import HypercubeAltitude.Graph

/-!
# Hypercubes `Q_d`, Pure-`Nat` Bit Flips, Regularity, Bipartiteness, `K_{2,3}`-Freeness, and Cartesian Products (`Hypercube`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Constructs the `d`-dimensional hypercube `cubeGraph d : SimpleGraph (2 ^ d)` using pure `Nat`
`bitAt` / `flipBit` arithmetic (zero bitwise library friction) and proves:
- `cubeGraph_regular`: `Q_d` is `d`-regular (`2 * edgeCount (cubeGraph d) = 2 ^ d * d`).
- `cubeGraph_bipartite`: `Q_d` is bipartite (by `popcount x % 2`).
- `cubeGraph_unique_4cycle` & `cubeGraph_k23free`: any two distinct vertices of `Q_d` share at most
  two common neighbors (`K_{2,3}`-free!).
- `cubeGraph_embed_succ`: canonical embedding `Q_d ↪ Q_{d + 1}` (`altitude_cube_mono`).
- `cartesianProduct`: Cartesian product `G □ H` of any two `SimpleGraph`s.
- `cubeGraph_cartesian_iso`: explicit graph isomorphism `Q_{m + n} ≃ Q_m □ Q_n`.
-/

namespace HypercubeAltitude

/-! ## Pure-`Nat` Bit Extraction, Bit Flipping, and Popcount -/

/-- Bit `i` of natural number `x` (true iff `(x / 2^i) % 2 = 1`). -/
def bitAt (x i : Nat) : Bool :=
  (x / 2 ^ i) % 2 == 1

/-- Flip bit `i` of natural number `x`. -/
def flipBit (x i : Nat) : Nat :=
  if bitAt x i then x - 2 ^ i else x + 2 ^ i

/-- Binary popcount (Hamming weight) of `n`, structurally recursive via fuel. -/
private def popcountFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + popcountFuel fuel (n / 2)

/-- Exact Hamming weight `popcount n` (since `n < 2^n` for all `n`, fuel `n` always suffices). -/
def popcount (n : Nat) : Nat := popcountFuel n n

private theorem popcountFuel_eq {fuel1 fuel2 n : Nat} (h1 : n ≤ fuel1) (h2 : n ≤ fuel2) :
    popcountFuel fuel1 n = popcountFuel fuel2 n := by
  induction fuel1 generalizing fuel2 n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    cases fuel2 with
    | zero => rfl
    | succ f2 => simp [popcountFuel]
  | succ f1 ih =>
    cases fuel2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn; simp [popcountFuel]
    | succ f2 =>
      unfold popcountFuel
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]
      · simp only [hn, ↓reduceIte]
        congr 1
        exact ih (by omega) (by omega)

theorem popcount_zero : popcount 0 = 0 := rfl

theorem popcount_eq_rec (n : Nat) (hn : n ≠ 0) :
    popcount n = n % 2 + popcount (n / 2) := by
  unfold popcount
  cases n with
  | zero => exact absurd rfl hn
  | succ m =>
    have hstep : popcountFuel (m + 1) (m + 1) = (m + 1) % 2 + popcountFuel m ((m + 1) / 2) := by
      conv => lhs; unfold popcountFuel
      simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [hstep]
    congr 1
    have hle : (m + 1) / 2 ≤ m := by omega
    exact popcountFuel_eq hle (Nat.le_refl _)

theorem popcount_two_mul (m : Nat) : popcount (2 * m) = popcount m := by
  by_cases hm : m = 0
  · subst hm; rfl
  · rw [popcount_eq_rec (2 * m) (by omega)]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m) / 2 = m := by omega
    rw [h1, h2, Nat.zero_add]

theorem popcount_two_mul_add_one (m : Nat) : popcount (2 * m + 1) = popcount m + 1 := by
  rw [popcount_eq_rec (2 * m + 1) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2, Nat.add_comm]

theorem popcount_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ popcount n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [popcount_eq_rec n (by omega)]
    by_cases hmod : n % 2 = 1
    · omega
    · have hdiv : 1 ≤ n / 2 := by omega
      have := ih (n / 2) (by omega) hdiv
      omega

/-! ## Pure-`Nat` Identities for `bitAt` and `flipBit` -/

theorem pow2_pos (i : Nat) : 0 < 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.pow_succ]; omega

theorem bitAt_true_iff (x i : Nat) : bitAt x i = true ↔ (x / 2 ^ i) % 2 = 1 := by
  unfold bitAt; simp

theorem bitAt_false_iff (x i : Nat) : bitAt x i = false ↔ (x / 2 ^ i) % 2 = 0 := by
  unfold bitAt
  have hmod : (x / 2 ^ i) % 2 = 0 ∨ (x / 2 ^ i) % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

theorem bitAt_true_le (x i : Nat) (h : bitAt x i = true) : 2 ^ i ≤ x := by
  have h1 : (x / 2 ^ i) % 2 = 1 := (bitAt_true_iff x i).mp h
  have hq : 1 ≤ x / 2 ^ i := by
    cases h0 : x / 2 ^ i with
    | zero => rw [h0] at h1; simp at h1
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hmul : 2 ^ i * 1 ≤ 2 ^ i * (x / 2 ^ i) := Nat.mul_le_mul_left (2 ^ i) hq
  have hdm := Nat.div_add_mod x (2 ^ i)
  omega

private theorem div_pow2_add (x i : Nat) : (x + 2 ^ i) / 2 ^ i = x / 2 ^ i + 1 := by
  have hpos := pow2_pos i
  have h1 : x + 2 ^ i = 2 ^ i * 1 + x := by omega
  rw [h1, Nat.mul_add_div hpos]; omega

private theorem div_pow2_sub {x i : Nat} (hx : 2 ^ i ≤ x) : (x - 2 ^ i) / 2 ^ i = x / 2 ^ i - 1 := by
  have h := div_pow2_add (x - 2 ^ i) i
  have hsub : x - 2 ^ i + 2 ^ i = x := by omega
  rw [hsub] at h
  rw [h]; exact (Nat.add_sub_cancel _ 1).symm

theorem bitAt_flipBit_self (x i : Nat) : bitAt (flipBit x i) i = !bitAt x i := by
  unfold flipBit
  cases hb : bitAt x i with
  | true =>
    simp only [↓reduceIte, Bool.not_true]
    rw [bitAt_false_iff, div_pow2_sub (bitAt_true_le x i hb)]
    have := (bitAt_true_iff x i).mp hb; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [bitAt_true_iff, div_pow2_add]
    have := (bitAt_false_iff x i).mp hb; omega

theorem flipBit_flipBit (x i : Nat) : flipBit (flipBit x i) i = x := by
  have hb' := bitAt_flipBit_self x i
  unfold flipBit
  cases hb : bitAt x i with
  | true =>
    have hle := bitAt_true_le x i hb
    have hfb : bitAt (x - 2 ^ i) i = false := by
      unfold flipBit at hb'; simp only [hb, ↓reduceIte, Bool.not_true] at hb'; exact hb'
    simp only [↓reduceIte, hfb, Bool.false_eq_true]; omega
  | false =>
    have hfb : bitAt (x + 2 ^ i) i = true := by
      unfold flipBit at hb'; simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hb'; exact hb'
    simp only [Bool.false_eq_true, ↓reduceIte, hfb]; omega

theorem flipBit_ne (x i : Nat) : flipBit x i ≠ x := by
  have hpos := pow2_pos i
  unfold flipBit
  cases hb : bitAt x i with
  | true => have := bitAt_true_le x i hb; simp only [↓reduceIte]; omega
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem bitAt_flipBit_ne {x i j : Nat} (hne : j ≠ i) : bitAt (flipBit x i) j = bitAt x j := by
  have hpj := pow2_pos j
  have hpi := pow2_pos i
  by_cases hlt : i < j
  · -- `2^i` is strictly below `2^j`, and adding/subtracting `2^i` cannot cross a multiple of `2^j`!
    have hdiv_pow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hsub_ge : 1 ≤ j - i := by omega
    have h2m : 2 ∣ 2 ^ (j - i) := by
      have : j - i = (j - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact ⟨2 ^ (j - i - 1), by omega⟩
    have hrem : ∀ q r, r < 2 ^ j → (q * 2 ^ j + r) / 2 ^ j = q := fun q r hr => by
      rw [Nat.mul_comm, Nat.mul_add_div hpj, Nat.div_eq_of_lt hr, Nat.add_zero]
    let q := x / 2 ^ j
    let r := x % 2 ^ j
    have hx : x = q * 2 ^ j + r := by have := Nat.div_add_mod x (2 ^ j); rw [Nat.mul_comm] at this; exact this.symm
    have hr_lt : r < 2 ^ j := Nat.mod_lt x hpj
    have hbit_r : bitAt x i = bitAt r i := by
      unfold bitAt; congr 1
      have h1 : x / 2 ^ i = q * 2 ^ (j - i) + r / 2 ^ i := by
        have hx2 : x = 2 ^ i * (q * 2 ^ (j - i)) + r := by
          rw [hx, hdiv_pow, ← Nat.mul_assoc q, Nat.mul_comm q (2 ^ i), Nat.mul_assoc (2 ^ i)]
        rw [hx2, Nat.mul_add_div hpi]
      rw [h1]
      rcases h2m with ⟨k, hk⟩
      have h2 : q * 2 ^ (j - i) = 2 * (q * k) := by
        rw [hk, ← Nat.mul_assoc q 2 k, Nat.mul_comm q 2, Nat.mul_assoc 2 q k]
      rw [h2, Nat.mul_add_mod]
    unfold flipBit
    cases hb : bitAt x i with
    | true =>
      have hbr : bitAt r i = true := by rw [← hbit_r]; exact hb
      have hr_ge : 2 ^ i ≤ r := bitAt_true_le r i hbr
      simp only [↓reduceIte]
      have hxsub : x - 2 ^ i = q * 2 ^ j + (r - 2 ^ i) := by omega
      unfold bitAt; rw [hxsub, hrem q (r - 2 ^ i) (by omega)]
    | false =>
      have hbr : bitAt r i = false := by rw [← hbit_r]; exact hb
      have hr_plus : r + 2 ^ i < 2 ^ j := by
        -- Write `r = (r / 2^i) * 2^i + (r % 2^i)`. Since `r / 2^i` is even and `< 2^(j-i)` (even!), `r/2^i + 1 < 2^(j-i)`!
        have hq_even : (r / 2 ^ i) % 2 = 0 := (bitAt_false_iff r i).mp hbr
        have hq_lt : r / 2 ^ i < 2 ^ (j - i) := by
          rw [hdiv_pow] at hr_lt
          exact (Nat.div_lt_iff_lt_mul hpi).mpr (by rw [Nat.mul_comm]; exact hr_lt)
        rcases h2m with ⟨k, hk⟩
        have hq_le : r / 2 ^ i + 2 ≤ 2 ^ (j - i) := by omega
        have hdm := Nat.div_add_mod r (2 ^ i)
        have hrm := Nat.mod_lt r hpi
        have hmul : 2 ^ i * (r / 2 ^ i + 2) ≤ 2 ^ i * 2 ^ (j - i) := Nat.mul_le_mul_left (2 ^ i) hq_le
        rw [Nat.mul_add] at hmul; rw [hdiv_pow]; omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hxadd : x + 2 ^ i = q * 2 ^ j + (r + 2 ^ i) := by omega
      unfold bitAt; rw [hxadd, hrem q (r + 2 ^ i) hr_plus]
  · -- `j < i`: `2^i` is an EVEN multiple of `2^j`, so adding/subtracting `2^i` shifts `x / 2^j` by an even number!
    have hgt : j < i := by omega
    have hdiv_pow : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← Nat.pow_add]; congr 1; omega
    have h2m : 2 ∣ 2 ^ (i - j) := by
      have : i - j = (i - j - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact ⟨2 ^ (i - j - 1), by omega⟩
    rcases h2m with ⟨k, hk⟩
    unfold flipBit
    cases hb : bitAt x i with
    | true =>
      have hxge : 2 ^ i ≤ x := bitAt_true_le x i hb
      simp only [↓reduceIte]
      have hsub : (x - 2 ^ i) / 2 ^ j + 2 * k = x / 2 ^ j := by
        have hpow_eq : 2 ^ i = 2 ^ j * (2 * k) := by rw [hdiv_pow, hk]
        have h1 : x = 2 ^ j * (2 * k) + (x - 2 ^ i) := by omega
        have h2 := congrArg (· / 2 ^ j) h1
        rw [Nat.mul_add_div hpj] at h2; omega
      unfold bitAt; congr 1; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : x + 2 ^ i = 2 ^ j * (2 * k) + x := by rw [hdiv_pow, hk]; omega
      have h2 : (x + 2 ^ i) / 2 ^ j = 2 * k + x / 2 ^ j := by rw [h1, Nat.mul_add_div hpj]
      unfold bitAt; congr 1; omega

theorem flipBit_lt {d x i : Nat} (hx : x < 2 ^ d) (hi : i < d) : flipBit x i < 2 ^ d := by
  have hb_top : bitAt x d = false := by
    rw [bitAt_false_iff, Nat.div_eq_of_lt hx]
  -- Write `x = (x / 2^i) * 2^i + x % 2^i`
  have hpi := pow2_pos i
  have hdiv : 2 ^ d = 2 ^ i * 2 ^ (d - i) := by rw [← Nat.pow_add]; congr 1; omega
  have h2m : 2 ∣ 2 ^ (d - i) := by
    have : d - i = (d - i - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact ⟨2 ^ (d - i - 1), by omega⟩
  rcases h2m with ⟨k, hk⟩
  unfold flipBit
  cases hb : bitAt x i with
  | true => simp only [↓reduceIte]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hq_even : (x / 2 ^ i) % 2 = 0 := (bitAt_false_iff x i).mp hb
    have hq_lt : x / 2 ^ i < 2 ^ (d - i) := by
      rw [hdiv] at hx; exact (Nat.div_lt_iff_lt_mul hpi).mpr (by rw [Nat.mul_comm]; exact hx)
    have hq_le : x / 2 ^ i + 2 ≤ 2 ^ (d - i) := by omega
    have hdm := Nat.div_add_mod x (2 ^ i)
    have hrm := Nat.mod_lt x hpi
    have hmul : 2 ^ i * (x / 2 ^ i + 2) ≤ 2 ^ i * 2 ^ (d - i) := Nat.mul_le_mul_left (2 ^ i) hq_le
    rw [Nat.mul_add] at hmul; rw [hdiv]; omega

theorem flipBit_inj {x i j : Nat} (h : flipBit x i = flipBit x j) : i = j := by
  by_cases hne : i = j
  · exact hne
  · exfalso
    have h1 := bitAt_flipBit_self x i
    have h2 : bitAt (flipBit x j) i = bitAt x i := bitAt_flipBit_ne hne
    rw [← h, h1] at h2
    cases hb : bitAt x i <;> simp [hb] at h2

theorem eq_of_all_bitAt_eq {x y : Nat} (h : ∀ i, bitAt x i = bitAt y i) : x = y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy0 : y = 0
      · exact hy0.symm
      · exfalso
        -- Find lowest set bit of `y > 0`
        have hex : ∀ m, 1 ≤ m → ∃ i, bitAt m i = true := by
          intro m; induction m using Nat.strongRecOn with
          | ind m ihm =>
            intro hm
            by_cases hm1 : m % 2 = 1
            · exact ⟨0, by rw [bitAt_true_iff]; simp [hm1]⟩
            · rcases ihm (m / 2) (by omega) (by omega) with ⟨j, hj⟩
              refine ⟨j + 1, ?_⟩
              rw [bitAt_true_iff] at hj ⊢
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]; exact hj
        rcases hex y (by omega) with ⟨i, hi⟩
        have h0 : bitAt 0 i = false := by rw [bitAt_false_iff]; simp
        have he := h i; rw [h0, hi] at he; exact Bool.false_ne_true he
    · have hbit0 : x % 2 = y % 2 := by
        have h0 := h 0; unfold bitAt at h0; simp only [Nat.pow_zero, Nat.div_one] at h0
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> simp_all
      have hdiv : x / 2 = y / 2 := ih (x / 2) (by omega) (fun i => by
        have hi := h (i + 1)
        unfold bitAt at hi ⊢
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi
        exact hi)
      omega

theorem flipBit_comm (x i j : Nat) : flipBit (flipBit x i) j = flipBit (flipBit x j) i := by
  apply eq_of_all_bitAt_eq; intro k
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · subst hij; rfl
    · rw [bitAt_flipBit_ne hij, bitAt_flipBit_self, bitAt_flipBit_self, bitAt_flipBit_ne hij]
  · by_cases hkj : k = j
    · subst hkj
      rw [bitAt_flipBit_self, bitAt_flipBit_ne hki, bitAt_flipBit_ne hki, bitAt_flipBit_self]
    · rw [bitAt_flipBit_ne hkj, bitAt_flipBit_ne hki, bitAt_flipBit_ne hki, bitAt_flipBit_ne hkj]

theorem popcount_flipBit_parity (x i : Nat) : popcount (flipBit x i) % 2 ≠ popcount x % 2 := by
  induction i generalizing x with
  | zero =>
    unfold flipBit bitAt
    simp only [Nat.pow_zero, Nat.div_one]
    by_cases hx : x % 2 = 1
    · simp only [hx, beq_self_eq_true, ↓reduceIte]
      have hx_eq : x = 2 * (x / 2) + 1 := by omega
      have hsub : x - 1 = 2 * (x / 2) := by omega
      rw [hsub, popcount_two_mul]
      conv => rhs; rw [hx_eq, popcount_two_mul_add_one]
      omega
    · have hx0 : x % 2 = 0 := by omega
      simp only [hx0, beq_iff_eq, show ¬ (0 = 1) by omega, ↓reduceIte]
      have hx_eq : x = 2 * (x / 2) := by omega
      have hadd : x + 1 = 2 * (x / 2) + 1 := by omega
      rw [hadd, popcount_two_mul_add_one]
      conv => rhs; rw [hx_eq, popcount_two_mul]
      omega
  | succ i ih =>
    have hbit : bitAt x (i + 1) = bitAt (x / 2) i := by
      unfold bitAt; rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
    have hflip : flipBit x (i + 1) = 2 * flipBit (x / 2) i + x % 2 := by
      unfold flipBit
      rw [hbit]
      cases hb : bitAt (x / 2) i with
      | true =>
        have hle := bitAt_true_le (x / 2) i hb
        simp only [↓reduceIte, Nat.pow_succ]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_succ]; omega
    rw [hflip]
    have hx_split : x = 2 * (x / 2) + x % 2 := by omega
    by_cases hmod : x % 2 = 0
    · rw [hmod, Nat.add_zero, popcount_two_mul]
      conv => rhs; rw [hx_split, hmod, Nat.add_zero, popcount_two_mul]
      exact ih (x / 2)
    · have hmod1 : x % 2 = 1 := by omega
      rw [hmod1, popcount_two_mul_add_one]
      conv => rhs; rw [hx_split, hmod1, popcount_two_mul_add_one]
      have hne := ih (x / 2); omega

/-! ## The `d`-Dimensional Hypercube `cubeGraph d` -/

/-- The `d`-dimensional hypercube `Q_d` on `Fin (2 ^ d)`. -/
def cubeGraph (d : Nat) : SimpleGraph (2 ^ d) where
  adj x y := (List.range d).any (fun i => y.val == flipBit x.val i)
  symm x y := by
    have hiff : ∀ a b : Fin (2 ^ d),
        ((List.range d).any (fun i => b.val == flipBit a.val i) = true) ↔
        ∃ i < d, b.val = flipBit a.val i := fun a b => by
      rw [List.any_eq_true]
      constructor
      · intro ⟨i, hi, he⟩; exact ⟨i, List.mem_range.mp hi, beq_iff_eq.mp he⟩
      · intro ⟨i, hi, he⟩; exact ⟨i, List.mem_range.mpr hi, beq_iff_eq.mpr he⟩
    cases h1 : (List.range d).any (fun i => y.val == flipBit x.val i) <;>
    cases h2 : (List.range d).any (fun i => x.val == flipBit y.val i)
    · rfl
    · exfalso; rcases (hiff y x).mp h2 with ⟨i, hi, he⟩
      have he' : y.val = flipBit x.val i := by rw [he, flipBit_flipBit]
      exact Bool.false_ne_true (h1.symm.trans ((hiff x y).mpr ⟨i, hi, he'⟩))
    · exfalso; rcases (hiff x y).mp h1 with ⟨i, hi, he⟩
      have he' : x.val = flipBit y.val i := by rw [he, flipBit_flipBit]
      exact Bool.false_ne_true (h2.symm.trans ((hiff y x).mpr ⟨i, hi, he'⟩))
    · rfl
  irrefl x := by
    cases h : (List.range d).any (fun i => x.val == flipBit x.val i) with
    | false => rfl
    | true =>
      rw [List.any_eq_true] at h
      rcases h with ⟨i, _, he⟩
      exact absurd (beq_iff_eq.mp he).symm (flipBit_ne x.val i)

theorem cubeGraph_adj_iff (d : Nat) (x y : Fin (2 ^ d)) :
    (cubeGraph d).adj x y = true ↔ ∃ i < d, y.val = flipBit x.val i := by
  unfold cubeGraph
  dsimp only
  rw [List.any_eq_true]
  constructor
  · intro ⟨i, hi, he⟩; exact ⟨i, List.mem_range.mp hi, beq_iff_eq.mp he⟩
  · intro ⟨i, hi, he⟩; exact ⟨i, List.mem_range.mpr hi, beq_iff_eq.mpr he⟩

/-- Neighbor of `x` in `Q_d` along direction `i : Fin d`. -/
def cubeNbr {d : Nat} (x : Fin (2 ^ d)) (i : Fin d) : Fin (2 ^ d) :=
  ⟨flipBit x.val i.val, flipBit_lt x.isLt i.isLt⟩

theorem cubeGraph_adj_cubeNbr {d : Nat} (x : Fin (2 ^ d)) (i : Fin d) :
    (cubeGraph d).adj x (cubeNbr x i) = true :=
  (cubeGraph_adj_iff d x (cubeNbr x i)).mpr ⟨i.val, i.isLt, rfl⟩

/-- `Q_d` is `d`-regular! -/
theorem cubeGraph_regular (d : Nat) : (cubeGraph d).IsRegular d := by
  intro x
  unfold SimpleGraph.deg countFin
  have h1 : ∀ y : Fin (2 ^ d),
      (if (cubeGraph d).adj x y then 1 else 0) =
      sumFin d (fun i => if y = cubeNbr x i then 1 else 0) := by
    intro y
    by_cases hadj : (cubeGraph d).adj x y = true
    · simp only [hadj, ↓reduceIte]
      rcases (cubeGraph_adj_iff d x y).mp hadj with ⟨i, hi, he⟩
      have hy : y = cubeNbr x ⟨i, hi⟩ := Fin.ext he
      rw [sumFin_congr (g := fun j : Fin d => if j = ⟨i, hi⟩ then 1 else 0)]
      · exact (sumFin_ite_eq d ⟨i, hi⟩ (fun _ => 1)).symm
      · intro j
        by_cases hj : j = ⟨i, hi⟩
        · subst hj; simp [hy]
        · have hne : y ≠ cubeNbr x j := fun h => hj (Fin.ext (flipBit_inj (congrArg Fin.val (hy.symm.trans h))).symm)
          simp [hj, hne]
    · have hfl : (cubeGraph d).adj x y = false := by cases h : (cubeGraph d).adj x y <;> simp_all
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      symm
      rw [sumFin_congr (g := fun _ => 0)]
      · rw [sumFin_const, Nat.mul_zero]
      · intro j
        have hne : y ≠ cubeNbr x j := fun h => by
          subst h; exact hadj (cubeGraph_adj_cubeNbr x j)
        simp [hne]
  rw [sumFin_congr h1, sumFin_swap]
  have h2 : ∀ i : Fin d, sumFin (2 ^ d) (fun y => if y = cubeNbr x i then 1 else 0) = 1 := fun i =>
    sumFin_ite_eq (2 ^ d) (cubeNbr x i) (fun _ => 1)
  rw [sumFin_congr h2, sumFin_const, Nat.mul_one]

/-- `Q_d` is bipartite (colored by `popcount x.val % 2`). -/
theorem cubeGraph_bipartite (d : Nat) : (cubeGraph d).IsBipartite := by
  refine ⟨fun x => popcount x.val % 2 == 1, fun u v hadj => ?_⟩
  rcases (cubeGraph_adj_iff d u v).mp hadj with ⟨i, _, he⟩
  have hpar := popcount_flipBit_parity u.val i
  rw [← he] at hpar
  intro hcol
  have hu : popcount u.val % 2 = 0 ∨ popcount u.val % 2 = 1 := by omega
  have hv : popcount v.val % 2 = 0 ∨ popcount v.val % 2 = 1 := by omega
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all

/-- Unique-4-cycle property of `Q_d`: two distinct vertices share at most two common neighbors! -/
theorem cubeGraph_unique_4cycle (d : Nat) :
    ∀ u1 u2 v1 v2 v3 : Fin (2 ^ d), u1 ≠ u2 → v1 ≠ v2 →
      (cubeGraph d).adj u1 v1 = true → (cubeGraph d).adj u1 v2 = true → (cubeGraph d).adj u1 v3 = true →
      (cubeGraph d).adj u2 v1 = true → (cubeGraph d).adj u2 v2 = true → (cubeGraph d).adj u2 v3 = true →
      v3 = v1 ∨ v3 = v2 := by
  intro u1 u2 v1 v2 v3 hu h12 a1 a2 a3 b1 b2 b3
  rcases (cubeGraph_adj_iff d u1 v1).mp a1 with ⟨i1, _, hv1⟩
  rcases (cubeGraph_adj_iff d u1 v2).mp a2 with ⟨i2, _, hv2⟩
  rcases (cubeGraph_adj_iff d u1 v3).mp a3 with ⟨i3, _, hv3⟩
  rcases (cubeGraph_adj_iff d v1 u2).mp ((cubeGraph d).symm u2 v1 ▸ b1) with ⟨j1, _, hu2_1⟩
  rcases (cubeGraph_adj_iff d v2 u2).mp ((cubeGraph d).symm u2 v2 ▸ b2) with ⟨j2, _, hu2_2⟩
  rcases (cubeGraph_adj_iff d v3 u2).mp ((cubeGraph d).symm u2 v3 ▸ b3) with ⟨j3, _, hu2_3⟩
  have hi12 : i1 ≠ i2 := fun h => h12 (Fin.ext (by rw [hv1, hv2, h]))
  have hj1_ne : j1 ≠ i1 := fun h => hu (Fin.ext (by rw [hu2_1, hv1, h, flipBit_flipBit])).symm
  -- `u2 = flipBit (flipBit u1 i1) j1`, so `u2` differs from `u1` ONLY at bits `i1` and `j1`!
  have hbit_u2 : ∀ k, k ≠ i1 → k ≠ j1 → bitAt u2.val k = bitAt u1.val k := fun k hk1 hk2 => by
    rw [hu2_1, hv1, bitAt_flipBit_ne hk2, bitAt_flipBit_ne hk1]
  -- Since `u2 = flipBit (flipBit u1 i2) j2`, `i2` must be `j1` (else `bitAt u2 i2` contradicts `i2 ≠ i1, j1`)!
  have hi2_eq : i2 = j1 := by
    by_cases hc : i2 = j1
    · exact hc
    · exfalso
      have hne_u2 : bitAt u2.val i2 = bitAt u1.val i2 := hbit_u2 i2 hi12.symm hc
      have hj2_ne : j2 ≠ i2 := fun h => hu (Fin.ext (by rw [hu2_2, hv2, h, flipBit_flipBit])).symm
      have hdiff : bitAt u2.val i2 = !bitAt u1.val i2 := by
        rw [hu2_2, hv2, bitAt_flipBit_ne hj2_ne.symm, bitAt_flipBit_self]
      rw [hne_u2] at hdiff
      cases hb : bitAt u1.val i2 <;> simp [hb] at hdiff
  -- Similarly `i3 ∈ {i1, j1} = {i1, i2}`!
  by_cases hc1 : i3 = i1
  · left; exact Fin.ext (by rw [hv3, hv1, hc1])
  · by_cases hc2 : i3 = j1
    · right; exact Fin.ext (by rw [hv3, hv2, hc2, hi2_eq])
    · exfalso
      have hne_u2 : bitAt u2.val i3 = bitAt u1.val i3 := hbit_u2 i3 hc1 hc2
      have hj3_ne : j3 ≠ i3 := fun h => hu (Fin.ext (by rw [hu2_3, hv3, h, flipBit_flipBit])).symm
      have hdiff : bitAt u2.val i3 = !bitAt u1.val i3 := by
        rw [hu2_3, hv3, bitAt_flipBit_ne hj3_ne.symm, bitAt_flipBit_self]
      rw [hne_u2] at hdiff
      cases hb : bitAt u1.val i3 <;> simp [hb] at hdiff

/-- Every hypercube `Q_d` is `K_{2,3}`-free! -/
theorem cubeGraph_k23free (d : Nat) : (cubeGraph d).IsK23Free :=
  SimpleGraph.isK23Free_of_two_common_nbrs (cubeGraph_unique_4cycle d)

/-- Canonical subgraph embedding `Q_d ↪ Q_{d + 1}`. -/
def cubeGraph_embed_succ (d : Nat) : (cubeGraph d).Embedding (cubeGraph (d + 1)) where
  toFun x := ⟨x.val, by have := x.isLt; rw [Nat.pow_succ]; omega⟩
  inj _ _ h := Fin.ext (by have := congrArg Fin.val h; exact this)
  map_adj u v h := by
    rcases (cubeGraph_adj_iff d u v).mp h with ⟨i, hi, he⟩
    exact (cubeGraph_adj_iff (d + 1) _ _).mpr ⟨i, by omega, he⟩

theorem altitude_cube_mono_succ {d k : Nat} (h : HasAltitudeGe (cubeGraph d) k) :
    HasAltitudeGe (cubeGraph (d + 1)) k :=
  altitude_ge_subgraph (cubeGraph_embed_succ d) h

theorem altitude_cube_mono {d1 d2 k : Nat} (hle : d1 ≤ d2) (h : HasAltitudeGe (cubeGraph d1) k) :
    HasAltitudeGe (cubeGraph d2) k := by
  induction d2 with
  | zero =>
    have hd : d1 = 0 := by omega
    subst hd; exact h
  | succ d2 ih =>
    by_cases he : d1 = d2 + 1
    · subst he; exact h
    · exact altitude_cube_mono_succ (ih (by omega))

/-! ## Cartesian Product `G □ H` and `Q_{m + n} ≃ Q_m □ Q_n` -/

/-- Cartesian product `G □ H` on `Fin (m * n)` via `(g, h) ↦ h.val * m + g.val`. -/
def cartesianProduct {m n : Nat} (G : SimpleGraph m) (H : SimpleGraph n) : SimpleGraph (m * n) where
  adj x y :=
    if hm : 0 < m then
      let gx : Fin m := ⟨x.val % m, Nat.mod_lt _ hm⟩
      let gy : Fin m := ⟨y.val % m, Nat.mod_lt _ hm⟩
      let hx : Fin n := ⟨x.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm m n))⟩
      let hy : Fin n := ⟨y.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (Nat.lt_of_lt_of_eq y.isLt (Nat.mul_comm m n))⟩
      ((hx == hy) && G.adj gx gy) || ((gx == gy) && H.adj hx hy)
    else false
  symm x y := by
    have hbeq : ∀ {k : Nat} (a b : Fin k), (a == b) = (b == a) := fun a b => by
      by_cases h : a = b
      · subst h; simp
      · have h' : b ≠ a := fun e => h e.symm
        simp [beq_false_of_ne h, beq_false_of_ne h']
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte]
      rw [G.symm, H.symm, hbeq (⟨x.val / m, _⟩ : Fin n), hbeq (⟨x.val % m, _⟩ : Fin m)]
    · simp only [hm, ↓reduceDIte]
  irrefl x := by
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte, G.irrefl, H.irrefl, Bool.and_false, Bool.or_self]
    · simp only [hm, ↓reduceDIte]

theorem flipBit_low {m x y i : Nat} (_hx : x < 2 ^ m) (hi : i < m) :
    flipBit (x + y * 2 ^ m) i = flipBit x i + y * 2 ^ m := by
  have hpi := pow2_pos i
  have hdiv : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← Nat.pow_add]; congr 1; omega
  have h2m : 2 ∣ 2 ^ (m - i) := by
    have : m - i = (m - i - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact ⟨2 ^ (m - i - 1), by omega⟩
  rcases h2m with ⟨k, hk⟩
  have hbit : bitAt (x + y * 2 ^ m) i = bitAt x i := by
    unfold bitAt; congr 1
    have h1 : x + y * 2 ^ m = 2 ^ i * (y * (2 * k)) + x := by
      rw [hdiv, hk, ← Nat.mul_assoc y (2 ^ i), Nat.mul_comm y (2 ^ i), Nat.mul_assoc (2 ^ i)]; omega
    have h2 : y * (2 * k) = 2 * (y * k) := by
      rw [← Nat.mul_assoc y 2 k, Nat.mul_comm y 2, Nat.mul_assoc 2 y k]
    rw [h1, Nat.mul_add_div hpi, h2, Nat.mul_add_mod]
  unfold flipBit; rw [hbit]
  cases hb : bitAt x i with
  | true =>
    have hle := bitAt_true_le x i hb
    simp only [↓reduceIte]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem flipBit_high {m x y j : Nat} (hx : x < 2 ^ m) :
    flipBit (x + y * 2 ^ m) (m + j) = x + flipBit y j * 2 ^ m := by
  have hpm := pow2_pos m
  have hpj := pow2_pos j
  have hbit : bitAt (x + y * 2 ^ m) (m + j) = bitAt y j := by
    unfold bitAt; congr 1
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have h1 : (x + y * 2 ^ m) / 2 ^ m = y := by
      rw [Nat.add_comm, Nat.mul_comm y, Nat.mul_add_div hpm, Nat.div_eq_of_lt hx, Nat.add_zero]
    rw [h1]
  unfold flipBit; rw [hbit, Nat.pow_add]
  cases hb : bitAt y j with
  | true =>
    have hle := bitAt_true_le y j hb
    simp only [↓reduceIte]
    have hsub : (y - 2 ^ j) * 2 ^ m + 2 ^ m * 2 ^ j = y * 2 ^ m := by
      rw [Nat.mul_comm (2 ^ m) (2 ^ j), ← Nat.add_mul]; congr 1; omega
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Nat.add_mul, Nat.mul_comm (2 ^ j) (2 ^ m)]; omega

/-- Explicit graph isomorphism `Q_{m + n} ≃ Q_m □ Q_n` (Kulamarva Lemma 18). -/
def cubeGraph_cartesian_iso (m n : Nat) :
    (cubeGraph (m + n)).Iso (cartesianProduct (cubeGraph m) (cubeGraph n)) where
  toFun x := ⟨x.val, by rw [← Nat.pow_add]; exact x.isLt⟩
  invFun y := ⟨y.val, by rw [Nat.pow_add]; exact y.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_adj u v := by
    have hpm : 0 < 2 ^ m := pow2_pos m
    have hu_div : u.val / 2 ^ m < 2 ^ n :=
      (Nat.div_lt_iff_lt_mul hpm).mpr (Nat.lt_of_lt_of_eq u.isLt (by rw [Nat.pow_add, Nat.mul_comm]))
    have hv_div : v.val / 2 ^ m < 2 ^ n :=
      (Nat.div_lt_iff_lt_mul hpm).mpr (Nat.lt_of_lt_of_eq v.isLt (by rw [Nat.pow_add, Nat.mul_comm]))
    unfold cartesianProduct; dsimp only
    simp only [hpm, ↓reduceDIte]
    have hiff :
        (((⟨u.val / 2 ^ m, hu_div⟩ : Fin (2 ^ n)) == ⟨v.val / 2 ^ m, hv_div⟩) &&
          (cubeGraph m).adj ⟨u.val % 2 ^ m, Nat.mod_lt _ hpm⟩ ⟨v.val % 2 ^ m, Nat.mod_lt _ hpm⟩ ||
         ((⟨u.val % 2 ^ m, Nat.mod_lt _ hpm⟩ : Fin (2 ^ m)) == ⟨v.val % 2 ^ m, Nat.mod_lt _ hpm⟩) &&
          (cubeGraph n).adj ⟨u.val / 2 ^ m, hu_div⟩ ⟨v.val / 2 ^ m, hv_div⟩) = true ↔
        (cubeGraph (m + n)).adj u v = true := by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
          cubeGraph_adj_iff m, cubeGraph_adj_iff n, cubeGraph_adj_iff (m + n)]
      have hu_split : u.val = u.val % 2 ^ m + (u.val / 2 ^ m) * 2 ^ m := by
        have := Nat.div_add_mod u.val (2 ^ m); rw [Nat.mul_comm] at this; omega
      have hv_split : v.val = v.val % 2 ^ m + (v.val / 2 ^ m) * 2 ^ m := by
        have := Nat.div_add_mod v.val (2 ^ m); rw [Nat.mul_comm] at this; omega
      constructor
      · intro h
        rcases h with ⟨hdiv, ⟨i, hi, he⟩⟩ | ⟨hmod, ⟨j, hj, he⟩⟩
        · refine ⟨i, by omega, ?_⟩
          have hd : u.val / 2 ^ m = v.val / 2 ^ m := congrArg Fin.val hdiv
          rw [hv_split, hu_split, flipBit_low (Nat.mod_lt _ hpm) hi, ← hd]; dsimp at he; rw [he]
        · refine ⟨m + j, by omega, ?_⟩
          have hm' : u.val % 2 ^ m = v.val % 2 ^ m := congrArg Fin.val hmod
          rw [hv_split, hu_split, flipBit_high (Nat.mod_lt _ hpm), ← hm']; dsimp at he; rw [he]
      · intro ⟨k, hk, he⟩
        by_cases hkm : k < m
        · left
          rw [hu_split, flipBit_low (Nat.mod_lt _ hpm) hkm] at he
          have hfl_lt := flipBit_lt (Nat.mod_lt u.val hpm) hkm
          have hdiv : v.val / 2 ^ m = u.val / 2 ^ m := by
            rw [he, Nat.add_comm, Nat.mul_comm _ (2 ^ m), Nat.mul_add_div hpm, Nat.div_eq_of_lt hfl_lt, Nat.add_zero]
          have hmod : v.val % 2 ^ m = flipBit (u.val % 2 ^ m) k := by
            rw [he, Nat.add_comm, Nat.mul_comm _ (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt hfl_lt]
          exact ⟨Fin.ext hdiv.symm, ⟨k, hkm, hmod⟩⟩
        · right
          have hkj : k - m < n := by omega
          have hk_eq : k = m + (k - m) := by omega
          rw [hk_eq, hu_split, flipBit_high (Nat.mod_lt _ hpm)] at he
          have hmod : v.val % 2 ^ m = u.val % 2 ^ m := by
            rw [he, Nat.add_comm, Nat.mul_comm _ (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hpm)]
          have hdiv : v.val / 2 ^ m = flipBit (u.val / 2 ^ m) (k - m) := by
            rw [he, Nat.add_comm, Nat.mul_comm _ (2 ^ m), Nat.mul_add_div hpm, Nat.div_eq_of_lt (Nat.mod_lt _ hpm), Nat.add_zero]
          exact ⟨Fin.ext hmod.symm, ⟨k - m, hkj, hdiv⟩⟩
    cases h1 : (((⟨u.val / 2 ^ m, hu_div⟩ : Fin (2 ^ n)) == ⟨v.val / 2 ^ m, hv_div⟩) &&
          (cubeGraph m).adj ⟨u.val % 2 ^ m, Nat.mod_lt _ hpm⟩ ⟨v.val % 2 ^ m, Nat.mod_lt _ hpm⟩ ||
         ((⟨u.val % 2 ^ m, Nat.mod_lt _ hpm⟩ : Fin (2 ^ m)) == ⟨v.val % 2 ^ m, Nat.mod_lt _ hpm⟩) &&
          (cubeGraph n).adj ⟨u.val / 2 ^ m, hu_div⟩ ⟨v.val / 2 ^ m, hv_div⟩) <;>
    cases h2 : (cubeGraph (m + n)).adj u v
    · rfl
    · exact absurd (hiff.mpr h2) (by simp [h1])
    · exact absurd (hiff.mp h1) (by simp [h2])
    · rfl

end HypercubeAltitude
