import HypercubeAltitude.Hypercube

/-!
# Harper–Hart–Lindsey Exact Edge-Isoperimetric Theorem for `Q_d` (`Harper`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Proves:
- `harperZeta n := ∑_{i < n} popcount i` (exact edge-isoperimetric function `ζ_n(Q_d)`).
- `hart_superadd`: Hart's (1976) exact discrete superadditivity inequality
  `harperZeta a + harperZeta b + min a b ≤ harperZeta (a + b)` for all `a, b : Nat`.
- `harper_edge_isoperimetric`: for EVERY `d : Nat` and EVERY subset `S : Fin (2 ^ d) → Bool`,
  `(cubeGraph d).inducedEdges S ≤ harperZeta (countFin (2 ^ d) S)`.
- `two_harperZeta_sub_mono`: monotonicity of `2 * harperZeta m - (m - 1)` for `1 ≤ m ≤ k`,
  powering De Silva–Molla–Pfender–Retter–Tait's pedestrian lower bound and our zero-slack
  hybrid proofs for `Q_6` and `Q_9`!
-/

namespace HypercubeAltitude

/-- Exact Harper–Hart–Lindsey edge-isoperimetric function `ζ_n(Q_d) = ∑_{i=0}^{n-1} popcount(i)`. -/
def harperZeta : Nat → Nat
  | 0 => 0
  | n + 1 => harperZeta n + popcount n

theorem harperZeta_zero : harperZeta 0 = 0 := rfl

theorem harperZeta_two_mul (m : Nat) : harperZeta (2 * m) = 2 * harperZeta m + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have h2 : harperZeta ((2 * m + 1) + 1) = harperZeta (2 * m) + popcount (2 * m) + popcount (2 * m + 1) := rfl
    have h3 : harperZeta (m + 1) = harperZeta m + popcount m := rfl
    rw [h1, h2, h3, ih, popcount_two_mul_add_one, popcount_two_mul]
    omega

theorem harperZeta_two_mul_add_one (m : Nat) :
    harperZeta (2 * m + 1) = harperZeta m + harperZeta (m + 1) + m := by
  have h1 : harperZeta (2 * m + 1) = harperZeta (2 * m) + popcount (2 * m) := rfl
  have h2 : harperZeta (m + 1) = harperZeta m + popcount m := rfl
  rw [h1, harperZeta_two_mul, popcount_two_mul, h2]; omega

/-- **Hart's (1976) Exact Discrete Superadditivity Theorem (`hart_superadd`):**
For ALL `a, b : Nat`, `harperZeta a + harperZeta b + min a b ≤ harperZeta (a + b)`! -/
theorem hart_superadd (a b : Nat) :
    harperZeta a + harperZeta b + min a b ≤ harperZeta (a + b) := by
  suffices h : ∀ s a b, a + b = s → a ≤ b → harperZeta a + harperZeta b + a ≤ harperZeta (a + b) by
    by_cases hab : a ≤ b
    · have hmin : min a b = a := Nat.min_eq_left hab
      rw [hmin]; exact h (a + b) a b rfl hab
    · have hba : b ≤ a := by omega
      have hmin : min a b = b := Nat.min_eq_right hba
      rw [hmin, Nat.add_comm a b, Nat.add_comm (harperZeta a) (harperZeta b)]
      exact h (b + a) b a rfl hba
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hs hab
    by_cases ha0 : a = 0
    · subst ha0; simp [harperZeta]
    · by_cases hmod_a : a % 2 = 0 <;> by_cases hmod_b : b % 2 = 0
      · -- Case (2p, 2q)
        let p := a / 2; let q := b / 2
        have ha : a = 2 * p := by omega
        have hb : b = 2 * q := by omega
        rw [ha, hb, ← Nat.mul_add 2 p q, harperZeta_two_mul, harperZeta_two_mul, harperZeta_two_mul]
        have hih := ih (p + q) (by omega) p q rfl (by omega)
        omega
      · -- Case (2p, 2q + 1)
        let p := a / 2; let q := b / 2
        have ha : a = 2 * p := by omega
        have hb : b = 2 * q + 1 := by omega
        have hab_eq : 2 * p + (2 * q + 1) = 2 * (p + q) + 1 := by omega
        rw [ha, hb, hab_eq, harperZeta_two_mul, harperZeta_two_mul_add_one, harperZeta_two_mul_add_one]
        have hih1 := ih (p + q) (by omega) p q rfl (by omega)
        have hih2 := ih (p + (q + 1)) (by omega) p (q + 1) rfl (by omega)
        have heq2 : p + (q + 1) = p + q + 1 := by omega
        rw [heq2] at hih2
        omega
      · -- Case (2p + 1, 2q) with `p + 1 ≤ q`
        let p := a / 2; let q := b / 2
        have ha : a = 2 * p + 1 := by omega
        have hb : b = 2 * q := by omega
        have hab_eq : (2 * p + 1) + 2 * q = 2 * (p + q) + 1 := by omega
        rw [ha, hb, hab_eq, harperZeta_two_mul_add_one, harperZeta_two_mul, harperZeta_two_mul_add_one]
        have hih1 := ih (p + q) (by omega) p q rfl (by omega)
        have hih2 := ih ((p + 1) + q) (by omega) (p + 1) q rfl (by omega)
        have heq2 : (p + 1) + q = p + q + 1 := by omega
        rw [heq2] at hih2
        omega
      · -- Case (2p + 1, 2q + 1) with `p ≤ q`
        let p := a / 2; let q := b / 2
        have ha : a = 2 * p + 1 := by omega
        have hb : b = 2 * q + 1 := by omega
        have hab_eq : (2 * p + 1) + (2 * q + 1) = 2 * (p + q + 1) := by omega
        rw [ha, hb, hab_eq, harperZeta_two_mul_add_one, harperZeta_two_mul_add_one, harperZeta_two_mul]
        by_cases hpq : p = q
        · rw [hpq]
          have heq : q + q + 1 = 2 * q + 1 := by omega
          rw [heq, harperZeta_two_mul_add_one]; omega
        · have hih1 := ih (p + (q + 1)) (by omega) p (q + 1) rfl (by omega)
          have hih2 := ih ((p + 1) + q) (by omega) (p + 1) q rfl (by omega)
          have heq1 : p + (q + 1) = p + q + 1 := by omega
          have heq2 : (p + 1) + q = p + q + 1 := by omega
          rw [heq1] at hih1; rw [heq2] at hih2
          omega

theorem two_harperZeta_sub_mono {m k : Nat} (hm : 1 ≤ m) (hmk : m ≤ k) :
    2 * harperZeta m - (m - 1) ≤ 2 * harperZeta k - (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : m = k + 1
    · subst he; exact Nat.le_refl _
    · have hle : m ≤ k := by omega
      have hprev := ih hle
      have hk1 : 1 ≤ k := by omega
      have hpop : 1 ≤ popcount k := popcount_pos hk1
      have hstep : harperZeta (k + 1) = harperZeta k + popcount k := rfl
      omega

theorem two_harperZeta_ge_pred (m : Nat) : m - 1 ≤ 2 * harperZeta m := by
  induction m with
  | zero => simp [harperZeta]
  | succ m ih =>
    cases m with
    | zero => simp [harperZeta]
    | succ m' =>
      have hpop : 1 ≤ popcount (m' + 1) := popcount_pos (by omega)
      have hstep : harperZeta (m' + 2) = harperZeta (m' + 1) + popcount (m' + 1) := rfl
      have hprev : m' ≤ 2 * harperZeta (m' + 1) := by simpa using ih
      show m' + 1 ≤ 2 * harperZeta (m' + 2)
      omega

/-- **Harper–Hart–Lindsey Exact Edge-Isoperimetric Theorem (`harper_edge_isoperimetric`):**
For EVERY `d : Nat` and EVERY subset `S : Fin (2 ^ d) → Bool` of vertices of `Q_d`,
the number of induced edges in `Q_d[S]` is at most `harperZeta (|S|)`! -/
theorem harper_edge_isoperimetric (d : Nat) (S : Fin (2 ^ d) → Bool) :
    (cubeGraph d).inducedEdges S ≤ harperZeta (countFin (2 ^ d) S) := by
  induction d with
  | zero =>
    unfold SimpleGraph.inducedEdges
    have hpow : 2 ^ 0 = 1 := rfl
    have h0 : (cubeGraph 0).inducedEdges S = 0 := by
      unfold SimpleGraph.inducedEdges
      have : sumFin (2 ^ 0) (fun u => sumFin (2 ^ 0) (fun v =>
          if u.val < v.val && S u && S v && (cubeGraph 0).adj u v then 1 else 0)) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · rw [sumFin_const, Nat.mul_zero]
        · intro u
          rw [sumFin_congr (g := fun _ => 0)]
          · rw [sumFin_const, Nat.mul_zero]
          · intro v; have := u.isLt; have := v.isLt
            have hnot : ¬ (u.val < v.val) := by omega
            simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact this
    unfold SimpleGraph.inducedEdges at h0
    rw [h0]; exact Nat.zero_le _
  | succ d ih =>
    -- Split `Fin (2^(d+1))` into low half `[0, 2^d)` and high half `[2^d, 2*2^d)`!
    let M := 2 ^ d
    have hpow : 2 ^ (d + 1) = M + M := by dsimp only [M]; rw [Nat.pow_succ]; omega
    let S0 : Fin M → Bool := fun x => S ⟨x.val, by have := x.isLt; omega⟩
    let S1 : Fin M → Bool := fun x => S ⟨M + x.val, by have := x.isLt; omega⟩
    have hcast : ∀ (n1 n2 : Nat) (he : n1 = n2) (f : Nat → Nat),
        sumFin n1 (fun i => f i.val) = sumFin n2 (fun i => f i.val) := by
      intro n1 n2 he f; subst he; rfl
    -- 1. Count split: `|S| = |S0| + |S1|`
    have hcnt : countFin (2 ^ (d + 1)) S = countFin M S0 + countFin M S1 := by
      unfold countFin
      let g : Nat → Nat := fun k => if hk : k < 2 ^ (d + 1) then (if S ⟨k, hk⟩ then 1 else 0) else 0
      have h1 : sumFin (2 ^ (d + 1)) (fun i => if S i then 1 else 0) = sumFin (2 ^ (d + 1)) (fun i => g i.val) :=
        sumFin_congr fun i => by dsimp only [g]; simp only [i.isLt, ↓reduceDIte]
      rw [h1, hcast _ _ hpow g, sumFin_add_split M M]
      congr 1
      · apply sumFin_congr; intro i; dsimp only [g, S0]
        have hi : i.val < 2 ^ (d + 1) := by have := i.isLt; omega
        simp only [hi, ↓reduceDIte]
      · apply sumFin_congr; intro i; dsimp only [g, S1]
        have hi : M + i.val < 2 ^ (d + 1) := by have := i.isLt; omega
        simp only [hi, ↓reduceDIte]
    -- 2. Adjacency inside low half, inside high half, and crossing between low and high halves!
    have hadj00 : ∀ u v : Fin M,
        (cubeGraph (d + 1)).adj ⟨u.val, by have := u.isLt; omega⟩ ⟨v.val, by have := v.isLt; omega⟩ =
        (cubeGraph d).adj u v := by
      intro u v
      have hiff : (cubeGraph (d + 1)).adj ⟨u.val, by have := u.isLt; omega⟩ ⟨v.val, by have := v.isLt; omega⟩ = true ↔
                  (cubeGraph d).adj u v = true := by
        rw [cubeGraph_adj_iff (d + 1), cubeGraph_adj_iff d]
        constructor
        · intro ⟨i, hi, he⟩
          by_cases hid : i < d
          · exact ⟨i, hid, he⟩
          · exfalso
            have hi_eq : i = d := by omega
            rw [hi_eq] at he
            have hbit : bitAt u.val d = false := by rw [bitAt_false_iff, Nat.div_eq_of_lt u.isLt]
            dsimp at he; unfold flipBit at he; rw [hbit] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
            have := v.isLt; dsimp only [M] at this; omega
        · intro ⟨i, hi, he⟩; exact ⟨i, by omega, he⟩
      cases h1 : (cubeGraph (d + 1)).adj ⟨u.val, by have := u.isLt; omega⟩ ⟨v.val, by have := v.isLt; omega⟩ <;>
      cases h2 : (cubeGraph d).adj u v
      · rfl
      · exact absurd (hiff.mpr h2) (by simp [h1])
      · exact absurd (hiff.mp h1) (by simp [h2])
      · rfl
    have hadj11 : ∀ u v : Fin M,
        (cubeGraph (d + 1)).adj ⟨M + u.val, by have := u.isLt; omega⟩ ⟨M + v.val, by have := v.isLt; omega⟩ =
        (cubeGraph d).adj u v := by
      intro u v
      have hiff : (cubeGraph (d + 1)).adj ⟨M + u.val, by have := u.isLt; omega⟩ ⟨M + v.val, by have := v.isLt; omega⟩ = true ↔
                  (cubeGraph d).adj u v = true := by
        rw [cubeGraph_adj_iff (d + 1), cubeGraph_adj_iff d]
        constructor
        · intro ⟨i, hi, he⟩
          by_cases hid : i < d
          · refine ⟨i, hid, ?_⟩
            dsimp only at he
            have hfl : flipBit (M + u.val) i = flipBit u.val i + M := by
              have h1 : M + u.val = u.val + 1 * 2 ^ d := by dsimp only [M]; omega
              rw [h1, flipBit_low (m := d) (x := u.val) (y := 1) u.isLt hid, Nat.one_mul]
            omega
          · exfalso
            have hi_eq : i = d := by omega
            rw [hi_eq] at he
            have hbit : bitAt (M + u.val) d = true := by
              rw [bitAt_true_iff]; dsimp only [M]
              have hpm := pow2_pos d
              have h1 : 2 ^ d + u.val = 2 ^ d * 1 + u.val := by omega
              rw [h1, Nat.mul_add_div hpm, Nat.div_eq_of_lt u.isLt]
            dsimp at he; unfold flipBit at he; rw [hbit] at he; simp only [↓reduceIte] at he
            dsimp only [M] at he; omega
        · intro ⟨i, hi, he⟩
          refine ⟨i, by omega, ?_⟩
          dsimp only
          have hfl : flipBit (M + u.val) i = M + flipBit u.val i := by
            have h1 : M + u.val = u.val + 1 * 2 ^ d := by dsimp only [M]; omega
            rw [h1, flipBit_low (m := d) (x := u.val) (y := 1) u.isLt hi, Nat.one_mul]
            dsimp only [M]; omega
          rw [hfl, he]
      cases h1 : (cubeGraph (d + 1)).adj ⟨M + u.val, by have := u.isLt; omega⟩ ⟨M + v.val, by have := v.isLt; omega⟩ <;>
      cases h2 : (cubeGraph d).adj u v
      · rfl
      · exact absurd (hiff.mpr h2) (by simp [h1])
      · exact absurd (hiff.mp h1) (by simp [h2])
      · rfl
    have hadj01 : ∀ u v : Fin M,
        (cubeGraph (d + 1)).adj ⟨u.val, by have := u.isLt; omega⟩ ⟨M + v.val, by have := v.isLt; omega⟩ =
        (u == v) := by
      intro u v
      have hiff : (cubeGraph (d + 1)).adj ⟨u.val, by have := u.isLt; omega⟩ ⟨M + v.val, by have := v.isLt; omega⟩ = true ↔
                  u = v := by
        rw [cubeGraph_adj_iff (d + 1)]
        constructor
        · intro ⟨i, hi, he⟩
          by_cases hid : i < d
          · exfalso; have hlt := flipBit_lt u.isLt hid; dsimp at he; dsimp only [M] at hlt; omega
          · have hi_eq : i = d := by omega
            rw [hi_eq] at he
            have hbit : bitAt u.val d = false := by rw [bitAt_false_iff, Nat.div_eq_of_lt u.isLt]
            dsimp at he; unfold flipBit at he; rw [hbit] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
            apply Fin.ext; dsimp only [M] at he; omega
        · intro huv; subst huv
          refine ⟨d, by omega, ?_⟩
          have hbit : bitAt u.val d = false := by rw [bitAt_false_iff, Nat.div_eq_of_lt u.isLt]
          dsimp only; unfold flipBit; rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [M]; omega
      cases h1 : (cubeGraph (d + 1)).adj ⟨u.val, by have := u.isLt; omega⟩ ⟨M + v.val, by have := v.isLt; omega⟩ <;>
      cases h2 : (u == v)
      · rfl
      · exact absurd (hiff.mpr (beq_iff_eq.mp h2)) (by simp [h1])
      · exact absurd (beq_iff_eq.mpr (hiff.mp h1)) (by simp [h2])
      · rfl
    -- 3. Split `inducedEdges S` into `inducedEdges S0 + inducedEdges S1 + cross`!
    let cross := sumFin M (fun u => if S0 u && S1 u then 1 else 0)
    have hedge_split : (cubeGraph (d + 1)).inducedEdges S =
        (cubeGraph d).inducedEdges S0 + (cubeGraph d).inducedEdges S1 + cross := by
      unfold SimpleGraph.inducedEdges
      let F : Nat → Nat → Nat := fun u v =>
        if hu : u < 2 ^ (d + 1) then if hv : v < 2 ^ (d + 1) then
          if u < v && S ⟨u, hu⟩ && S ⟨v, hv⟩ && (cubeGraph (d + 1)).adj ⟨u, hu⟩ ⟨v, hv⟩ then 1 else 0
        else 0 else 0
      have hrew : sumFin (2 ^ (d + 1)) (fun u => sumFin (2 ^ (d + 1)) (fun v =>
          if u.val < v.val && S u && S v && (cubeGraph (d + 1)).adj u v then 1 else 0)) =
          sumFin (M + M) (fun u => sumFin (M + M) (fun v => F u.val v.val)) := by
        have hA : ∀ u : Fin (2 ^ (d + 1)),
            sumFin (2 ^ (d + 1)) (fun v => if u.val < v.val && S u && S v && (cubeGraph (d + 1)).adj u v then 1 else 0) =
            sumFin (M + M) (fun v => F u.val v.val) := fun u => by
          rw [← hcast (2 ^ (d + 1)) (M + M) hpow (fun v => F u.val v)]
          apply sumFin_congr; intro v; dsimp only [F]; simp only [u.isLt, v.isLt, ↓reduceDIte]
        rw [sumFin_congr hA, hcast (2 ^ (d + 1)) (M + M) hpow (fun u => sumFin (M + M) (fun v => F u v))]
      rw [hrew, sumFin_add_split M M]
      have hlo : sumFin M (fun u => sumFin (M + M) (fun v => F u.val v.val)) =
                 (cubeGraph d).inducedEdges S0 + cross := by
        have h1 : ∀ u : Fin M, sumFin (M + M) (fun v => F u.val v.val) =
            sumFin M (fun v => if u.val < v.val && S0 u && S0 v && (cubeGraph d).adj u v then 1 else 0) +
            (if S0 u && S1 u then 1 else 0) := by
          intro u
          rw [sumFin_add_split M M]
          congr 1
          · apply sumFin_congr; intro v
            dsimp only [F, S0]
            have hu : u.val < 2 ^ (d + 1) := by have := u.isLt; omega
            have hv : v.val < 2 ^ (d + 1) := by have := v.isLt; omega
            simp only [hu, hv, ↓reduceDIte, hadj00 u v]
          · rw [sumFin_congr (g := fun v : Fin M => if v = u then (if S0 u && S1 u then 1 else 0) else 0)]
            · exact sumFin_ite_eq M u _
            · intro v
              dsimp only [F, S0, S1]
              have hu : u.val < 2 ^ (d + 1) := by have := u.isLt; omega
              have hv : M + v.val < 2 ^ (d + 1) := by have := v.isLt; omega
              have hlt : u.val < M + v.val := by have := u.isLt; omega
              simp only [hu, hv, ↓reduceDIte, hadj01 u v]
              by_cases hvu : v = u
              · subst hvu; simp [hlt]
              · have huv : (u == v) = false := beq_false_of_ne (fun h => hvu h.symm)
                simp [hvu, huv]
        rw [sumFin_congr h1, sumFin_add]; rfl
      have hhi : sumFin M (fun u => sumFin (M + M) (fun v => F (M + u.val) v.val)) =
                 (cubeGraph d).inducedEdges S1 := by
        unfold SimpleGraph.inducedEdges
        apply sumFin_congr; intro u
        rw [sumFin_add_split M M]
        have hzero : sumFin M (fun v => F (M + u.val) v.val) = 0 := by
          rw [sumFin_congr (g := fun _ => 0)]
          · rw [sumFin_const, Nat.mul_zero]
          · intro v; dsimp only [F]
            have hu : M + u.val < 2 ^ (d + 1) := by have := u.isLt; omega
            have hv : v.val < 2 ^ (d + 1) := by have := v.isLt; omega
            have hnot : ¬ (M + u.val < v.val) := by have := v.isLt; omega
            simp [hu, hv, hnot]
        rw [hzero, Nat.zero_add]
        apply sumFin_congr; intro v
        dsimp only [F, S1]
        have hu : M + u.val < 2 ^ (d + 1) := by have := u.isLt; omega
        have hv : M + v.val < 2 ^ (d + 1) := by have := v.isLt; omega
        have hlt_iff : (M + u.val < M + v.val) ↔ (u.val < v.val) := by omega
        simp only [hu, hv, ↓reduceDIte, hadj11 u v]
        by_cases hlt : u.val < v.val
        · have hlt' : M + u.val < M + v.val := hlt_iff.mpr hlt
          simp [hlt, hlt']
        · have hlt' : ¬ (M + u.val < M + v.val) := fun h => hlt (hlt_iff.mp h)
          simp [hlt, hlt']
      rw [hlo, hhi]
      show (cubeGraph d).inducedEdges S0 + cross + (cubeGraph d).inducedEdges S1 =
           (cubeGraph d).inducedEdges S0 + (cubeGraph d).inducedEdges S1 + cross
      omega
    -- 4. Bound `cross ≤ min (|S0|, |S1|)` and apply `ih` + `hart_superadd`!
    have hcross0 : cross ≤ countFin M S0 :=
      sumFin_le (fun u => by cases S0 u <;> cases S1 u <;> simp)
    have hcross1 : cross ≤ countFin M S1 :=
      sumFin_le (fun u => by cases S0 u <;> cases S1 u <;> simp)
    have hcross_min : cross ≤ min (countFin M S0) (countFin M S1) := Nat.le_min.mpr ⟨hcross0, hcross1⟩
    have hih0 : (cubeGraph d).inducedEdges S0 ≤ harperZeta (countFin M S0) := ih S0
    have hih1 : (cubeGraph d).inducedEdges S1 ≤ harperZeta (countFin M S1) := ih S1
    have hhart := hart_superadd (countFin M S0) (countFin M S1)
    rw [hedge_split, hcnt]
    omega

end HypercubeAltitude
