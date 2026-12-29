import HypercubeAltitude.UpperBounds

/-!
# Two Sharp Structural Barriers: Single-Trail Wall `T_inc(7) = ∞` and 2-Part Class-Ordering Barrier `⌊d/2⌋ + 1` (`Barriers`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Proves our **Theorems 4 & 5**, explaining the EXACT structural limits of BOTH sides of the hypercube
altitude frontier:
1. **Theorem 4 (`single_trail_wall_k7` — Lower-Bound Barrier `T_inc(7) = ∞`):**
   For EVERY `m ≥ 1`, `flowerWalkNat m` defines an explicit `4 * m`-edge cube walk
   in `Q_{2 * m}` (the 4-cycle flower `[0, 1, 0, 1, 2, 3, 2, 3, ..., 2m-2, 2m-1, 2m-2, 2m-1]`) whose
   edge-set predicate `isFlowerEdge m` admits ZERO simple `7`-edge paths (hence ZERO undirected
   increasing simple `7`-paths!). Thus while single-trail obstruction bounds `T_inc(5) = 6` and
   `T_inc(6) = 9` drive our proofs of `f(Q_6) = 5` and `f(Q_9) ≥ 6`, `T_inc(7) = ∞` marks a sharp
   methodological wall for `k ≥ 7`!
2. **Theorem 5 (`class_ordering_linear_barrier` — Upper-Bound Barrier `≥ ⌊(a + b)/2⌋ + 1`):**
   For EVERY `a, b ≥ 1` and EVERY total ordering of the `2 * (a + b)` edge-classes in Kulamarva's
   (`arXiv:2612.43876v1`) 2-part class ordering `O(A, B, ≺)` on `Q_{a + b}`, the resulting edge-ordering
   contains a strictly increasing simple path of length at least `(a + b) / 2 + 1` (via either a
   pure one-side bounce path of length `max(a, b)` when `a ≠ b`, or a 2-side L-path starting with
   the global minimum-rank edge-class followed by all `a` classes of an adjacent side when `a = b`!).
   Hence NO 2-part class ordering `O(A, B, ≺)` can achieve `≤ d / 2`, let alone sublinear `o(d)`.
-/

namespace HypercubeAltitude

/-! ## Barrier A: The 4-Cycle Flower Single-Trail Wall `T_inc(7) = ∞` -/

/-- The `4 * m`-edge 4-cycle flower subgraph of `Q_{2 * m}`: `m` edge-disjoint 4-cycles
`C_j = (0, 2^{2j}, 2^{2j} + 2^{2j+1}, 2^{2j+1})` sharing ONLY the hub vertex `0`. -/
def flowerEdgeSet (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap (fun j =>
    let a := 2 ^ (2 * j)
    let b := 2 ^ (2 * j + 1)
    [(0, a), (a, a + b), (a + b, b), (b, 0)])

/-- Undirected membership in `flowerEdgeSet m`. -/
def isFlowerEdge (m u v : Nat) : Bool :=
  (List.range m).any (fun j =>
    let a := 2 ^ (2 * j)
    let b := 2 ^ (2 * j + 1)
    (u == 0 && v == a) || (u == a && v == 0) ||
    (u == a && v == a + b) || (u == a + b && v == a) ||
    (u == a + b && v == b) || (u == b && v == a + b) ||
    (u == b && v == 0) || (u == 0 && v == b))

/-- The explicit `(4 * m + 1)`-vertex 4-cycle flower walk in `Q_{2 * m}`. -/
def flowerWalkNat : Nat → List Nat
  | 0 => [0]
  | j + 1 =>
    let a := 2 ^ (2 * j)
    let b := 2 ^ (2 * j + 1)
    flowerWalkNat j ++ [a, a + b, b, 0]

private theorem pow2_two_j_lt {m j : Nat} (hj : j < m) :
    2 ^ (2 * j) + 2 ^ (2 * j + 1) < 2 ^ (2 * m) := by
  have h1 : 2 ^ (2 * j + 1) = 2 * 2 ^ (2 * j) := by rw [Nat.pow_succ]; omega
  have h2 : 2 ^ (2 * j + 2) = 4 * 2 ^ (2 * j) := by
    rw [Nat.pow_succ, Nat.pow_succ]; omega
  have h3 : 2 ^ (2 * j + 2) ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos := pow2_pos (2 * j)
  omega

/-- Each nonzero vertex of petal `j` belongs to `{2^{2j}, 2^{2j} + 2^{2j+1}, 2^{2j+1}}`,
which lies strictly inside `[2^{2j}, 2^{2j+2})`, so DISTINCT petals are PAIRWISE DISJOINT! -/
private theorem petal_disjoint {j1 j2 x : Nat}
    (h1 : x = 2 ^ (2 * j1) ∨ x = 2 ^ (2 * j1) + 2 ^ (2 * j1 + 1) ∨ x = 2 ^ (2 * j1 + 1))
    (h2 : x = 2 ^ (2 * j2) ∨ x = 2 ^ (2 * j2) + 2 ^ (2 * j2 + 1) ∨ x = 2 ^ (2 * j2 + 1)) :
    j1 = j2 := by
  have hrange : ∀ j y,
      (y = 2 ^ (2 * j) ∨ y = 2 ^ (2 * j) + 2 ^ (2 * j + 1) ∨ y = 2 ^ (2 * j + 1)) →
      2 ^ (2 * j) ≤ y ∧ y < 2 ^ (2 * j + 2) := by
    intro j y hy
    have hp := pow2_pos (2 * j)
    have h1' : 2 ^ (2 * j + 1) = 2 * 2 ^ (2 * j) := by rw [Nat.pow_succ]; omega
    have h2' : 2 ^ (2 * j + 2) = 4 * 2 ^ (2 * j) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    rcases hy with rfl | rfl | rfl <;> omega
  have hr1 := hrange j1 x h1
  have hr2 := hrange j2 x h2
  by_cases hlt : j1 < j2
  · have hle : 2 ^ (2 * j1 + 2) ≤ 2 ^ (2 * j2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · by_cases hgt : j2 < j1
    · have hle : 2 ^ (2 * j2 + 2) ≤ 2 ^ (2 * j1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · omega

private theorem four_in_three {α : Type} {a b c w0 w1 w2 w3 : α}
    (n01 : w0 ≠ w1) (n02 : w0 ≠ w2) (n03 : w0 ≠ w3)
    (n12 : w1 ≠ w2) (n13 : w1 ≠ w3) (n23 : w2 ≠ w3)
    (h0 : w0 = a ∨ w0 = b ∨ w0 = c) (h1 : w1 = a ∨ w1 = b ∨ w1 = c)
    (h2 : w2 = a ∨ w2 = b ∨ w2 = c) (h3 : w3 = a ∨ w3 = b ∨ w3 = c) : False := by
  rcases h0 with rfl | rfl | rfl
  · rcases h1 with rfl | rfl | rfl
    · exact n01 rfl
    · rcases h2 with rfl | rfl | rfl
      · exact n02 rfl
      · exact n12 rfl
      · rcases h3 with rfl | rfl | rfl
        · exact n03 rfl
        · exact n13 rfl
        · exact n23 rfl
    · rcases h2 with rfl | rfl | rfl
      · exact n02 rfl
      · rcases h3 with rfl | rfl | rfl
        · exact n03 rfl
        · exact n23 rfl
        · exact n13 rfl
      · exact n12 rfl
  · rcases h1 with rfl | rfl | rfl
    · rcases h2 with rfl | rfl | rfl
      · exact n12 rfl
      · exact n02 rfl
      · rcases h3 with rfl | rfl | rfl
        · exact n13 rfl
        · exact n03 rfl
        · exact n23 rfl
    · exact n01 rfl
    · rcases h2 with rfl | rfl | rfl
      · rcases h3 with rfl | rfl | rfl
        · exact n23 rfl
        · exact n03 rfl
        · exact n13 rfl
      · exact n02 rfl
      · exact n12 rfl
  · rcases h1 with rfl | rfl | rfl
    · rcases h2 with rfl | rfl | rfl
      · exact n12 rfl
      · rcases h3 with rfl | rfl | rfl
        · exact n13 rfl
        · exact n23 rfl
        · exact n03 rfl
      · exact n02 rfl
    · rcases h2 with rfl | rfl | rfl
      · rcases h3 with rfl | rfl | rfl
        · exact n23 rfl
        · exact n13 rfl
        · exact n03 rfl
      · exact n12 rfl
      · exact n02 rfl
    · exact n01 rfl

/-- Every `Nodup` walk in `isFlowerEdge m` that avoids the hub vertex `0` has at most `3` vertices. -/
private theorem flower_nonzero_path_len_le3 {m : Nat} {ws : List Nat}
    (hnd : ws.Nodup)
    (hno0 : ∀ x ∈ ws, x ≠ 0)
    (hadj : ∀ t (ht : t + 1 < ws.length), isFlowerEdge m (ws[t]'(by omega)) (ws[t + 1]'ht) = true) :
    ws.length ≤ 3 := by
  -- If `ws.length ≥ 4`, all vertices lie in the SAME petal `{a, a+b, b}` (size 3), contradicting `Nodup`!
  by_cases hle : ws.length ≤ 3
  · exact hle
  · exfalso
    have hge4 : 4 ≤ ws.length := by omega
    have hedge_petal : ∀ {u v : Nat}, u ≠ 0 → v ≠ 0 → isFlowerEdge m u v = true →
        ∃ j < m,
          (u = 2 ^ (2 * j) ∨ u = 2 ^ (2 * j) + 2 ^ (2 * j + 1) ∨ u = 2 ^ (2 * j + 1)) ∧
          (v = 2 ^ (2 * j) ∨ v = 2 ^ (2 * j) + 2 ^ (2 * j + 1) ∨ v = 2 ^ (2 * j + 1)) := by
      intro u v hu hv hf
      unfold isFlowerEdge at hf
      rcases List.any_eq_true.mp hf with ⟨j, hj, hcond⟩
      refine ⟨j, List.mem_range.mp hj, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with (((((((⟨rfl, _⟩ | ⟨_, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨_, rfl⟩) | ⟨rfl, _⟩)
      · exact absurd rfl hu
      · exact absurd rfl hv
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      · exact absurd rfl hv
      · exact absurd rfl hu
    match ws, hnd, hno0, hadj, hge4 with
    | w0 :: w1 :: w2 :: w3 :: rest, hnd4, hno0', hadj4, _ =>
      have hw0 : w0 ≠ 0 := hno0' w0 (by simp)
      have hw1 : w1 ≠ 0 := hno0' w1 (by simp)
      have hw2 : w2 ≠ 0 := hno0' w2 (by simp)
      have hw3 : w3 ≠ 0 := hno0' w3 (by simp)
      rcases hedge_petal hw0 hw1 (hadj4 0 (by simp)) with ⟨j0, _, p0a, p1a⟩
      rcases hedge_petal hw1 hw2 (hadj4 1 (by simp)) with ⟨j1, _, p1b, p2b⟩
      rcases hedge_petal hw2 hw3 (hadj4 2 (by simp)) with ⟨j2, _, p2c, p3c⟩
      have hj01 : j0 = j1 := petal_disjoint p1a p1b
      have hj12 : j1 = j2 := petal_disjoint p2b p2c
      subst hj01; subst hj12
      -- Now ALL FOUR DISTINCT vertices `w0, w1, w2, w3` belong to the 3-element set `{a, a+b, b}`!
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd4
      rcases hnd4 with ⟨⟨n01, n02, n03, _⟩, ⟨n12, n13, _⟩, ⟨n23, _⟩, _⟩
      exact four_in_three n01 n02 n03 n12 n13 n23 p0a p1a p2b p3c

/-- Every `Nodup` walk in `isFlowerEdge m` has at most `7` vertices (`≤ 6` edges, zero `7`-paths). -/
theorem flower_no_simple_7path (m : Nat) (ws : List Nat)
    (hnd : ws.Nodup)
    (hadj : ∀ t (ht : t + 1 < ws.length), isFlowerEdge m (ws[t]'(by omega)) (ws[t + 1]'ht) = true) :
    ws.length ≤ 7 := by
  by_cases h0 : 0 ∈ ws
  · -- Split `ws = pre ++ 0 :: suf`! Since `ws.Nodup`, `0 ∉ pre` and `0 ∉ suf`, so `pre.length ≤ 3` and `suf.length ≤ 3`!
    have hsplit : ∃ pre suf : List Nat, ws = pre ++ 0 :: suf := by
      clear hnd hadj
      induction ws with
      | nil => simp at h0
      | cons a tl ih =>
        rcases List.mem_cons.mp h0 with rfl | h'
        · exact ⟨[], tl, rfl⟩
        · rcases ih h' with ⟨p, s, hp⟩; exact ⟨a :: p, s, by simp [hp]⟩
    rcases hsplit with ⟨pre, suf, rfl⟩
    rw [List.nodup_append] at hnd
    rcases hnd with ⟨hnd_pre, hnd_0suf, hdisj⟩
    rcases List.nodup_cons.mp hnd_0suf with ⟨h0_suf, hnd_suf⟩
    have hno0_pre : ∀ x ∈ pre, x ≠ 0 := fun x hx h => hdisj x hx 0 (List.mem_cons_self ..) h
    have hno0_suf : ∀ x ∈ suf, x ≠ 0 := fun x hx h => h0_suf (h ▸ hx)
    have hadj_pre : ∀ t (ht : t + 1 < pre.length),
        isFlowerEdge m (pre[t]'(by omega)) (pre[t + 1]'ht) = true := by
      intro t ht
      have h := hadj t (by simp; omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_left ht] at h
      exact h
    have hadj_suf : ∀ t (ht : t + 1 < suf.length),
        isFlowerEdge m (suf[t]'(by omega)) (suf[t + 1]'ht) = true := by
      intro t ht
      have h := hadj (pre.length + 1 + t) (by simp; omega)
      have h1 : (pre ++ 0 :: suf)[pre.length + 1 + t]'(by simp; omega) = suf[t]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        have : pre.length + 1 + t - pre.length = t + 1 := by omega
        simp [this]
      have h2 : (pre ++ 0 :: suf)[pre.length + 1 + t + 1]'(by simp; omega) = suf[t + 1]'ht := by
        rw [List.getElem_append_right (by omega)]
        have : pre.length + 1 + t + 1 - pre.length = t + 2 := by omega
        simp [this]
      rw [h1, h2] at h; exact h
    have hpre_le := flower_nonzero_path_len_le3 hnd_pre hno0_pre hadj_pre
    have hsuf_le := flower_nonzero_path_len_le3 hnd_suf hno0_suf hadj_suf
    simp only [List.length_append, List.length_cons]
    omega
  · have hle3 := flower_nonzero_path_len_le3 hnd (fun x hx h => h0 (h ▸ hx)) hadj
    omega

/-- **Theorem 4 (`single_trail_wall_k7` — Sharp Single-Trail Wall `T_inc(7) = ∞`):**
For EVERY `m : Nat`, the `4 * m`-edge 4-cycle flower walk `flowerWalkNat m` in `Q_{2 * m}`:
1. Has length `4 * m + 1` (`4 * m` edges),
2. Every vertex is `< 2 ^ (2 * m)`,
3. Every consecutive pair is an edge of `Q_{2 * m}` AND of `isFlowerEdge m` (pairwise edge
   distinctness and ordering extension to `Q_{2 * m}` are immediate informal steps outside this signature),
4. Yet the ENTIRE `4 * m`-edge subgraph `isFlowerEdge m` contains ZERO simple `7`-edge paths
   (`ws.length ≤ 7` for every `Nodup` path in `isFlowerEdge m`)! -/
theorem single_trail_wall_k7 (m : Nat) :
    (flowerWalkNat m).length = 4 * m + 1 ∧
    (∀ x ∈ flowerWalkNat m, x < 2 ^ (2 * m)) ∧
    (∀ t (ht : t + 1 < (flowerWalkNat m).length),
      let u := (flowerWalkNat m)[t]'(by omega)
      let v := (flowerWalkNat m)[t + 1]'ht
      (∃ i < 2 * m, v = flipBit u i) ∧ isFlowerEdge m u v = true) ∧
    (∀ ws : List Nat, ws.Nodup →
      (∀ t (ht : t + 1 < ws.length), isFlowerEdge m (ws[t]'(by omega)) (ws[t + 1]'ht) = true) →
      ws.length ≤ 7) := by
  have hlen : ∀ k, (flowerWalkNat k).length = 4 * k + 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => unfold flowerWalkNat; simp [ih]; omega
  have hlt : ∀ k x, x ∈ flowerWalkNat k → x < 2 ^ (2 * k) := by
    intro k; induction k with
    | zero => intro x hx; simp [flowerWalkNat] at hx; subst hx; simp
    | succ k ih =>
      intro x hx
      unfold flowerWalkNat at hx
      rcases List.mem_append.mp hx with h1 | h2
      · have := ih x h1
        have hle : 2 ^ (2 * k) ≤ 2 ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hp := pow2_two_j_lt (m := k + 1) (j := k) (by omega)
        have hpos1 := pow2_pos (2 * k)
        have hpos2 := pow2_pos (2 * k + 1)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl <;> omega
  have hlast0 : ∀ k, (flowerWalkNat k)[4 * k]'(by rw [hlen]; omega) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k _ =>
      unfold flowerWalkNat
      rw [List.getElem_append_right (by rw [hlen]; omega)]
      have hidx : 4 * (k + 1) - (flowerWalkNat k).length = 3 := by rw [hlen]; omega
      simp only [hidx]; rfl
  have hstep : ∀ k t (ht : t + 1 < (flowerWalkNat k).length),
      let u := (flowerWalkNat k)[t]'(by omega)
      let v := (flowerWalkNat k)[t + 1]'ht
      (∃ i < 2 * k, v = flipBit u i) ∧ isFlowerEdge k u v = true := by
    intro k
    induction k with
    | zero => intro t ht; simp [flowerWalkNat] at ht
    | succ k ih =>
      intro t ht
      have hlen_k := hlen k
      by_cases htk : t + 1 < (flowerWalkNat k).length
      · have h1 := ih t htk
        unfold flowerWalkNat
        rw [List.getElem_append_left (by omega), List.getElem_append_left htk]
        refine ⟨?_, ?_⟩
        · rcases h1.1 with ⟨i, hi, he⟩; exact ⟨i, by omega, he⟩
        · unfold isFlowerEdge at h1 ⊢
          rcases List.any_eq_true.mp h1.2 with ⟨j, hj, hc⟩
          exact List.any_eq_true.mpr ⟨j, List.mem_range.mpr (by have := List.mem_range.mp hj; omega), hc⟩
      · have hfl_0 : ∀ p, flipBit 0 p = 2 ^ p := fun p => by
          unfold flipBit; rw [(bitAt_false_iff 0 p).mpr (by simp)]; simp
        have hfl_p : ∀ p, flipBit (2 ^ p) p = 0 := fun p => by
          rw [← hfl_0 p, flipBit_flipBit]
        have hfl_ab : flipBit (2 ^ (2 * k)) (2 * k + 1) = 2 ^ (2 * k) + 2 ^ (2 * k + 1) := by
          have hb : bitAt (2 ^ (2 * k)) (2 * k + 1) = false := by
            rw [bitAt_false_iff, Nat.div_eq_of_lt (by rw [Nat.pow_succ]; have := pow2_pos (2 * k); omega)]
          unfold flipBit; rw [hb]; simp
        have hfl_ba : flipBit (2 ^ (2 * k) + 2 ^ (2 * k + 1)) (2 * k) = 2 ^ (2 * k + 1) := by
          have h1 : flipBit (2 ^ (2 * k) + 2 ^ (2 * k + 1)) (2 * k) =
                    flipBit (flipBit (2 ^ (2 * k)) (2 * k + 1)) (2 * k) := by rw [hfl_ab]
          rw [h1, flipBit_comm, hfl_p, hfl_0]
        have htot : (flowerWalkNat (k + 1)).length = 4 * k + 5 := by rw [hlen]; omega
        have htot_app : (flowerWalkNat k ++ [2 ^ (2 * k), 2 ^ (2 * k) + 2 ^ (2 * k + 1), 2 ^ (2 * k + 1), 0]).length = 4 * k + 5 := htot
        have ht_ge : 4 * k ≤ t := by omega
        have ht_le : t ≤ 4 * k + 3 := by omega
        have hmem_k : k ∈ List.range (k + 1) := List.mem_range.mpr (Nat.lt_succ_self k)
        by_cases ht0 : t = 4 * k
        · subst ht0; unfold flowerWalkNat
          have hu : (flowerWalkNat k ++ [2 ^ (2 * k), 2 ^ (2 * k) + 2 ^ (2 * k + 1), 2 ^ (2 * k + 1), 0])[4 * k]'(by omega) = 0 := by
            rw [List.getElem_append_left (by omega)]; exact hlast0 k
          have hv : (flowerWalkNat k ++ [2 ^ (2 * k), 2 ^ (2 * k) + 2 ^ (2 * k + 1), 2 ^ (2 * k + 1), 0])[4 * k + 1]'(by omega) = 2 ^ (2 * k) := by
            rw [List.getElem_append_right (by omega)]; simp [hlen_k]
          dsimp only; rw [hu, hv]
          exact ⟨⟨2 * k, by omega, (hfl_0 (2 * k)).symm⟩,
                 List.any_eq_true.mpr ⟨k, hmem_k, by simp⟩⟩
        · by_cases ht1 : t = 4 * k + 1
          · subst ht1; unfold flowerWalkNat
            have hu : (flowerWalkNat k ++ [2 ^ (2 * k), 2 ^ (2 * k) + 2 ^ (2 * k + 1), 2 ^ (2 * k + 1), 0])[4 * k + 1]'(by omega) = 2 ^ (2 * k) := by
              rw [List.getElem_append_right (by omega)]; simp [hlen_k]
            have hv : (flowerWalkNat k ++ [2 ^ (2 * k), 2 ^ (2 * k) + 2 ^ (2 * k + 1), 2 ^ (2 * k + 1), 0])[4 * k + 2]'(by omega) = 2 ^ (2 * k) + 2 ^ (2 * k + 1) := by
              rw [List.getElem_append_right (by omega)]
              have : 4 * k + 2 - (flowerWalkNat k).length = 1 := by omega
              simp [this]
            dsimp only; rw [hu, hv]
            exact ⟨⟨2 * k + 1, by omega, hfl_ab.symm⟩,
                   List.any_eq_true.mpr ⟨k, hmem_k, by simp⟩⟩
          · by_cases ht2 : t = 4 * k + 2
            · subst ht2; unfold flowerWalkNat
              have hu : (flowerWalkNat k ++ [2 ^ (2 * k), 2 ^ (2 * k) + 2 ^ (2 * k + 1), 2 ^ (2 * k + 1), 0])[4 * k + 2]'(by omega) = 2 ^ (2 * k) + 2 ^ (2 * k + 1) := by
                rw [List.getElem_append_right (by omega)]
                have : 4 * k + 2 - (flowerWalkNat k).length = 1 := by omega
                simp [this]
              have hv : (flowerWalkNat k ++ [2 ^ (2 * k), 2 ^ (2 * k) + 2 ^ (2 * k + 1), 2 ^ (2 * k + 1), 0])[4 * k + 3]'(by omega) = 2 ^ (2 * k + 1) := by
                rw [List.getElem_append_right (by omega)]
                have : 4 * k + 3 - (flowerWalkNat k).length = 2 := by omega
                simp [this]
              dsimp only; rw [hu, hv]
              exact ⟨⟨2 * k, by omega, hfl_ba.symm⟩,
                     List.any_eq_true.mpr ⟨k, hmem_k, by simp⟩⟩
            · have ht3 : t = 4 * k + 3 := by omega
              subst ht3; unfold flowerWalkNat
              have hu : (flowerWalkNat k ++ [2 ^ (2 * k), 2 ^ (2 * k) + 2 ^ (2 * k + 1), 2 ^ (2 * k + 1), 0])[4 * k + 3]'(by omega) = 2 ^ (2 * k + 1) := by
                rw [List.getElem_append_right (by omega)]
                have : 4 * k + 3 - (flowerWalkNat k).length = 2 := by omega
                simp [this]
              have hv : (flowerWalkNat k ++ [2 ^ (2 * k), 2 ^ (2 * k) + 2 ^ (2 * k + 1), 2 ^ (2 * k + 1), 0])[4 * k + 4]'(by omega) = 0 := by
                rw [List.getElem_append_right (by omega)]
                have : 4 * k + 4 - (flowerWalkNat k).length = 3 := by omega
                simp [this]
              dsimp only; rw [hu, hv]
              exact ⟨⟨2 * k + 1, by omega, (hfl_p (2 * k + 1)).symm⟩,
                     List.any_eq_true.mpr ⟨k, hmem_k, by simp⟩⟩
  exact ⟨hlen m, hlt m, hstep m, flower_no_simple_7path m⟩

/-! ## Barrier B: Sharp Linear Barrier `≥ ⌊(a + b)/2⌋ + 1` for Every 2-Part Class Ordering `O(A, B, ≺)` -/

/-- Parity of the low `a` bits (`A = {0..a-1}`) and high `b` bits (`B = {a..a+b-1}`) of `x : Nat`. -/
def parA (a x : Nat) : Bool := popcount (x % 2 ^ a) % 2 == 1

def parB (a x : Nat) : Bool := popcount (x / 2 ^ a) % 2 == 1

/-- The `4` sides of the `Q_2` quotient cycle `(parA, parB)` in Kulamarva's `O(A, B, ≺)`:
- `WX`: `parB = false` (edges in `A` flip `parA`),
- `ZY`: `parB = true`  (edges in `A` flip `parA`),
- `WZ`: `parA = false` (edges in `B` flip `parB`),
- `XY`: `parA = true`  (edges in `B` flip `parB`). -/
structure ClassOrdering2Part (a b : Nat) where
  rankWX : Fin a → Nat
  rankZY : Fin a → Nat
  rankWZ : Fin b → Nat
  rankXY : Fin b → Nat
  -- Total ordering of the `2a + 2b` edge-classes: all `2a + 2b` class ranks are pairwise distinct!
  injWX : ∀ i1 i2, rankWX i1 = rankWX i2 → i1 = i2
  injZY : ∀ i1 i2, rankZY i1 = rankZY i2 → i1 = i2
  injWZ : ∀ j1 j2, rankWZ j1 = rankWZ j2 → j1 = j2
  injXY : ∀ j1 j2, rankXY j1 = rankXY j2 → j1 = j2
  disj_WX_WZ : ∀ i j, rankWX i ≠ rankWZ j
  disj_WX_XY : ∀ i j, rankWX i ≠ rankXY j
  disj_ZY_WZ : ∀ i j, rankZY i ≠ rankWZ j
  disj_ZY_XY : ∀ i j, rankZY i ≠ rankXY j
  disj_WX_ZY : ∀ i1 i2, rankWX i1 ≠ rankZY i2
  disj_WZ_XY : ∀ j1 j2, rankWZ j1 ≠ rankXY j2

/-- Class rank of an edge `{u, v}` in `Q_{a + b}` under `O(A, B, ≺)`. -/
def classRankOf {a b : Nat} (O : ClassOrdering2Part a b) (u v : Fin (2 ^ (a + b))) : Nat :=
  let dir := findDiffBit (a + b) u.val v.val
  if h1 : dir < a then
    if parB a u.val then O.rankZY ⟨dir, h1⟩ else O.rankWX ⟨dir, h1⟩
  else if h2 : dir < a + b then
    if parA a u.val then O.rankXY ⟨dir - a, by omega⟩ else O.rankWZ ⟨dir - a, by omega⟩
  else 0

/-- An `EdgeOrdering (cubeGraph (a + b))` realizes the 2-part class ordering `O` if whenever two
edges have strictly ordered class ranks, their actual edge ranks follow that order! -/
def RealizesClassOrdering {a b : Nat} (O : ClassOrdering2Part a b)
    (φ : EdgeOrdering (cubeGraph (a + b))) : Prop :=
  ∀ u1 v1 u2 v2 : Fin (2 ^ (a + b)),
    (cubeGraph (a + b)).adj u1 v1 = true →
    (cubeGraph (a + b)).adj u2 v2 = true →
    classRankOf O u1 v1 < classRankOf O u2 v2 →
    φ.rank u1 v1 < φ.rank u2 v2

/-- Key hypercube lemma: a walk starting at `w0` that flips a `Nodup` list of distinct directions
`dirs` (`∀ i ∈ dirs, i < d`) visits ALL DISTINCT vertices (`Nodup`)! -/
private def walkByDirs {d : Nat} (w0 : Fin (2 ^ d)) :
    (dirs : List Nat) → (∀ i ∈ dirs, i < d) → List (Fin (2 ^ d))
  | [], _ => [w0]
  | i :: rest, hlt =>
    let hi : i < d := hlt i (List.mem_cons_self ..)
    let w1 : Fin (2 ^ d) := ⟨flipBit w0.val i, flipBit_lt w0.isLt hi⟩
    w0 :: walkByDirs w1 rest (fun j hj => hlt j (List.mem_cons_of_mem i hj))

private theorem walkByDirs_length {d : Nat} (w0 : Fin (2 ^ d)) (dirs : List Nat)
    (hlt : ∀ i ∈ dirs, i < d) :
    (walkByDirs w0 dirs hlt).length = dirs.length + 1 := by
  induction dirs generalizing w0 with
  | nil => rfl
  | cons i rest ih => unfold walkByDirs; simp [ih]

private theorem walkByDirs_bitAt_not_mem {d : Nat} (w0 : Fin (2 ^ d)) (dirs : List Nat)
    (hlt : ∀ i ∈ dirs, i < d) {k : Nat} (hnot : k ∉ dirs) :
    ∀ x ∈ walkByDirs w0 dirs hlt, bitAt x.val k = bitAt w0.val k := by
  induction dirs generalizing w0 with
  | nil => intro x hx; simp [walkByDirs] at hx; subst hx; rfl
  | cons i rest ih =>
    intro x hx
    unfold walkByDirs at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · have hne : k ≠ i := fun h => hnot (h ▸ List.mem_cons_self ..)
      have hnot' : k ∉ rest := fun h => hnot (List.mem_cons_of_mem i h)
      have h1 := ih _ _ hnot' x hx'
      rw [h1, bitAt_flipBit_ne hne]

private theorem walkByDirs_nodup {d : Nat} (w0 : Fin (2 ^ d)) {dirs : List Nat}
    (hnd : dirs.Nodup) (hlt : ∀ i ∈ dirs, i < d) :
    (walkByDirs w0 dirs hlt).Nodup := by
  induction dirs generalizing w0 with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons i rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hni, hnd_rest⟩
    unfold walkByDirs
    rw [List.nodup_cons]
    refine ⟨?_, ih _ hnd_rest _⟩
    intro hmem
    have hbit := walkByDirs_bitAt_not_mem _ rest _ hni w0 hmem
    dsimp only at hbit
    rw [bitAt_flipBit_self] at hbit
    cases h : bitAt w0.val i <;> simp [h] at hbit

private theorem flipBit_low_parB {a x i : Nat} (hi : i < a) :
    parB a (flipBit x i) = parB a x := by
  unfold parB
  have hpa := pow2_pos a
  have hx : x = x % 2 ^ a + (x / 2 ^ a) * 2 ^ a := by
    have := Nat.div_add_mod x (2 ^ a); rw [Nat.mul_comm] at this; omega
  have hfl : flipBit x i = flipBit (x % 2 ^ a) i + (x / 2 ^ a) * 2 ^ a := by
    conv => lhs; rw [hx]
    exact flipBit_low (Nat.mod_lt x hpa) hi
  have hmod_lt : flipBit (x % 2 ^ a) i < 2 ^ a := flipBit_lt (Nat.mod_lt x hpa) hi
  have hdiv : flipBit x i / 2 ^ a = x / 2 ^ a := by
    rw [hfl, Nat.add_comm, Nat.mul_comm _ (2 ^ a), Nat.mul_add_div hpa, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
  rw [hdiv]

private theorem flipBit_high_parA {a x j : Nat} :
    parA a (flipBit x (a + j)) = parA a x := by
  unfold parA
  have hpa := pow2_pos a
  have hx : x = x % 2 ^ a + (x / 2 ^ a) * 2 ^ a := by
    have := Nat.div_add_mod x (2 ^ a); rw [Nat.mul_comm] at this; omega
  have hfl : flipBit x (a + j) = x % 2 ^ a + flipBit (x / 2 ^ a) j * 2 ^ a := by
    conv => lhs; rw [hx]
    exact flipBit_high (Nat.mod_lt x hpa)
  have hmod : flipBit x (a + j) % 2 ^ a = x % 2 ^ a := by
    rw [hfl, Nat.add_comm, Nat.mul_comm _ (2 ^ a), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt x hpa)]
  rw [hmod]

/-- Sort a `Nodup` list of keys `l : List α` by an injective `Nat` key `f : α → Nat`. -/
private def insertBy {α : Type} (f : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if f x < f y then x :: y :: ys else y :: insertBy f x ys

private def sortBy {α : Type} (f : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertBy f x (sortBy f xs)

private theorem insertBy_len {α : Type} (f : α → Nat) (x : α) (l : List α) :
    (insertBy f x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih => unfold insertBy; by_cases h : f x < f y <;> simp [h, ih]

private theorem mem_insertBy {α : Type} (f : α → Nat) (x a : α) (l : List α) :
    a ∈ insertBy f x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    unfold insertBy
    by_cases h : f x < f y
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro m; rcases m with rfl | (rfl | m)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr m)
      · intro m; rcases m with rfl | (rfl | m)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr m)

private theorem pairwise_insertBy {α : Type} (f : α → Nat) (x : α) {l : List α}
    (hpw : List.Pairwise (fun u v => f u < f v) l)
    (hne : ∀ y ∈ l, f x ≠ f y) :
    List.Pairwise (fun u v => f u < f v) (insertBy f x l) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ihy =>
    rcases List.pairwise_cons.mp hpw with ⟨hy_lt, hys⟩
    unfold insertBy
    by_cases h : f x < f y
    · simp only [h, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨hy_lt, hys⟩⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h
      · exact Nat.lt_trans h (hy_lt z hz')
    · simp only [h, ↓reduceIte]
      rw [List.pairwise_cons]
      have hgt : f y < f x := by have := hne y (List.mem_cons_self ..); omega
      refine ⟨fun z hz => ?_, ihy hys (fun z hz => hne z (List.mem_cons_of_mem y hz))⟩
      rcases (mem_insertBy f x z ys).mp hz with rfl | hz'
      · exact hgt
      · exact hy_lt z hz'

private theorem sortBy_props {α : Type} (f : α → Nat) (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) :
    (sortBy f l).length = l.length ∧
    (∀ a, a ∈ sortBy f l ↔ a ∈ l) ∧
    (sortBy f l).Nodup ∧
    List.Pairwise (fun x y => f x < f y) (sortBy f l) := by
  induction l with
  | nil => exact ⟨rfl, fun _ => Iff.rfl, List.nodup_nil, List.Pairwise.nil⟩
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnx, hxs⟩
    rcases ih hxs with ⟨hlen, hmem, _, hpw⟩
    have hnot : x ∉ sortBy f xs := fun h => hnx ((hmem x).mp h)
    have hlen' : (sortBy f (x :: xs)).length = (x :: xs).length := by
      unfold sortBy; rw [insertBy_len, hlen]; rfl
    have hmem' : ∀ a, a ∈ sortBy f (x :: xs) ↔ a ∈ x :: xs := fun a => by
      unfold sortBy; rw [mem_insertBy, hmem, List.mem_cons]
    have hpw' : List.Pairwise (fun u v => f u < f v) (insertBy f x (sortBy f xs)) :=
      pairwise_insertBy f x hpw (fun y hy he => hnot ((hinj x y he) ▸ hy))
    have hnd'' : (sortBy f (x :: xs)).Nodup := by
      unfold sortBy
      exact hpw'.imp (fun h he => by rw [he] at h; exact Nat.lt_irrefl _ h)
    exact ⟨hlen', hmem', hnd'', hpw'⟩

private theorem pairwise_rel_getElem {α : Type} {R : α → α → Prop} {l : List α}
    (hp : List.Pairwise R l) :
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i < j → R (l[i]'hi) (l[j]'hj) := by
  induction l with
  | nil => intro _ _ hi; simp at hi
  | cons a tl ih =>
    intro i j hi hj hij
    rcases List.pairwise_cons.mp hp with ⟨ha, htl⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact ha _ (List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih htl (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- Build a strictly increasing trail from `walkByDirs` whenever consecutive step class-ranks strictly increase! -/
private theorem walkByDirs_isIncTrail {a b : Nat} (O : ClassOrdering2Part a b)
    {φ : EdgeOrdering (cubeGraph (a + b))} (hreal : RealizesClassOrdering O φ)
    (w0 : Fin (2 ^ (a + b))) (dirs : List Nat) (hlt : ∀ i ∈ dirs, i < a + b)
    (hstep : ∀ t (ht : t + 1 < dirs.length),
      let wt := (walkByDirs w0 dirs hlt)[t]'(by rw [walkByDirs_length]; omega)
      let wt1 := (walkByDirs w0 dirs hlt)[t + 1]'(by rw [walkByDirs_length]; omega)
      let wt2 := (walkByDirs w0 dirs hlt)[t + 2]'(by rw [walkByDirs_length]; omega)
      classRankOf O wt wt1 < classRankOf O wt1 wt2) :
    IsIncTrail (cubeGraph (a + b)) φ (walkByDirs w0 dirs hlt) := by
  have hadj_all : ∀ t (ht : t + 1 < (walkByDirs w0 dirs hlt).length),
      (cubeGraph (a + b)).adj
        ((walkByDirs w0 dirs hlt)[t]'(by omega))
        ((walkByDirs w0 dirs hlt)[t + 1]'ht) = true := by
    clear hstep
    induction dirs generalizing w0 with
    | nil => intro t ht; simp [walkByDirs] at ht
    | cons i rest ih =>
      intro t ht
      cases t with
      | zero =>
        unfold walkByDirs
        cases rest with
        | nil => exact (cubeGraph_adj_iff (a + b) _ _).mpr ⟨i, hlt i (List.mem_cons_self ..), rfl⟩
        | cons j tl => exact (cubeGraph_adj_iff (a + b) _ _).mpr ⟨i, hlt i (List.mem_cons_self ..), rfl⟩
      | succ t' =>
        unfold walkByDirs at ht ⊢
        exact ih _ _ t' (by simp at ht ⊢; omega)
  refine isIncTrail_of_getElem (fun h => by
      have := congrArg List.length h; rw [walkByDirs_length] at this; simp at this) hadj_all ?_
  intro t ht
  have ht' : t + 1 < dirs.length := by rw [walkByDirs_length] at ht; omega
  exact hreal _ _ _ _ (hadj_all t (by omega)) (hadj_all (t + 1) ht) (hstep t ht')

private theorem walkByDirs_step_eq {d : Nat} (w0 : Fin (2 ^ d)) (dirs : List Nat)
    (hlt : ∀ i ∈ dirs, i < d) (t : Nat) (ht : t < dirs.length) :
    ((walkByDirs w0 dirs hlt)[t + 1]'(by rw [walkByDirs_length]; omega)).val =
    flipBit ((walkByDirs w0 dirs hlt)[t]'(by rw [walkByDirs_length]; omega)).val (dirs[t]'ht) := by
  induction dirs generalizing w0 t with
  | nil => simp at ht
  | cons i rest ih =>
    cases t with
    | zero =>
      unfold walkByDirs
      cases rest with
      | nil => rfl
      | cons _ _ => rfl
    | succ t' =>
      unfold walkByDirs
      exact ih _ _ t' (by simp at ht; omega)

private theorem walkByDirs_parB_const {a b : Nat} (w0 : Fin (2 ^ (a + b))) (dirs : List Nat)
    (hA : ∀ i ∈ dirs, i < a) (hlt : ∀ i ∈ dirs, i < a + b) :
    ∀ x ∈ walkByDirs w0 dirs hlt, parB a x.val = parB a w0.val := by
  induction dirs generalizing w0 with
  | nil => intro x hx; simp [walkByDirs] at hx; subst hx; rfl
  | cons i rest ih =>
    intro x hx
    unfold walkByDirs at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · have hi : i < a := hA i (List.mem_cons_self ..)
      have h1 := ih _ (fun j hj => hA j (List.mem_cons_of_mem i hj)) _ x hx'
      dsimp only at h1; rw [h1, flipBit_low_parB hi]

private theorem walkByDirs_parA_const {a b : Nat} (w0 : Fin (2 ^ (a + b))) (dirs : List Nat)
    (hB : ∀ i ∈ dirs, a ≤ i ∧ i < a + b) (hlt : ∀ i ∈ dirs, i < a + b) :
    ∀ x ∈ walkByDirs w0 dirs hlt, parA a x.val = parA a w0.val := by
  induction dirs generalizing w0 with
  | nil => intro x hx; simp [walkByDirs] at hx; subst hx; rfl
  | cons i rest ih =>
    intro x hx
    unfold walkByDirs at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · have hi := hB i (List.mem_cons_self ..)
      have h1 := ih _ (fun j hj => hB j (List.mem_cons_of_mem i hj)) _ x hx'
      have hieq : i = a + (i - a) := by omega
      dsimp only at h1; rw [h1, hieq, flipBit_high_parA]

private theorem walkByDirs_head? {d : Nat} (w0 : Fin (2 ^ d)) (dirs : List Nat)
    (hlt : ∀ i ∈ dirs, i < d) :
    (walkByDirs w0 dirs hlt).head? = some w0 := by
  cases dirs <;> rfl

/-- Helper: construct a strictly increasing simple path bouncing on side `WX` (`parB = false`) of
length `a`, OR on side `ZY` (`parB = true`) of length `a`, OR on side `WZ` (`parA = false`) of
length `b`, OR on side `XY` (`parA = true`) of length `b` — AND optionally prepending 1 strictly
lower-rank edge from an adjacent side! -/
private theorem build_sideA_path {a b : Nat} (O : ClassOrdering2Part a b)
    {φ : EdgeOrdering (cubeGraph (a + b))} (hreal : RealizesClassOrdering O φ)
    (pb : Bool) (w0 : Fin (2 ^ (a + b))) (hpb : parB a w0.val = pb) :
    ∃ ws : List (Fin (2 ^ (a + b))),
      IsIncPath (cubeGraph (a + b)) φ ws ∧
      (∃ (hlen : ws.length = a + 1),
        ws.head? = some w0 ∧
        (∀ x ∈ ws, parB a x.val = pb) ∧
        (∀ (hpos : 0 < a),
          let rkA := if pb then O.rankZY else O.rankWX
          ∃ i0 : Fin a, classRankOf O (ws[0]'(by omega)) (ws[1]'(by omega)) = rkA i0)) := by
  let rkA : Fin a → Nat := if pb then O.rankZY else O.rankWX
  have hinj : ∀ i1 i2 : Fin a, rkA i1 = rkA i2 → i1 = i2 := by
    dsimp only [rkA]
    cases pb with
    | false => exact O.injWX
    | true => exact O.injZY
  let sortedA := sortBy rkA (finList a)
  rcases sortBy_props rkA hinj (finList_nodup a) with ⟨hlen_s, _, hnd_s, hpw_s⟩
  have hfl_len : (finList a).length = a := by
    have := sumFin_eq_finList_sum (n := a) (fun _ => 1)
    rw [sumFin_const, Nat.mul_one] at this
    have hmap : ∀ l : List (Fin a), (l.map (fun _ => 1)).sum = l.length := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simp [ih]; omega
    rw [hmap] at this; exact this.symm
  have hsorted_len : sortedA.length = a := hlen_s.trans hfl_len
  let dirs : List Nat := sortedA.map Fin.val
  have hdirs_len : dirs.length = a := by dsimp only [dirs]; rw [List.length_map, hsorted_len]
  have hdirs_A : ∀ i ∈ dirs, i < a := fun i hi => by
    rcases List.mem_map.mp hi with ⟨x, _, rfl⟩; exact x.isLt
  have hdirs_lt : ∀ i ∈ dirs, i < a + b := fun i hi => by have := hdirs_A i hi; omega
  have hdirs_nd : dirs.Nodup := by
    have hgen : ∀ l : List (Fin a), l.Nodup → (l.map Fin.val).Nodup := fun l hl => by
      induction l with
      | nil => exact List.nodup_nil
      | cons x tl ih =>
        rcases List.nodup_cons.mp hl with ⟨hnx, htl⟩
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih htl⟩
        rcases List.mem_map.mp hm with ⟨y, hy, hye⟩
        exact hnx ((Fin.ext hye) ▸ hy)
    exact hgen sortedA hnd_s
  let ws := walkByDirs w0 dirs hdirs_lt
  have hcr : ∀ t (ht : t < a),
      classRankOf O (ws[t]'(by simp [ws, walkByDirs_length, hdirs_len]; omega))
                    (ws[t + 1]'(by simp [ws, walkByDirs_length, hdirs_len]; omega)) =
      rkA (sortedA[t]'(by omega)) := by
    intro t ht
    have hst := walkByDirs_step_eq w0 dirs hdirs_lt t (by omega)
    have hdt : dirs[t]'(by omega) = (sortedA[t]'(by omega)).val := by
      dsimp only [dirs]; exact List.getElem_map ..
    have hpb_t : parB a (ws[t]'(by simp [ws, walkByDirs_length, hdirs_len]; omega)).val = pb := by
      rw [walkByDirs_parB_const w0 dirs hdirs_A hdirs_lt _ (List.getElem_mem _), hpb]
    unfold classRankOf
    have hfd : findDiffBit (a + b) (ws[t]'(by simp [ws, walkByDirs_length, hdirs_len]; omega)).val
                                   (ws[t + 1]'(by simp [ws, walkByDirs_length, hdirs_len]; omega)).val =
               (sortedA[t]'(by omega)).val := by
      rw [hst, hdt]
      exact findDiffBit_eq (by have := (sortedA[t]'(by omega)).isLt; omega) rfl
    have hlt_a : (sortedA[t]'(by omega)).val < a := (sortedA[t]'(by omega)).isLt
    simp only [hfd, hlt_a, ↓reduceDIte, hpb_t]
    dsimp only [rkA]
    cases pb <;> simp
  have htr : IsIncTrail (cubeGraph (a + b)) φ ws := by
    refine walkByDirs_isIncTrail O hreal w0 dirs hdirs_lt fun t ht => ?_
    dsimp only
    change classRankOf O (ws[t]'(by simp [ws, walkByDirs_length, hdirs_len]; omega))
                         (ws[t + 1]'(by simp [ws, walkByDirs_length, hdirs_len]; omega)) <
           classRankOf O (ws[t + 1]'(by simp [ws, walkByDirs_length, hdirs_len]; omega))
                         (ws[t + 2]'(by simp [ws, walkByDirs_length, hdirs_len]; omega))
    rw [hcr t (by omega), hcr (t + 1) (by omega)]
    exact pairwise_rel_getElem hpw_s (by omega) (by omega) (by omega)
  have hnd_ws : ws.Nodup := walkByDirs_nodup w0 hdirs_nd hdirs_lt
  have hhd_ws : ws.head? = some w0 := walkByDirs_head? w0 dirs hdirs_lt
  refine ⟨ws, ⟨htr, hnd_ws⟩, by rw [walkByDirs_length, hdirs_len], hhd_ws,
          fun x hx => by rw [walkByDirs_parB_const w0 dirs hdirs_A hdirs_lt x hx, hpb],
          fun hpos => ?_⟩
  exact ⟨sortedA[0]'(by omega), hcr 0 hpos⟩

private theorem build_sideB_path {a b : Nat} (O : ClassOrdering2Part a b)
    {φ : EdgeOrdering (cubeGraph (a + b))} (hreal : RealizesClassOrdering O φ)
    (pa : Bool) (w0 : Fin (2 ^ (a + b))) (hpa : parA a w0.val = pa) :
    ∃ ws : List (Fin (2 ^ (a + b))),
      IsIncPath (cubeGraph (a + b)) φ ws ∧
      (∃ (hlen : ws.length = b + 1),
        ws.head? = some w0 ∧
        (∀ x ∈ ws, parA a x.val = pa) ∧
        (∀ (hpos : 0 < b),
          let rkB := if pa then O.rankXY else O.rankWZ
          ∃ j0 : Fin b, classRankOf O (ws[0]'(by omega)) (ws[1]'(by omega)) = rkB j0)) := by
  let rkB : Fin b → Nat := if pa then O.rankXY else O.rankWZ
  have hinj : ∀ j1 j2 : Fin b, rkB j1 = rkB j2 → j1 = j2 := by
    dsimp only [rkB]
    cases pa with
    | false => exact O.injWZ
    | true => exact O.injXY
  let sortedB := sortBy rkB (finList b)
  rcases sortBy_props rkB hinj (finList_nodup b) with ⟨hlen_s, _, hnd_s, hpw_s⟩
  have hfl_len : (finList b).length = b := by
    have := sumFin_eq_finList_sum (n := b) (fun _ => 1)
    rw [sumFin_const, Nat.mul_one] at this
    have hmap : ∀ l : List (Fin b), (l.map (fun _ => 1)).sum = l.length := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simp [ih]; omega
    rw [hmap] at this; exact this.symm
  have hsorted_len : sortedB.length = b := hlen_s.trans hfl_len
  let dirs : List Nat := sortedB.map (fun j => a + j.val)
  have hdirs_len : dirs.length = b := by dsimp only [dirs]; rw [List.length_map, hsorted_len]
  have hdirs_B : ∀ i ∈ dirs, a ≤ i ∧ i < a + b := fun i hi => by
    rcases List.mem_map.mp hi with ⟨x, _, rfl⟩; have := x.isLt; omega
  have hdirs_lt : ∀ i ∈ dirs, i < a + b := fun i hi => (hdirs_B i hi).2
  have hdirs_nd : dirs.Nodup := by
    have hgen : ∀ l : List (Fin b), l.Nodup → (l.map (fun j : Fin b => a + j.val)).Nodup := fun l hl => by
      induction l with
      | nil => exact List.nodup_nil
      | cons x tl ih =>
        rcases List.nodup_cons.mp hl with ⟨hnx, htl⟩
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih htl⟩
        rcases List.mem_map.mp hm with ⟨y, hy, hye⟩
        exact hnx ((Fin.ext (by omega : y.val = x.val)) ▸ hy)
    exact hgen sortedB hnd_s
  let ws := walkByDirs w0 dirs hdirs_lt
  have hcr : ∀ t (ht : t < b),
      classRankOf O (ws[t]'(by simp [ws, walkByDirs_length, hdirs_len]; omega))
                    (ws[t + 1]'(by simp [ws, walkByDirs_length, hdirs_len]; omega)) =
      rkB (sortedB[t]'(by omega)) := by
    intro t ht
    have hst := walkByDirs_step_eq w0 dirs hdirs_lt t (by omega)
    have hdt : dirs[t]'(by omega) = a + (sortedB[t]'(by omega)).val := by
      dsimp only [dirs]; exact List.getElem_map ..
    have hpa_t : parA a (ws[t]'(by simp [ws, walkByDirs_length, hdirs_len]; omega)).val = pa := by
      rw [walkByDirs_parA_const w0 dirs hdirs_B hdirs_lt _ (List.getElem_mem _), hpa]
    unfold classRankOf
    have hfd : findDiffBit (a + b) (ws[t]'(by simp [ws, walkByDirs_length, hdirs_len]; omega)).val
                                   (ws[t + 1]'(by simp [ws, walkByDirs_length, hdirs_len]; omega)).val =
               a + (sortedB[t]'(by omega)).val := by
      rw [hst, hdt]
      exact findDiffBit_eq (by have := (sortedB[t]'(by omega)).isLt; omega) rfl
    have hna : ¬ (a + (sortedB[t]'(by omega)).val < a) := by omega
    have hlt_ab : a + (sortedB[t]'(by omega)).val < a + b := by have := (sortedB[t]'(by omega)).isLt; omega
    have hsub : (⟨a + (sortedB[t]'(by omega)).val - a, by omega⟩ : Fin b) = sortedB[t]'(by omega) :=
      Fin.ext (Nat.add_sub_cancel_left a _)
    simp only [hfd, hna, hlt_ab, ↓reduceDIte, hpa_t, hsub]
    dsimp only [rkB]
    cases pa <;> simp
  have htr : IsIncTrail (cubeGraph (a + b)) φ ws := by
    refine walkByDirs_isIncTrail O hreal w0 dirs hdirs_lt fun t ht => ?_
    dsimp only
    change classRankOf O (ws[t]'(by simp [ws, walkByDirs_length, hdirs_len]; omega))
                         (ws[t + 1]'(by simp [ws, walkByDirs_length, hdirs_len]; omega)) <
           classRankOf O (ws[t + 1]'(by simp [ws, walkByDirs_length, hdirs_len]; omega))
                         (ws[t + 2]'(by simp [ws, walkByDirs_length, hdirs_len]; omega))
    rw [hcr t (by omega), hcr (t + 1) (by omega)]
    exact pairwise_rel_getElem hpw_s (by omega) (by omega) (by omega)
  have hnd_ws : ws.Nodup := walkByDirs_nodup w0 hdirs_nd hdirs_lt
  have hhd_ws : ws.head? = some w0 := walkByDirs_head? w0 dirs hdirs_lt
  refine ⟨ws, ⟨htr, hnd_ws⟩, by rw [walkByDirs_length, hdirs_len], hhd_ws,
          fun x hx => by rw [walkByDirs_parA_const w0 dirs hdirs_B hdirs_lt x hx, hpa],
          fun hpos => ?_⟩
  exact ⟨sortedB[0]'(by omega), hcr 0 hpos⟩

/-- Find the global minimum over a nonempty list of `Nat`-valued items. -/
private theorem exists_min_fin {k : Nat} (hk : 0 < k) (f : Fin k → Nat) :
    ∃ i0 : Fin k, ∀ i : Fin k, f i0 ≤ f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
      rw [hi]; exact Nat.le_refl _
    | succ k' =>
      rcases ih (by omega) (fun j => f j.castSucc) with ⟨i0, hi0⟩
      let last : Fin (k' + 2) := ⟨k' + 1, Nat.lt_succ_self _⟩
      by_cases hle : f i0.castSucc ≤ f last
      · refine ⟨i0.castSucc, fun i => ?_⟩
        by_cases hi : i.val < k' + 1
        · have : i = (⟨i.val, hi⟩ : Fin (k' + 1)).castSucc := Fin.ext rfl
          rw [this]; exact hi0 ⟨i.val, hi⟩
        · have hlt_i : i.val < k' + 2 := i.isLt
          have hval : i.val = k' + 1 := by omega
          have : i = last := Fin.ext hval
          rw [this]; exact hle
      · refine ⟨last, fun i => ?_⟩
        by_cases hi : i.val < k' + 1
        · have : i = (⟨i.val, hi⟩ : Fin (k' + 1)).castSucc := Fin.ext rfl
          rw [this]; have := hi0 ⟨i.val, hi⟩; omega
        · have hlt_i : i.val < k' + 2 := i.isLt
          have hval : i.val = k' + 1 := by omega
          have : i = last := Fin.ext hval
          rw [this]; exact Nat.le_refl _

/-- **Theorem 5 (`class_ordering_linear_barrier`):**
For EVERY `a ≥ 1, b ≥ 1`, EVERY 2-part class ordering `O` on `Q_{a + b}` (Kulamarva `arXiv:2612.43876v1`),
and EVERY `EdgeOrdering` `φ` realizing `O`, `(Q_{a + b}, φ)` contains a strictly increasing simple path
of length at least `(a + b) / 2 + 1`! -/
theorem class_ordering_linear_barrier {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (O : ClassOrdering2Part a b) {φ : EdgeOrdering (cubeGraph (a + b))}
    (hreal : RealizesClassOrdering O φ) :
    HasIncPath (cubeGraph (a + b)) φ ((a + b) / 2 + 1) := by
  let z0 : Fin (2 ^ (a + b)) := ⟨0, pow2_pos (a + b)⟩
  have hparA0 : parA a z0.val = false := by unfold parA; simp [z0, popcount_zero]
  have hparB0 : parB a z0.val = false := by unfold parB; simp [z0, popcount_zero]
  by_cases hgt : b < a
  · -- **Case 1 (`a > b`):** Pure `WX` bounce path has length `a ≥ (a + b) / 2 + 1`!
    rcases build_sideA_path O hreal false z0 hparB0 with ⟨ws, hpath, hlen, _, _, _⟩
    exact hasIncPath_mono (by omega : (a + b) / 2 + 1 ≤ a) ⟨ws, hpath, hlen⟩
  · by_cases hlt : a < b
    · -- **Case 2 (`b > a`):** Pure `WZ` bounce path has length `b ≥ (a + b) / 2 + 1`!
      rcases build_sideB_path O hreal false z0 hparA0 with ⟨ws, hpath, hlen, _, _, _⟩
      exact hasIncPath_mono (by omega : (a + b) / 2 + 1 ≤ b) ⟨ws, hpath, hlen⟩
    · -- **Case 3 (`a = b`):** Find the global minimum-rank edge-class among all 4 sides, take 1 edge
      -- of that class, then ALL `a` edges of an adjacent side -> 2-side L-path of length `a + 1 = (a + b)/2 + 1`!
      have hab : a = b := by omega
      rcases exists_min_fin ha O.rankWX with ⟨iWX, hWX⟩
      rcases exists_min_fin ha O.rankZY with ⟨iZY, hZY⟩
      rcases exists_min_fin hb O.rankWZ with ⟨jWZ, hWZ⟩
      rcases exists_min_fin hb O.rankXY with ⟨jXY, hXY⟩
      let rWX := O.rankWX iWX
      let rZY := O.rankZY iZY
      let rWZ := O.rankWZ jWZ
      let rXY := O.rankXY jXY
      -- Prepend 1 A-edge (`dir = i0 < a`) from `w0` to a B-side path starting at `w1 = flipBit w0 i0`!
      have prependA : ∀ (w0 : Fin (2 ^ (a + b))) (i0 : Fin a),
          (∀ j : Fin b, classRankOf O w0 ⟨flipBit w0.val i0.val, flipBit_lt w0.isLt (by omega)⟩ <
            (if parA a (flipBit w0.val i0.val) then O.rankXY j else O.rankWZ j)) →
          HasIncPath (cubeGraph (a + b)) φ ((a + b) / 2 + 1) := by
        intro w0 i0 hminA
        let w1 : Fin (2 ^ (a + b)) := ⟨flipBit w0.val i0.val, flipBit_lt w0.isLt (by omega)⟩
        let pa1 := parA a w1.val
        rcases build_sideB_path O hreal pa1 w1 rfl with ⟨ws, ⟨htrB, hndB⟩, hlenB, hhdB, hpaB, hfirstB⟩
        match ws, htrB, hndB, hlenB, hhdB, hpaB, hfirstB with
        | [], _, _, hlenB', _, _, _ => simp at hlenB'
        | [_], _, _, hlenB', _, _, _ => simp at hlenB'; omega
        | w1' :: w2 :: rest, htrB', hndB', hlenB', hhdB', hpaB', hfirstB' =>
          have hw1eq : w1' = w1 := by simp at hhdB'; exact hhdB'
          subst hw1eq
          have hadj01 : (cubeGraph (a + b)).adj w0 w1 = true :=
            (cubeGraph_adj_iff (a + b) w0 w1).mpr ⟨i0.val, by omega, rfl⟩
          have hadj12 : (cubeGraph (a + b)).adj w1 w2 = true := isIncTrail_head_adj htrB'
          rcases hfirstB' hb with ⟨j0, hj0⟩
          dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hj0
          have hcr_lt : classRankOf O w0 w1 < classRankOf O w1 w2 := by
            rw [hj0]
            have hm := hminA j0
            dsimp only [pa1, w1]
            by_cases hpa : parA a (flipBit w0.val i0.val) = true
            · simp only [hpa, ↓reduceIte] at hm ⊢; exact hm
            · simp only [hpa] at hm ⊢; exact hm
          have hrk012 : φ.rank w0 w1 < φ.rank w1 w2 := hreal w0 w1 w1 w2 hadj01 hadj12 hcr_lt
          have htr_full : IsIncTrail (cubeGraph (a + b)) φ (w0 :: w1 :: w2 :: rest) :=
            ⟨hadj01, hrk012, htrB'⟩
          have hpar_diff : parA a w0.val ≠ parA a w1.val := by
            unfold parA
            have hpa := pow2_pos a
            have hx : w0.val = w0.val % 2 ^ a + (w0.val / 2 ^ a) * 2 ^ a := by
              have := Nat.div_add_mod w0.val (2 ^ a); rw [Nat.mul_comm] at this; omega
            have hfl : w1.val = flipBit (w0.val % 2 ^ a) i0.val + (w0.val / 2 ^ a) * 2 ^ a := by
              dsimp only [w1]; conv => lhs; rw [hx]
              exact flipBit_low (Nat.mod_lt _ hpa) i0.isLt
            have hmod_w1 : w1.val % 2 ^ a = flipBit (w0.val % 2 ^ a) i0.val := by
              rw [hfl, Nat.add_comm, Nat.mul_comm _ (2 ^ a), Nat.mul_add_mod,
                  Nat.mod_eq_of_lt (flipBit_lt (Nat.mod_lt _ hpa) i0.isLt)]
            rw [hmod_w1]
            have hpar := popcount_flipBit_parity (w0.val % 2 ^ a) i0.val
            intro heq
            have h0 : popcount (w0.val % 2 ^ a) % 2 = 0 ∨ popcount (w0.val % 2 ^ a) % 2 = 1 := by omega
            have h1 : popcount (flipBit (w0.val % 2 ^ a) i0.val) % 2 = 0 ∨
                      popcount (flipBit (w0.val % 2 ^ a) i0.val) % 2 = 1 := by omega
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
            · rw [h0, h1] at hpar; exact hpar rfl
            · rw [h0, h1] at heq; simp at heq
            · rw [h0, h1] at heq; simp at heq
            · rw [h0, h1] at hpar; exact hpar rfl
          have hw0_not : w0 ∉ w1 :: w2 :: rest := fun hm => hpar_diff (hpaB' w0 hm)
          have hnd_full : (w0 :: w1 :: w2 :: rest).Nodup := List.nodup_cons.mpr ⟨hw0_not, hndB'⟩
          refine ⟨w0 :: w1 :: w2 :: rest, ⟨htr_full, hnd_full⟩, ?_⟩
          simp at hlenB' ⊢; omega
      have prependB : ∀ (w0 : Fin (2 ^ (a + b))) (j0 : Fin b),
          (∀ i : Fin a, classRankOf O w0 ⟨flipBit w0.val (a + j0.val), flipBit_lt w0.isLt (by omega)⟩ <
            (if parB a (flipBit w0.val (a + j0.val)) then O.rankZY i else O.rankWX i)) →
          HasIncPath (cubeGraph (a + b)) φ ((a + b) / 2 + 1) := by
        intro w0 j0 hminB
        let w1 : Fin (2 ^ (a + b)) := ⟨flipBit w0.val (a + j0.val), flipBit_lt w0.isLt (by omega)⟩
        let pb1 := parB a w1.val
        rcases build_sideA_path O hreal pb1 w1 rfl with ⟨ws, ⟨htrA, hndA⟩, hlenA, hhdA, hpbA, hfirstA⟩
        match ws, htrA, hndA, hlenA, hhdA, hpbA, hfirstA with
        | [], _, _, hlenA', _, _, _ => simp at hlenA'
        | [_], _, _, hlenA', _, _, _ => simp at hlenA'; omega
        | w1' :: w2 :: rest, htrA', hndA', hlenA', hhdA', hpbA', hfirstA' =>
          have hw1eq : w1' = w1 := by simp at hhdA'; exact hhdA'
          subst hw1eq
          have hadj01 : (cubeGraph (a + b)).adj w0 w1 = true :=
            (cubeGraph_adj_iff (a + b) w0 w1).mpr ⟨a + j0.val, by omega, rfl⟩
          have hadj12 : (cubeGraph (a + b)).adj w1 w2 = true := isIncTrail_head_adj htrA'
          rcases hfirstA' ha with ⟨i0, hi0⟩
          dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hi0
          have hcr_lt : classRankOf O w0 w1 < classRankOf O w1 w2 := by
            rw [hi0]
            have hm := hminB i0
            dsimp only [pb1, w1]
            by_cases hpb : parB a (flipBit w0.val (a + j0.val)) = true
            · simp only [hpb, ↓reduceIte] at hm ⊢; exact hm
            · simp only [hpb] at hm ⊢; exact hm
          have hrk012 : φ.rank w0 w1 < φ.rank w1 w2 := hreal w0 w1 w1 w2 hadj01 hadj12 hcr_lt
          have htr_full : IsIncTrail (cubeGraph (a + b)) φ (w0 :: w1 :: w2 :: rest) :=
            ⟨hadj01, hrk012, htrA'⟩
          have hpar_diff : parB a w0.val ≠ parB a w1.val := by
            unfold parB
            have hpa := pow2_pos a
            have hx : w0.val = w0.val % 2 ^ a + (w0.val / 2 ^ a) * 2 ^ a := by
              have := Nat.div_add_mod w0.val (2 ^ a); rw [Nat.mul_comm] at this; omega
            have hfl : w1.val = w0.val % 2 ^ a + flipBit (w0.val / 2 ^ a) j0.val * 2 ^ a := by
              dsimp only [w1]; conv => lhs; rw [hx]
              exact flipBit_high (Nat.mod_lt _ hpa)
            have hdiv_w1 : w1.val / 2 ^ a = flipBit (w0.val / 2 ^ a) j0.val := by
              rw [hfl, Nat.add_comm, Nat.mul_comm _ (2 ^ a), Nat.mul_add_div hpa,
                  Nat.div_eq_of_lt (Nat.mod_lt _ hpa), Nat.add_zero]
            rw [hdiv_w1]
            have hpar := popcount_flipBit_parity (w0.val / 2 ^ a) j0.val
            intro heq
            have h0 : popcount (w0.val / 2 ^ a) % 2 = 0 ∨ popcount (w0.val / 2 ^ a) % 2 = 1 := by omega
            have h1 : popcount (flipBit (w0.val / 2 ^ a) j0.val) % 2 = 0 ∨
                      popcount (flipBit (w0.val / 2 ^ a) j0.val) % 2 = 1 := by omega
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
            · rw [h0, h1] at hpar; exact hpar rfl
            · rw [h0, h1] at heq; simp at heq
            · rw [h0, h1] at heq; simp at heq
            · rw [h0, h1] at hpar; exact hpar rfl
          have hw0_not : w0 ∉ w1 :: w2 :: rest := fun hm => hpar_diff (hpbA' w0 hm)
          have hnd_full : (w0 :: w1 :: w2 :: rest).Nodup := List.nodup_cons.mpr ⟨hw0_not, hndA'⟩
          refine ⟨w0 :: w1 :: w2 :: rest, ⟨htr_full, hnd_full⟩, ?_⟩
          simp at hlenA' ⊢; omega
      have hcr_A : ∀ (w0 : Fin (2 ^ (a + b))) (i0 : Fin a),
          classRankOf O w0 ⟨flipBit w0.val i0.val, flipBit_lt w0.isLt (by omega)⟩ =
          if parB a w0.val then O.rankZY i0 else O.rankWX i0 := by
        intro w0 i0
        unfold classRankOf
        have hfd : findDiffBit (a + b) w0.val (flipBit w0.val i0.val) = i0.val :=
          findDiffBit_eq (by omega) rfl
        simp only [hfd, i0.isLt, ↓reduceDIte]
      have hcr_B : ∀ (w0 : Fin (2 ^ (a + b))) (j0 : Fin b),
          classRankOf O w0 ⟨flipBit w0.val (a + j0.val), flipBit_lt w0.isLt (by omega)⟩ =
          if parA a w0.val then O.rankXY j0 else O.rankWZ j0 := by
        intro w0 j0
        unfold classRankOf
        have hfd : findDiffBit (a + b) w0.val (flipBit w0.val (a + j0.val)) = a + j0.val :=
          findDiffBit_eq (by omega) rfl
        have hna : ¬ (a + j0.val < a) := by omega
        have hlt_ab : a + j0.val < a + b := by omega
        have hsub : (⟨a + j0.val - a, by omega⟩ : Fin b) = j0 := Fin.ext (Nat.add_sub_cancel_left a _)
        simp only [hfd, hna, hlt_ab, ↓reduceDIte, hsub]
      let w01 : Fin (2 ^ (a + b)) := ⟨2 ^ a, by
        have h1 : 2 ^ a < 2 ^ (a + b) := Nat.pow_lt_pow_right (by omega) (by omega)
        exact h1⟩
      have hparB_w01 : parB a w01.val = true := by
        unfold parB; dsimp only [w01]
        rw [Nat.div_self (pow2_pos a)]
        have : popcount 1 = 1 := rfl
        simp [this]
      let w10 : Fin (2 ^ (a + b)) := ⟨1, by
        have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ a + b)
        have h2 : 2 ^ 1 = 2 := rfl
        omega⟩
      have hparA_w10 : parA a w10.val = true := by
        unfold parA; dsimp only [w10]
        have h1 : 1 < 2 ^ a := by
          have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) ha
          have h2 : 2 ^ 1 = 2 := rfl
          omega
        rw [Nat.mod_eq_of_lt h1]
        have : popcount 1 = 1 := rfl
        simp [this]
      by_cases h1 : rWX ≤ rZY ∧ rWX ≤ rWZ ∧ rWX ≤ rXY
      · refine prependA z0 iWX fun j => ?_
        rw [hcr_A z0 iWX, hparB0]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases parA a (flipBit z0.val iWX.val) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hle := hWZ j; have hne := O.disj_WX_WZ iWX j; dsimp only [rWX, rWZ] at h1; omega
        | true =>
          simp only [↓reduceIte]
          have hle := hXY j; have hne := O.disj_WX_XY iWX j; dsimp only [rWX, rXY] at h1; omega
      · by_cases h2 : rZY ≤ rWX ∧ rZY ≤ rWZ ∧ rZY ≤ rXY
        · refine prependA w01 iZY fun j => ?_
          rw [hcr_A w01 iZY, hparB_w01]; simp only [↓reduceIte]
          cases parA a (flipBit w01.val iZY.val) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hle := hWZ j; have hne := O.disj_ZY_WZ iZY j; dsimp only [rZY, rWZ] at h2; omega
          | true =>
            simp only [↓reduceIte]
            have hle := hXY j; have hne := O.disj_ZY_XY iZY j; dsimp only [rZY, rXY] at h2; omega
        · by_cases h3 : rWZ ≤ rWX ∧ rWZ ≤ rZY ∧ rWZ ≤ rXY
          · refine prependB z0 jWZ fun i => ?_
            rw [hcr_B z0 jWZ, hparA0]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases parB a (flipBit z0.val (a + jWZ.val)) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hle := hWX i; have hne := (O.disj_WX_WZ i jWZ).symm; dsimp only [rWZ, rWX] at h3; omega
            | true =>
              simp only [↓reduceIte]
              have hle := hZY i; have hne := (O.disj_ZY_WZ i jWZ).symm; dsimp only [rWZ, rZY] at h3; omega
          · have h4 : rXY ≤ rWX ∧ rXY ≤ rZY ∧ rXY ≤ rWZ := by omega
            refine prependB w10 jXY fun i => ?_
            rw [hcr_B w10 jXY, hparA_w10]; simp only [↓reduceIte]
            cases parB a (flipBit w10.val (a + jXY.val)) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hle := hWX i; have hne := (O.disj_WX_XY i jXY).symm; dsimp only [rXY, rWX] at h4; omega
            | true =>
              simp only [↓reduceIte]
              have hle := hZY i; have hne := (O.disj_ZY_XY i jXY).symm; dsimp only [rXY, rZY] at h4; omega

end HypercubeAltitude
