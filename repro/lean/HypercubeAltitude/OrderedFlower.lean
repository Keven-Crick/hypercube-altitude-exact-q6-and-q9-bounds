import HypercubeAltitude.Barriers

/-!
# Ordering the flower trail

Keven Crick. Pure Init, Lean 4.37.0. The path bound concerns the first
`4*m` edges in the constructed order, not the remaining edges of the cube.
-/

namespace HypercubeAltitude

/-- The sorted endpoints represent an unoriented edge. -/
def unorientedKey (x y : Nat) : Nat × Nat := (min x y, max x y)

/-- Promote the prescribed keys to the front, leaving the remaining keys
in base-n order. The first hit wins even for a list with repetitions. -/
private def promote (n : Nat) : List (Nat × Nat) → Nat × Nat → Nat
  | [], p => n * p.1 + p.2
  | e :: es, p => if p = e then 0 else promote n es p + 1

private theorem promote_inj {n : Nat} (es : List (Nat × Nat)) {p q : Nat × Nat}
    (hp : p.2 < n) (hq : q.2 < n) (h : promote n es p = promote n es q) : p = q := by
  induction es with
  | nil =>
    have hn : 0 < n := by omega
    unfold promote at h
    have hd := congrArg (· / n) h
    have hm := congrArg (· % n) h
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hp, Nat.add_zero,
        Nat.mul_add_div hn, Nat.div_eq_of_lt hq, Nat.add_zero] at hd
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp, Nat.mul_add_mod, Nat.mod_eq_of_lt hq] at hm
    exact Prod.ext hd hm
  | cons e es ih =>
    simp only [promote] at h
    by_cases hpe : p = e <;> by_cases hqe : q = e
    · exact hpe.trans hqe.symm
    · simp [hpe, hqe] at h
    · simp [hpe, hqe] at h
    · exact ih (by simpa [hpe, hqe] using h)

private theorem promote_at {es : List (Nat × Nat)} (n : Nat) (h : es.Nodup)
    (i : Nat) (hi : i < es.length) : promote n es es[i] = i := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    rcases List.nodup_cons.mp h with ⟨hn, ht⟩
    cases i with
    | zero => simp [promote]
    | succ i =>
      have hi' : i < es.length := by simpa using hi
      have hne : es[i] ≠ e := fun he => hn (he ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, promote, hne, ↓reduceIte, ih ht i hi']

private def keyOrder {n : Nat} (G : SimpleGraph n) (es : List (Nat × Nat)) : EdgeOrdering G where
  rank u v := promote n es (unorientedKey u.val v.val)
  symm u v := by unfold unorientedKey; rw [Nat.min_comm, Nat.max_comm]
  inj u v x y _ _ hr := by
    have h := promote_inj es (p := unorientedKey u.val v.val) (q := unorientedKey x.val y.val)
      (by simp only [unorientedKey]; omega) (by simp only [unorientedKey]; omega) hr
    simp only [unorientedKey, Prod.mk.injEq] at h
    by_cases huv : u.val ≤ v.val <;> by_cases hxy : x.val ≤ y.val
    · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Any list of pairs, distinct up to reversal, receives exactly the initial
ranks in its given order. Even adjacency of the listed pairs is unnecessary. -/
theorem extend_edge_list {n : Nat} (G : SimpleGraph n) (es : List (Fin n × Fin n))
    (h : (es.map (fun e => unorientedKey e.1.val e.2.val)).Nodup) :
    ∃ φ : EdgeOrdering G, ∀ i (hi : i < es.length), φ.rank es[i].1 es[i].2 = i := by
  refine ⟨keyOrder G (es.map (fun e => unorientedKey e.1.val e.2.val)), ?_⟩
  intro i hi
  have hp := promote_at n h i (by rw [List.length_map]; exact hi)
  rw [List.getElem_map] at hp
  exact hp

/-- All consecutive pairs in traversal order, with orientation forgotten. -/
def stepKeys : List Nat → List (Nat × Nat)
  | x :: y :: rest => unorientedKey x y :: stepKeys (y :: rest)
  | _ => []

private theorem stepKeys_at (xs : List Nat) (i : Nat) (hi : i + 1 < xs.length) :
    ∃ h : i < (stepKeys xs).length,
      (stepKeys xs)[i]'h = unorientedKey (xs[i]'(by omega)) xs[i+1] := by
  induction i generalizing xs with
  | zero =>
    match xs, hi with
    | x :: y :: rest, _ => exact ⟨by simp [stepKeys], rfl⟩
    | [], h => simp at h
    | [_], h => simp at h
  | succ i ih =>
    match xs, hi with
    | x :: y :: rest, h =>
      rcases ih (y :: rest) (by simp at h ⊢; omega) with ⟨ht, he⟩
      refine ⟨by simp only [stepKeys, List.length_cons]; omega, ?_⟩
      exact he
    | [], h => simp at h
    | [_], h => simp at h

private theorem split_steps (pre suf : List Nat) (z : Nat) :
    stepKeys (pre ++ z :: suf) = stepKeys (pre ++ [z]) ++ stepKeys (z :: suf) := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact congrArg (List.cons (unorientedKey x y)) ih

private theorem flower_ends_zero (m : Nat) : ∃ pre, flowerWalkNat m = pre ++ [0] := by
  cases m with
  | zero => exact ⟨[], rfl⟩
  | succ j =>
    let a := 2 ^ (2 * j)
    let b := 2 ^ (2 * j + 1)
    exact ⟨flowerWalkNat j ++ [a, a+b, b], by rw [List.append_assoc]; rfl⟩

private theorem old_key_bound {xs : List Nat} {B : Nat} (hb : ∀ x ∈ xs, x < B)
    (e : Nat × Nat) (he : e ∈ stepKeys xs) : e.2 < B := by
  induction xs with
  | nil => simp [stepKeys] at he
  | cons x xs ih =>
    cases xs with
    | nil => simp [stepKeys] at he
    | cons y ys =>
      rw [stepKeys] at he
      rcases List.mem_cons.mp he with rfl | hm
      · have hx := hb x (by simp)
        have hy := hb y (by simp)
        simp only [unorientedKey]; omega
      · exact ih (fun z hz => hb z (List.mem_cons_of_mem x hz)) hm

/-- No unoriented edge is used twice, including the two hub edges of each petal. -/
theorem flower_stepKeys_nodup (m : Nat) : (stepKeys (flowerWalkNat m)).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ j ih =>
    let a := 2 ^ (2 * j)
    let b := 2 ^ (2 * j + 1)
    have ha : 0 < a := pow2_pos _
    have hab : a < b := Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.lt_succ_self (2*j))
    have hs : stepKeys (flowerWalkNat (j+1)) = stepKeys (flowerWalkNat j) ++
        [unorientedKey 0 a, unorientedKey a (a+b), unorientedKey (a+b) b, unorientedKey b 0] := by
      obtain ⟨pre, he⟩ := flower_ends_zero j
      rw [flowerWalkNat, he, List.append_assoc]
      exact split_steps pre [a, a+b, b, 0] 0
    rw [hs, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, by simp⟩⟩⟩
      all_goals
        intro h
        simp only [List.mem_cons, List.not_mem_nil, or_false, unorientedKey, Prod.mk.injEq] at h
        omega
    · intro e he f hf hef
      have hlt : e.2 < a := old_key_bound (single_trail_wall_k7 j).2.1 e he
      have hge : a ≤ f.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> simp only [unorientedKey] <;> omega
      rw [hef] at hlt
      omega

private theorem lift_vertices {n : Nat} (xs : List Nat) (hb : ∀ x ∈ xs, x < n) :
    ∃ ws : List (Fin n), ws.map Fin.val = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨ws, hw⟩ := ih (fun y hy => hb y (List.mem_cons_of_mem x hy))
    exact ⟨⟨x, hb x (List.mem_cons_self ..)⟩ :: ws, by rw [List.map_cons, hw]⟩

private theorem nodup_values {n : Nat} {ws : List (Fin n)} (h : ws.Nodup) :
    (ws.map Fin.val).Nodup := by
  induction ws with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rcases List.nodup_cons.mp h with ⟨hn, ht⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih ht⟩
    rcases List.mem_map.mp hm with ⟨y, hy, he⟩
    exact hn ((Fin.ext he) ▸ hy)

private theorem flower_symm {m u v : Nat} (h : isFlowerEdge m u v = true) :
    isFlowerEdge m v u = true := by
  unfold isFlowerEdge at h ⊢
  rcases List.any_eq_true.mp h with ⟨j, hj, he⟩
  refine List.any_eq_true.mpr ⟨j, hj, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he ⊢
  rcases he with (((((((p | p) | p) | p) | p) | p) | p) | p) <;> simp [p.1, p.2]

/-- The first `4*m` edges of an order on the whole cube form an increasing
trail, in precisely the traversal order of the published walk. Every simple
path using only edges of that initial segment has at most six edges; the
path need not be increasing. This also covers the zero-petal singleton. -/
theorem ordered_flower (m : Nat) :
    ∃ (φ : EdgeOrdering (cubeGraph (2*m))) (ws : List (Fin (2 ^ (2*m)))),
      ws.map Fin.val = flowerWalkNat m ∧ ws.length = 4*m + 1 ∧
      IsIncTrail (cubeGraph (2*m)) φ ws ∧
      (∀ t (ht : t+1 < ws.length),
        isFlowerEdge m (ws[t]'(by omega)).val ws[t+1].val = true ∧
        φ.rank (ws[t]'(by omega)) ws[t+1] = t) ∧
      (∀ p : List (Fin (2 ^ (2*m))), p.Nodup →
        (∀ t (ht : t+1 < p.length),
          (cubeGraph (2*m)).adj (p[t]'(by omega)) p[t+1] = true ∧
          φ.rank (p[t]'(by omega)) p[t+1] < 4*m) → p.length ≤ 7) := by
  obtain ⟨hl, hb, hs, hc⟩ := single_trail_wall_k7 m
  obtain ⟨ws, hw⟩ := lift_vertices _ hb
  have hnd := flower_stepKeys_nodup m
  have transfer : ∀ xs : List Nat, xs = flowerWalkNat m →
      ∀ t (ht : t+1 < xs.length),
        (∃ i < 2*m, xs[t+1] = flipBit (xs[t]'(by omega)) i) ∧
        isFlowerEdge m (xs[t]'(by omega)) xs[t+1] = true := by
    intro xs hxs
    subst xs
    exact hs
  rw [← hw] at hl hnd
  rw [List.length_map] at hl
  let φ := keyOrder (cubeGraph (2*m)) (stepKeys (ws.map Fin.val))
  have hadj : ∀ t (ht : t+1 < ws.length),
      (cubeGraph (2*m)).adj (ws[t]'(by omega)) ws[t+1] = true ∧
      isFlowerEdge m (ws[t]'(by omega)).val ws[t+1].val = true := by
    intro t ht
    have hh := transfer _ hw t (by rw [List.length_map]; exact ht)
    simp only [List.getElem_map] at hh
    exact ⟨(cubeGraph_adj_iff _ _ _).mpr hh.1, hh.2⟩
  have hr : ∀ t (ht : t+1 < ws.length), φ.rank (ws[t]'(by omega)) ws[t+1] = t := by
    intro t ht
    rcases stepKeys_at (ws.map Fin.val) t (by rw [List.length_map]; exact ht) with ⟨hi, he⟩
    have hp := promote_at (2 ^ (2*m)) hnd t hi
    rw [he, List.getElem_map, List.getElem_map] at hp
    exact hp
  refine ⟨φ, ws, hw, hl, ?_, fun t ht => ⟨(hadj t ht).2, hr t ht⟩, ?_⟩
  · refine isIncTrail_of_getElem (fun h => by rw [h] at hl; simp at hl)
      (fun t ht => (hadj t ht).1) ?_
    intro t ht
    rw [hr t (by omega), hr (t+1) ht]
    exact Nat.lt_succ_self _
  · intro p hp he
    have cap := hc (p.map Fin.val) (nodup_values hp)
    suffices h : (p.map Fin.val).length ≤ 7 by simpa using h
    apply cap
    intro t htmap
    have ht : t+1 < p.length := by simpa using htmap
    simp only [List.getElem_map]
    let i := φ.rank (p[t]'(by omega)) p[t+1]
    have hi : i < 4*m := (he t ht).2
    have hi' : i+1 < ws.length := by omega
    rcases φ.inj _ _ _ _ (he t ht).1 (hadj i hi').1 (hr i hi').symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact (hadj i hi').2
    · rw [h1, h2]; exact flower_symm (hadj i hi').2

end HypercubeAltitude
