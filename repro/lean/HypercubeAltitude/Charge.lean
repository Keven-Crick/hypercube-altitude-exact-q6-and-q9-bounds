import HypercubeAltitude.Pedestrian

/-!
# Charges on completed Graham–Kleitman trails

The charge of a step may depend on the entire trajectory, including later steps.
Freeze the completed trajectories before accumulating charges along the run.
-/

namespace HypercubeAltitude

private def chargeAt {n : Nat} (cost : List (Fin n) → Nat → Nat)
    (w tr : List (Fin n)) : Nat :=
  ((List.range (tr.length - 1)).map (cost w)).sum

private def chargeTotal {n : Nat} (cost : List (Fin n) → Nat → Nat)
    (w : Fin n → List (Fin n)) (st : GKState n) : Nat :=
  sumFin n (fun r => chargeAt cost (w r) (st.revTrail r))

private theorem chargeAt_cons {n : Nat} (cost : List (Fin n) → Nat → Nat)
    (w : List (Fin n)) (v : Fin n) {tr : List (Fin n)} {i : Nat} (hlen : tr.length = i + 1) :
    chargeAt cost w (v :: tr) = chargeAt cost w tr + cost w i := by
  unfold chargeAt
  simp only [List.length_cons, hlen, Nat.add_sub_cancel]
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

-- Locate the new step in the final, chronological trail, not in the reversed state.
private theorem charge_occurrence {n : Nat} {tr w : List (Fin n)} {u v : Fin n}
    (hhead : tr.head? = some u) (hext : ∃ tail, w = (v :: tr).reverse ++ tail) :
    ∃ i, tr.length = i + 1 ∧ ∃ hi : i + 1 < w.length,
      w[i]'(by omega) = u ∧ w[i + 1]'hi = v := by
  obtain ⟨tail, ht⟩ := hext
  cases tr with
  | nil => simp at hhead
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst x
    have he : w = xs.reverse ++ u :: v :: tail := by
      simp only [ht, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    have he' : w = (xs.reverse ++ [u]) ++ v :: tail := by
      simp only [he, List.append_assoc, List.singleton_append]
    have hi : xs.length + 1 < w.length := by
      simp only [he, List.length_append, List.length_reverse, List.length_cons]
      omega
    exact ⟨xs.length, rfl, hi, List.getElem_of_append he List.length_reverse,
      List.getElem_of_append he' (by simp)⟩

private theorem charge_step {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {pre : List (Fin n × Fin n)} {st : GKState n} {u v : Fin n}
    (cost : List (Fin n) → Nat → Nat) (w : Fin n → List (Fin n)) (A : Nat)
    (hinv : GKInv G φ pre st) (huv : u ≠ v)
    (hext : ∀ r, ∃ tail, w r = ((gkStep st (u, v)).revTrail r).reverse ++ tail)
    (hpair : ∀ p q i j (hi : i + 1 < (w p).length) (hj : j + 1 < (w q).length),
      (w p)[i]'(by omega) = (w q)[j + 1]'hj → (w p)[i + 1]'hi = (w q)[j]'(by omega) →
      2 * A ≤ cost (w p) i + cost (w q) j) :
    chargeTotal cost w st + 2 * A ≤ chargeTotal cost w (gkStep st (u, v)) := by
  have hpq : st.atVert u ≠ st.atVert v := fun h =>
    huv (by rw [← hinv.loc_atVert u, h, hinv.loc_atVert v])
  have hat (x : Fin n) : (st.revTrail (st.atVert x)).head? = some x := by
    rw [hinv.head_eq_loc, hinv.loc_atVert]
  have hp := hext (st.atVert u)
  have hq := hext (st.atVert v)
  dsimp only [gkStep] at hp hq
  rw [upd2_eq1] at hp
  rw [upd2_eq2 _ hpq] at hq
  obtain ⟨i, hli, hi, hui, hvi⟩ := charge_occurrence (hat u) hp
  obtain ⟨j, hlj, hj, hvj, huj⟩ := charge_occurrence (hat v) hq
  have he := hpair (st.atVert u) (st.atVert v) i j hi hj
    (hui.trans huj.symm) (hvi.trans hvj.symm)
  have hd : ∀ r, chargeAt cost (w r) ((gkStep st (u, v)).revTrail r) =
      chargeAt cost (w r) (st.revTrail r) +
      (if r = st.atVert u then cost (w (st.atVert u)) i else 0) +
      (if r = st.atVert v then cost (w (st.atVert v)) j else 0) := by
    intro r
    dsimp only [gkStep]
    by_cases hrp : r = st.atVert u
    · rw [hrp, upd2_eq1, chargeAt_cons _ _ _ hli]
      simp only [↓reduceIte, hpq, Nat.add_zero]
    · by_cases hrq : r = st.atVert v
      · rw [hrq, upd2_eq2 _ hpq, chargeAt_cons _ _ _ hlj]
        simp only [↓reduceIte, hpq.symm, Nat.add_zero]
      · rw [upd2_ne _ hrp hrq]
        simp only [hrp, hrq, ↓reduceIte, Nat.add_zero]
  unfold chargeTotal
  rw [sumFin_congr hd, sumFin_add, sumFin_add,
    sumFin_ite_eq n (st.atVert u) (fun _ => cost (w (st.atVert u)) i),
    sumFin_ite_eq n (st.atVert v) (fun _ => cost (w (st.atVert v)) j)]
  omega

/-- If each increasing trail costs at most `B` and opposite traversals of an edge
cost at least `2 * A` together, the runner double count gives `2 |E| A ≤ n B`. -/
theorem gk_charge {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G)
    (cost : List (Fin n) → Nat → Nat) (A B : Nat)
    (hsum : ∀ w, IsIncTrail G φ w → ((List.range (w.length - 1)).map (cost w)).sum ≤ B)
    (hpair : ∀ w z, IsIncTrail G φ w → IsIncTrail G φ z →
      ∀ i j (hi : i + 1 < w.length) (hj : j + 1 < z.length),
      w[i]'(by omega) = z[j + 1]'hj → w[i + 1]'hi = z[j]'(by omega) →
      2 * A ≤ cost w i + cost z j) :
    2 * G.edgeCount * A ≤ n * B := by
  let final := gkRun (sortedEdges G φ)
  let w := fun r => (final.revTrail r).reverse
  have hsorted := sortedEdges_isSortedByRank G φ
  have htr : ∀ r, IsIncTrail G φ (w r) := fun r =>
    isIncTrail_reverse_of_isRevIncTrail ((gkRun_inv hsorted).isRevTrail r)
  have hfinal : chargeTotal cost w final ≤ n * B := by
    unfold chargeTotal
    rw [← sumFin_const n B]
    apply sumFin_le
    intro r
    have h := hsum (w r) (htr r)
    have hlen : (w r).length = (final.revTrail r).length := List.length_reverse
    rw [hlen] at h
    exact h
  -- The unprocessed edges still contribute at least 2A each to the final budget.
  have bound : ∀ (pre suf : List (Fin n × Fin n)) (st : GKState n),
      GKInv G φ pre st → IsSortedByRank G φ (pre ++ suf) → suf.foldl gkStep st = final →
      chargeTotal cost w st + 2 * suf.length * A ≤ n * B := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro st _ _ hf
      rw [List.foldl_nil] at hf
      rw [hf, List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      exact hfinal
    | cons e tl ih =>
      rcases e with ⟨u, v⟩
      intro st hinv hs hf
      rw [List.foldl_cons] at hf
      have hval : u.val < v.val ∧ G.adj u v = true :=
        hs.1 (u, v) (List.mem_append_right pre (List.mem_cons_self ..))
      have huv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
      have hgt : ∀ a ∈ pre, φ.rank a.1 a.2 < φ.rank u v := fun a ha =>
        (List.pairwise_append.mp hs.2).2.2 a ha (u, v) (List.mem_cons_self ..)
      have hnext := ih (pre ++ [(u, v)]) (gkStep st (u, v))
        (gkStep_inv (e := (u, v)) hinv hval hgt)
        (by simpa only [List.append_assoc, List.singleton_append] using hs) hf
      have hext : ∀ r, ∃ tail, w r = ((gkStep st (u, v)).revTrail r).reverse ++ tail := by
        intro r
        obtain ⟨extra, h⟩ := gkRun_foldl_suffix tl (gkStep st (u, v)) r
        rw [hf] at h
        exact ⟨extra.reverse, by dsimp only [w]; rw [h, List.reverse_append]⟩
      have hstep := charge_step cost w A hinv huv hext
        (fun p q => hpair (w p) (w q) (htr p) (htr q))
      rw [List.length_cons, Nat.mul_succ, Nat.add_mul]
      omega
  have h := bound [] (sortedEdges G φ) (gkInit n) (gkInit_inv G φ)
    (by simpa using hsorted) rfl
  rw [sortedEdges_length] at h
  exact Nat.le_trans (Nat.le_add_left _ _) h

/-- A uniform ceiling on the number of edges of increasing trails in `Q_d`
must be at least `d`. This is not a bound for vertex-simple paths. -/
theorem gk_cube_trail_cap {d k : Nat} (φ : EdgeOrdering (cubeGraph d))
    (hcap : ∀ w, IsIncTrail (cubeGraph d) φ w → w.length - 1 ≤ k) : d ≤ k := by
  have h := gk_charge (cubeGraph d) φ (fun _ _ => 1) 1 k
    (by
      intro w hw
      rw [List.map_const', List.sum_replicate_nat, List.length_range, Nat.mul_one]
      exact hcap w hw)
    (by intros; exact Nat.le_refl 2)
  rw [SimpleGraph.two_edgeCount_of_regular (cubeGraph_regular d), Nat.mul_one] at h
  exact Nat.le_of_mul_le_mul_left h (pow2_pos d)

/-- No ordering of `Q₈` keeps all increasing trails to six edges. -/
theorem q8_no_trail_cap_six (φ : EdgeOrdering (cubeGraph 8)) :
    ¬ (∀ w, IsIncTrail (cubeGraph 8) φ w → w.length - 1 ≤ 6) := by
  intro hcap
  have := gk_cube_trail_cap φ hcap
  omega

end HypercubeAltitude
