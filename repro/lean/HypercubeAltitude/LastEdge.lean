import HypercubeAltitude.Pedestrian

/-!
# Last-edge improvement of the Harper pedestrian bound

Keven Crick · Pure Init, Lean 4.37.0

Deleting just the maximum-rank edge costs two units in the pedestrian sum.
An endpoint that could cross that edge has at most `k` visited vertices if
there is no increasing simple path of `k + 1` edges. Its deficit is at least
three when `harperZeta` jumps by at least two. The alternative, a double
block, is ruled out by the full-run inequality in `Pedestrian`.
-/

namespace HypercubeAltitude

private theorem lastEdge_reverse_nodup {α : Type} {ws : List α} (h : ws.Nodup) :
    ws.reverse.Nodup := by
  induction ws with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih hxs, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb he => ?_⟩
    rw [List.mem_singleton] at hb
    subst b; subst a
    exact hx (List.mem_reverse.mp ha)

private theorem lastEdge_path_cap {n t : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {ws : List (Fin n)} (hno : ¬ HasIncPath G φ t)
    (htr : IsRevIncTrail G φ ws) (hnd : ws.Nodup) : ws.length ≤ t := by
  by_cases h : ws.length ≤ t
  · exact h
  exfalso
  apply hno
  refine hasIncPath_mono (k2 := ws.length - 1) (by omega) ?_
  refine ⟨ws.reverse, ⟨isIncTrail_reverse_of_isRevIncTrail htr,
    lastEdge_reverse_nodup hnd⟩, ?_⟩
  rw [List.length_reverse]; omega

/-- Even if the other pedestrian blocks the swap, one can extend this path alone. -/
private theorem lastEdge_open_cap {n k : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {pre : List (Fin n × Fin n)} {st : PedState n} {u v : Fin n}
    (hi : PedInv G φ pre st) (hno : ¬ HasIncPath G φ (k + 1))
    (hadj : G.adj u v = true) (hgt : ∀ e ∈ pre, φ.rank e.1 e.2 < φ.rank u v)
    (ho : ¬ st.visited (st.atVert u) v = true) : (st.revPath (st.atVert u)).length ≤ k := by
  have hn : (v :: st.revPath (st.atVert u)).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => ho ((hi.visited_iff _ v).mpr hm), hi.nodup_path _⟩
  have ht : IsRevIncTrail G φ (v :: st.revPath (st.atVert u)) := by
    have hhead := hi.head_eq_loc (st.atVert u)
    rw [hi.loc_atVert] at hhead
    have hpath := hi.isRevTrail (st.atVert u)
    have hrank := hi.rankLt _ hgt (st.atVert u)
    cases hw : st.revPath (st.atVert u) with
    | nil => rw [hw] at hhead; contradiction
    | cons x xs =>
      rw [hw] at hhead hpath hrank
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst x
      exact isRevIncTrail_cons_of_rankLt hpath hrank hadj
  exact Nat.le_of_succ_le_succ (lastEdge_path_cap hno ht hn)

private theorem lastEdge_short {n k : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {pre : List (Fin n × Fin n)} {e : Fin n × Fin n} {st : PedState n}
    (hs : IsSortedByRank G φ (pre ++ [e])) (hi : PedInv G φ pre st)
    (hno : ¬ HasIncPath G φ (k + 1)) (hdb : ¬ 1 ≤ (pedStep st e).doubleBlk) :
    ∃ i, (st.revPath i).length ≤ k := by
  have ha : G.adj e.1 e.2 = true := (hs.1 e (by simp)).2
  have hg : ∀ f ∈ pre, φ.rank f.1 f.2 < φ.rank e.1 e.2 :=
    fun f hf => (List.pairwise_append.mp hs.2).2.2 f hf e (List.mem_singleton_self _)
  by_cases hp : st.visited (st.atVert e.1) e.2 = true
  · by_cases hq : st.visited (st.atVert e.2) e.1 = true
    · exfalso
      apply hdb
      unfold pedStep; dsimp only; rw [hp, hq]
      simp only [Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      omega
    · have ha' : G.adj e.2 e.1 = true := (G.symm _ _).trans ha
      have hg' : ∀ f ∈ pre, φ.rank f.1 f.2 < φ.rank e.2 e.1 := by
        rw [φ.symm e.2 e.1]; exact hg
      exact ⟨_, lastEdge_open_cap hi hno ha' hg' hq⟩
  · exact ⟨_, lastEdge_open_cap hi hno ha hg hp⟩

/-- Charge the short pedestrian `r` three extra units. The charge still fits under `d`. -/
private theorem lastEdge_prefix_budget {d k : Nat} {φ : EdgeOrdering (cubeGraph d)}
    {pre : List (Fin (2 ^ d) × Fin (2 ^ d))} {st : PedState (2 ^ d)}
    (hi : PedInv (cubeGraph d) φ pre st) (hno : ¬ HasIncPath (cubeGraph d) φ (k + 1))
    (hd : 2 * harperZeta (k + 1) - k ≤ d) (hgap : 2 * harperZeta k - (k - 1) + 3 ≤ d)
    (r : Fin (2 ^ d)) (hr : (st.revPath r).length ≤ k) :
    2 * pre.length + 3 ≤ 2 ^ d * d := by
  have hpoint : ∀ i : Fin (2 ^ d),
      (st.revPath i).length - 1 + 2 * (st.blkEdges i).length + (if i = r then 3 else 0) ≤ d := by
    intro i
    have hpos : 1 ≤ (st.revPath i).length := by
      cases hw : st.revPath i with
      | nil => have hh := hi.head_eq_loc i; rw [hw] at hh; contradiction
      | cons _ _ => simp
    have hu := length_le_inducedEdges_of_nodup (cubeGraph d) (st.visited i)
      (hi.used_nodup i) (hi.used_induced i)
    have hl := hi.used_len i
    have hz := harper_edge_isoperimetric d (st.visited i)
    rw [countFin_visited_eq_revPath_length hi i] at hz
    by_cases he : i = r
    · rw [ite_eq_left he]
      have hle : (st.revPath i).length ≤ k := by rw [he]; exact hr
      have hm := two_harperZeta_sub_mono hpos hle
      omega
    · rw [ite_eq_right he]
      have hm := two_harperZeta_sub_mono hpos
        (lastEdge_path_cap hno (hi.isRevTrail i) (hi.nodup_path i))
      omega
  have hsum := sumFin_le hpoint
  rw [sumFin_add, sumFin_add, sumFin_mul_left, sumFin_ite_eq _ r (fun _ => 3),
      sumFin_const, hi.sum_path, hi.sum_blk] at hsum
  have hp := hi.edge_partition
  omega

private theorem lastEdge_split {α : Type} (es : List α) (h : 0 < es.length) :
    ∃ (pre : List α) (e : α), es = pre ++ [e] := by
  cases he : es.reverse with
  | nil =>
    have hl := congrArg List.length he
    rw [List.length_reverse, List.length_nil] at hl
    omega
  | cons e rest =>
    exact ⟨rest.reverse, e, by
      simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse he⟩

/-- At a jump of at least two the strict Harper threshold can be made inclusive. -/
theorem altitude_qd_harper_last_edge {k d : Nat}
    (hjump : harperZeta k + 2 ≤ harperZeta (k + 1))
    (hd : 2 * harperZeta (k + 1) - k ≤ d) :
    HasAltitudeGe (cubeGraph d) (k + 1) := by
  intro φ
  by_cases hno : HasIncPath (cubeGraph d) φ (k + 1)
  · exact hno
  exfalso
  have hgap : 2 * harperZeta k - (k - 1) + 3 ≤ d := by
    have := two_harperZeta_ge_pred k
    omega
  have hreg := SimpleGraph.two_edgeCount_of_regular (cubeGraph_regular d)
  have hpos : 0 < 2 ^ d * d := Nat.mul_pos (pow2_pos d) (by omega)
  have hlen := sortedEdges_length (cubeGraph d) φ
  obtain ⟨pre, e, hsplit⟩ := lastEdge_split (sortedEdges (cubeGraph d) φ) (by omega)
  have hs := sortedEdges_isSortedByRank (cubeGraph d) φ
  rw [hsplit] at hs
  have hs' : IsSortedByRank (cubeGraph d) φ pre :=
    ⟨fun f hf => hs.1 f (List.mem_append_left _ hf), (List.pairwise_append.mp hs.2).1⟩
  have hi := pedRun_inv hs'
  have hdb : ¬ 1 ≤ (pedStep (pedRun pre) e).doubleBlk := by
    have hz := zero_slack_double_blocked_contradiction (k := k + 1) (by omega) hd hno
    rw [hsplit] at hz
    unfold pedRun at hz
    rw [List.foldl_append] at hz
    exact hz
  obtain ⟨r, hr⟩ := lastEdge_short hs hi hno hdb
  have hbudget := lastEdge_prefix_budget hi hno hd hgap r hr
  rw [hsplit, List.length_append, List.length_singleton] at hlen
  omega

/-- Both low bits of `4n + 3` contribute to the jump. -/
theorem harperZeta_jump_four_mul_add_three (n : Nat) :
    harperZeta (4 * n + 3) + 2 ≤ harperZeta (4 * n + 3 + 1) := by
  have hp : 2 ≤ popcount (4 * n + 3) := by
    rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega,
      popcount_two_mul_add_one, popcount_two_mul_add_one]
    omega
  exact Nat.add_le_add (Nat.le_refl _) hp

/-- Unbounded path lengths and dimensions at the equality threshold. -/
theorem altitude_qd_harper_last_edge_infinite (N : Nat) :
    ∃ k, N < k ∧ N < 2 * harperZeta (k + 1) - k ∧
      harperZeta k + 2 ≤ harperZeta (k + 1) ∧
      HasAltitudeGe (cubeGraph (2 * harperZeta (k + 1) - k)) (k + 1) := by
  have hz : ∀ m, m ≤ harperZeta (m + 1) := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.add_le_add ih (popcount_pos (n := m + 1) (by omega))
  have hj := harperZeta_jump_four_mul_add_three N
  refine ⟨4 * N + 3, by omega, ?_, hj, altitude_qd_harper_last_edge hj (Nat.le_refl _)⟩
  have := hz (4 * N + 3)
  omega

theorem altitude_q12_ge_7 : HasAltitudeGe (cubeGraph 12) 7 :=
  altitude_qd_harper_last_edge (k := 6) (d := 12) (Nat.le_refl 9) (Nat.le_refl 12)

theorem altitude_q17_ge_8 : HasAltitudeGe (cubeGraph 17) 8 :=
  altitude_qd_harper_last_edge (k := 7) (d := 17) (harperZeta_jump_four_mul_add_three 1)
    (Nat.le_refl 17)

theorem altitude_q21_ge_10 : HasAltitudeGe (cubeGraph 21) 10 :=
  altitude_qd_harper_last_edge (k := 9) (d := 21) (Nat.le_refl 15) (Nat.le_refl 21)

end HypercubeAltitude
