import HypercubeAltitude.Harper

/-!
# Graham–Kleitman Runners, De Silva–Molla–Pfender–Retter–Tait Pedestrians, Double-Blocking Bonus, and Exact All-`d` Harper–Hart Altitude Bounds (`Pedestrian`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Provides:
1. `sortedEdges G φ`: strictly rank-increasing list of all undirected edges `{u, v}` (`u < v`) of `G`.
2. `GKState` / `gkRun`: Graham–Kleitman always-swap runner execution with exact invariants:
   - Bijection `atVert` ↔ `loc`, strictly increasing trails `IsIncTrail G φ ((revTrail r).reverse)`,
   - Sum of trail lengths `∑_r ((revTrail r).length - 1) = 2 * G.edgeCount`,
   - Suffix monotonicity `gkRun_foldl_suffix`.
3. `PedState` / `pedRun`: De Silva–Molla–Pfender–Retter–Tait swap-unless-blocked pedestrian execution:
   - Every pedestrian's walk is a strictly increasing SIMPLE path `IsIncPath G φ`,
   - Enhanced double-blocking inequality (`pedestrian_double_blocked_ineq`):
     `2 * G.edgeCount + 2 * st.doubleBlk ≤ ∑_i (2 * G.inducedEdges (st.visited i) - (|st.visited i| - 1))`.
4. `pedRun_eq_gkRun_of_nodup` & `double_blocked_at_mutual_first_repeat`:
   Exact coupling between GK runners and De Silva pedestrians up to the minimum-rank vertex-repeat edge.
5. `altitude_qd_harper_lb` & `zero_slack_double_blocked_contradiction`:
   Exact all-`d` Harper–Hart–Lindsey lower bound `2 * harperZeta k - (k - 1) < d → HasAltitudeGe (cubeGraph d) k`.
-/

namespace HypercubeAltitude

/-! ## Tiny Pure Function-Update Helpers (`upd1`, `upd2`) -/

def upd1 {α β : Type} [DecidableEq α] (f : α → β) (a : α) (va : β) (x : α) : β :=
  if x = a then va else f x

def upd2 {α β : Type} [DecidableEq α] (f : α → β) (a b : α) (va vb : β) (x : α) : β :=
  if x = a then va else if x = b then vb else f x

theorem upd1_eq {α β : Type} [DecidableEq α] (f : α → β) (a : α) (va : β) :
    upd1 f a va a = va := by unfold upd1; simp

theorem upd1_ne {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (h : x ≠ a) (va : β) :
    upd1 f a va x = f x := by unfold upd1; simp [h]

theorem upd2_eq1 {α β : Type} [DecidableEq α] (f : α → β) (a b : α) (va vb : β) :
    upd2 f a b va vb a = va := by unfold upd2; simp

theorem upd2_eq2 {α β : Type} [DecidableEq α] (f : α → β) {a b : α} (hab : a ≠ b) (va vb : β) :
    upd2 f a b va vb b = vb := by unfold upd2; simp [hab.symm]

theorem upd2_ne {α β : Type} [DecidableEq α] (f : α → β) {a b x : α}
    (ha : x ≠ a) (hb : x ≠ b) (va vb : β) :
    upd2 f a b va vb x = f x := by unfold upd2; simp [ha, hb]

/-! ## Reversed Increasing Trails (`IsRevIncTrail`) and Reversal Equivalence -/

/-- Reversed strictly increasing trail `w_L :: ... :: w_1 :: w_0 :: []` (head is current endpoint). -/
def IsRevIncTrail {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | [v, u] => G.adj u v = true
  | w :: v :: u :: rest =>
    G.adj v w = true ∧ φ.rank u v < φ.rank v w ∧ IsRevIncTrail G φ (v :: u :: rest)

/-- All edges of a reversed trail `rws` have rank strictly less than `R`. -/
def RevTrailRankLt {n : Nat} {G : SimpleGraph n} (φ : EdgeOrdering G) (R : Nat) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | v :: u :: rest => φ.rank u v < R ∧ RevTrailRankLt φ R (u :: rest)

theorem isRevIncTrail_cons_of_rankLt {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {v u : Fin n} {rest : List (Fin n)}
    (htr : IsRevIncTrail G φ (u :: rest))
    (hlt : RevTrailRankLt φ (φ.rank u v) (u :: rest))
    (hadj : G.adj u v = true) :
    IsRevIncTrail G φ (v :: u :: rest) := by
  cases rest with
  | nil => exact hadj
  | cons a tl => exact ⟨hadj, hlt.1, htr⟩

theorem revTrailRankLt_cons {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {R : Nat} {v u : Fin n} {rest : List (Fin n)}
    (h1 : φ.rank u v < R) (h2 : RevTrailRankLt φ R (u :: rest)) :
    RevTrailRankLt φ R (v :: u :: rest) :=
  ⟨h1, h2⟩

private theorem isIncTrail_append_step {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {ws : List (Fin n)} {u v : Fin n}
    (htr : IsIncTrail G φ (ws ++ [u]))
    (hadj : G.adj u v = true)
    (hlast : ∀ a pre, ws = pre ++ [a] → φ.rank a u < φ.rank u v) :
    IsIncTrail G φ (ws ++ [u, v]) := by
  induction ws with
  | nil => exact hadj
  | cons x tl ih =>
    cases tl with
    | nil =>
      exact ⟨htr, hlast x [] rfl, hadj⟩
    | cons y tl2 =>
      cases tl2 with
      | nil =>
        simp only [List.cons_append, List.nil_append] at htr ⊢
        exact ⟨htr.1, htr.2.1, htr.2.2, hlast y [x] rfl, hadj⟩
      | cons z tl3 =>
        simp only [List.cons_append] at htr ⊢
        exact ⟨htr.1, htr.2.1, ih htr.2.2 (fun a pre hpre => hlast a (x :: pre) (by simp [hpre]))⟩

theorem isIncTrail_reverse_of_isRevIncTrail {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {rws : List (Fin n)} (h : IsRevIncTrail G φ rws) :
    IsIncTrail G φ rws.reverse := by
  induction rws with
  | nil => exact False.elim h
  | cons v tl ih =>
    cases tl with
    | nil => simp [IsIncTrail]
    | cons u rest =>
      have hsub : IsRevIncTrail G φ (u :: rest) := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact h.2.2
      have ih' := ih hsub
      have hadj : G.adj u v = true := by
        cases rest with
        | nil => exact h
        | cons _ _ => exact h.1
      have hrev : (v :: u :: rest).reverse = rest.reverse ++ [u, v] := by simp [List.reverse_cons]
      have hrev_sub : (u :: rest).reverse = rest.reverse ++ [u] := by simp [List.reverse_cons]
      rw [hrev]
      rw [hrev_sub] at ih'
      refine isIncTrail_append_step ih' hadj ?_
      intro a pre hpre
      cases rest with
      | nil =>
        have hlen := congrArg List.length hpre
        simp at hlen
      | cons b tl2 =>
        have hrev_b : (b :: tl2).reverse = tl2.reverse ++ [b] := by simp [List.reverse_cons]
        rw [hrev_b] at hpre
        have ha : b = a := by
          have := List.append_inj_right' hpre rfl
          simpa using this
        subst ha
        exact h.2.1

/-! ## Canonical Enumeration and Rank-Sorting of Undirected Edges -/

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rcases List.nodup_cons.mp h with ⟨hna, htl⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih htl⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact hna (hf b a hfb ▸ hb)

private theorem nodup_one {α : Type} (x : α) : ([x] : List α).Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

/-- Canonical list `[0, 1, ..., n - 1]` of all elements of `Fin n`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩]

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    unfold finList
    rw [List.mem_append, List.mem_map, List.mem_singleton]
    by_cases hx : x.val < n
    · left; exact ⟨⟨x.val, hx⟩, ih ⟨x.val, hx⟩, Fin.ext rfl⟩
    · right
      apply Fin.ext
      dsimp only
      have hlt : x.val < n + 1 := x.isLt
      omega

theorem finList_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    unfold finList
    rw [List.nodup_append]
    refine ⟨nodup_map_inj (f := Fin.castSucc) (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this)) ih, nodup_one _, ?_⟩
    intro a ha b hb heq
    rw [List.mem_singleton] at hb; subst hb
    rw [List.mem_map] at ha
    rcases ha with ⟨x, _, hx⟩
    have hval := congrArg Fin.val (hx.trans heq)
    dsimp at hval; have hlt : x.val < n := x.isLt; omega

theorem sumFin_eq_finList_sum {n : Nat} (f : Fin n → Nat) :
    sumFin n f = ((finList n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumFin, finList]
    rw [List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    rw [ih (fun i => f i.castSucc)]
    rfl

theorem countFin_eq_filter_length {n : Nat} (p : Fin n → Bool) :
    countFin n p = ((finList n).filter p).length := by
  unfold countFin
  rw [sumFin_eq_finList_sum]
  have hgen : ∀ l : List (Fin n), (l.map (fun i => if p i then 1 else 0)).sum = (l.filter p).length := by
    intro l
    induction l with
    | nil => rfl
    | cons x tl ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p x <;> simp [ih] <;> omega
  exact hgen (finList n)

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hna, htl⟩
    have ha_in : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ tl, x ∈ l2.erase a := fun x hx => by
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih htl hsub'
    have herase : (l2.erase a).length + 1 = l2.length := by
      have h1 := List.length_erase_of_mem ha_in
      have hpos : 0 < l2.length := List.length_pos_of_mem ha_in
      omega
    simp only [List.length_cons]
    omega

/-- All undirected edges `(u, v)` (`u.val < v.val`, `G.adj u v = true`) of `G`. -/
def allUndirEdges {n : Nat} (G : SimpleGraph n) : List (Fin n × Fin n) :=
  (finList n).flatMap (fun u =>
    ((finList n).filter (fun v => decide (u.val < v.val) && G.adj u v)).map (fun v => (u, v)))

theorem mem_allUndirEdges {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    (u, v) ∈ allUndirEdges G ↔ u.val < v.val ∧ G.adj u v = true := by
  unfold allUndirEdges
  rw [List.mem_flatMap]
  constructor
  · intro ⟨u', _, hm⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨v', hv', hp⟩
    have hu : u' = u := congrArg Prod.fst hp
    have hv : v' = v := congrArg Prod.snd hp
    subst hu; subst hv
    rw [List.mem_filter] at hv'
    have hcond := (Bool.and_eq_true _ _).mp hv'.2
    exact ⟨of_decide_eq_true hcond.1, hcond.2⟩
  · intro ⟨hlt, hadj⟩
    refine ⟨u, mem_finList u, ?_⟩
    rw [List.mem_map]
    refine ⟨v, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨mem_finList v, by simp [hlt, hadj]⟩

private theorem nodup_flatMap_pair {n : Nat} (P : Fin n → Fin n → Bool) :
    ((finList n).flatMap (fun u => ((finList n).filter (fun v => P u v)).map (fun v => (u, v)))).Nodup := by
  have hgen : ∀ l : List (Fin n), l.Nodup →
      (l.flatMap (fun u => ((finList n).filter (fun v => P u v)).map (fun v => (u, v)))).Nodup := by
    intro l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons u tl ih =>
      rcases List.nodup_cons.mp hnd with ⟨hnu, htl⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_inj (fun _ _ h => congrArg Prod.snd h) ((finList_nodup n).filter _), ih htl, ?_⟩
      intro e1 he1 e2 he2 heq
      subst heq
      rw [List.mem_map] at he1
      rcases he1 with ⟨v1, _, rfl⟩
      rw [List.mem_flatMap] at he2
      rcases he2 with ⟨u2, hu2, hm2⟩
      rw [List.mem_map] at hm2
      rcases hm2 with ⟨v2, _, hp2⟩
      have hu_eq : u2 = u := congrArg Prod.fst hp2
      exact hnu (hu_eq ▸ hu2)
  exact hgen (finList n) (finList_nodup n)

theorem allUndirEdges_nodup {n : Nat} (G : SimpleGraph n) : (allUndirEdges G).Nodup :=
  nodup_flatMap_pair (fun u v => decide (u.val < v.val) && G.adj u v)

theorem allUndirEdges_length {n : Nat} (G : SimpleGraph n) :
    (allUndirEdges G).length = G.edgeCount := by
  unfold allUndirEdges SimpleGraph.edgeCount
  rw [sumFin_eq_finList_sum, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro u _
  rw [List.length_map]
  have h := countFin_eq_filter_length (fun v : Fin n => decide (u.val < v.val) && G.adj u v)
  unfold countFin at h
  exact h.symm

theorem length_le_inducedEdges_of_nodup {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool)
    {L : List (Fin n × Fin n)} (hnd : L.Nodup)
    (hmem : ∀ e ∈ L, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true ∧ S e.1 = true ∧ S e.2 = true) :
    L.length ≤ G.inducedEdges S := by
  let indList := (finList n).flatMap (fun u =>
    ((finList n).filter (fun v => decide (u.val < v.val) && S u && S v && G.adj u v)).map (fun v => (u, v)))
  have hlen : indList.length = G.inducedEdges S := by
    dsimp only [indList]
    unfold SimpleGraph.inducedEdges
    rw [sumFin_eq_finList_sum, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro u _
    rw [List.length_map]
    have h := countFin_eq_filter_length (fun v : Fin n => decide (u.val < v.val) && S u && S v && G.adj u v)
    unfold countFin at h
    exact h.symm
  rw [← hlen]
  apply length_le_of_nodup_subset hnd
  intro e he
  rcases hmem e he with ⟨hlt, hadj, hs1, hs2⟩
  dsimp only [indList]
  rw [List.mem_flatMap]
  refine ⟨e.1, mem_finList e.1, ?_⟩
  rw [List.mem_map]
  refine ⟨e.2, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨mem_finList e.2, by simp [hlt, hadj, hs1, hs2]⟩

/-- Insertion sort of undirected edges by `φ.rank`. -/
def insertEdge {n : Nat} {G : SimpleGraph n} (φ : EdgeOrdering G)
    (e : Fin n × Fin n) : List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => [e]
  | x :: xs =>
    if φ.rank e.1 e.2 < φ.rank x.1 x.2 then e :: x :: xs
    else x :: insertEdge φ e xs

def sortEdges {n : Nat} {G : SimpleGraph n} (φ : EdgeOrdering G) :
    List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => []
  | e :: es => insertEdge φ e (sortEdges φ es)

/-- Strictly rank-sorted list of all undirected edges of `(G, φ)`. -/
def sortedEdges {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) : List (Fin n × Fin n) :=
  sortEdges φ (allUndirEdges G)

/-- Validity + strict rank-sorting invariant for an undirected edge list `es`. -/
def IsSortedByRank {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G)
    (es : List (Fin n × Fin n)) : Prop :=
  (∀ e ∈ es, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) ∧
  List.Pairwise (fun e1 e2 => φ.rank e1.1 e1.2 < φ.rank e2.1 e2.2) es

private theorem insertEdge_length {n : Nat} {G : SimpleGraph n} (φ : EdgeOrdering G)
    (e : Fin n × Fin n) (l : List (Fin n × Fin n)) :
    (insertEdge φ e l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold insertEdge
    by_cases h : φ.rank e.1 e.2 < φ.rank x.1 x.2
    · simp [h]
    · simp [h, ih]

private theorem mem_insertEdge {n : Nat} {G : SimpleGraph n} (φ : EdgeOrdering G)
    (e a : Fin n × Fin n) (l : List (Fin n × Fin n)) :
    a ∈ insertEdge φ e l ↔ a = e ∨ a ∈ l := by
  induction l with
  | nil => simp [insertEdge]
  | cons x xs ih =>
    unfold insertEdge
    by_cases h : φ.rank e.1 e.2 < φ.rank x.1 x.2
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro hm
        rcases hm with rfl | (rfl | hm)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)
      · intro hm
        rcases hm with rfl | (rfl | hm)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)

private theorem pairwise_insertEdge {n : Nat} {G : SimpleGraph n} (φ : EdgeOrdering G)
    (e : Fin n × Fin n) {l : List (Fin n × Fin n)}
    (hp : List.Pairwise (fun e1 e2 => φ.rank e1.1 e1.2 < φ.rank e2.1 e2.2) l)
    (hne : ∀ x ∈ l, φ.rank e.1 e.2 ≠ φ.rank x.1 x.2) :
    List.Pairwise (fun e1 e2 => φ.rank e1.1 e1.2 < φ.rank e2.1 e2.2) (insertEdge φ e l) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hp with ⟨hx_lt, hxs⟩
    unfold insertEdge
    by_cases h : φ.rank e.1 e.2 < φ.rank x.1 x.2
    · simp only [h, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr ⟨hx_lt, hxs⟩⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h
      · exact Nat.lt_trans h (hx_lt y hy')
    · simp only [h, ↓reduceIte]
      have hgt : φ.rank x.1 x.2 < φ.rank e.1 e.2 := by
        have := hne x (List.mem_cons_self ..); omega
      rw [List.pairwise_cons]
      refine ⟨?_, ih hxs (fun y hy => hne y (List.mem_cons_of_mem x hy))⟩
      intro y hy
      rcases (mem_insertEdge φ e y xs).mp hy with rfl | hy'
      · exact hgt
      · exact hx_lt y hy'

theorem sortedEdges_length {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) :
    (sortedEdges G φ).length = G.edgeCount := by
  have hgen : ∀ l : List (Fin n × Fin n), (sortEdges φ l).length = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons e es ih => unfold sortEdges; rw [insertEdge_length, ih]; rfl
  unfold sortedEdges; rw [hgen, allUndirEdges_length]

theorem mem_sortedEdges {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) (u v : Fin n) :
    (u, v) ∈ sortedEdges G φ ↔ u.val < v.val ∧ G.adj u v = true := by
  have hgen : ∀ (a : Fin n × Fin n) (l : List (Fin n × Fin n)), a ∈ sortEdges φ l ↔ a ∈ l := by
    intro a l; induction l with
    | nil => rfl
    | cons e es ih => unfold sortEdges; rw [mem_insertEdge, ih, List.mem_cons]
  unfold sortedEdges; rw [hgen, mem_allUndirEdges]

theorem sortedEdges_isSortedByRank {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) :
    IsSortedByRank G φ (sortedEdges G φ) := by
  refine ⟨fun e he => (mem_sortedEdges G φ e.1 e.2).mp he, ?_⟩
  have hgen : ∀ l : List (Fin n × Fin n), l.Nodup →
      (∀ e ∈ l, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) →
      List.Pairwise (fun e1 e2 => φ.rank e1.1 e1.2 < φ.rank e2.1 e2.2) (sortEdges φ l) := by
    intro l hnd hval
    induction l with
    | nil => exact List.Pairwise.nil
    | cons e es ih =>
      rcases List.nodup_cons.mp hnd with ⟨hne, hes⟩
      unfold sortEdges
      apply pairwise_insertEdge
      · exact ih hes (fun x hx => hval x (List.mem_cons_of_mem e hx))
      · intro x hx hrk
        have hmem_es : x ∈ es := by
          have hgen_m : ∀ (a : Fin n × Fin n) (ls : List (Fin n × Fin n)), a ∈ sortEdges φ ls ↔ a ∈ ls := by
            intro a ls; induction ls with
            | nil => rfl
            | cons e' es' ih' => unfold sortEdges; rw [mem_insertEdge, ih', List.mem_cons]
          exact (hgen_m x es).mp hx
        have hev := hval e (List.mem_cons_self ..)
        have hxv := hval x (List.mem_cons_of_mem e hmem_es)
        rcases φ.inj e.1 e.2 x.1 x.2 hev.2 hxv.2 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have heq : e = x := Prod.ext h1 h2
          exact hne (heq ▸ hmem_es)
        · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
          omega
  exact hgen (allUndirEdges G) (allUndirEdges_nodup G) (fun e he => (mem_allUndirEdges G e.1 e.2).mp he)

/-! ## Process 1: Graham–Kleitman Always-Swap Runners (`GKState` / `gkRun`) -/

/-- State of the Graham–Kleitman always-swap runner execution on `Fin n`. -/
structure GKState (n : Nat) where
  atVert : Fin n → Fin n
  loc : Fin n → Fin n
  revTrail : Fin n → List (Fin n)

/-- Initial GK state: runner `i` starts at vertex `i` with trail `[i]`. -/
def gkInit (n : Nat) : GKState n where
  atVert := id
  loc := id
  revTrail := fun i => [i]

/-- Process one undirected edge `e = (u, v)`: swap the two runners at `u` and `v`. -/
def gkStep {n : Nat} (st : GKState n) (e : Fin n × Fin n) : GKState n :=
  let u := e.1
  let v := e.2
  let p := st.atVert u
  let q := st.atVert v
  { atVert := upd2 st.atVert u v q p
    loc := upd2 st.loc p q v u
    revTrail := upd2 st.revTrail p q (v :: st.revTrail p) (u :: st.revTrail q) }

/-- Execute Graham–Kleitman runners over an edge list `es`. -/
def gkRun {n : Nat} (es : List (Fin n × Fin n)) : GKState n :=
  es.foldl gkStep (gkInit n)

/-- Structural invariant of `GKState` after processing a sorted prefix `es`. -/
structure GKInv {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G)
    (es : List (Fin n × Fin n)) (st : GKState n) : Prop where
  atVert_loc : ∀ r, st.atVert (st.loc r) = r
  loc_atVert : ∀ v, st.loc (st.atVert v) = v
  head_eq_loc : ∀ r, (st.revTrail r).head? = some (st.loc r)
  isRevTrail : ∀ r, IsRevIncTrail G φ (st.revTrail r)
  rankLt : ∀ R, (∀ e ∈ es, φ.rank e.1 e.2 < R) → ∀ r, RevTrailRankLt φ R (st.revTrail r)
  sum_len : sumFin n (fun r => (st.revTrail r).length - 1) = 2 * es.length

theorem gkInit_inv {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) :
    GKInv G φ [] (gkInit n) where
  atVert_loc _ := rfl
  loc_atVert _ := rfl
  head_eq_loc _ := rfl
  isRevTrail _ := trivial
  rankLt _ _ _ := trivial
  sum_len := by
    simp only [gkInit, List.length_singleton, Nat.sub_self, sumFin_const, Nat.mul_zero, List.length_nil]

theorem gkStep_inv {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {es : List (Fin n × Fin n)} {e : Fin n × Fin n} {st : GKState n}
    (hinv : GKInv G φ es st)
    (hval : e.1.val < e.2.val ∧ G.adj e.1 e.2 = true)
    (hgt : ∀ e' ∈ es, φ.rank e'.1 e'.2 < φ.rank e.1 e.2) :
    GKInv G φ (es ++ [e]) (gkStep st e) := by
  rcases e with ⟨u, v⟩
  dsimp only at hval hgt
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
  have hloc_p : st.loc (st.atVert u) = u := hinv.loc_atVert u
  have hloc_q : st.loc (st.atVert v) = v := hinv.loc_atVert v
  have hpq : st.atVert u ≠ st.atVert v := fun h => huv (by rw [← hloc_p, h, hloc_q])
  have htr_p : ∃ rest, st.revTrail (st.atVert u) = u :: rest := by
    cases h : st.revTrail (st.atVert u) with
    | nil => have := hinv.head_eq_loc (st.atVert u); rw [h] at this; simp at this
    | cons x tl =>
      have := hinv.head_eq_loc (st.atVert u); rw [h, hloc_p] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      exact ⟨tl, by rw [this]⟩
  have htr_q : ∃ rest, st.revTrail (st.atVert v) = v :: rest := by
    cases h : st.revTrail (st.atVert v) with
    | nil => have := hinv.head_eq_loc (st.atVert v); rw [h] at this; simp at this
    | cons x tl =>
      have := hinv.head_eq_loc (st.atVert v); rw [h, hloc_q] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      exact ⟨tl, by rw [this]⟩
  refine {
    atVert_loc := fun r => by
      dsimp only [gkStep]
      by_cases hrp : r = st.atVert u
      · rw [hrp, upd2_eq1, upd2_eq2 _ huv]
      · by_cases hrq : r = st.atVert v
        · rw [hrq, upd2_eq2 _ hpq, upd2_eq1]
        · rw [upd2_ne _ hrp hrq]
          have hne_u : st.loc r ≠ u := fun h => hrp (by rw [← hinv.atVert_loc r, h])
          have hne_v : st.loc r ≠ v := fun h => hrq (by rw [← hinv.atVert_loc r, h])
          rw [upd2_ne _ hne_u hne_v, hinv.atVert_loc r]
    loc_atVert := fun x => by
      dsimp only [gkStep]
      by_cases hxu : x = u
      · rw [hxu, upd2_eq1, upd2_eq2 _ hpq]
      · by_cases hxv : x = v
        · rw [hxv, upd2_eq2 _ huv, upd2_eq1]
        · rw [upd2_ne _ hxu hxv]
          have hne_p : st.atVert x ≠ st.atVert u := fun h => hxu (by rw [← hinv.loc_atVert x, h, hloc_p])
          have hne_q : st.atVert x ≠ st.atVert v := fun h => hxv (by rw [← hinv.loc_atVert x, h, hloc_q])
          rw [upd2_ne _ hne_p hne_q, hinv.loc_atVert x]
    head_eq_loc := fun r => by
      dsimp only [gkStep]
      by_cases hrp : r = st.atVert u
      · rw [hrp, upd2_eq1, upd2_eq1]; rfl
      · by_cases hrq : r = st.atVert v
        · rw [hrq, upd2_eq2 _ hpq, upd2_eq2 _ hpq]; rfl
        · rw [upd2_ne _ hrp hrq, upd2_ne _ hrp hrq]; exact hinv.head_eq_loc r
    isRevTrail := fun r => by
      dsimp only [gkStep]
      by_cases hrp : r = st.atVert u
      · rw [hrp, upd2_eq1]
        rcases htr_p with ⟨rp, hrp_eq⟩
        rw [hrp_eq]
        have htr := hinv.isRevTrail (st.atVert u); rw [hrp_eq] at htr
        have hlt := hinv.rankLt (φ.rank u v) hgt (st.atVert u); rw [hrp_eq] at hlt
        exact isRevIncTrail_cons_of_rankLt htr hlt hval.2
      · by_cases hrq : r = st.atVert v
        · rw [hrq, upd2_eq2 _ hpq]
          rcases htr_q with ⟨rq, hrq_eq⟩
          rw [hrq_eq]
          have htr := hinv.isRevTrail (st.atVert v); rw [hrq_eq] at htr
          have hlt := hinv.rankLt (φ.rank u v) hgt (st.atVert v); rw [hrq_eq] at hlt
          rw [φ.symm u v] at hlt
          exact isRevIncTrail_cons_of_rankLt htr hlt ((G.symm u v) ▸ hval.2)
        · rw [upd2_ne _ hrp hrq]; exact hinv.isRevTrail r
    rankLt := fun R hR r => by
      have hR_pre : ∀ e' ∈ es, φ.rank e'.1 e'.2 < R := fun e' he' =>
        hR e' (List.mem_append_left [(u, v)] he')
      have hR_e : φ.rank u v < R := hR (u, v) (List.mem_append_right es (List.mem_singleton_self _))
      dsimp only [gkStep]
      by_cases hrp : r = st.atVert u
      · rw [hrp, upd2_eq1]
        rcases htr_p with ⟨rp, hrp_eq⟩
        rw [hrp_eq]
        have hlt := hinv.rankLt R hR_pre (st.atVert u); rw [hrp_eq] at hlt
        exact revTrailRankLt_cons hR_e hlt
      · by_cases hrq : r = st.atVert v
        · rw [hrq, upd2_eq2 _ hpq]
          rcases htr_q with ⟨rq, hrq_eq⟩
          rw [hrq_eq]
          have hlt := hinv.rankLt R hR_pre (st.atVert v); rw [hrq_eq] at hlt
          exact revTrailRankLt_cons (by rw [φ.symm]; exact hR_e) hlt
        · rw [upd2_ne _ hrp hrq]; exact hinv.rankLt R hR_pre r
    sum_len := by
      have hdiff : ∀ r : Fin n,
          ((gkStep st (u, v)).revTrail r).length - 1 =
          ((st.revTrail r).length - 1) + (if r = st.atVert u then 1 else 0) + (if r = st.atVert v then 1 else 0) := by
        intro r
        have hpos_p : 1 ≤ (st.revTrail (st.atVert u)).length := by rcases htr_p with ⟨rp, heq⟩; rw [heq]; simp
        have hpos_q : 1 ≤ (st.revTrail (st.atVert v)).length := by rcases htr_q with ⟨rq, heq⟩; rw [heq]; simp
        dsimp only [gkStep]
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1]; simp only [↓reduceIte, hpq, List.length_cons]; omega
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq]; simp only [hpq.symm, ↓reduceIte, List.length_cons]; omega
          · rw [upd2_ne _ hrp hrq]; simp only [hrp, hrq, ↓reduceIte]; omega
      rw [sumFin_congr hdiff, sumFin_add, sumFin_add,
          sumFin_ite_eq n (st.atVert u) (fun _ => 1), sumFin_ite_eq n (st.atVert v) (fun _ => 1),
          hinv.sum_len, List.length_append, List.length_singleton]
      omega
  }

theorem gkRun_inv {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {es : List (Fin n × Fin n)} (hsort : IsSortedByRank G φ es) :
    GKInv G φ es (gkRun es) := by
  have hgen : ∀ (pre suf : List (Fin n × Fin n)) (st : GKState n),
      GKInv G φ pre st →
      IsSortedByRank G φ (pre ++ suf) →
      GKInv G φ (pre ++ suf) (suf.foldl gkStep st) := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro st hinv _; simpa using hinv
    | cons e tl ih =>
      intro st hinv hs
      rw [List.foldl_cons]
      have hassoc : pre ++ (e :: tl) = (pre ++ [e]) ++ tl := by simp [List.append_assoc]
      rw [hassoc] at hs ⊢
      have hval : e.1.val < e.2.val ∧ G.adj e.1 e.2 = true := hs.1 e (by simp)
      have hgt : ∀ e' ∈ pre, φ.rank e'.1 e'.2 < φ.rank e.1 e.2 := by
        have hp := hs.2
        rw [← hassoc, List.pairwise_append] at hp
        intro e' he'
        exact hp.2.2 e' he' e (List.mem_cons_self ..)
      exact ih (pre ++ [e]) (gkStep st e) (gkStep_inv hinv hval hgt) hs
  have := hgen [] es (gkInit n) (gkInit_inv G φ) (by simpa using hsort)
  simpa [gkRun] using this

/-- Monotonicity of `revTrail`: after running `suf` from `st`, every runner's `revTrail` ends with
`st.revTrail r` (`∃ extra, final.revTrail r = extra ++ st.revTrail r`). -/
theorem gkRun_foldl_suffix {n : Nat} (suf : List (Fin n × Fin n)) (st : GKState n) (r : Fin n) :
    ∃ extra : List (Fin n), (suf.foldl gkStep st).revTrail r = extra ++ st.revTrail r := by
  induction suf generalizing st with
  | nil => exact ⟨[], rfl⟩
  | cons e tl ih =>
    rw [List.foldl_cons]
    rcases ih (gkStep st e) with ⟨ex, hex⟩
    have hstep : (gkStep st e).revTrail r =
        upd2 st.revTrail (st.atVert e.1) (st.atVert e.2)
          (e.2 :: st.revTrail (st.atVert e.1)) (e.1 :: st.revTrail (st.atVert e.2)) r := rfl
    rw [hstep] at hex
    by_cases hrp : r = st.atVert e.1
    · rw [hrp, upd2_eq1] at hex
      exact ⟨ex ++ [e.2], by rw [hrp, hex, List.append_assoc]; rfl⟩
    · by_cases hrq : r = st.atVert e.2
      · have hne : st.atVert e.1 ≠ st.atVert e.2 := fun h => hrp (hrq.trans h.symm)
        rw [hrq, upd2_eq2 _ hne] at hex
        exact ⟨ex ++ [e.1], by rw [hrq, hex, List.append_assoc]; rfl⟩
      · rw [upd2_ne _ hrp hrq] at hex
        exact ⟨ex, hex⟩

/-! ## Process 2: De Silva–Molla–Pfender–Retter–Tait Swap-Unless-Blocked Pedestrians (`PedState` / `pedRun`) -/

/-- State of De Silva–Molla–Pfender–Retter–Tait swap-unless-blocked pedestrians on `Fin n`. -/
structure PedState (n : Nat) where
  atVert : Fin n → Fin n
  loc : Fin n → Fin n
  visited : Fin n → Fin n → Bool
  revPath : Fin n → List (Fin n)
  swapped : Nat
  singleBlk : Nat
  doubleBlk : Nat
  blkEdges : Fin n → List (Fin n × Fin n)
  usedEdges : Fin n → List (Fin n × Fin n)

/-- Initial pedestrian state: pedestrian `i` starts at vertex `i` with `visited i = {i}`. -/
def pedInit (n : Nat) : PedState n where
  atVert := id
  loc := id
  visited := fun i x => i == x
  revPath := fun i => [i]
  swapped := 0
  singleBlk := 0
  doubleBlk := 0
  blkEdges := fun _ => []
  usedEdges := fun _ => []

/-- One De Silva pedestrian step across undirected edge `e = (u, v)`. -/
def pedStep {n : Nat} (st : PedState n) (e : Fin n × Fin n) : PedState n :=
  let u := e.1
  let v := e.2
  let p := st.atVert u
  let q := st.atVert v
  let bp := st.visited p v
  let bq := st.visited q u
  if !bp && !bq then
    { atVert := upd2 st.atVert u v q p
      loc := upd2 st.loc p q v u
      visited := upd2 st.visited p q (upd1 (st.visited p) v true) (upd1 (st.visited q) u true)
      revPath := upd2 st.revPath p q (v :: st.revPath p) (u :: st.revPath q)
      swapped := st.swapped + 1
      singleBlk := st.singleBlk
      doubleBlk := st.doubleBlk
      blkEdges := st.blkEdges
      usedEdges := upd2 st.usedEdges p q (e :: st.usedEdges p) (e :: st.usedEdges q) }
  else if bp && bq then
    { st with
      doubleBlk := st.doubleBlk + 1
      blkEdges := upd2 st.blkEdges p q (e :: st.blkEdges p) (e :: st.blkEdges q)
      usedEdges := upd2 st.usedEdges p q (e :: st.usedEdges p) (e :: st.usedEdges q) }
  else if bp then
    { st with
      singleBlk := st.singleBlk + 1
      blkEdges := upd1 st.blkEdges p (e :: st.blkEdges p)
      usedEdges := upd1 st.usedEdges p (e :: st.usedEdges p) }
  else
    { st with
      singleBlk := st.singleBlk + 1
      blkEdges := upd1 st.blkEdges q (e :: st.blkEdges q)
      usedEdges := upd1 st.usedEdges q (e :: st.usedEdges q) }

/-- Execute De Silva pedestrians over an edge list `es`. -/
def pedRun {n : Nat} (es : List (Fin n × Fin n)) : PedState n :=
  es.foldl pedStep (pedInit n)

/-- Structural invariant of `PedState` after processing a sorted prefix `es`. -/
structure PedInv {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G)
    (es : List (Fin n × Fin n)) (st : PedState n) : Prop where
  atVert_loc : ∀ r, st.atVert (st.loc r) = r
  loc_atVert : ∀ v, st.loc (st.atVert v) = v
  head_eq_loc : ∀ r, (st.revPath r).head? = some (st.loc r)
  visited_iff : ∀ r x, st.visited r x = true ↔ x ∈ st.revPath r
  isRevTrail : ∀ r, IsRevIncTrail G φ (st.revPath r)
  nodup_path : ∀ r, (st.revPath r).Nodup
  rankLt : ∀ R, (∀ e ∈ es, φ.rank e.1 e.2 < R) → ∀ r, RevTrailRankLt φ R (st.revPath r)
  edge_partition : st.swapped + st.singleBlk + st.doubleBlk = es.length
  sum_path : sumFin n (fun r => (st.revPath r).length - 1) = 2 * st.swapped
  sum_blk : sumFin n (fun r => (st.blkEdges r).length) = st.singleBlk + 2 * st.doubleBlk
  used_len : ∀ r, (st.usedEdges r).length = ((st.revPath r).length - 1) + (st.blkEdges r).length
  used_nodup : ∀ r, (st.usedEdges r).Nodup
  used_in_es : ∀ r, ∀ e ∈ st.usedEdges r, e ∈ es
  used_induced : ∀ r, ∀ e ∈ st.usedEdges r,
    e.1.val < e.2.val ∧ G.adj e.1 e.2 = true ∧ st.visited r e.1 = true ∧ st.visited r e.2 = true

theorem pedInit_inv {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) :
    PedInv G φ [] (pedInit n) where
  atVert_loc _ := rfl
  loc_atVert _ := rfl
  head_eq_loc _ := rfl
  visited_iff r x := by
    dsimp only [pedInit]
    rw [beq_iff_eq, List.mem_singleton]
    exact ⟨Eq.symm, Eq.symm⟩
  isRevTrail _ := trivial
  nodup_path i := nodup_one i
  rankLt _ _ _ := trivial
  edge_partition := rfl
  sum_path := by simp only [pedInit, List.length_singleton, Nat.sub_self, sumFin_const, Nat.mul_zero]
  sum_blk := by simp only [pedInit, List.length_nil, sumFin_const, Nat.mul_zero]
  used_len _ := rfl
  used_nodup _ := List.nodup_nil
  used_in_es _ _ h := by simp [pedInit] at h
  used_induced _ _ h := by simp [pedInit] at h

theorem pedStep_inv {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {es : List (Fin n × Fin n)} {e : Fin n × Fin n} {st : PedState n}
    (hinv : PedInv G φ es st)
    (hval : e.1.val < e.2.val ∧ G.adj e.1 e.2 = true)
    (hgt : ∀ e' ∈ es, φ.rank e'.1 e'.2 < φ.rank e.1 e.2) :
    PedInv G φ (es ++ [e]) (pedStep st e) := by
  rcases e with ⟨u, v⟩
  dsimp only at hval hgt
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
  have hloc_p : st.loc (st.atVert u) = u := hinv.loc_atVert u
  have hloc_q : st.loc (st.atVert v) = v := hinv.loc_atVert v
  have hpq : st.atVert u ≠ st.atVert v := fun h => huv (by rw [← hloc_p, h, hloc_q])
  have hnot_in_es : (u, v) ∉ es := fun h => Nat.lt_irrefl _ (hgt (u, v) h)
  have hnot_used : ∀ r, (u, v) ∉ st.usedEdges r := fun r h => hnot_in_es (hinv.used_in_es r (u, v) h)
  have htr_p : ∃ rest, st.revPath (st.atVert u) = u :: rest := by
    cases h : st.revPath (st.atVert u) with
    | nil => have := hinv.head_eq_loc (st.atVert u); rw [h] at this; simp at this
    | cons x tl =>
      have := hinv.head_eq_loc (st.atVert u); rw [h, hloc_p] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      exact ⟨tl, by rw [this]⟩
  have htr_q : ∃ rest, st.revPath (st.atVert v) = v :: rest := by
    cases h : st.revPath (st.atVert v) with
    | nil => have := hinv.head_eq_loc (st.atVert v); rw [h] at this; simp at this
    | cons x tl =>
      have := hinv.head_eq_loc (st.atVert v); rw [h, hloc_q] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      exact ⟨tl, by rw [this]⟩
  have hvis_pu : st.visited (st.atVert u) u = true := by
    rw [hinv.visited_iff]; rcases htr_p with ⟨rp, hrp⟩; rw [hrp]; exact List.mem_cons_self ..
  have hvis_qv : st.visited (st.atVert v) v = true := by
    rw [hinv.visited_iff]; rcases htr_q with ⟨rq, hrq⟩; rw [hrq]; exact List.mem_cons_self ..
  unfold pedStep
  dsimp only
  cases hbp : st.visited (st.atVert u) v <;> cases hbq : st.visited (st.atVert v) u
  · -- Case 1: BOTH unvisited -> SWAP!
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    have hv_not_p : v ∉ st.revPath (st.atVert u) := fun hm => by
      have := (hinv.visited_iff (st.atVert u) v).mpr hm; rw [hbp] at this; exact Bool.false_ne_true this
    have hu_not_q : u ∉ st.revPath (st.atVert v) := fun hm => by
      have := (hinv.visited_iff (st.atVert v) u).mpr hm; rw [hbq] at this; exact Bool.false_ne_true this
    refine {
      atVert_loc := fun r => by
        dsimp only
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1, upd2_eq2 _ huv]
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq, upd2_eq1]
          · rw [upd2_ne _ hrp hrq]
            have hne_u : st.loc r ≠ u := fun h => hrp (by rw [← hinv.atVert_loc r, h])
            have hne_v : st.loc r ≠ v := fun h => hrq (by rw [← hinv.atVert_loc r, h])
            rw [upd2_ne _ hne_u hne_v, hinv.atVert_loc r]
      loc_atVert := fun x => by
        dsimp only
        by_cases hxu : x = u
        · rw [hxu, upd2_eq1, upd2_eq2 _ hpq]
        · by_cases hxv : x = v
          · rw [hxv, upd2_eq2 _ huv, upd2_eq1]
          · rw [upd2_ne _ hxu hxv]
            have hne_p : st.atVert x ≠ st.atVert u := fun h => hxu (by rw [← hinv.loc_atVert x, h, hloc_p])
            have hne_q : st.atVert x ≠ st.atVert v := fun h => hxv (by rw [← hinv.loc_atVert x, h, hloc_q])
            rw [upd2_ne _ hne_p hne_q, hinv.loc_atVert x]
      head_eq_loc := fun r => by
        dsimp only
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1, upd2_eq1]; rfl
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq, upd2_eq2 _ hpq]; rfl
          · rw [upd2_ne _ hrp hrq, upd2_ne _ hrp hrq]; exact hinv.head_eq_loc r
      visited_iff := fun r x => by
        dsimp only
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1, upd2_eq1, List.mem_cons]
          by_cases hxv : x = v
          · rw [hxv, upd1_eq]; simp
          · rw [upd1_ne _ hxv, hinv.visited_iff]; simp [hxv]
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq, upd2_eq2 _ hpq, List.mem_cons]
            by_cases hxu : x = u
            · rw [hxu, upd1_eq]; simp
            · rw [upd1_ne _ hxu, hinv.visited_iff]; simp [hxu]
          · rw [upd2_ne _ hrp hrq, upd2_ne _ hrp hrq]; exact hinv.visited_iff r x
      isRevTrail := fun r => by
        dsimp only
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1]
          rcases htr_p with ⟨rp, hrp_eq⟩; rw [hrp_eq]
          have htr := hinv.isRevTrail (st.atVert u); rw [hrp_eq] at htr
          have hlt := hinv.rankLt (φ.rank u v) hgt (st.atVert u); rw [hrp_eq] at hlt
          exact isRevIncTrail_cons_of_rankLt htr hlt hval.2
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq]
            rcases htr_q with ⟨rq, hrq_eq⟩; rw [hrq_eq]
            have htr := hinv.isRevTrail (st.atVert v); rw [hrq_eq] at htr
            have hlt := hinv.rankLt (φ.rank u v) hgt (st.atVert v); rw [hrq_eq] at hlt
            rw [φ.symm u v] at hlt
            exact isRevIncTrail_cons_of_rankLt htr hlt ((G.symm u v) ▸ hval.2)
          · rw [upd2_ne _ hrp hrq]; exact hinv.isRevTrail r
      nodup_path := fun r => by
        dsimp only
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1]; exact List.nodup_cons.mpr ⟨hv_not_p, hinv.nodup_path _⟩
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq]; exact List.nodup_cons.mpr ⟨hu_not_q, hinv.nodup_path _⟩
          · rw [upd2_ne _ hrp hrq]; exact hinv.nodup_path r
      rankLt := fun R hR r => by
        dsimp only
        have hR_pre : ∀ e' ∈ es, φ.rank e'.1 e'.2 < R := fun e' he' => hR e' (List.mem_append_left [(u, v)] he')
        have hR_e : φ.rank u v < R := hR (u, v) (List.mem_append_right es (List.mem_singleton_self _))
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1]
          rcases htr_p with ⟨rp, hrp_eq⟩; rw [hrp_eq]
          have hlt := hinv.rankLt R hR_pre (st.atVert u); rw [hrp_eq] at hlt
          exact revTrailRankLt_cons hR_e hlt
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq]
            rcases htr_q with ⟨rq, hrq_eq⟩; rw [hrq_eq]
            have hlt := hinv.rankLt R hR_pre (st.atVert v); rw [hrq_eq] at hlt
            exact revTrailRankLt_cons (by rw [φ.symm]; exact hR_e) hlt
          · rw [upd2_ne _ hrp hrq]; exact hinv.rankLt R hR_pre r
      edge_partition := by
        dsimp only; rw [List.length_append, List.length_singleton]; have := hinv.edge_partition; omega
      sum_path := by
        have hdiff : ∀ r : Fin n,
            (upd2 st.revPath (st.atVert u) (st.atVert v)
              (v :: st.revPath (st.atVert u)) (u :: st.revPath (st.atVert v)) r).length - 1 =
            ((st.revPath r).length - 1) + (if r = st.atVert u then 1 else 0) + (if r = st.atVert v then 1 else 0) := by
          intro r
          have hpos_p : 1 ≤ (st.revPath (st.atVert u)).length := by rcases htr_p with ⟨rp, heq⟩; rw [heq]; simp
          have hpos_q : 1 ≤ (st.revPath (st.atVert v)).length := by rcases htr_q with ⟨rq, heq⟩; rw [heq]; simp
          by_cases hrp : r = st.atVert u
          · rw [hrp, upd2_eq1]; simp only [↓reduceIte, hpq, List.length_cons]; omega
          · by_cases hrq : r = st.atVert v
            · rw [hrq, upd2_eq2 _ hpq]; simp only [hpq.symm, ↓reduceIte, List.length_cons]; omega
            · rw [upd2_ne _ hrp hrq]; simp only [hrp, hrq, ↓reduceIte]; omega
        dsimp only
        rw [sumFin_congr hdiff, sumFin_add, sumFin_add,
            sumFin_ite_eq n (st.atVert u) (fun _ => 1), sumFin_ite_eq n (st.atVert v) (fun _ => 1),
            hinv.sum_path]
        omega
      sum_blk := hinv.sum_blk
      used_len := fun r => by
        dsimp only
        have hpos_p : 1 ≤ (st.revPath (st.atVert u)).length := by rcases htr_p with ⟨rp, heq⟩; rw [heq]; simp
        have hpos_q : 1 ≤ (st.revPath (st.atVert v)).length := by rcases htr_q with ⟨rq, heq⟩; rw [heq]; simp
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1, upd2_eq1]; simp only [List.length_cons]; have := hinv.used_len (st.atVert u); omega
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq, upd2_eq2 _ hpq]; simp only [List.length_cons]; have := hinv.used_len (st.atVert v); omega
          · rw [upd2_ne _ hrp hrq, upd2_ne _ hrp hrq]; exact hinv.used_len r
      used_nodup := fun r => by
        dsimp only
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1]; exact List.nodup_cons.mpr ⟨hnot_used _, hinv.used_nodup _⟩
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq]; exact List.nodup_cons.mpr ⟨hnot_used _, hinv.used_nodup _⟩
          · rw [upd2_ne _ hrp hrq]; exact hinv.used_nodup r
      used_in_es := fun r e' he' => by
        dsimp only at he'
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1, List.mem_cons] at he'
          rcases he' with rfl | h'
          · exact List.mem_append_right es (List.mem_singleton_self _)
          · exact List.mem_append_left [(u, v)] (hinv.used_in_es _ e' h')
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq, List.mem_cons] at he'
            rcases he' with rfl | h'
            · exact List.mem_append_right es (List.mem_singleton_self _)
            · exact List.mem_append_left [(u, v)] (hinv.used_in_es _ e' h')
          · rw [upd2_ne _ hrp hrq] at he'
            exact List.mem_append_left [(u, v)] (hinv.used_in_es r e' he')
      used_induced := fun r e' he' => by
        dsimp only at he' ⊢
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1] at he' ⊢
          rw [List.mem_cons] at he'
          rcases he' with rfl | h'
          · exact ⟨hval.1, hval.2, by rw [upd1_ne _ huv]; exact hvis_pu, upd1_eq _ _ _⟩
          · rcases hinv.used_induced _ e' h' with ⟨a, b, c, d⟩
            refine ⟨a, b, ?_, ?_⟩
            · by_cases h1 : e'.1 = v
              · rw [h1, upd1_eq]
              · rw [upd1_ne _ h1]; exact c
            · by_cases h2 : e'.2 = v
              · rw [h2, upd1_eq]
              · rw [upd1_ne _ h2]; exact d
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq] at he' ⊢
            rw [List.mem_cons] at he'
            rcases he' with rfl | h'
            · exact ⟨hval.1, hval.2, upd1_eq _ _ _, by rw [upd1_ne _ huv.symm]; exact hvis_qv⟩
            · rcases hinv.used_induced _ e' h' with ⟨a, b, c, d⟩
              refine ⟨a, b, ?_, ?_⟩
              · by_cases h1 : e'.1 = u
                · rw [h1, upd1_eq]
                · rw [upd1_ne _ h1]; exact c
              · by_cases h2 : e'.2 = u
                · rw [h2, upd1_eq]
                · rw [upd1_ne _ h2]; exact d
          · rw [upd2_ne _ hrp hrq] at he' ⊢
            exact hinv.used_induced r e' he'
    }
  · -- Case 2: p NOT blocked, q BLOCKED -> singleBlk!
    simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine {
      atVert_loc := hinv.atVert_loc
      loc_atVert := hinv.loc_atVert
      head_eq_loc := hinv.head_eq_loc
      visited_iff := hinv.visited_iff
      isRevTrail := hinv.isRevTrail
      nodup_path := hinv.nodup_path
      rankLt := fun R hR r => hinv.rankLt R (fun e' he' => hR e' (List.mem_append_left [(u, v)] he')) r
      edge_partition := by dsimp only; rw [List.length_append, List.length_singleton]; have := hinv.edge_partition; omega
      sum_path := hinv.sum_path
      sum_blk := by
        dsimp only
        have hdiff : ∀ r : Fin n,
            (upd1 st.blkEdges (st.atVert v) ((u, v) :: st.blkEdges (st.atVert v)) r).length =
            (st.blkEdges r).length + (if r = st.atVert v then 1 else 0) := fun r => by
          by_cases hrq : r = st.atVert v
          · rw [hrq, upd1_eq]; simp
          · rw [upd1_ne _ hrq]; simp [hrq]
        rw [sumFin_congr hdiff, sumFin_add, sumFin_ite_eq n (st.atVert v) (fun _ => 1), hinv.sum_blk]; omega
      used_len := fun r => by
        dsimp only
        by_cases hrq : r = st.atVert v
        · rw [hrq, upd1_eq, upd1_eq]; simp only [List.length_cons]; have := hinv.used_len (st.atVert v); omega
        · rw [upd1_ne _ hrq, upd1_ne _ hrq]; exact hinv.used_len r
      used_nodup := fun r => by
        dsimp only
        by_cases hrq : r = st.atVert v
        · rw [hrq, upd1_eq]; exact List.nodup_cons.mpr ⟨hnot_used _, hinv.used_nodup _⟩
        · rw [upd1_ne _ hrq]; exact hinv.used_nodup r
      used_in_es := fun r e' he' => by
        dsimp only at he'
        by_cases hrq : r = st.atVert v
        · rw [hrq, upd1_eq, List.mem_cons] at he'
          rcases he' with rfl | h'
          · exact List.mem_append_right es (List.mem_singleton_self _)
          · exact List.mem_append_left [(u, v)] (hinv.used_in_es _ e' h')
        · rw [upd1_ne _ hrq] at he'
          exact List.mem_append_left [(u, v)] (hinv.used_in_es r e' he')
      used_induced := fun r e' he' => by
        dsimp only at he' ⊢
        by_cases hrq : r = st.atVert v
        · rw [hrq, upd1_eq, List.mem_cons] at he'
          rw [hrq]
          rcases he' with rfl | h'
          · exact ⟨hval.1, hval.2, hbq, hvis_qv⟩
          · exact hinv.used_induced _ e' h'
        · rw [upd1_ne _ hrq] at he'
          exact hinv.used_induced r e' he'
    }
  · -- Case 3: p BLOCKED, q NOT blocked -> singleBlk!
    simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine {
      atVert_loc := hinv.atVert_loc
      loc_atVert := hinv.loc_atVert
      head_eq_loc := hinv.head_eq_loc
      visited_iff := hinv.visited_iff
      isRevTrail := hinv.isRevTrail
      nodup_path := hinv.nodup_path
      rankLt := fun R hR r => hinv.rankLt R (fun e' he' => hR e' (List.mem_append_left [(u, v)] he')) r
      edge_partition := by dsimp only; rw [List.length_append, List.length_singleton]; have := hinv.edge_partition; omega
      sum_path := hinv.sum_path
      sum_blk := by
        dsimp only
        have hdiff : ∀ r : Fin n,
            (upd1 st.blkEdges (st.atVert u) ((u, v) :: st.blkEdges (st.atVert u)) r).length =
            (st.blkEdges r).length + (if r = st.atVert u then 1 else 0) := fun r => by
          by_cases hrp : r = st.atVert u
          · rw [hrp, upd1_eq]; simp
          · rw [upd1_ne _ hrp]; simp [hrp]
        rw [sumFin_congr hdiff, sumFin_add, sumFin_ite_eq n (st.atVert u) (fun _ => 1), hinv.sum_blk]; omega
      used_len := fun r => by
        dsimp only
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd1_eq, upd1_eq]; simp only [List.length_cons]; have := hinv.used_len (st.atVert u); omega
        · rw [upd1_ne _ hrp, upd1_ne _ hrp]; exact hinv.used_len r
      used_nodup := fun r => by
        dsimp only
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd1_eq]; exact List.nodup_cons.mpr ⟨hnot_used _, hinv.used_nodup _⟩
        · rw [upd1_ne _ hrp]; exact hinv.used_nodup r
      used_in_es := fun r e' he' => by
        dsimp only at he'
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd1_eq, List.mem_cons] at he'
          rcases he' with rfl | h'
          · exact List.mem_append_right es (List.mem_singleton_self _)
          · exact List.mem_append_left [(u, v)] (hinv.used_in_es _ e' h')
        · rw [upd1_ne _ hrp] at he'
          exact List.mem_append_left [(u, v)] (hinv.used_in_es r e' he')
      used_induced := fun r e' he' => by
        dsimp only at he' ⊢
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd1_eq, List.mem_cons] at he'
          rw [hrp]
          rcases he' with rfl | h'
          · exact ⟨hval.1, hval.2, hvis_pu, hbp⟩
          · exact hinv.used_induced _ e' h'
        · rw [upd1_ne _ hrp] at he'
          exact hinv.used_induced r e' he'
    }
  · -- Case 4: BOTH blocked -> doubleBlk!
    simp only [Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    refine {
      atVert_loc := hinv.atVert_loc
      loc_atVert := hinv.loc_atVert
      head_eq_loc := hinv.head_eq_loc
      visited_iff := hinv.visited_iff
      isRevTrail := hinv.isRevTrail
      nodup_path := hinv.nodup_path
      rankLt := fun R hR r => hinv.rankLt R (fun e' he' => hR e' (List.mem_append_left [(u, v)] he')) r
      edge_partition := by dsimp only; rw [List.length_append, List.length_singleton]; have := hinv.edge_partition; omega
      sum_path := hinv.sum_path
      sum_blk := by
        dsimp only
        have hdiff : ∀ r : Fin n,
            (upd2 st.blkEdges (st.atVert u) (st.atVert v)
              ((u, v) :: st.blkEdges (st.atVert u)) ((u, v) :: st.blkEdges (st.atVert v)) r).length =
            (st.blkEdges r).length + (if r = st.atVert u then 1 else 0) + (if r = st.atVert v then 1 else 0) := fun r => by
          by_cases hrp : r = st.atVert u
          · rw [hrp, upd2_eq1]; simp [hpq]
          · by_cases hrq : r = st.atVert v
            · rw [hrq, upd2_eq2 _ hpq]; simp [hpq.symm]
            · rw [upd2_ne _ hrp hrq]; simp [hrp, hrq]
        rw [sumFin_congr hdiff, sumFin_add, sumFin_add,
            sumFin_ite_eq n (st.atVert u) (fun _ => 1), sumFin_ite_eq n (st.atVert v) (fun _ => 1),
            hinv.sum_blk]; omega
      used_len := fun r => by
        dsimp only
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1, upd2_eq1]; simp only [List.length_cons]; have := hinv.used_len (st.atVert u); omega
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq, upd2_eq2 _ hpq]; simp only [List.length_cons]; have := hinv.used_len (st.atVert v); omega
          · rw [upd2_ne _ hrp hrq, upd2_ne _ hrp hrq]; exact hinv.used_len r
      used_nodup := fun r => by
        dsimp only
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1]; exact List.nodup_cons.mpr ⟨hnot_used _, hinv.used_nodup _⟩
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq]; exact List.nodup_cons.mpr ⟨hnot_used _, hinv.used_nodup _⟩
          · rw [upd2_ne _ hrp hrq]; exact hinv.used_nodup r
      used_in_es := fun r e' he' => by
        dsimp only at he'
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1, List.mem_cons] at he'
          rcases he' with rfl | h'
          · exact List.mem_append_right es (List.mem_singleton_self _)
          · exact List.mem_append_left [(u, v)] (hinv.used_in_es _ e' h')
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq, List.mem_cons] at he'
            rcases he' with rfl | h'
            · exact List.mem_append_right es (List.mem_singleton_self _)
            · exact List.mem_append_left [(u, v)] (hinv.used_in_es _ e' h')
          · rw [upd2_ne _ hrp hrq] at he'
            exact List.mem_append_left [(u, v)] (hinv.used_in_es r e' he')
      used_induced := fun r e' he' => by
        dsimp only at he' ⊢
        by_cases hrp : r = st.atVert u
        · rw [hrp, upd2_eq1, List.mem_cons] at he'
          rw [hrp]
          rcases he' with rfl | h'
          · exact ⟨hval.1, hval.2, hvis_pu, hbp⟩
          · exact hinv.used_induced _ e' h'
        · by_cases hrq : r = st.atVert v
          · rw [hrq, upd2_eq2 _ hpq, List.mem_cons] at he'
            rw [hrq]
            rcases he' with rfl | h'
            · exact ⟨hval.1, hval.2, hbq, hvis_qv⟩
            · exact hinv.used_induced _ e' h'
          · rw [upd2_ne _ hrp hrq] at he'
            exact hinv.used_induced r e' he'
    }

theorem pedRun_inv {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {es : List (Fin n × Fin n)} (hsort : IsSortedByRank G φ es) :
    PedInv G φ es (pedRun es) := by
  have hgen : ∀ (pre suf : List (Fin n × Fin n)) (st : PedState n),
      PedInv G φ pre st →
      IsSortedByRank G φ (pre ++ suf) →
      PedInv G φ (pre ++ suf) (suf.foldl pedStep st) := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro st hinv _; simpa using hinv
    | cons e tl ih =>
      intro st hinv hs
      rw [List.foldl_cons]
      have hassoc : pre ++ (e :: tl) = (pre ++ [e]) ++ tl := by simp [List.append_assoc]
      rw [hassoc] at hs ⊢
      have hval : e.1.val < e.2.val ∧ G.adj e.1 e.2 = true := hs.1 e (by simp)
      have hgt : ∀ e' ∈ pre, φ.rank e'.1 e'.2 < φ.rank e.1 e.2 := by
        have hp := hs.2
        rw [← hassoc, List.pairwise_append] at hp
        intro e' he'
        exact hp.2.2 e' he' e (List.mem_cons_self ..)
      exact ih (pre ++ [e]) (pedStep st e) (pedStep_inv hinv hval hgt) hs
  have := hgen [] es (pedInit n) (pedInit_inv G φ) (by simpa using hsort)
  simpa [pedRun] using this

theorem pedStep_doubleBlk_mono {n : Nat} (st : PedState n) (e : Fin n × Fin n) :
    st.doubleBlk ≤ (pedStep st e).doubleBlk := by
  unfold pedStep; dsimp only
  cases st.visited (st.atVert e.1) e.2 <;> cases st.visited (st.atVert e.2) e.1 <;> simp <;> omega

theorem pedRun_foldl_doubleBlk_mono {n : Nat} (suf : List (Fin n × Fin n)) (st : PedState n) :
    st.doubleBlk ≤ (suf.foldl pedStep st).doubleBlk := by
  induction suf generalizing st with
  | nil => exact Nat.le_refl _
  | cons e tl ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (pedStep_doubleBlk_mono st e) (ih (pedStep st e))

theorem countFin_visited_eq_revPath_length {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {es : List (Fin n × Fin n)} {st : PedState n} (hinv : PedInv G φ es st) (r : Fin n) :
    countFin n (st.visited r) = (st.revPath r).length := by
  rw [countFin_eq_filter_length]
  have h1 : ((finList n).filter (st.visited r)).length ≤ (st.revPath r).length := by
    apply length_le_of_nodup_subset ((finList_nodup n).filter _)
    intro x hx
    rw [List.mem_filter] at hx
    exact (hinv.visited_iff r x).mp hx.2
  have h2 : (st.revPath r).length ≤ ((finList n).filter (st.visited r)).length := by
    apply length_le_of_nodup_subset (hinv.nodup_path r)
    intro x hx
    rw [List.mem_filter]
    exact ⟨mem_finList x, (hinv.visited_iff r x).mpr hx⟩
  omega

private theorem nodup_reverse_of_nodup {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rcases List.nodup_cons.mp h with ⟨hna, htl⟩
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih htl, nodup_one a, fun x hx y hy heq => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst heq
    exact hna (List.mem_reverse.mp hx)

/-- **Enhanced De Silva–Molla–Pfender–Retter–Tait Pedestrian Inequality (`pedestrian_double_blocked_ineq`):**
For EVERY finite simple graph `G` and EVERY edge-ordering `φ`, with `st := pedRun (sortedEdges G φ)`:
  `2 * G.edgeCount + 2 * st.doubleBlk ≤ ∑_i (2 * G.inducedEdges (st.visited i) - (|st.visited i| - 1))`! -/
theorem pedestrian_double_blocked_ineq {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) :
    let st := pedRun (sortedEdges G φ)
    2 * G.edgeCount + 2 * st.doubleBlk ≤
    sumFin n (fun i => 2 * G.inducedEdges (st.visited i) - (countFin n (st.visited i) - 1)) := by
  intro st
  have hinv : PedInv G φ (sortedEdges G φ) st := pedRun_inv (sortedEdges_isSortedByRank G φ)
  have hpart : st.swapped + st.singleBlk + st.doubleBlk = G.edgeCount := by
    rw [← sortedEdges_length G φ]; exact hinv.edge_partition
  have hpoint : ∀ i : Fin n,
      (countFin n (st.visited i) - 1) + 2 * (st.blkEdges i).length ≤
      2 * G.inducedEdges (st.visited i) - (countFin n (st.visited i) - 1) := by
    intro i
    have hind : (st.usedEdges i).length ≤ G.inducedEdges (st.visited i) :=
      length_le_inducedEdges_of_nodup G (st.visited i) (hinv.used_nodup i) (hinv.used_induced i)
    have hcnt : countFin n (st.visited i) = (st.revPath i).length :=
      countFin_visited_eq_revPath_length hinv i
    have hlen : (st.usedEdges i).length = ((st.revPath i).length - 1) + (st.blkEdges i).length :=
      hinv.used_len i
    rw [hcnt]; omega
  have hsum_le := sumFin_le hpoint
  rw [sumFin_add, sumFin_mul_left] at hsum_le
  have hsp : sumFin n (fun i => countFin n (st.visited i) - 1) = 2 * st.swapped := by
    rw [sumFin_congr (fun i => by rw [countFin_visited_eq_revPath_length hinv i])]
    exact hinv.sum_path
  have hsb : sumFin n (fun i => (st.blkEdges i).length) = st.singleBlk + 2 * st.doubleBlk :=
    hinv.sum_blk
  rw [hsp, hsb] at hsum_le
  omega

/-- Every pedestrian's visited count is `1 ≤ |U_i| ≤ k` whenever `(G, φ)` has no `k`-edge increasing simple path. -/
theorem pedRun_visited_bounds_of_no_incPath {n k : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    (hno : ¬ HasIncPath G φ k) (i : Fin n) :
    let st := pedRun (sortedEdges G φ)
    1 ≤ countFin n (st.visited i) ∧ countFin n (st.visited i) ≤ k := by
  intro st
  have hinv : PedInv G φ (sortedEdges G φ) st := pedRun_inv (sortedEdges_isSortedByRank G φ)
  have hcnt := countFin_visited_eq_revPath_length hinv i
  have hpos : 1 ≤ (st.revPath i).length := by
    cases h : st.revPath i with
    | nil => have := hinv.head_eq_loc i; rw [h] at this; simp at this
    | cons _ _ => simp
  refine ⟨by rw [hcnt]; exact hpos, ?_⟩
  by_cases hle : (st.revPath i).length ≤ k
  · rw [hcnt]; exact hle
  · exfalso
    have hge : k + 1 ≤ (st.revPath i).length := by omega
    have htr : IsIncTrail G φ (st.revPath i).reverse :=
      isIncTrail_reverse_of_isRevIncTrail (hinv.isRevTrail i)
    have hnd : (st.revPath i).reverse.Nodup := nodup_reverse_of_nodup (hinv.nodup_path i)
    have hpath : HasIncPath G φ ((st.revPath i).length - 1) := by
      refine ⟨(st.revPath i).reverse, ⟨htr, hnd⟩, ?_⟩
      rw [List.length_reverse]; omega
    exact hno (hasIncPath_mono (by omega) hpath)

/-! ## Exact Coupling Between GK Runners and De Silva Pedestrians Before First Repeat -/

/-- If NO GK runner repeats a vertex during `pre` (`∀ r, ((gkRun pre).revTrail r).Nodup`), then
`pedRun pre` agrees identically with `gkRun pre` on `atVert`, `loc`, and `revPath = revTrail`. -/
theorem pedRun_eq_gkRun_of_nodup {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {pre : List (Fin n × Fin n)} (hsort : IsSortedByRank G φ pre)
    (hnd : ∀ r : Fin n, ((gkRun pre).revTrail r).Nodup) :
    (pedRun pre).atVert = (gkRun pre).atVert ∧
    (pedRun pre).loc = (gkRun pre).loc ∧
    (pedRun pre).revPath = (gkRun pre).revTrail := by
  have hgen : ∀ (p s : List (Fin n × Fin n)),
      IsSortedByRank G φ (p ++ s) →
      (∀ r, ((s.foldl gkStep (gkRun p)).revTrail r).Nodup) →
      ((pedRun p).atVert = (gkRun p).atVert ∧
       (pedRun p).loc = (gkRun p).loc ∧
       (pedRun p).revPath = (gkRun p).revTrail) →
      ((s.foldl pedStep (pedRun p)).atVert = (s.foldl gkStep (gkRun p)).atVert ∧
       (s.foldl pedStep (pedRun p)).loc = (s.foldl gkStep (gkRun p)).loc ∧
       (s.foldl pedStep (pedRun p)).revPath = (s.foldl gkStep (gkRun p)).revTrail) := by
    intro p s
    induction s generalizing p with
    | nil => intro _ _ h; exact h
    | cons e tl ih =>
      intro hs hnd_all heq
      rw [List.foldl_cons, List.foldl_cons]
      have hassoc : p ++ (e :: tl) = (p ++ [e]) ++ tl := by simp [List.append_assoc]
      rw [hassoc] at hs
      have hsort_p : IsSortedByRank G φ p := by
        refine ⟨fun x hx => hs.1 x (by simp [hx]), ?_⟩
        have hp := hs.2; rw [← hassoc, List.pairwise_append] at hp; exact hp.1
      have hpinv := pedRun_inv hsort_p
      have hginv := gkRun_inv hsort_p
      rcases e with ⟨u, v⟩
      have hval : u.val < v.val := (hs.1 (u, v) (by simp)).1
      have huv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
      have hpq : (gkRun p).atVert u ≠ (gkRun p).atVert v := fun h => huv (by
        have h1 := hginv.loc_atVert u; have h2 := hginv.loc_atVert v
        rw [h] at h1; exact h1.symm.trans h2)
      have hat_u : (pedRun p).atVert u = (gkRun p).atVert u := congrFun heq.1 u
      have hat_v : (pedRun p).atVert v = (gkRun p).atVert v := congrFun heq.1 v
      have hgp_nd : (v :: (gkRun p).revTrail ((gkRun p).atVert u)).Nodup := by
        rcases gkRun_foldl_suffix tl (gkStep (gkRun p) (u, v)) ((gkRun p).atVert u) with ⟨ex, hex⟩
        have htot := hnd_all ((gkRun p).atVert u)
        rw [List.foldl_cons, hex] at htot
        have hsub := htot.sublist (List.sublist_append_right ex _)
        have hst : (gkStep (gkRun p) (u, v)).revTrail ((gkRun p).atVert u) =
            v :: (gkRun p).revTrail ((gkRun p).atVert u) := by
          unfold gkStep; dsimp only; rw [upd2_eq1]
        rw [hst] at hsub; exact hsub
      have hgq_nd : (u :: (gkRun p).revTrail ((gkRun p).atVert v)).Nodup := by
        rcases gkRun_foldl_suffix tl (gkStep (gkRun p) (u, v)) ((gkRun p).atVert v) with ⟨ex, hex⟩
        have htot := hnd_all ((gkRun p).atVert v)
        rw [List.foldl_cons, hex] at htot
        have hsub := htot.sublist (List.sublist_append_right ex _)
        have hst : (gkStep (gkRun p) (u, v)).revTrail ((gkRun p).atVert v) =
            u :: (gkRun p).revTrail ((gkRun p).atVert v) := by
          unfold gkStep; dsimp only; rw [upd2_eq2 _ hpq]
        rw [hst] at hsub; exact hsub
      have hv_not_p : (pedRun p).visited ((gkRun p).atVert u) v = false := by
        cases hv : (pedRun p).visited ((gkRun p).atVert u) v with
        | false => rfl
        | true =>
          exfalso
          have hm := (hpinv.visited_iff _ v).mp hv
          rw [congrFun heq.2.2] at hm
          exact (List.nodup_cons.mp hgp_nd).1 hm
      have hu_not_q : (pedRun p).visited ((gkRun p).atVert v) u = false := by
        cases hu : (pedRun p).visited ((gkRun p).atVert v) u with
        | false => rfl
        | true =>
          exfalso
          have hm := (hpinv.visited_iff _ u).mp hu
          rw [congrFun heq.2.2] at hm
          exact (List.nodup_cons.mp hgq_nd).1 hm
      have hstep_eq : pedStep (pedRun p) (u, v) = pedRun (p ++ [(u, v)]) := by
        unfold pedRun; rw [List.foldl_append]; rfl
      have hgstep_eq : gkStep (gkRun p) (u, v) = gkRun (p ++ [(u, v)]) := by
        unfold gkRun; rw [List.foldl_append]; rfl
      have hnext :
          (pedStep (pedRun p) (u, v)).atVert = (gkStep (gkRun p) (u, v)).atVert ∧
          (pedStep (pedRun p) (u, v)).loc = (gkStep (gkRun p) (u, v)).loc ∧
          (pedStep (pedRun p) (u, v)).revPath = (gkStep (gkRun p) (u, v)).revTrail := by
        unfold pedStep gkStep
        dsimp only
        rw [hat_u, hat_v, hv_not_p, hu_not_q]
        simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        rw [heq.1, heq.2.1, heq.2.2]
        exact ⟨rfl, rfl, rfl⟩
      rw [hstep_eq, hgstep_eq] at hnext ⊢
      exact ih (p ++ [(u, v)]) hs (by simpa [hgstep_eq] using hnd_all) hnext
  have h0 : (pedRun ([] : List (Fin n × Fin n))).atVert = (gkRun []).atVert ∧
            (pedRun ([] : List (Fin n × Fin n))).loc = (gkRun []).loc ∧
            (pedRun ([] : List (Fin n × Fin n))).revPath = (gkRun []).revTrail := ⟨rfl, rfl, rfl⟩
  simpa [pedRun, gkRun] using hgen [] pre (by simpa using hsort) (by simpa [gkRun] using hnd) h0

/-- **Double-Blocking Trigger Theorem (`double_blocked_at_mutual_first_repeat`):**
If `sortedEdges G φ = pre ++ e :: post` such that:
1. No GK runner repeats a vertex during `pre`, AND
2. At `e = (u, v)`, BOTH GK runners `p := (gkRun pre).atVert u` and `q := (gkRun pre).atVert v`
   have ALREADY visited their target (`v ∈ (gkRun pre).revTrail p` AND `u ∈ (gkRun pre).revTrail q`),
then `1 ≤ (pedRun (sortedEdges G φ)).doubleBlk`! -/
theorem double_blocked_at_mutual_first_repeat {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {pre post : List (Fin n × Fin n)} {e : Fin n × Fin n}
    (hsplit : sortedEdges G φ = pre ++ e :: post)
    (hnd : ∀ r : Fin n, ((gkRun pre).revTrail r).Nodup)
    (hvp : e.2 ∈ (gkRun pre).revTrail ((gkRun pre).atVert e.1))
    (huq : e.1 ∈ (gkRun pre).revTrail ((gkRun pre).atVert e.2)) :
    1 ≤ (pedRun (sortedEdges G φ)).doubleBlk := by
  have hsort_all := sortedEdges_isSortedByRank G φ
  rw [hsplit] at hsort_all
  have hsort_pre : IsSortedByRank G φ pre := by
    refine ⟨fun x hx => hsort_all.1 x (List.mem_append_left _ hx), ?_⟩
    exact (List.pairwise_append.mp hsort_all.2).1
  have heq := pedRun_eq_gkRun_of_nodup hsort_pre hnd
  have hpinv := pedRun_inv hsort_pre
  have hp_at : (pedRun pre).atVert e.1 = (gkRun pre).atVert e.1 := congrFun heq.1 e.1
  have hq_at : (pedRun pre).atVert e.2 = (gkRun pre).atVert e.2 := congrFun heq.1 e.2
  have hbp : (pedRun pre).visited ((pedRun pre).atVert e.1) e.2 = true := by
    rw [hp_at, hpinv.visited_iff, congrFun heq.2.2]; exact hvp
  have hbq : (pedRun pre).visited ((pedRun pre).atVert e.2) e.1 = true := by
    rw [hq_at, hpinv.visited_iff, congrFun heq.2.2]; exact huq
  have hdb_step : 1 ≤ (pedStep (pedRun pre) e).doubleBlk := by
    unfold pedStep; dsimp only; rw [hbp, hbq]
    simp only [Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    omega
  unfold pedRun
  rw [hsplit, List.foldl_append, List.foldl_cons]
  exact Nat.le_trans hdb_step (pedRun_foldl_doubleBlk_mono post (pedStep (pedRun pre) e))

/-! ## All-`d` Exact Harper–Hart–Lindsey Pedestrian Altitude Lower Bound for `Q_d` -/

/-- **All-`d` Exact Harper–Hart–Lindsey Pedestrian Lower Bound (`altitude_qd_harper_lb`):**
For EVERY `d, k : Nat` with `1 ≤ k` and `2 * harperZeta k - (k - 1) < d`,
every edge-ordering of `Q_d` contains a `k`-edge increasing simple path (`f(Q_d) ≥ k`). -/
theorem altitude_qd_harper_lb {d k : Nat} (_hk : 1 ≤ k) (hd : 2 * harperZeta k - (k - 1) < d) :
    HasAltitudeGe (cubeGraph d) k := by
  intro φ
  by_cases hhas : HasIncPath (cubeGraph d) φ k
  · exact hhas
  · exfalso
    let st := pedRun (sortedEdges (cubeGraph d) φ)
    have hineq := pedestrian_double_blocked_ineq (cubeGraph d) φ
    have hreg := SimpleGraph.two_edgeCount_of_regular (cubeGraph_regular d)
    have hpoint : ∀ i : Fin (2 ^ d),
        2 * (cubeGraph d).inducedEdges (st.visited i) - (countFin (2 ^ d) (st.visited i) - 1) ≤
        2 * harperZeta k - (k - 1) := by
      intro i
      have hbd : 1 ≤ countFin (2 ^ d) (st.visited i) ∧ countFin (2 ^ d) (st.visited i) ≤ k :=
        pedRun_visited_bounds_of_no_incPath hhas i
      have hharp : (cubeGraph d).inducedEdges (st.visited i) ≤ harperZeta (countFin (2 ^ d) (st.visited i)) :=
        harper_edge_isoperimetric d (st.visited i)
      have hmono := two_harperZeta_sub_mono hbd.1 hbd.2
      omega
    have hsum_le : sumFin (2 ^ d) (fun i =>
        2 * (cubeGraph d).inducedEdges (st.visited i) - (countFin (2 ^ d) (st.visited i) - 1)) ≤
        2 ^ d * (2 * harperZeta k - (k - 1)) := by
      rw [← sumFin_const (2 ^ d) (2 * harperZeta k - (k - 1))]
      exact sumFin_le hpoint
    have hpow_pos : 0 < 2 ^ d := pow2_pos d
    have hstrict : 2 ^ d * (2 * harperZeta k - (k - 1)) < 2 ^ d * d :=
      Nat.mul_lt_mul_of_pos_left hd hpow_pos
    dsimp only [st] at hineq hsum_le
    omega

/-- Strict zero-slack contradiction for `Q_d`: if `2 * harperZeta k - (k - 1) ≤ d`, `(Q_d, φ)` has no
`k`-path, and `1 ≤ (pedRun (sortedEdges (cubeGraph d) φ)).doubleBlk`, then `False`. -/
theorem zero_slack_double_blocked_contradiction {d k : Nat} {φ : EdgeOrdering (cubeGraph d)}
    (_hk : 1 ≤ k) (hd : 2 * harperZeta k - (k - 1) ≤ d)
    (hno : ¬ HasIncPath (cubeGraph d) φ k)
    (hdb : 1 ≤ (pedRun (sortedEdges (cubeGraph d) φ)).doubleBlk) : False := by
  let st := pedRun (sortedEdges (cubeGraph d) φ)
  have hineq := pedestrian_double_blocked_ineq (cubeGraph d) φ
  have hreg := SimpleGraph.two_edgeCount_of_regular (cubeGraph_regular d)
  have hpoint : ∀ i : Fin (2 ^ d),
      2 * (cubeGraph d).inducedEdges (st.visited i) - (countFin (2 ^ d) (st.visited i) - 1) ≤ d := by
    intro i
    have hbd : 1 ≤ countFin (2 ^ d) (st.visited i) ∧ countFin (2 ^ d) (st.visited i) ≤ k :=
      pedRun_visited_bounds_of_no_incPath hno i
    have hharp : (cubeGraph d).inducedEdges (st.visited i) ≤ harperZeta (countFin (2 ^ d) (st.visited i)) :=
      harper_edge_isoperimetric d (st.visited i)
    have hmono := two_harperZeta_sub_mono hbd.1 hbd.2
    omega
  have hsum_le : sumFin (2 ^ d) (fun i =>
      2 * (cubeGraph d).inducedEdges (st.visited i) - (countFin (2 ^ d) (st.visited i) - 1)) ≤
      2 ^ d * d := by
    rw [← sumFin_const (2 ^ d) d]
    exact sumFin_le hpoint
  dsimp only [st] at hineq hsum_le
  omega

end HypercubeAltitude
