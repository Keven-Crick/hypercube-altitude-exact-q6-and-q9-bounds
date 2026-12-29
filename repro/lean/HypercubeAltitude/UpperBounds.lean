import HypercubeAltitude.ZeroSlackQ9

/-!
# Cartesian-Product Upper Bounds, Exact Small Values `f(Q_0)..f(Q_6)`, and Sharp Brackets (`UpperBounds`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Provides:
1. `altitude_cartesian_subadd`: `f(G □ H) ≤ f(G) + f(H)` for any nonempty `G, H`
   (Kulamarva Theorem 4; see Corollary 19 for hypercubes).
2. `altitude_cube_subadd`: `f(Q_{m + n}) ≤ f(Q_m) + f(Q_n)`.
3. `altitude_cube_le_d`: trivial direction-rank upper bound `f(Q_d) ≤ d`.
4. `altitude_q4_le_3`: explicit 8-class proper weak ordering witnessing `f(Q_4) ≤ 3`, kernel-verified
   by `rfl` (`checkQ4SymmProp_valid`, `checkQ4NoPath4_valid`) + 100% pure-`Init` soundness.
5. `altitude_qd_le_three_quarters`: `f(Q_d) ≤ (3 * d + 3) / 4` (`⌈3d/4⌉`) for ALL `d : Nat`
   (Kulamarva Theorem 5; see Remark 20 for the general slope bound).
6. `bipartite_5reg_altitude_ge_4`: every nonempty `5`-regular bipartite graph has `f(G) ≥ 4`,
   yielding `f(Q_5) ≥ 4`.
7. Exact small altitudes `f(Q_0) = 0, f(Q_1) = 1, f(Q_2) = 2, f(Q_3) = 3, f(Q_4) = 3, f(Q_5) = 4,
   f(Q_6) = 5` and sharp brackets `5 ≤ f(Q_7) ≤ 6`, `5 ≤ f(Q_8) ≤ 6`, `6 ≤ f(Q_9) ≤ 7`, plus
   exact discrete Harper–Hart bounds (`f(Q_13) ≥ 7`, `f(Q_18) ≥ 8`, `f(Q_19) ≥ 9`, `f(Q_22) ≥ 10`).
-/

namespace HypercubeAltitude

/-! ## Cartesian-Product Subadditivity: `f(G □ H) ≤ f(G) + f(H)` -/

private theorem le_sumFin {n : Nat} (f : Fin n → Nat) (k : Fin n) : f k ≤ sumFin n f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    dsimp only [sumFin]
    by_cases hk : k.val < n
    · have h1 := ih (fun i => f i.castSucc) ⟨k.val, hk⟩
      have heq : (⟨k.val, hk⟩ : Fin n).castSucc = k := Fin.ext rfl
      rw [heq] at h1; omega
    · have hkn : k.val = n := by have hlt := k.isLt; omega
      have heq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
      rw [heq]; omega

private theorem pair_le_maxRank {m : Nat} {G : SimpleGraph m} (φ : EdgeOrdering G)
    (u v : Fin m) :
    φ.rank u v < 1 + sumFin m (fun x => sumFin m (fun y => φ.rank x y)) := by
  have h1 : φ.rank u v ≤ sumFin m (fun y => φ.rank u y) := le_sumFin (fun y => φ.rank u y) v
  have h2 : sumFin m (fun y => φ.rank u y) ≤ sumFin m (fun x => sumFin m (fun y => φ.rank x y)) :=
    le_sumFin (fun x => sumFin m (fun y => φ.rank x y)) u
  omega

private def cartProjG {m n : Nat} (hm : 0 < m) (x : Fin (m * n)) : Fin m :=
  ⟨x.val % m, Nat.mod_lt _ hm⟩

private def cartProjH {m n : Nat} (hm : 0 < m) (x : Fin (m * n)) : Fin n :=
  ⟨x.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm m n))⟩

private theorem cart_adj_iff {m n : Nat} (hm : 0 < m) (G : SimpleGraph m) (H : SimpleGraph n)
    (x y : Fin (m * n)) :
    (cartesianProduct G H).adj x y = true ↔
    (cartProjH hm x = cartProjH hm y ∧ G.adj (cartProjG hm x) (cartProjG hm y) = true) ∨
    (cartProjG hm x = cartProjG hm y ∧ H.adj (cartProjH hm x) (cartProjH hm y) = true) := by
  unfold cartesianProduct cartProjG cartProjH; dsimp only
  simp only [hm, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

private theorem fin_prod_ext {m n : Nat} {x y : Fin (m * n)}
    (hmod : x.val % m = y.val % m) (hdiv : x.val / m = y.val / m) : x = y := by
  apply Fin.ext
  have hx := Nat.div_add_mod x.val m
  have hy := Nat.div_add_mod y.val m
  rw [hdiv, hmod] at hx
  omega

private theorem mem_exists_idx {α : Type} {l : List α} {x : α} (h : x ∈ l) :
    ∃ (i : Nat) (hi : i < l.length), l[i]'hi = x := by
  induction l with
  | nil => simp at h
  | cons a tl ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨0, by simp, rfl⟩
    · rcases ih h' with ⟨i, hi, hg⟩; exact ⟨i + 1, by simp; omega, hg⟩

theorem isIncTrail_of_getElem {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {ws : List (Fin n)} (hne : ws ≠ [])
    (hadj : ∀ t (ht : t + 1 < ws.length), G.adj (ws[t]'(by omega)) (ws[t + 1]'ht) = true)
    (hlt : ∀ t (ht : t + 2 < ws.length),
      φ.rank (ws[t]'(by omega)) (ws[t + 1]'(by omega)) <
      φ.rank (ws[t + 1]'(by omega)) (ws[t + 2]'ht)) :
    IsIncTrail G φ ws := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons u tl ih =>
    cases tl with
    | nil => trivial
    | cons v tl2 =>
      cases tl2 with
      | nil => exact hadj 0 (by simp)
      | cons w tl3 =>
        refine ⟨hadj 0 (by simp), hlt 0 (by simp), ih (by simp) ?_ ?_⟩
        · intro t ht; exact hadj (t + 1) (by simp at ht ⊢; omega)
        · intro t ht; exact hlt (t + 1) (by simp at ht ⊢; omega)

/-- **Cartesian-Product Subadditivity (`altitude_cartesian_subadd`, Kulamarva Theorem 4):**
For any nonempty simple graphs `G` and `H`, `f(G □ H) ≤ f(G) + f(H)`. -/
theorem altitude_cartesian_subadd {m n a b : Nat} (hm : 0 < m)
    {G : SimpleGraph m} {H : SimpleGraph n}
    (hG : HasAltitudeLe G a) (hH : HasAltitudeLe H b) :
    HasAltitudeLe (cartesianProduct G H) (a + b) := by
  rcases hG with ⟨φG, hnoG⟩
  rcases hH with ⟨φH, hnoH⟩
  let M := 1 + sumFin m (fun x => sumFin m (fun y => φG.rank x y))
  let ρ : Fin (m * n) → Fin (m * n) → Nat := fun x y =>
    if cartProjH hm x = cartProjH hm y then φG.rank (cartProjG hm x) (cartProjG hm y)
    else M + φH.rank (cartProjH hm x) (cartProjH hm y)
  have hρ_symm : ∀ x y, ρ x y = ρ y x := fun x y => by
    dsimp only [ρ]
    by_cases hh : cartProjH hm x = cartProjH hm y
    · rw [hh]; simp only [↓reduceIte]; exact φG.symm _ _
    · have hh' : cartProjH hm y ≠ cartProjH hm x := fun e => hh e.symm
      simp only [hh, hh', ↓reduceIte]
      rw [φH.symm]
  have hρ_prop : ∀ x y z, (cartesianProduct G H).adj x y = true →
      (cartesianProduct G H).adj y z = true → x ≠ z → ρ x y ≠ ρ y z := by
    intro x y z hxy hyz hxz
    rcases (cart_adj_iff hm G H x y).mp hxy with ⟨hHxy, hGxy⟩ | ⟨hGxy, hHxy⟩ <;>
    rcases (cart_adj_iff hm G H y z).mp hyz with ⟨hHyz, hGyz⟩ | ⟨hGyz, hHyz⟩
    · dsimp only [ρ]; simp only [hHxy, hHyz, ↓reduceIte]
      intro heq
      rcases φG.inj _ _ _ _ hGxy hGyz heq with ⟨e1, _⟩ | ⟨e1, _⟩
      · have hne : cartProjG hm x ≠ cartProjG hm y := fun h => by
          rw [h, G.irrefl] at hGxy; exact Bool.false_ne_true hGxy
        exact hne e1
      · exact hxz (fin_prod_ext (congrArg Fin.val e1) (congrArg Fin.val (hHxy.trans hHyz)))
    · have hneH : cartProjH hm y ≠ cartProjH hm z := fun h => by
        rw [h, H.irrefl] at hHyz; exact Bool.false_ne_true hHyz
      dsimp only [ρ]; simp only [hHxy, hneH, ↓reduceIte]
      have hlt : φG.rank (cartProjG hm x) (cartProjG hm y) < M :=
        pair_le_maxRank φG (cartProjG hm x) (cartProjG hm y)
      omega
    · have hneH : cartProjH hm x ≠ cartProjH hm y := fun h => by
        rw [h, H.irrefl] at hHxy; exact Bool.false_ne_true hHxy
      dsimp only [ρ]
      simp only [hneH, ↓reduceIte]
      simp only [hHyz, ↓reduceIte]
      have hlt : φG.rank (cartProjG hm y) (cartProjG hm z) < M :=
        pair_le_maxRank φG (cartProjG hm y) (cartProjG hm z)
      omega
    · have hne1 : cartProjH hm x ≠ cartProjH hm y := fun h => by
        rw [h, H.irrefl] at hHxy; exact Bool.false_ne_true hHxy
      have hne2 : cartProjH hm y ≠ cartProjH hm z := fun h => by
        rw [h, H.irrefl] at hHyz; exact Bool.false_ne_true hHyz
      dsimp only [ρ]; simp only [hne1, hne2, ↓reduceIte]
      intro heq
      have hreq : φH.rank (cartProjH hm x) (cartProjH hm y) = φH.rank (cartProjH hm y) (cartProjH hm z) := by omega
      rcases φH.inj _ _ _ _ hHxy hHyz hreq with ⟨e1, _⟩ | ⟨e1, _⟩
      · exact hne1 e1
      · exact hxz (fin_prod_ext (congrArg Fin.val (hGxy.trans hGyz)) (congrArg Fin.val e1))
  refine altitude_le_of_proper_weak_ordering (cartesianProduct G H) ρ hρ_symm hρ_prop ?_
  intro ws hlen hnd hadj hlt
  have hedge_lt_M : ∀ i (hi : i + 1 < ws.length),
      cartProjH hm (ws[i]'(by omega)) = cartProjH hm (ws[i + 1]'hi) ↔
      ρ (ws[i]'(by omega)) (ws[i + 1]'hi) < M := by
    intro i hi
    dsimp only [ρ]
    by_cases hh : cartProjH hm (ws[i]'(by omega)) = cartProjH hm (ws[i + 1]'hi)
    · simp only [hh, ↓reduceIte, true_iff]
      exact pair_le_maxRank φG _ _
    · simp only [hh, ↓reduceIte, false_iff]; omega
  have ha_lt : a + 1 < ws.length := by omega
  have hrk_mono : ∀ i j (hi : i + 1 < ws.length) (hj : j + 1 < ws.length), i ≤ j →
      ρ (ws[i]'(by omega)) (ws[i + 1]'hi) ≤ ρ (ws[j]'(by omega)) (ws[j + 1]'hj) := by
    intro i j
    induction j with
    | zero =>
      intro hi hj hij
      have h0 : i = 0 := by omega
      subst h0; exact Nat.le_refl _
    | succ j ih =>
      intro hi hj hij
      by_cases he : i = j + 1
      · subst he; exact Nat.le_refl _
      · have h1 := ih hi (by omega) (by omega)
        have h2 : ρ (ws[j]'(by omega)) (ws[j + 1]'(by omega)) <
                  ρ (ws[j + 1]'(by omega)) (ws[j + 1 + 1]'hj) := hlt j hj
        omega
  by_cases ha_G : cartProjH hm (ws[a]'(by omega)) = cartProjH hm (ws[a + 1]'ha_lt)
  · have hallG : ∀ t (ht : t ≤ a),
        cartProjH hm (ws[t]'(by omega)) = cartProjH hm (ws[t + 1]'(by omega)) ∧
        G.adj (cartProjG hm (ws[t]'(by omega))) (cartProjG hm (ws[t + 1]'(by omega))) = true ∧
        ρ (ws[t]'(by omega)) (ws[t + 1]'(by omega)) =
          φG.rank (cartProjG hm (ws[t]'(by omega))) (cartProjG hm (ws[t + 1]'(by omega))) := by
      intro t ht
      have hlt_a : ρ (ws[a]'(by omega)) (ws[a + 1]'ha_lt) < M := (hedge_lt_M a ha_lt).mp ha_G
      have hle_t := hrk_mono t a (by omega) ha_lt ht
      have hH : cartProjH hm (ws[t]'(by omega)) = cartProjH hm (ws[t + 1]'(by omega)) :=
        (hedge_lt_M t (by omega)).mpr (by omega)
      have hGadj : G.adj (cartProjG hm (ws[t]'(by omega))) (cartProjG hm (ws[t + 1]'(by omega))) = true := by
        rcases (cart_adj_iff hm G H _ _).mp (hadj t (by omega)) with ⟨_, hGa⟩ | ⟨_, hHa⟩
        · exact hGa
        · rw [hH, H.irrefl] at hHa; exact absurd hHa Bool.false_ne_true
      refine ⟨hH, hGadj, ?_⟩
      dsimp only [ρ]; simp only [hH, ↓reduceIte]
    have hH_const : ∀ t (ht : t < a + 2),
        cartProjH hm (ws[t]'(by omega)) = cartProjH hm (ws[0]'(by omega)) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        rw [← (hallG t (by omega)).1, ih (by omega)]
    let pG := (ws.take (a + 2)).map (cartProjG hm)
    have hpG_len : pG.length = a + 2 := by simp [pG, List.length_take, hlen]
    have hpG_nd : pG.Nodup := by
      have hsub_nd : (ws.take (a + 2)).Nodup := hnd.sublist (List.take_sublist _ _)
      have hgen : ∀ (l : List (Fin (m * n))), l.Nodup →
          (∀ x ∈ l, cartProjH hm x = cartProjH hm (ws[0]'(by omega))) →
          (l.map (cartProjG hm)).Nodup := by
        intro l hl hconst
        induction l with
        | nil => exact List.nodup_nil
        | cons x tl ih' =>
          rcases List.nodup_cons.mp hl with ⟨hnx, htl⟩
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih' htl (fun y hy => hconst y (List.mem_cons_of_mem x hy))⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨y, hy, hgy⟩
          have hhy : cartProjH hm y = cartProjH hm x :=
            (hconst y (List.mem_cons_of_mem x hy)).trans (hconst x (List.mem_cons_self ..)).symm
          have hxy : y = x := fin_prod_ext (congrArg Fin.val hgy) (congrArg Fin.val hhy)
          exact hnx (hxy ▸ hy)
      refine hgen (ws.take (a + 2)) hsub_nd fun x hx => ?_
      rcases mem_exists_idx hx with ⟨i, hi, hget⟩
      have hi_lt : i < a + 2 := by rw [List.length_take] at hi; omega
      rw [← hget, List.getElem_take]
      exact hH_const i hi_lt
    have hpG_tr : IsIncTrail G φG pG := by
      refine isIncTrail_of_getElem (fun h => by rw [h] at hpG_len; simp at hpG_len) ?_ ?_
      · intro t ht
        have ht_a : t ≤ a := by omega
        dsimp only [pG]
        rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
        exact (hallG t ht_a).2.1
      · intro t ht
        have ht_a : t + 1 ≤ a := by omega
        dsimp only [pG]
        rw [List.getElem_map, List.getElem_map, List.getElem_map,
            List.getElem_take, List.getElem_take, List.getElem_take]
        rw [← (hallG t (by omega)).2.2, ← (hallG (t + 1) ht_a).2.2]
        exact hlt t (by omega)
    exact hnoG ⟨pG, ⟨hpG_tr, hpG_nd⟩, hpG_len⟩
  · have ha_ge : M ≤ ρ (ws[a]'(by omega)) (ws[a + 1]'ha_lt) := by
      have hnot := mt (hedge_lt_M a ha_lt).mpr ha_G; omega
    have hallH : ∀ t (ht : t ≤ b),
        cartProjG hm (ws[a + t]'(by omega)) = cartProjG hm (ws[a + t + 1]'(by omega)) ∧
        H.adj (cartProjH hm (ws[a + t]'(by omega))) (cartProjH hm (ws[a + t + 1]'(by omega))) = true ∧
        ρ (ws[a + t]'(by omega)) (ws[a + t + 1]'(by omega)) =
          M + φH.rank (cartProjH hm (ws[a + t]'(by omega))) (cartProjH hm (ws[a + t + 1]'(by omega))) := by
      intro t ht
      have hle_t := hrk_mono a (a + t) ha_lt (by omega) (by omega)
      have hneH : cartProjH hm (ws[a + t]'(by omega)) ≠ cartProjH hm (ws[a + t + 1]'(by omega)) := fun h => by
        have := (hedge_lt_M (a + t) (by omega)).mp h; omega
      have hHpair : cartProjG hm (ws[a + t]'(by omega)) = cartProjG hm (ws[a + t + 1]'(by omega)) ∧
                    H.adj (cartProjH hm (ws[a + t]'(by omega))) (cartProjH hm (ws[a + t + 1]'(by omega))) = true := by
        rcases (cart_adj_iff hm G H _ _).mp (hadj (a + t) (by omega)) with ⟨hHeq, _⟩ | hHok
        · exact absurd hHeq hneH
        · exact hHok
      refine ⟨hHpair.1, hHpair.2, ?_⟩
      dsimp only [ρ]; simp only [hneH, ↓reduceIte]
    have hG_const : ∀ t (ht : t < b + 2),
        cartProjG hm (ws[a + t]'(by omega)) = cartProjG hm (ws[a]'(by omega)) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h1 := (hallH t (by omega)).1
        have heq : a + (t + 1) = a + t + 1 := by omega
        simp only [heq]
        rw [← h1, ih (by omega)]
    let pH := (ws.drop a).map (cartProjH hm)
    have hpH_len : pH.length = b + 2 := by simp [pH, List.length_drop, hlen]; omega
    have hpH_nd : pH.Nodup := by
      have hsub_nd : (ws.drop a).Nodup := hnd.sublist (List.drop_sublist _ _)
      have hgen : ∀ (l : List (Fin (m * n))), l.Nodup →
          (∀ x ∈ l, cartProjG hm x = cartProjG hm (ws[a]'(by omega))) →
          (l.map (cartProjH hm)).Nodup := by
        intro l hl hconst
        induction l with
        | nil => exact List.nodup_nil
        | cons x tl ih' =>
          rcases List.nodup_cons.mp hl with ⟨hnx, htl⟩
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih' htl (fun y hy => hconst y (List.mem_cons_of_mem x hy))⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨y, hy, hhy⟩
          have hgy : cartProjG hm y = cartProjG hm x :=
            (hconst y (List.mem_cons_of_mem x hy)).trans (hconst x (List.mem_cons_self ..)).symm
          have hxy : y = x := fin_prod_ext (congrArg Fin.val hgy) (congrArg Fin.val hhy)
          exact hnx (hxy ▸ hy)
      refine hgen (ws.drop a) hsub_nd fun x hx => ?_
      rcases mem_exists_idx hx with ⟨i, hi, hget⟩
      have hi_lt : i < b + 2 := by rw [List.length_drop] at hi; omega
      rw [← hget, List.getElem_drop]
      exact hG_const i hi_lt
    have hpH_tr : IsIncTrail H φH pH := by
      refine isIncTrail_of_getElem (fun h => by rw [h] at hpH_len; simp at hpH_len) ?_ ?_
      · intro t ht
        have ht_b : t ≤ b := by omega
        dsimp only [pH]
        rw [List.getElem_map, List.getElem_map, List.getElem_drop, List.getElem_drop]
        have h1 := (hallH t ht_b).2.1
        have heq : a + (t + 1) = a + t + 1 := by omega
        simp only [heq]; exact h1
      · intro t ht
        have ht_b : t + 1 ≤ b := by omega
        dsimp only [pH]
        rw [List.getElem_map, List.getElem_map, List.getElem_map,
            List.getElem_drop, List.getElem_drop, List.getElem_drop]
        have heq1 : a + (t + 1) = a + t + 1 := by omega
        have heq2 : a + (t + 2) = a + (t + 1) + 1 := by omega
        have hr1 := (hallH t (by omega)).2.2
        have hr2 := (hallH (t + 1) ht_b).2.2
        have hstep := hlt (a + t) (by omega)
        simp only [heq1, heq2] at hstep hr1 hr2 ⊢
        rw [hr1, hr2] at hstep
        omega
    exact hnoH ⟨pH, ⟨hpH_tr, hpH_nd⟩, hpH_len⟩

/-- **Hypercube Subadditivity (`altitude_cube_subadd`):** `f(Q_{m + n}) ≤ f(Q_m) + f(Q_n)`. -/
theorem altitude_cube_subadd {m n a b : Nat}
    (hm : HasAltitudeLe (cubeGraph m) a) (hn : HasAltitudeLe (cubeGraph n) b) :
    HasAltitudeLe (cubeGraph (m + n)) (a + b) := by
  have hprod := altitude_cartesian_subadd (pow2_pos m) hm hn
  let iso := cubeGraph_cartesian_iso m n
  let isoInv : (cartesianProduct (cubeGraph m) (cubeGraph n)).Iso (cubeGraph (m + n)) := {
    toFun := iso.invFun
    invFun := iso.toFun
    left_inv := iso.right_inv
    right_inv := iso.left_inv
    map_adj := fun u v => by rw [← iso.map_adj, iso.right_inv, iso.right_inv]
  }
  exact altitude_le_of_iso isoInv hprod

/-! ## Universal Trivial Upper Bound `f(Q_d) ≤ d` -/

def findDiffBit (d x y : Nat) : Nat :=
  match (List.range d).find? (fun i => y == flipBit x i) with
  | some i => i
  | none => d

theorem findDiffBit_eq {d x y i : Nat} (hi : i < d) (he : y = flipBit x i) :
    findDiffBit d x y = i := by
  unfold findDiffBit
  cases hf : (List.range d).find? (fun j => y == flipBit x j) with
  | none =>
    exfalso
    have hfalse := (List.find?_eq_none.mp hf) i (List.mem_range.mpr hi)
    simp [he] at hfalse
  | some j =>
    have htrue := List.find?_some hf
    have hj_eq : y = flipBit x j := beq_iff_eq.mp htrue
    exact flipBit_inj (hj_eq.symm.trans he)

/-- **Trivial Direction-Rank Upper Bound (`altitude_cube_le_d`):** `f(Q_d) ≤ d` for every `d : Nat`. -/
theorem altitude_cube_le_d (d : Nat) : HasAltitudeLe (cubeGraph d) d := by
  let ρ : Fin (2 ^ d) → Fin (2 ^ d) → Nat := fun u v => findDiffBit d u.val v.val
  have hsymm : ∀ u v : Fin (2 ^ d), ρ u v = ρ v u := fun u v => by
    dsimp only [ρ]
    by_cases hadj : (cubeGraph d).adj u v = true
    · rcases (cubeGraph_adj_iff d u v).mp hadj with ⟨i, hi, he⟩
      have he' : u.val = flipBit v.val i := by rw [he, flipBit_flipBit]
      rw [findDiffBit_eq hi he, findDiffBit_eq hi he']
    · have hadj' : ¬ (cubeGraph d).adj v u = true := by rw [(cubeGraph d).symm]; exact hadj
      have hnone1 : (List.range d).find? (fun i => v.val == flipBit u.val i) = none := by
        rw [List.find?_eq_none]
        intro i hi hbeq
        exact hadj ((cubeGraph_adj_iff d u v).mpr ⟨i, List.mem_range.mp hi, beq_iff_eq.mp hbeq⟩)
      have hnone2 : (List.range d).find? (fun i => u.val == flipBit v.val i) = none := by
        rw [List.find?_eq_none]
        intro i hi hbeq
        exact hadj' ((cubeGraph_adj_iff d v u).mpr ⟨i, List.mem_range.mp hi, beq_iff_eq.mp hbeq⟩)
      unfold findDiffBit; rw [hnone1, hnone2]
  have hprop : ∀ u v w : Fin (2 ^ d),
      (cubeGraph d).adj u v = true → (cubeGraph d).adj v w = true → u ≠ w → ρ u v ≠ ρ v w := by
    intro u v w huv hvw huw
    rcases (cubeGraph_adj_iff d u v).mp huv with ⟨i, hi, he1⟩
    rcases (cubeGraph_adj_iff d v w).mp hvw with ⟨j, hj, he2⟩
    dsimp only [ρ]
    rw [findDiffBit_eq hi he1, findDiffBit_eq hj he2]
    intro hij; subst hij
    exact huw (Fin.ext (by rw [he2, he1, flipBit_flipBit])).symm
  refine altitude_le_of_proper_weak_ordering (cubeGraph d) ρ hsymm hprop ?_
  intro ws hlen _ hadj hlt
  have hbd : ∀ t (ht : t + 1 < ws.length), t ≤ ρ (ws[t]'(by omega)) (ws[t + 1]'ht) := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 : ρ (ws[t]'(by omega)) (ws[t + 1]'(by omega)) <
                ρ (ws[t + 1]'(by omega)) (ws[t + 1 + 1]'ht) := hlt t ht
      omega
  have hlast_ge : d ≤ ρ (ws[d]'(by omega)) (ws[d + 1]'(by omega)) := hbd d (by omega)
  rcases (cubeGraph_adj_iff d _ _).mp (hadj d (by omega)) with ⟨i, hi, he⟩
  have hlast_eq : ρ (ws[d]'(by omega)) (ws[d + 1]'(by omega)) = i := findDiffBit_eq hi he
  rw [hlast_eq] at hlast_ge; omega

/-! ## Explicit `Q_4` Counterexample (`f(Q_4) ≤ 3`, Kulamarva Theorem 15) -/

/-- `Q_2`-quotient state `s(x) = (b0 ^ b2) + 2*(b1 ^ b3) ∈ {0, 1, 2, 3}` for `Q_4`. -/
def stateQ4 (x : Nat) : Nat :=
  let b0 := x % 2
  let b1 := (x / 2) % 2
  let b2 := (x / 4) % 2
  let b3 := (x / 8) % 2
  ((b0 + b2) % 2) + 2 * ((b1 + b3) % 2)

/-- 8-class proper weak ordering rank on `Q_4` witnessing `f(Q_4) ≤ 3`. -/
def rhoQ4Class (dir st : Nat) : Nat :=
  match dir, st with
  | 1, 0 => 0 | 1, 2 => 0
  | 3, 1 => 1 | 3, 3 => 1
  | 0, 0 => 2 | 0, 1 => 2
  | 2, 2 => 3 | 2, 3 => 3
  | 1, 1 => 4 | 1, 3 => 4
  | 3, 0 => 5 | 3, 2 => 5
  | 0, 2 => 6 | 0, 3 => 6
  | 2, 0 => 7 | 2, 1 => 7
  | _, _ => 8

def rhoQ4Nat (u v : Nat) : Nat :=
  let dir := findDiffBit 4 u v
  rhoQ4Class dir (stateQ4 u)

def rhoQ4 (u v : Fin 16) : Nat := rhoQ4Nat u.val v.val

/-- Exhaustive Bool verifier checking symmetry, properness, and zero strictly `rhoQ4`-increasing
4-edge simple paths on all 16 vertices of `Q_4`. -/
def checkQ4SymmProp : Bool :=
  (List.range 16).all (fun u =>
    (List.range 4).all (fun i =>
      let v := flipBit u i
      (rhoQ4Nat u v == rhoQ4Nat v u) &&
      (List.range 4).all (fun j =>
        if i == j then true else !(rhoQ4Nat u v == rhoQ4Nat v (flipBit v j)))))

def checkQ4NoPath4 : Bool :=
  (List.range 16).all (fun v0 =>
    (List.range 4).all (fun d0 =>
      let v1 := flipBit v0 d0
      let r0 := rhoQ4Nat v0 v1
      (List.range 4).all (fun d1 =>
        let v2 := flipBit v1 d1
        let r1 := rhoQ4Nat v1 v2
        if !(decide (r0 < r1) && !(v2 == v0)) then true
        else (List.range 4).all (fun d2 =>
          let v3 := flipBit v2 d2
          let r2 := rhoQ4Nat v2 v3
          if !(decide (r1 < r2) && !(v3 == v0) && !(v3 == v1)) then true
          else (List.range 4).all (fun d3 =>
            let v4 := flipBit v3 d3
            let r3 := rhoQ4Nat v3 v4
            !(decide (r2 < r3) && !(v4 == v0) && !(v4 == v1) && !(v4 == v2)))))))

theorem checkQ4SymmProp_valid : checkQ4SymmProp = true := rfl

theorem checkQ4NoPath4_valid : checkQ4NoPath4 = true := rfl

/-- **Theorem (`altitude_q4_le_3`, Kulamarva Theorem 15):** `f(Q_4) ≤ 3` (refuting the `f(Q_d) = d` conjecture!). -/
theorem altitude_q4_le_3 : HasAltitudeLe (cubeGraph 4) 3 := by
  let ρ : Fin (2 ^ 4) → Fin (2 ^ 4) → Nat := fun u v => rhoQ4Nat u.val v.val
  have hsymm_adj : ∀ u v : Fin (2 ^ 4), (cubeGraph 4).adj u v = true → ρ u v = ρ v u := by
    intro u v hadj
    rcases (cubeGraph_adj_iff 4 u v).mp hadj with ⟨i, hi, hv⟩
    have h1 := List.all_eq_true.mp checkQ4SymmProp_valid u.val (List.mem_range.mpr u.isLt)
    have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
    have h3 := ((Bool.and_eq_true _ _).mp h2).1
    dsimp only [ρ]; rw [hv]; exact beq_iff_eq.mp h3
  -- Symmetrize off-edge entries via `if (cubeGraph 4).adj u v then ρ u v else 0`!
  let ρs : Fin (2 ^ 4) → Fin (2 ^ 4) → Nat := fun u v =>
    if (cubeGraph 4).adj u v then ρ u v else 0
  have hsymm : ∀ u v, ρs u v = ρs v u := fun u v => by
    dsimp only [ρs]
    cases h : (cubeGraph 4).adj u v with
    | false =>
      have h' : (cubeGraph 4).adj v u = false := by rw [(cubeGraph 4).symm, h]
      simp [h']
    | true =>
      have h' : (cubeGraph 4).adj v u = true := by rw [(cubeGraph 4).symm, h]
      simp only [h', ↓reduceIte]
      exact hsymm_adj u v h
  have hprop : ∀ u v w, (cubeGraph 4).adj u v = true → (cubeGraph 4).adj v w = true → u ≠ w →
      ρs u v ≠ ρs v w := by
    intro u v w huv hvw huw
    dsimp only [ρs]; simp only [huv, hvw, ↓reduceIte]
    rcases (cubeGraph_adj_iff 4 u v).mp huv with ⟨i, hi, hv⟩
    rcases (cubeGraph_adj_iff 4 v w).mp hvw with ⟨j, hj, hw⟩
    have hij : i ≠ j := fun h => by
      subst h; exact huw (Fin.ext (by rw [hw, hv, flipBit_flipBit])).symm
    have h1 := List.all_eq_true.mp checkQ4SymmProp_valid u.val (List.mem_range.mpr u.isLt)
    have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
    have h3 := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h2).2 j (List.mem_range.mpr hj)
    have hij_b : (i == j) = false := beq_false_of_ne hij
    simp only [hij_b, Bool.false_eq_true, ↓reduceIte] at h3
    dsimp only [ρ]; rw [hw, hv]
    intro heq
    have hbeq : (rhoQ4Nat u.val (flipBit u.val i) == rhoQ4Nat (flipBit u.val i) (flipBit (flipBit u.val i) j)) = true :=
      beq_iff_eq.mpr heq
    rw [hbeq] at h3; simp at h3
  refine altitude_le_of_proper_weak_ordering (cubeGraph 4) ρs hsymm hprop ?_
  intro ws hlen hnd hadj hlt
  match ws, hlen, hnd, hadj, hlt with
  | [w0, w1, w2, w3, w4], _, hnd5, hadj5, hlt5 =>
    have a0 := hadj5 0 (by simp)
    have a1 := hadj5 1 (by simp)
    have a2 := hadj5 2 (by simp)
    have a3 := hadj5 3 (by simp)
    have r0 := hlt5 0 (by simp); dsimp only [ρs, ρ] at r0; simp only [a0, a1, ↓reduceIte] at r0
    have r1 := hlt5 1 (by simp); dsimp only [ρs, ρ] at r1; simp only [a1, a2, ↓reduceIte] at r1
    have r2 := hlt5 2 (by simp); dsimp only [ρs, ρ] at r2; simp only [a2, a3, ↓reduceIte] at r2
    rcases (cubeGraph_adj_iff 4 w0 w1).mp a0 with ⟨d0, hd0, hw1⟩
    rcases (cubeGraph_adj_iff 4 w1 w2).mp a1 with ⟨d1, hd1, hw2⟩
    rcases (cubeGraph_adj_iff 4 w2 w3).mp a2 with ⟨d2, hd2, hw3⟩
    rcases (cubeGraph_adj_iff 4 w3 w4).mp a3 with ⟨d3, hd3, hw4⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5
    rcases hnd5 with ⟨⟨_, n02, n03, n04⟩, ⟨_, n13, n14⟩, ⟨_, n24⟩, _, _⟩
    have hc0 := List.all_eq_true.mp checkQ4NoPath4_valid w0.val (List.mem_range.mpr w0.isLt)
    have hc1 := List.all_eq_true.mp hc0 d0 (List.mem_range.mpr hd0)
    have hc2 := List.all_eq_true.mp hc1 d1 (List.mem_range.mpr hd1)
    dsimp only at hc2
    rw [← hw1, ← hw2] at hc2
    have hr0_b : decide (rhoQ4Nat w0.val w1.val < rhoQ4Nat w1.val w2.val) = true := decide_eq_true r0
    have h20 : (w2.val == w0.val) = false := beq_false_of_ne (fun h => n02 (Fin.ext h.symm))
    rw [hr0_b, h20] at hc2
    simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc2
    have hc3 := List.all_eq_true.mp hc2 d2 (List.mem_range.mpr hd2)
    rw [← hw3] at hc3
    have hr1_b : decide (rhoQ4Nat w1.val w2.val < rhoQ4Nat w2.val w3.val) = true := decide_eq_true r1
    have h30 : (w3.val == w0.val) = false := beq_false_of_ne (fun h => n03 (Fin.ext h.symm))
    have h31 : (w3.val == w1.val) = false := beq_false_of_ne (fun h => n13 (Fin.ext h.symm))
    rw [hr1_b, h30, h31] at hc3
    simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc3
    have hc4 := List.all_eq_true.mp hc3 d3 (List.mem_range.mpr hd3)
    rw [← hw4] at hc4
    have hr2_b : decide (rhoQ4Nat w2.val w3.val < rhoQ4Nat w3.val w4.val) = true := decide_eq_true r2
    have h40 : (w4.val == w0.val) = false := beq_false_of_ne (fun h => n04 (Fin.ext h.symm))
    have h41 : (w4.val == w1.val) = false := beq_false_of_ne (fun h => n14 (Fin.ext h.symm))
    have h42 : (w4.val == w2.val) = false := beq_false_of_ne (fun h => n24 (Fin.ext h.symm))
    rw [hr2_b, h40, h41, h42] at hc4
    simp only [Bool.not_false, Bool.and_true, Bool.not_true] at hc4
    exact Bool.false_ne_true hc4

/-- **Kulamarva's General Upper Bound (`altitude_qd_le_three_quarters`, Theorem 5):**
For EVERY `d : Nat`, `f(Q_d) ≤ (3 * d + 3) / 4` (`⌈3d/4⌉`)! -/
theorem altitude_qd_le_three_quarters (d : Nat) :
    HasAltitudeLe (cubeGraph d) ((3 * d + 3) / 4) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => exact altitude_cube_le_d 0
    | 1 => exact altitude_cube_le_d 1
    | 2 => exact altitude_cube_le_d 2
    | 3 => exact altitude_cube_le_d 3
    | d' + 4 =>
      have hsub := altitude_cube_subadd (ih d' (by omega)) altitude_q4_le_3
      have heq : (3 * d' + 3) / 4 + 3 = (3 * (d' + 4) + 3) / 4 := by omega
      rw [← heq]; exact hsub

/-! ## Exact `5`-Regular Bipartite Lower Bound `f(G) ≥ 4` and Exact Values `f(Q_0)..f(Q_6)` -/

/-- Every nonempty `5`-regular bipartite graph `G` satisfies `f(G) ≥ 4` (Graham–Kleitman trail pigeonhole). -/
theorem bipartite_5reg_altitude_ge_4 {n : Nat} (hn : 0 < n) (G : SimpleGraph n)
    (hreg : G.IsRegular 5) (hbip : G.IsBipartite) : HasAltitudeGe G 4 := by
  intro φ
  rcases hbip with ⟨col, hcol⟩
  let gkF := gkRun (sortedEdges G φ)
  have hginv := gkRun_inv (sortedEdges_isSortedByRank G φ)
  have hsum : n * 4 < sumFin n (fun r => (gkF.revTrail r).length - 1) := by
    rw [hginv.sum_len, sortedEdges_length, SimpleGraph.two_edgeCount_of_regular hreg]
    have : n * 4 < n * 5 := Nat.mul_lt_mul_of_pos_left (by omega) hn
    exact this
  rcases exists_ge_of_sumFin_gt hsum with ⟨r, hr⟩
  have htr : IsIncTrail G φ (gkF.revTrail r).reverse :=
    isIncTrail_reverse_of_isRevIncTrail (hginv.isRevTrail r)
  have hlen : 6 ≤ (gkF.revTrail r).reverse.length := by rw [List.length_reverse]; omega
  have htk := isIncTrail_take htr 6 (by omega)
  have htk_len : ((gkF.revTrail r).reverse.take 6).length = 6 := by rw [List.length_take]; omega
  match h6 : (gkF.revTrail r).reverse.take 6, htk_len, htk with
  | [w0, w1, w2, w3, w4, w5], _, htr6 =>
    rcases htr6 with ⟨a01, r01, a12, r12, a23, r23, a34, r34, a45⟩
    have hc1 : col w1 = !col w0 := by
      have hne := hcol w0 w1 a01; cases h0 : col w0 <;> cases h1 : col w1 <;> simp_all
    have hc2 : col w2 = col w0 := by
      have hne := hcol w1 w2 a12; rw [hc1] at hne; cases h0 : col w0 <;> cases h2 : col w2 <;> simp_all
    have hc3 : col w3 = !col w0 := by
      have hne := hcol w2 w3 a23; rw [hc2] at hne; cases h0 : col w0 <;> cases h3 : col w3 <;> simp_all
    have hc4 : col w4 = col w0 := by
      have hne := hcol w3 w4 a34; rw [hc3] at hne; cases h0 : col w0 <;> cases h4 : col w4 <;> simp_all
    have hc5 : col w5 = !col w0 := by
      have hne := hcol w4 w5 a45; rw [hc4] at hne; cases h0 : col w0 <;> cases h5 : col w5 <;> simp_all
    have hne_col : ∀ {x y : Fin n}, col x = col w0 → col y = !col w0 → x ≠ y := fun hx hy h => by
      rw [h, hy] at hx; cases c : col w0 <;> simp [c] at hx
    have h01 : w0 ≠ w1 := hne_col rfl hc1
    have h03 : w0 ≠ w3 := hne_col rfl hc3
    have h12 : w1 ≠ w2 := (hne_col hc2 hc1).symm
    have h14 : w1 ≠ w4 := (hne_col hc4 hc1).symm
    have h23 : w2 ≠ w3 := hne_col hc2 hc3
    have h25 : w2 ≠ w5 := hne_col hc2 hc5
    have h34 : w3 ≠ w4 := (hne_col hc4 hc3).symm
    have h45 : w4 ≠ w5 := hne_col hc4 hc5
    have h02 : w0 ≠ w2 := fun h => by subst h; rw [φ.symm w0 w1] at r01; omega
    have h13 : w1 ≠ w3 := fun h => by subst h; rw [φ.symm w1 w2] at r12; omega
    have h24 : w2 ≠ w4 := fun h => by subst h; rw [φ.symm w2 w3] at r23; omega
    have h35 : w3 ≠ w5 := fun h => by subst h; rw [φ.symm w3 w4] at r34; omega
    by_cases h04 : w0 = w4
    · have h15 : w1 ≠ w5 := fun h => by
        subst h04; subst h; omega
      have hnd : ([w1, w2, w3, w4, w5] : List (Fin n)).Nodup := by
        simp [List.nodup_cons, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
      exact ⟨[w1, w2, w3, w4, w5], ⟨⟨a12, r12, a23, r23, a34, r34, a45⟩, hnd⟩, rfl⟩
    · have hnd : ([w0, w1, w2, w3, w4] : List (Fin n)).Nodup := by
        simp [List.nodup_cons, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
      exact ⟨[w0, w1, w2, w3, w4], ⟨⟨a01, r01, a12, r12, a23, r23, a34⟩, hnd⟩, rfl⟩

/-- Exact small values `f(Q_0) = 0, f(Q_1) = 1, f(Q_2) = 2, f(Q_3) = 3, f(Q_4) = 3, f(Q_5) = 4, f(Q_6) = 5`! -/
theorem altitude_q0_exact : HasExactAltitude (cubeGraph 0) 0 :=
  ⟨fun _ => ⟨[⟨0, pow2_pos 0⟩], ⟨trivial, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩, rfl⟩,
   altitude_cube_le_d 0⟩

theorem altitude_q1_exact : HasExactAltitude (cubeGraph 1) 1 :=
  ⟨altitude_qd_harper_lb (by omega) (by have : 2 * harperZeta 1 - (1 - 1) = 0 := rfl; omega),
   altitude_cube_le_d 1⟩

theorem altitude_q2_exact : HasExactAltitude (cubeGraph 2) 2 :=
  ⟨altitude_qd_harper_lb (by omega) (by have : 2 * harperZeta 2 - (2 - 1) = 1 := rfl; omega),
   altitude_cube_le_d 2⟩

theorem altitude_q3_exact : HasExactAltitude (cubeGraph 3) 3 :=
  ⟨altitude_qd_harper_lb (by omega) (by have : 2 * harperZeta 3 - (3 - 1) = 2 := rfl; omega),
   altitude_cube_le_d 3⟩

theorem altitude_q4_exact : HasExactAltitude (cubeGraph 4) 3 :=
  ⟨altitude_cube_mono (by omega : 3 ≤ 4) altitude_q3_exact.1, altitude_q4_le_3⟩

theorem altitude_q5_exact : HasExactAltitude (cubeGraph 5) 4 :=
  ⟨bipartite_5reg_altitude_ge_4 (pow2_pos 5) (cubeGraph 5) (cubeGraph_regular 5) (cubeGraph_bipartite 5),
   altitude_qd_le_three_quarters 5⟩

/-- **Exact Hypercube Altitude `f(Q_6) = 5` (Resolves the `Q_6` half of Open Problem 2 & Table 1 of `arXiv:2612.43876v1`; `Q_7` remains open).** -/
theorem altitude_q6_exact : HasExactAltitude (cubeGraph 6) 5 :=
  ⟨altitude_q6_ge_5, altitude_qd_le_three_quarters 6⟩

/-- Sharp brackets for `Q_7, Q_8, Q_9` (improving `Q_9` from Kulamarva Table 1 `[4, 7]` and derived Harper `[5, 7]` to `[6, 7]`). -/
theorem altitude_q7_bracket : HasAltitudeGe (cubeGraph 7) 5 ∧ HasAltitudeLe (cubeGraph 7) 6 :=
  ⟨altitude_qd_ge_5_of_ge_6 (by omega), altitude_qd_le_three_quarters 7⟩

theorem altitude_q8_bracket : HasAltitudeGe (cubeGraph 8) 5 ∧ HasAltitudeLe (cubeGraph 8) 6 :=
  ⟨altitude_qd_ge_5_of_ge_6 (by omega), altitude_qd_le_three_quarters 8⟩

theorem altitude_q9_bracket : HasAltitudeGe (cubeGraph 9) 6 ∧ HasAltitudeLe (cubeGraph 9) 7 :=
  ⟨altitude_q9_ge_6, altitude_qd_le_three_quarters 9⟩

/-- Strict exact discrete Harper–Hart Table-1 improvements (`f(Q_13) ≥ 7`, `f(Q_18) ≥ 8`,
`f(Q_19) ≥ 9`, `f(Q_22) ≥ 10`, combining De Silva et al. Lemma 3 with exact Harper–Lindsey–Hart `ζ_k`). -/
theorem altitude_q13_ge_7 : HasAltitudeGe (cubeGraph 13) 7 :=
  altitude_qd_harper_lb (by omega) (by have : 2 * harperZeta 7 - (7 - 1) = 12 := rfl; omega)

theorem altitude_q18_ge_8 : HasAltitudeGe (cubeGraph 18) 8 :=
  altitude_qd_harper_lb (by omega) (by have : 2 * harperZeta 8 - (8 - 1) = 17 := rfl; omega)

theorem altitude_q19_ge_9 : HasAltitudeGe (cubeGraph 19) 9 :=
  altitude_qd_harper_lb (by omega) (by have : 2 * harperZeta 9 - (9 - 1) = 18 := rfl; omega)

theorem altitude_q22_ge_10 : HasAltitudeGe (cubeGraph 22) 10 :=
  altitude_qd_harper_lb (by omega) (by have : 2 * harperZeta 10 - (10 - 1) = 21 := rfl; omega)

end HypercubeAltitude
