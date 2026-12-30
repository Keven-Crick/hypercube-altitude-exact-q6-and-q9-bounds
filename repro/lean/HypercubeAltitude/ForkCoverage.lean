import HypercubeAltitude.ForkTree

/-!
# Soundness of Centred-Word Fork Tree Verification (`ForkCoverage`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib, zero `sorry`/`axiom`/`native_decide`/`unsafe`).

Proves `verify_sound`: if `(cubeGraph d, φ)` has no strictly increasing simple `6`-path and
`verify ok rel fuel [] 0 0 [] none t = true`, then `Covers φ ok rel`.
-/

namespace HypercubeAltitude.Fork

private theorem mem_exists_getElem {α : Type} {l : List α} {x : α} (h : x ∈ l) :
    ∃ (i : Nat) (hi : i < l.length), l[i]'hi = x := by
  induction l with
  | nil => simp at h
  | cons a tl ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨0, by simp, rfl⟩
    · rcases ih h' with ⟨i, hi, hg⟩
      exact ⟨i + 1, by simp; omega, hg⟩

/-- Extend a `TraceRealized` by ONE strictly higher-rank edge `(cur, flipBit cur c)` along
direction `dir < d`, preserving all existing slots and binding slot `c` to `dir`. -/
private theorem traceRealized_extend {d : Nat} {φ : EdgeOrdering (cubeGraph d)} {w0 : Nat}
    {slots : List Nat} {edges : List (Nat × Nat)} {ranks : List Nat}
    (hreal : TraceRealized φ w0 slots edges ranks)
    {cur : Nat} (hcur : cur < 2 ^ slots.length)
    {dir : Nat} (hdir : dir < d)
    (hgt : ∀ r ∈ ranks, r < φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                                   ⟨flipBit (evalMask w0 slots cur) dir, flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩) :
    ∃ (c : Nat) (slots' : List Nat),
      c < slots.length + 1 ∧
      slots'.length = (if c == slots.length then slots.length + 1 else slots.length) ∧
      edgeUsedBool edges cur (flipBit cur c) = false ∧
      flipBit cur c < 2 ^ slots'.length ∧
      (∀ m, m < 2 ^ slots.length → evalMask w0 slots' m = evalMask w0 slots m) ∧
      evalMask w0 slots' (flipBit cur c) = flipBit (evalMask w0 slots cur) dir ∧
      slots.length ≤ slots'.length ∧
      (∀ (i : Nat) (hi : i < slots.length) (hi' : i < slots'.length), slots'[i]'hi' = slots[i]'hi) ∧
      (∃ hc : c < slots'.length, slots'[c]'hc = dir) ∧
      TraceRealized φ w0 slots' (edges ++ [(cur, flipBit cur c)])
        (ranks ++ [φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                          ⟨flipBit (evalMask w0 slots cur) dir, flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩]) := by
  let uFin : Fin (2 ^ d) := ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
  let vFin : Fin (2 ^ d) := ⟨flipBit (evalMask w0 slots cur) dir, flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) hdir⟩
  let rkNew := φ.rank uFin vFin
  have hadj_uv : (cubeGraph d).adj uFin vFin = true :=
    (cubeGraph_adj_iff d uFin vFin).mpr ⟨dir, hdir, rfl⟩
  have hranks_inc' : List.Pairwise (· < ·) (ranks ++ [rkNew]) := by
    rw [List.pairwise_append]
    refine ⟨hreal.ranks_inc, List.pairwise_singleton _ _, fun r hr y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; exact hgt r hr
  by_cases hmem : dir ∈ slots
  · rcases mem_exists_getElem hmem with ⟨j, hj, hget⟩
    have hfl_lt : flipBit cur j < 2 ^ slots.length := flipBit_lt hcur hj
    have hev_fl : evalMask w0 slots (flipBit cur j) = flipBit (evalMask w0 slots cur) dir := by
      rw [evalMask_flipBit_in w0 hreal.slots_nodup hj cur, hget]
    have hnot_used : edgeUsedBool edges cur (flipBit cur j) = false := by
      cases hu : edgeUsedBool edges cur (flipBit cur j) with
      | false => rfl
      | true =>
        exfalso
        unfold edgeUsedBool at hu
        rcases List.any_eq_true.mp hu with ⟨e, he_mem, he_eq⟩
        rcases mem_exists_getElem he_mem with ⟨t, ht, hgt_e⟩
        have hv := hreal.edges_valid t ht
        have hrk_t : ranks[t]'(hreal.len_eq ▸ ht) < rkNew := hgt _ (List.getElem_mem _)
        rw [hgt_e] at hv
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at he_eq
        have heq_rk : ranks[t]'(hreal.len_eq ▸ ht) = rkNew := by
          rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha : e.1 = cur := beq_iff_eq.mp h1
            have hb : e.2 = flipBit cur j := beq_iff_eq.mp h2
            rw [← hv.2.2.2]
            congr 1
            · apply Fin.ext; dsimp only; rw [ha]
            · apply Fin.ext; dsimp only [vFin]; rw [hb, hev_fl]
          · have ha : e.1 = flipBit cur j := beq_iff_eq.mp h1
            have hb : e.2 = cur := beq_iff_eq.mp h2
            rw [← hv.2.2.2, φ.symm]
            congr 1
            · apply Fin.ext; dsimp only; rw [hb]
            · apply Fin.ext; dsimp only [vFin]; rw [ha, hev_fl]
        omega
    refine ⟨j, slots, by omega, by simp [show ¬ (j == slots.length) = true by
      intro h; have := beq_iff_eq.mp h; omega], hnot_used, hfl_lt, fun _ _ => rfl, hev_fl,
      Nat.le_refl _, fun _ _ _ => rfl, ⟨hj, hget⟩, ?_⟩
    refine {
      w0_lt := hreal.w0_lt
      slots_lt := hreal.slots_lt
      slots_nodup := hreal.slots_nodup
      len_eq := by simp [hreal.len_eq]
      ranks_inc := hranks_inc'
      edges_valid := fun t ht => by
        by_cases htl : t < edges.length
        · have hv := hreal.edges_valid t htl
          have hge : (edges ++ [(cur, flipBit cur j)])[t]'ht = edges[t]'htl :=
            List.getElem_append_left htl
          have hgr : (ranks ++ [rkNew])[t]'(by simp [hreal.len_eq] at ht ⊢; exact ht) =
                     ranks[t]'(hreal.len_eq ▸ htl) :=
            List.getElem_append_left (hreal.len_eq ▸ htl)
          dsimp only; rw [hge, hgr]; exact hv
        · have hteq : t = edges.length := by simp at ht; omega
          subst hteq
          have hge : (edges ++ [(cur, flipBit cur j)])[edges.length]'ht = (cur, flipBit cur j) := by simp
          have hgr : (ranks ++ [rkNew])[edges.length]'(by simp [hreal.len_eq]) = rkNew := by
            simp [← hreal.len_eq]
          dsimp only; rw [hge, hgr]; dsimp only
          have hvfin : (⟨evalMask w0 slots (flipBit cur j), evalMask_lt hreal.w0_lt hreal.slots_lt (flipBit cur j)⟩ : Fin (2 ^ d)) = vFin :=
            Fin.ext hev_fl
          rw [hvfin]; exact ⟨hcur, hfl_lt, hadj_uv, rfl⟩
    }
  · let c := slots.length
    let slots' := slots ++ [dir]
    have hlen' : slots'.length = slots.length + 1 := by simp [slots']
    have hnd' : slots'.Nodup := by
      rw [List.nodup_append]
      refine ⟨hreal.slots_nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy heq => ?_⟩
      rw [List.mem_singleton] at hy; subst hy; subst heq; exact hmem hx
    have hsl' : ∀ x ∈ slots', x < d := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hreal.slots_lt x h1
      · rw [List.mem_singleton] at h2; subst h2; exact hdir
    have hcur_lt' : cur < 2 ^ slots'.length := by rw [hlen', Nat.pow_succ]; omega
    have hfl_lt' : flipBit cur c < 2 ^ slots'.length := flipBit_lt hcur_lt' (by rw [hlen']; omega)
    have hfl_ge : 2 ^ slots.length ≤ flipBit cur c := by
      have hbit : bitAt cur c = false := by rw [bitAt_false_iff, Nat.div_eq_of_lt hcur]
      unfold flipBit; rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [c]; omega
    have hnot_used : edgeUsedBool edges cur (flipBit cur c) = false := by
      cases hu : edgeUsedBool edges cur (flipBit cur c) with
      | false => rfl
      | true =>
        exfalso
        unfold edgeUsedBool at hu
        rcases List.any_eq_true.mp hu with ⟨e, he_mem, he_eq⟩
        rcases mem_exists_getElem he_mem with ⟨t, ht, hgt_e⟩
        have hv := hreal.edges_valid t ht
        rw [hgt_e] at hv
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at he_eq
        rcases he_eq with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hb : e.2 = flipBit cur c := beq_iff_eq.mp h2
          have hlt2 : e.2 < 2 ^ slots.length := hv.2.1
          rw [hb] at hlt2; omega
        · have ha : e.1 = flipBit cur c := beq_iff_eq.mp h1
          have hlt1 : e.1 < 2 ^ slots.length := hv.1
          rw [ha] at hlt1; omega
    have hev_fl : evalMask w0 slots' (flipBit cur c) = flipBit (evalMask w0 slots cur) dir :=
      evalMask_flipBit_fresh w0 hreal.slots_nodup hmem hcur
    have hev_cur : evalMask w0 slots' cur = evalMask w0 slots cur :=
      evalMask_append_of_lt w0 slots dir hcur
    refine ⟨c, slots', by omega, by simp [c, hlen'], hnot_used, hfl_lt',
            fun _ hm => evalMask_append_of_lt w0 slots dir hm, hev_fl,
            by omega, fun _ hi _ => List.getElem_append_left hi,
            ⟨by simp [c, slots'], by simp [c, slots']⟩, ?_⟩
    refine {
      w0_lt := hreal.w0_lt
      slots_lt := hsl'
      slots_nodup := hnd'
      len_eq := by simp [hreal.len_eq]
      ranks_inc := hranks_inc'
      edges_valid := fun t ht => by
        by_cases htl : t < edges.length
        · have hv := hreal.edges_valid t htl
          have hge : (edges ++ [(cur, flipBit cur c)])[t]'ht = edges[t]'htl :=
            List.getElem_append_left htl
          have hgr : (ranks ++ [rkNew])[t]'(by simp [hreal.len_eq] at ht ⊢; exact ht) =
                     ranks[t]'(hreal.len_eq ▸ htl) :=
            List.getElem_append_left (hreal.len_eq ▸ htl)
          dsimp only; rw [hge, hgr]
          have ha' : (edges[t]'htl).1 < 2 ^ slots'.length := by rw [hlen', Nat.pow_succ]; have := hv.1; omega
          have hb' : (edges[t]'htl).2 < 2 ^ slots'.length := by rw [hlen', Nat.pow_succ]; have := hv.2.1; omega
          have hea : (⟨evalMask w0 slots' (edges[t]'htl).1, evalMask_lt hreal.w0_lt hsl' _⟩ : Fin (2 ^ d)) =
                     ⟨evalMask w0 slots (edges[t]'htl).1, evalMask_lt hreal.w0_lt hreal.slots_lt _⟩ :=
            Fin.ext (evalMask_append_of_lt w0 slots dir hv.1)
          have heb : (⟨evalMask w0 slots' (edges[t]'htl).2, evalMask_lt hreal.w0_lt hsl' _⟩ : Fin (2 ^ d)) =
                     ⟨evalMask w0 slots (edges[t]'htl).2, evalMask_lt hreal.w0_lt hreal.slots_lt _⟩ :=
            Fin.ext (evalMask_append_of_lt w0 slots dir hv.2.1)
          rw [hea, heb]; exact ⟨ha', hb', hv.2.2.1, hv.2.2.2⟩
        · have hteq : t = edges.length := by simp at ht; omega
          subst hteq
          have hge : (edges ++ [(cur, flipBit cur c)])[edges.length]'ht = (cur, flipBit cur c) := by simp
          have hgr : (ranks ++ [rkNew])[edges.length]'(by simp [hreal.len_eq]) = rkNew := by
            simp [← hreal.len_eq]
          dsimp only; rw [hge, hgr]; dsimp only
          have hea : (⟨evalMask w0 slots' cur, evalMask_lt hreal.w0_lt hsl' _⟩ : Fin (2 ^ d)) = uFin :=
            Fin.ext hev_cur
          have heb : (⟨evalMask w0 slots' (flipBit cur c), evalMask_lt hreal.w0_lt hsl' _⟩ : Fin (2 ^ d)) = vFin :=
            Fin.ext hev_fl
          rw [hea, heb]; exact ⟨hcur_lt', hfl_lt', hadj_uv, rfl⟩
    }

private theorem idxOf_map_of_inj {f : Nat → Nat} {xs : List Nat} {x : Nat}
    (hinj : ∀ a ∈ xs, f a = f x → a = x) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hax : a = x
    · subst hax; simp
    · have hfax : f a ≠ f x := fun h => hax (hinj a List.mem_cons_self h)
      rw [beq_false_of_ne hax, beq_false_of_ne hfax]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun b hb => hinj b (List.mem_cons_of_mem a hb))]

private theorem foldl_congr {α β : Type} {f g : α → β → α} {l : List β} {init : α}
    (h : ∀ acc, ∀ x ∈ l, f acc x = g acc x) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [h init a List.mem_cons_self]
    exact ih (fun acc x hx => h acc x (List.mem_cons_of_mem a hx))

private theorem sig_map_of_inj {f : Nat → Nat} {xs : List Nat}
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    sig (xs.map f) = sig xs := by
  unfold sig
  rw [List.foldl_map]
  apply foldl_congr
  intro acc x hx
  rw [idxOf_map_of_inj (fun a ha hfa => hinj a ha x hx hfa)]

private theorem left_map_of_inj {f : Nat → Nat} {xs : List Nat} {i : Nat}
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    left (xs.map f) i = left xs i := by
  unfold left
  rw [← List.map_take]
  exact sig_map_of_inj (fun a ha b hb =>
    hinj a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb))

private theorem right_map_of_inj {f : Nat → Nat} {xs : List Nat} {i : Nat}
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    right (xs.map f) i = right xs i := by
  unfold right
  rw [← List.map_drop]
  exact sig_map_of_inj (fun a ha b hb =>
    hinj a (List.mem_of_mem_drop ha) b (List.mem_of_mem_drop hb))

private def expectedPivot (skip : Option Nat) (k : Nat) : Option Nat :=
  match skip with
  | none => none
  | some i => if i < k then some i else none

private def coversGoal (ok : Nat → Bool) (rel : Nat → Nat → Bool)
    (skip : Option Nat) (w : List Nat) : Prop :=
  match skip with
  | none => ok (sig w) = true
  | some i => rel (left w i) (right w i) = true

private theorem verify_runs {d : Nat} {φ : EdgeOrdering (cubeGraph d)}
    {ok : Nat → Bool} {rel : Nat → Nat → Bool}
    (hno : ¬ HasIncPath (cubeGraph d) φ 6)
    {skip : Option Nat} {w0 : Nat} {k r : Nat} {x : Fin (2 ^ d)} {suf : List Nat}
    (hrun : Runs φ skip k r x suf) :
    ∀ {fuel : Nat} {word : List Nat} {cur : Nat} {slots : List Nat}
      {es : List (Nat × Nat)} {ranks : List Nat} {pre : List Nat}
      {pivot : Option Nat} {t : Tree},
      TraceRealized φ w0 slots es ranks →
      cur < 2 ^ slots.length →
      x.val = evalMask w0 slots cur →
      (∀ rk ∈ ranks, rk < r) →
      (∀ c ∈ word, c < slots.length) →
      pre = word.map (fun j => slots.getD j 0) →
      k = word.length →
      (∀ i, skip = some i → i < k + suf.length) →
      pivot = expectedPivot skip k →
      verify ok rel fuel word cur slots.length es pivot t = true →
      coversGoal ok rel skip (pre ++ suf) := by
  induction hrun with
  | nil k _ _ =>
    intro fuel word _ slots _ _ pre pivot t hreal _ _ _ hw_lt hpre _ hbound hpiv ht
    cases fuel with
    | zero => simp [verify] at ht
    | succ _ =>
      cases t with
      | stop _ _ =>
        simp only [verify] at ht
        exact False.elim (hno (checkKill_sound hreal ht))
      | more _ _ =>
        simp only [verify] at ht
        rcases Bool.and_eq_true_iff.mp ht with ⟨hgood, _⟩
        have hinj : ∀ a ∈ word, ∀ b ∈ word, slots.getD a 0 = slots.getD b 0 → a = b :=
          fun a ha b hb heq => (List.Nodup.getD_inj (hw_lt a ha) (hw_lt b hb) hreal.slots_nodup).mp heq
        cases skip with
        | none =>
          simp only [coversGoal, List.append_nil]
          simp only [hpiv, expectedPivot] at hgood
          rw [hpre, sig_map_of_inj hinj]
          exact hgood
        | some i =>
          simp only [coversGoal, List.append_nil]
          have hik : i < k := by
            have hb := hbound i rfl
            simp only [List.length_nil, Nat.add_zero] at hb
            exact hb
          simp only [hpiv, expectedPivot, ite_eq_left hik] at hgood
          rw [hpre, left_map_of_inj hinj, right_map_of_inj hinj]
          exact hgood
  | @step k r x y a w ha hy hr _ ih =>
    intro fuel word cur slots es ranks pre pivot t hreal hcur hx hranks hw_lt hpre hk hbound hpiv ht
    cases fuel with
    | zero => simp [verify] at ht
    | succ fuel =>
      cases t with
      | stop _ _ =>
        simp only [verify] at ht
        exact False.elim (hno (checkKill_sound hreal ht))
      | more walks forks =>
        simp only [verify] at ht
        rcases Bool.and_eq_true_iff.mp ht with ⟨_, hall⟩
        have hx_fin : x = ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩ :=
          Fin.ext hx
        have hy_fin : y = ⟨flipBit (evalMask w0 slots cur) a,
                           flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) ha⟩ :=
          Fin.ext (by rw [hy, hx])
        have hgt : ∀ rk ∈ ranks,
            rk < φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                        ⟨flipBit (evalMask w0 slots cur) a,
                         flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) ha⟩ := by
          intro rk hrk
          rw [← hx_fin, ← hy_fin]
          exact Nat.lt_of_lt_of_le (hranks rk hrk) hr
        rcases traceRealized_extend hreal hcur ha hgt with
          ⟨c, slots', hc_lt, hsl_len, hnot_used, hfl_lt, hpres, hev_fl, hsl_le, hsl_ext, ⟨hc', hsc⟩, hreal'⟩
        have hstep := List.all_eq_true.mp hall c (List.mem_range.mpr hc_lt)
        rw [hnot_used, Bool.false_or] at hstep
        rcases Bool.and_eq_true_iff.mp hstep with ⟨hwalk, hfork⟩
        have hranks' : ∀ rk ∈ ranks ++ [φ.rank ⟨evalMask w0 slots cur, evalMask_lt hreal.w0_lt hreal.slots_lt cur⟩
                                               ⟨flipBit (evalMask w0 slots cur) a,
                                                flipBit_lt (evalMask_lt hreal.w0_lt hreal.slots_lt cur) ha⟩],
            rk < φ.rank x y + 1 := by
          intro rk hrk
          rcases List.mem_append.mp hrk with h1 | h2
          · have := Nat.lt_of_lt_of_le (hranks rk h1) hr
            omega
          · rw [List.mem_singleton] at h2
            rw [h2, ← hx_fin, ← hy_fin]
            omega
        have hw_lt' : ∀ j ∈ word ++ [c], j < slots'.length := by
          intro j hj
          rcases List.mem_append.mp hj with h1 | h2
          · exact Nat.lt_of_lt_of_le (hw_lt j h1) hsl_le
          · rw [List.mem_singleton] at h2; subst h2; exact hc'
        have hpre' : pre ++ [a] = (word ++ [c]).map (fun j => slots'.getD j 0) := by
          have hmap : word.map (fun j => slots'.getD j 0) = pre := by
            rw [hpre]
            apply List.map_congr_left
            intro j hj
            have hj_lt : j < slots.length := hw_lt j hj
            have hj_lt' : j < slots'.length := Nat.lt_of_lt_of_le hj_lt hsl_le
            simp only [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hj_lt, List.getElem?_eq_getElem hj_lt',
                Option.getD_some]
            exact hsl_ext j hj_lt hj_lt'
          have hget_c : slots'.getD c 0 = a := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
            exact hsc
          rw [List.map_append, List.map_singleton, hmap, hget_c]
        have hk' : k + 1 = (word ++ [c]).length := by simp [hk]
        have hbound' : ∀ i, skip = some i → i < (k + 1) + w.length := by
          intro i hi
          have hb := hbound i hi
          simp only [List.length_cons] at hb
          omega
        have hpre_eq : pre ++ (a :: w) = (pre ++ [a]) ++ w := by simp [List.append_assoc]
        by_cases hskip : skip = some k
        · have hpiv_none : pivot = none := by
            simp only [hpiv, hskip, expectedPivot, ite_eq_right (Nat.lt_irrefl k)]
          simp only [hpiv_none] at hfork
          cases hf : forks[c]? with
          | none => rw [hf] at hfork; simp at hfork
          | some t' =>
            simp only [hf, ← hsl_len] at hfork
            have hcur' : cur < 2 ^ slots'.length :=
              Nat.lt_of_lt_of_le hcur (Nat.pow_le_pow_right (by omega) hsl_le)
            have hx' : (if skip = some k then x else y).val = evalMask w0 slots' cur := by
              rw [ite_eq_left hskip, hpres cur hcur]
              exact hx
            have hpiv' : some word.length = expectedPivot skip (k + 1) := by
              simp only [hskip, ← hk, expectedPivot, ite_eq_left (Nat.lt_succ_self k)]
            rw [hpre_eq]
            exact ih hreal' hcur' hx' hranks' hw_lt' hpre' hk' hbound' hpiv' hfork
        · cases hw : walks[c]? with
          | none => rw [hw] at hwalk; simp at hwalk
          | some t' =>
            simp only [hw, ← hsl_len] at hwalk
            have hy' : (if skip = some k then x else y).val = evalMask w0 slots' (flipBit cur c) := by
              rw [ite_eq_right hskip, hev_fl, hy, hx]
            have hpiv' : pivot = expectedPivot skip (k + 1) := by
              rw [hpiv]
              cases skip with
              | none => rfl
              | some i =>
                have hne : i ≠ k := fun h => hskip (by rw [h])
                by_cases hik : i < k
                · simp only [expectedPivot, ite_eq_left hik, ite_eq_left (show i < k + 1 by omega)]
                · simp only [expectedPivot, ite_eq_right hik, ite_eq_right (show ¬ i < k + 1 by omega)]
            rw [hpre_eq]
            exact ih hreal' hfl_lt hy' hranks' hw_lt' hpre' hk' hbound' hpiv' hwalk

theorem verify_sound {d : Nat} {φ : EdgeOrdering (cubeGraph d)}
    {ok : Nat → Bool} {rel : Nat → Nat → Bool} {fuel : Nat} {t : Tree}
    (hno : ¬ HasIncPath (cubeGraph d) φ 6)
    (ht : verify ok rel fuel [] 0 0 [] none t = true) :
    Covers φ ok rel := by
  have hreal0 : ∀ x : Fin (2 ^ d), TraceRealized φ x.val [] [] [] := fun x => {
    w0_lt := x.isLt
    slots_lt := fun _ h => by simp at h
    slots_nodup := List.nodup_nil
    len_eq := rfl
    ranks_inc := List.Pairwise.nil
    edges_valid := fun _ h => by simp at h
  }
  refine ⟨?_, ?_⟩
  · intro x w hrun
    exact verify_runs hno hrun (word := []) (cur := 0) (pre := []) (pivot := none)
      (hreal0 x) (by simp) rfl (fun _ h => by simp at h) (fun _ h => by simp at h) rfl rfl
      (fun _ h => by cases h) rfl ht
  · intro x w i hi hrun
    exact verify_runs hno hrun (word := []) (cur := 0) (pre := []) (pivot := none)
      (hreal0 x) (by simp) rfl (fun _ h => by simp at h) (fun _ h => by simp at h) rfl rfl
      (fun j hj => by cases hj; omega) (by simp [expectedPivot]) ht

end HypercubeAltitude.Fork
