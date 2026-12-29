import Init

/-!
# Finite Simple Graphs, Edge Orderings, Increasing Paths & Trails, and Altitude (`Graph`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Provides:
- `sumFin`, `countFin` (finite `Nat` sums and boolean counts over `Fin n`).
- `SimpleGraph n`: finite simple undirected graph on `Fin n` with decidable `Bool` adjacency.
- `deg`, `edgeCount`, `inducedEdges`, `edgesList`, Handshaking Lemma `sum_deg_eq_two_edgeCount`.
- `IsRegular`, `IsBipartite`, `IsK23Free`.
- `EdgeOrdering G`, `IsIncTrail`, `IsIncPath`, `HasIncPath`, `HasAltitudeGe`, `HasAltitudeLe`,
  `HasExactAltitude`.
- `altitude_ge_subgraph`, `altitude_ge_of_iso`, `altitude_le_of_iso`, and
  `altitude_le_of_proper_weak_ordering` (tie-breaking lemma for proper weak orderings).
-/

namespace HypercubeAltitude

/-! ## Finite Sums and Counts over `Fin n` -/

/-- Sum of `f : Fin n → Nat`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Count of indices `i : Fin n` with `p i = true`. -/
def countFin (n : Nat) (p : Fin n → Bool) : Nat :=
  sumFin n (fun i => if p i then 1 else 0)

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => unfold sumFin; rw [ih, Nat.succ_mul]

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold sumFin
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_mul_left (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    unfold sumFin
    rw [ih (fun i => f i.castSucc), Nat.mul_add]

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp only [sumFin]
    symm
    rw [sumFin_const, Nat.mul_zero]
  | succ m ih =>
    dsimp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_ite_eq (n : Nat) (k : Fin n) (f : Fin n → Nat) :
    sumFin n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold sumFin
    by_cases hk : k = ⟨n, Nat.lt_succ_self n⟩
    · subst hk
      simp only [↓reduceIte]
      have h0 : sumFin n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then f i.castSucc else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · rw [sumFin_const, Nat.mul_zero]
        · intro i
          have hne : i.castSucc ≠ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) := by
            intro he; have := congrArg Fin.val he; dsimp at this; have := i.isLt; omega
          simp only [hne, ↓reduceIte]
      rw [h0, Nat.zero_add]
    · have hlt : k.val < n := by
        have hne : k.val ≠ n := fun h => hk (Fin.ext h)
        have := k.isLt; omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := fun h => hk h.symm
      simp only [hne_last, ↓reduceIte, Nat.add_zero]
      have hsame : sumFin n (fun i : Fin n => if i.castSucc = k then f i.castSucc else 0) =
                   sumFin n (fun i : Fin n => if i = k' then f i.castSucc else 0) := by
        apply sumFin_congr; intro i
        have hcast : k'.castSucc = k := Fin.ext rfl
        have hiff : i.castSucc = k ↔ i = k' :=
          ⟨fun h => Fin.ext (by have := congrArg Fin.val h; exact this),
           fun h => by subst h; exact hcast⟩
        by_cases hi : i = k'
        · subst hi; simp only [hcast, ↓reduceIte]
        · have hi' : i.castSucc ≠ k := fun h => hi (hiff.mp h)
          simp only [hi, hi', ↓reduceIte]
      rw [hsame, ih k' (fun i => f i.castSucc)]
      rfl

theorem sumFin_le_of_eq_all {n c : Nat} {f : Fin n → Nat}
    (hle : ∀ i, f i ≤ c) (hsum : sumFin n f = n * c) :
    ∀ i, f i = c := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    unfold sumFin at hsum
    rw [Nat.succ_mul] at hsum
    have hprev_le : sumFin n (fun i => f i.castSucc) ≤ n * c := by
      rw [← sumFin_const n c]
      exact sumFin_le (fun i => hle i.castSucc)
    have hlast_le : f ⟨n, Nat.lt_succ_self n⟩ ≤ c := hle ⟨n, Nat.lt_succ_self n⟩
    have hprev_eq : sumFin n (fun i => f i.castSucc) = n * c := by omega
    have hlast_eq : f ⟨n, Nat.lt_succ_self n⟩ = c := by omega
    intro i
    by_cases hi : i.val < n
    · exact ih (fun j => hle j.castSucc) hprev_eq ⟨i.val, hi⟩
    · have hin : i.val = n := by have hlt : i.val < n + 1 := i.isLt; omega
      have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin
      rw [heq]; exact hlast_eq

theorem exists_ge_of_sumFin_gt {n c : Nat} {f : Fin n → Nat}
    (hsum : n * c < sumFin n f) : ∃ i : Fin n, c < f i := by
  induction n with
  | zero => simp [sumFin] at hsum
  | succ n ih =>
    unfold sumFin at hsum
    rw [Nat.succ_mul] at hsum
    by_cases hlast : c < f ⟨n, Nat.lt_succ_self n⟩
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    · have hprev : n * c < sumFin n (fun i => f i.castSucc) := by omega
      rcases ih hprev with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩

theorem sumFin_add_split (m n : Nat) (f : Fin (m + n) → Nat) :
    sumFin (m + n) f =
    sumFin m (fun i => f ⟨i.val, by have := i.isLt; omega⟩) +
    sumFin n (fun j => f ⟨m + j.val, by have := j.isLt; omega⟩) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    have h1 : sumFin (m + (n + 1)) f =
        sumFin (m + n) (fun i => f i.castSucc) + f ⟨m + n, Nat.lt_succ_self _⟩ := rfl
    rw [h1, ih (fun i => f i.castSucc)]
    dsimp only [sumFin]
    rw [Nat.add_assoc]; rfl

theorem countFin_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    countFin n p = countFin n q :=
  sumFin_congr fun i => by rw [h i]

theorem countFin_le_n (n : Nat) (p : Fin n → Bool) : countFin n p ≤ n := by
  unfold countFin
  have h1 : sumFin n (fun i => if p i then 1 else 0) ≤ sumFin n (fun _ => 1) :=
    sumFin_le (fun i => by cases p i <;> simp)
  rw [sumFin_const, Nat.mul_one] at h1; exact h1

/-- Bijection invariance of `sumFin`. -/
theorem sumFin_reindex {n : Nat} (e : Fin n → Fin n) (eInv : Fin n → Fin n)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j) (f : Fin n → Nat) :
    sumFin n (fun i => f (e i)) = sumFin n f := by
  have h1 : sumFin n (fun i => f (e i)) =
            sumFin n (fun i => sumFin n (fun j => if j = e i then f j else 0)) := by
    apply sumFin_congr; intro i
    exact (sumFin_ite_eq n (e i) f).symm
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro j
  have h2 : sumFin n (fun i => if j = e i then f j else 0) =
            sumFin n (fun i => if i = eInv j then f j else 0) := by
    apply sumFin_congr; intro i
    have hiff : j = e i ↔ i = eInv j :=
      ⟨fun h => by rw [h, hl], fun h => by rw [h, hr]⟩
    by_cases hc : i = eInv j
    · subst hc; simp only [hr, ↓reduceIte]
    · have hc' : j ≠ e i := fun h => hc (hiff.mp h)
      simp only [hc, hc', ↓reduceIte]
  rw [h2, sumFin_ite_eq]

/-! ## Finite Simple Graphs -/

/-- A finite simple undirected graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ v, adj v v = false

namespace SimpleGraph

/-- Degree of vertex `v` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  countFin n (fun u => G.adj v u)

/-- Number of undirected edges `{u, v}` in `G` (counted with `u.val < v.val`). -/
def edgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  sumFin n (fun u => sumFin n (fun v => if u.val < v.val && G.adj u v then 1 else 0))

/-- Number of undirected edges of `G` with both endpoints in subset `S : Fin n → Bool`. -/
def inducedEdges {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : Nat :=
  sumFin n (fun u => sumFin n (fun v =>
    if u.val < v.val && S u && S v && G.adj u v then 1 else 0))

/-- Handshaking Lemma: `∑_v deg G v = 2 * edgeCount G`. -/
theorem sum_deg_eq_two_edgeCount {n : Nat} (G : SimpleGraph n) :
    sumFin n (fun u => G.deg u) = 2 * G.edgeCount := by
  unfold deg countFin edgeCount
  have h1 : ∀ u v : Fin n,
      (if G.adj u v then 1 else 0) =
      (if u.val < v.val && G.adj u v then 1 else 0) +
      (if v.val < u.val && G.adj v u then 1 else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [G.irrefl]
    · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rw [G.symm v u]
      cases G.adj u v with
      | false => simp
      | true =>
        by_cases hlt : u.val < v.val
        · have hngt : ¬ (v.val < u.val) := by omega
          simp [hlt, hngt]
        · have hgt : v.val < u.val := by omega
          simp [hlt, hgt]
  have hsplit : sumFin n (fun u => sumFin n (fun v => if G.adj u v then 1 else 0)) =
      sumFin n (fun u => sumFin n (fun v => if u.val < v.val && G.adj u v then 1 else 0)) +
      sumFin n (fun u => sumFin n (fun v => if v.val < u.val && G.adj v u then 1 else 0)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_add]
    apply sumFin_congr; intro v
    exact h1 u v
  rw [hsplit, sumFin_swap n n (fun u v => if v.val < u.val && G.adj v u then 1 else 0)]
  omega

/-- Double-counting induced edges: `∑_{u, v} [S u ∧ S v ∧ adj u v] = 2 * inducedEdges G S`. -/
theorem sum_induced_eq_two_inducedEdges {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) :
    sumFin n (fun u => sumFin n (fun v => if S u && S v && G.adj u v then 1 else 0)) =
    2 * G.inducedEdges S := by
  unfold inducedEdges
  have h1 : ∀ u v : Fin n,
      (if S u && S v && G.adj u v then 1 else 0) =
      (if u.val < v.val && S u && S v && G.adj u v then 1 else 0) +
      (if v.val < u.val && S v && S u && G.adj v u then 1 else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [G.irrefl]
    · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rw [G.symm v u]
      cases S u <;> cases S v <;> cases G.adj u v <;> try (simp; done)
      by_cases hlt : u.val < v.val
      · have hngt : ¬ (v.val < u.val) := by omega
        simp [hlt, hngt]
      · have hgt : v.val < u.val := by omega
        simp [hlt, hgt]
  have hsplit : sumFin n (fun u => sumFin n (fun v => if S u && S v && G.adj u v then 1 else 0)) =
      sumFin n (fun u => sumFin n (fun v => if u.val < v.val && S u && S v && G.adj u v then 1 else 0)) +
      sumFin n (fun u => sumFin n (fun v => if v.val < u.val && S v && S u && G.adj v u then 1 else 0)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_add]
    apply sumFin_congr; intro v
    exact h1 u v
  rw [hsplit, sumFin_swap n n (fun u v => if v.val < u.val && S v && S u && G.adj v u then 1 else 0)]
  omega

/-- `G` is `d`-regular. -/
def IsRegular {n : Nat} (G : SimpleGraph n) (d : Nat) : Prop :=
  ∀ v : Fin n, G.deg v = d

theorem two_edgeCount_of_regular {n d : Nat} {G : SimpleGraph n} (hreg : G.IsRegular d) :
    2 * G.edgeCount = n * d := by
  rw [← G.sum_deg_eq_two_edgeCount, sumFin_congr hreg, sumFin_const]

/-- `G` is bipartite (admits a proper 2-coloring). -/
def IsBipartite {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ col : Fin n → Bool, ∀ u v, G.adj u v = true → col u ≠ col v

/-- `G` contains no `K_{2,3}` subgraph (any two distinct vertices have at most 2 common neighbors). -/
def IsK23Free {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u1 u2 v1 v2 v3 : Fin n,
    u1 ≠ u2 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
    G.adj u1 v1 = true → G.adj u1 v2 = true → G.adj u1 v3 = true →
    G.adj u2 v1 = true → G.adj u2 v2 = true → G.adj u2 v3 = true → False

/-- `G` has the unique-4-cycle property (implies `IsK23Free`, holds for every hypercube `Q_d`). -/
theorem isK23Free_of_two_common_nbrs {n : Nat} {G : SimpleGraph n}
    (h : ∀ u1 u2 v1 v2 v3 : Fin n, u1 ≠ u2 → v1 ≠ v2 →
      G.adj u1 v1 = true → G.adj u1 v2 = true → G.adj u1 v3 = true →
      G.adj u2 v1 = true → G.adj u2 v2 = true → G.adj u2 v3 = true →
      v3 = v1 ∨ v3 = v2) :
    G.IsK23Free := by
  intro u1 u2 v1 v2 v3 hu h12 h13 h23 a1 a2 a3 b1 b2 b3
  rcases h u1 u2 v1 v2 v3 hu h12 a1 a2 a3 b1 b2 b3 with rfl | rfl
  · exact h13 rfl
  · exact h23 rfl

/-- Graph isomorphism `G ≃ H`. -/
structure Iso {m n : Nat} (G : SimpleGraph m) (H : SimpleGraph n) where
  toFun : Fin m → Fin n
  invFun : Fin n → Fin m
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ u v, H.adj (toFun u) (toFun v) = G.adj u v

/-- Subgraph embedding `H ↪ G`. -/
structure Embedding {m n : Nat} (H : SimpleGraph m) (G : SimpleGraph n) where
  toFun : Fin m → Fin n
  inj : ∀ u v, toFun u = toFun v → u = v
  map_adj : ∀ u v, H.adj u v = true → G.adj (toFun u) (toFun v) = true

end SimpleGraph

/-! ## Edge Orderings, Increasing Trails & Paths, and Altitude -/

/-- An edge-ordering of `G`: symmetric `Nat` rank function injective on unordered edges of `G`. -/
structure EdgeOrdering {n : Nat} (G : SimpleGraph n) where
  rank : Fin n → Fin n → Nat
  symm : ∀ u v, rank u v = rank v u
  inj : ∀ u1 v1 u2 v2,
    G.adj u1 v1 = true → G.adj u2 v2 = true →
    rank u1 v1 = rank u2 v2 →
    (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2)

/-- Strictly increasing walk (trail) `ws = [w_0, w_1, ..., w_L]` in `(G, φ)` of length `L = ws.length - 1`. -/
def IsIncTrail {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | [u, v] => G.adj u v = true
  | u :: v :: w :: rest =>
    G.adj u v = true ∧ φ.rank u v < φ.rank v w ∧ IsIncTrail G φ (v :: w :: rest)

/-- Strictly increasing simple path in `(G, φ)`. -/
def IsIncPath {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) (ws : List (Fin n)) : Prop :=
  IsIncTrail G φ ws ∧ ws.Nodup

/-- `(G, φ)` contains an increasing simple path with `k` edges (`k + 1` vertices). -/
def HasIncPath {n : Nat} (G : SimpleGraph n) (φ : EdgeOrdering G) (k : Nat) : Prop :=
  ∃ ws : List (Fin n), IsIncPath G φ ws ∧ ws.length = k + 1

/-- Lower bound on altitude: `f(G) ≥ k` (every edge-ordering of `G` has a `k`-edge increasing path). -/
def HasAltitudeGe {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∀ φ : EdgeOrdering G, HasIncPath G φ k

/-- Upper bound on altitude: `f(G) ≤ k` (some edge-ordering of `G` has no `(k + 1)`-edge increasing path). -/
def HasAltitudeLe {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ φ : EdgeOrdering G, ¬ HasIncPath G φ (k + 1)

/-- Exact altitude: `f(G) = k`. -/
def HasExactAltitude {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  HasAltitudeGe G k ∧ HasAltitudeLe G k

/-! ## Basic Structural Lemmas on Trails, Paths, and Altitude -/

theorem isIncTrail_tail {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {u v : Fin n} {rest : List (Fin n)}
    (h : IsIncTrail G φ (u :: v :: rest)) : IsIncTrail G φ (v :: rest) := by
  cases rest with
  | nil => trivial
  | cons w tl => exact h.2.2

theorem isIncTrail_head_adj {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {u v : Fin n} {rest : List (Fin n)}
    (h : IsIncTrail G φ (u :: v :: rest)) : G.adj u v = true := by
  cases rest with
  | nil => exact h
  | cons w tl => exact h.1

theorem isIncTrail_take {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {ws : List (Fin n)} (h : IsIncTrail G φ ws) (m : Nat) (hm : 1 ≤ m) :
    IsIncTrail G φ (ws.take m) := by
  induction ws generalizing m with
  | nil => exact False.elim h
  | cons u tl ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => simp [List.take, IsIncTrail]
      | succ m'' =>
        cases tl with
        | nil => simp [List.take, IsIncTrail]
        | cons v tl2 =>
          cases m'' with
          | zero =>
            simp only [List.take]
            exact isIncTrail_head_adj h
          | succ m''' =>
            cases tl2 with
            | nil => simp only [List.take]; exact h
            | cons w tl3 =>
              simp only [List.take]
              exact ⟨h.1, h.2.1, ih h.2.2 (m''' + 2) (by omega)⟩

theorem isIncPath_drop {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {ws : List (Fin n)} (h : IsIncPath G φ ws) (m : Nat) (hm : m < ws.length) :
    IsIncPath G φ (ws.drop m) := by
  induction m generalizing ws with
  | zero => simpa using h
  | succ m ih =>
    cases ws with
    | nil => simp at hm
    | cons u tl =>
      cases tl with
      | nil => simp at hm
      | cons v tl2 =>
        have htr : IsIncTrail G φ (v :: tl2) := isIncTrail_tail h.1
        have hnd : (v :: tl2).Nodup := (List.nodup_cons.mp h.2).2
        have hm' : m < (v :: tl2).length := by simp at hm ⊢; omega
        exact ih ⟨htr, hnd⟩ hm'

theorem hasIncPath_mono {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {k1 k2 : Nat} (hle : k1 ≤ k2) (h : HasIncPath G φ k2) : HasIncPath G φ k1 := by
  rcases h with ⟨ws, ⟨htr, hnd⟩, hlen⟩
  refine ⟨ws.take (k1 + 1), ⟨isIncTrail_take htr (k1 + 1) (by omega), ?_⟩, ?_⟩
  · exact hnd.sublist (List.take_sublist (k1 + 1) ws)
  · rw [List.length_take]; omega

theorem altitude_ge_mono_k {n : Nat} {G : SimpleGraph n} {k1 k2 : Nat}
    (hle : k1 ≤ k2) (h : HasAltitudeGe G k2) : HasAltitudeGe G k1 :=
  fun φ => hasIncPath_mono hle (h φ)

theorem altitude_le_mono_k {n : Nat} {G : SimpleGraph n} {k1 k2 : Nat}
    (hle : k1 ≤ k2) (h : HasAltitudeLe G k1) : HasAltitudeLe G k2 := by
  rcases h with ⟨φ, hno⟩
  exact ⟨φ, fun h2 => hno (hasIncPath_mono (by omega) h2)⟩

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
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

private theorem isIncTrail_map_of_hom {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    {φH : EdgeOrdering H} {φG : EdgeOrdering G} (f : Fin m → Fin n)
    (hadj : ∀ u v, H.adj u v = true → G.adj (f u) (f v) = true)
    (hrk : ∀ u v, φH.rank u v = φG.rank (f u) (f v))
    {ws : List (Fin m)} (htr : IsIncTrail H φH ws) :
    IsIncTrail G φG (ws.map f) := by
  induction ws with
  | nil => exact False.elim htr
  | cons u tl ih =>
    cases tl with
    | nil => trivial
    | cons v tl2 =>
      cases tl2 with
      | nil => exact hadj u v htr
      | cons w tl3 =>
        refine ⟨hadj u v htr.1, ?_, ih htr.2.2⟩
        rw [← hrk u v, ← hrk v w]; exact htr.2.1

private theorem isIncTrail_adj_getElem {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {ws : List (Fin n)} (htr : IsIncTrail G φ ws) :
    ∀ t (ht : t + 1 < ws.length), G.adj (ws[t]'(by omega)) (ws[t + 1]'ht) = true := by
  induction ws with
  | nil => exact False.elim htr
  | cons u tl ih =>
    intro t ht
    cases tl with
    | nil => simp at ht
    | cons v tl2 =>
      cases t with
      | zero => exact isIncTrail_head_adj htr
      | succ t' => exact ih (isIncTrail_tail htr) t' (by simp at ht ⊢; omega)

private theorem isIncTrail_rank_getElem {n : Nat} {G : SimpleGraph n} {φ : EdgeOrdering G}
    {ws : List (Fin n)} (htr : IsIncTrail G φ ws) :
    ∀ t (ht : t + 2 < ws.length),
      φ.rank (ws[t]'(by omega)) (ws[t + 1]'(by omega)) <
      φ.rank (ws[t + 1]'(by omega)) (ws[t + 2]'ht) := by
  induction ws with
  | nil => exact False.elim htr
  | cons u tl ih =>
    intro t ht
    cases tl with
    | nil => simp at ht
    | cons v tl2 =>
      cases tl2 with
      | nil => simp at ht; omega
      | cons w tl3 =>
        cases t with
        | zero => exact htr.2.1
        | succ t' => exact ih htr.2.2 t' (by simp at ht ⊢; omega)

private theorem nodup_getElem_ne {α : Type} {l : List α} (hnd : l.Nodup) :
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i]'hi ≠ l[j]'hj := by
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons a tl ih =>
    intro i j hi hj hne
    rcases List.nodup_cons.mp hnd with ⟨hna, htl⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        intro heq
        dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : tl[j']'(by simp at hj; omega) ∈ tl := List.getElem_mem _
        exact hna (heq ▸ hmem)
    | succ i' =>
      cases j with
      | zero =>
        intro heq
        dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : tl[i']'(by simp at hi; omega) ∈ tl := List.getElem_mem _
        exact hna (heq.symm ▸ hmem)
      | succ j' =>
        exact ih htl (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- Subgraph monotonicity: if `H ↪ G` and `f(H) ≥ k`, then `f(G) ≥ k` (Kulamarva Lemma 6). -/
theorem altitude_ge_subgraph {m n k : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (emb : H.Embedding G) (hH : HasAltitudeGe H k) : HasAltitudeGe G k := by
  intro φG
  let φH : EdgeOrdering H := {
    rank := fun u v => φG.rank (emb.toFun u) (emb.toFun v)
    symm := fun u v => φG.symm _ _
    inj := fun u1 v1 u2 v2 h1 h2 hr => by
      have h := φG.inj _ _ _ _ (emb.map_adj _ _ h1) (emb.map_adj _ _ h2) hr
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · left; exact ⟨emb.inj _ _ a, emb.inj _ _ b⟩
      · right; exact ⟨emb.inj _ _ a, emb.inj _ _ b⟩
  }
  rcases hH φH with ⟨ws, ⟨htr, hnd⟩, hlen⟩
  refine ⟨ws.map emb.toFun, ⟨?_, nodup_map_of_inj emb.inj hnd⟩, by rw [List.length_map, hlen]⟩
  exact isIncTrail_map_of_hom emb.toFun emb.map_adj (fun _ _ => rfl) htr

/-- Isomorphism invariance of `HasAltitudeGe` and `HasAltitudeLe`. -/
theorem altitude_ge_of_iso {m n k : Nat} {G : SimpleGraph m} {H : SimpleGraph n}
    (iso : G.Iso H) (hG : HasAltitudeGe G k) : HasAltitudeGe H k :=
  altitude_ge_subgraph
    { toFun := iso.toFun
      inj := fun u v h => by rw [← iso.left_inv u, ← iso.left_inv v, h]
      map_adj := fun u v h => by rw [iso.map_adj]; exact h } hG

theorem altitude_le_of_iso {m n k : Nat} {G : SimpleGraph m} {H : SimpleGraph n}
    (iso : G.Iso H) (hG : HasAltitudeLe G k) : HasAltitudeLe H k := by
  rcases hG with ⟨φG, hno⟩
  let φH : EdgeOrdering H := {
    rank := fun u v => φG.rank (iso.invFun u) (iso.invFun v)
    symm := fun u v => φG.symm _ _
    inj := fun u1 v1 u2 v2 h1 h2 hr => by
      have ha1 : G.adj (iso.invFun u1) (iso.invFun v1) = true := by
        rw [← iso.map_adj, iso.right_inv, iso.right_inv]; exact h1
      have ha2 : G.adj (iso.invFun u2) (iso.invFun v2) = true := by
        rw [← iso.map_adj, iso.right_inv, iso.right_inv]; exact h2
      rcases φG.inj _ _ _ _ ha1 ha2 hr with ⟨a, b⟩ | ⟨a, b⟩
      · left; exact ⟨by rw [← iso.right_inv u1, ← iso.right_inv u2, a],
                     by rw [← iso.right_inv v1, ← iso.right_inv v2, b]⟩
      · right; exact ⟨by rw [← iso.right_inv u1, ← iso.right_inv v2, a],
                      by rw [← iso.right_inv v1, ← iso.right_inv u2, b]⟩
  }
  refine ⟨φH, fun hH => hno ?_⟩
  rcases hH with ⟨ws, ⟨htr, hnd⟩, hlen⟩
  refine ⟨ws.map iso.invFun, ⟨?_, nodup_map_of_inj (fun u v h => by rw [← iso.right_inv u, ← iso.right_inv v, h]) hnd⟩,
          by rw [List.length_map, hlen]⟩
  exact isIncTrail_map_of_hom iso.invFun
    (fun u v h => by rw [← iso.map_adj, iso.right_inv, iso.right_inv]; exact h)
    (fun _ _ => rfl) htr

/-- Proper weak ordering lemma (Kulamarva Lemma 7): any symmetric map `ρ : Fin n → Fin n → Nat`
that assigns distinct values to adjacent edges and admits no strictly `ρ`-increasing `(k + 1)`-path
lifts via lexicographic tie-breaking to an injective `EdgeOrdering G` witnessing `HasAltitudeLe G k`! -/
theorem altitude_le_of_proper_weak_ordering {n k : Nat} (G : SimpleGraph n)
    (ρ : Fin n → Fin n → Nat)
    (hsymm : ∀ u v, ρ u v = ρ v u)
    (hprop : ∀ u v w, G.adj u v = true → G.adj v w = true → u ≠ w → ρ u v ≠ ρ v w)
    (hno : ∀ ws : List (Fin n), ws.length = k + 2 → ws.Nodup →
      (∀ t (ht : t + 1 < ws.length), G.adj (ws[t]'(by omega)) (ws[t + 1]'ht) = true) →
      (∀ t (ht : t + 2 < ws.length), ρ (ws[t]'(by omega)) (ws[t + 1]'(by omega)) <
                                     ρ (ws[t + 1]'(by omega)) (ws[t + 2]'ht)) → False) :
    HasAltitudeLe G k := by
  let M := n * n + 1
  let tie : Fin n → Fin n → Nat := fun u v => min u.val v.val * n + max u.val v.val
  have htie_lt : ∀ u v : Fin n, tie u v < M := fun u v => by
    dsimp only [tie, M]
    have hu := u.isLt; have hv := v.isLt
    have hmn : min u.val v.val + 1 ≤ n := by omega
    have hmx : max u.val v.val < n := by omega
    have h1 : (min u.val v.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hmn
    have h2 : (min u.val v.val + 1) * n = min u.val v.val * n + n := Nat.succ_mul _ n
    omega
  have htie_symm : ∀ u v : Fin n, tie u v = tie v u := fun u v => by
    dsimp only [tie]; rw [Nat.min_comm, Nat.max_comm]
  let φ : EdgeOrdering G := {
    rank := fun u v => ρ u v * M + tie u v
    symm := fun u v => by rw [hsymm u v, htie_symm u v]
    inj := fun u1 v1 u2 v2 _ _ hr => by
      have hM : 0 < M := by dsimp only [M]; omega
      have hmod : ∀ a b, b < M → (a * M + b) % M = b := fun a b hb => by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have htie_eq : tie u1 v1 = tie u2 v2 := by
        have hm := congrArg (· % M) hr
        rw [hmod _ _ (htie_lt u1 v1), hmod _ _ (htie_lt u2 v2)] at hm
        exact hm
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le u1.val) u1.isLt
      have hmx1 : max u1.val v1.val < n := by have := u1.isLt; have := v1.isLt; omega
      have hmx2 : max u2.val v2.val < n := by have := u2.isLt; have := v2.isLt; omega
      have hmin_eq : min u1.val v1.val = min u2.val v2.val := by
        have hd := congrArg (· / n) htie_eq
        dsimp only [tie] at hd
        rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hmx1, Nat.add_zero,
            Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hmx2, Nat.add_zero] at hd
        exact hd
      have hmax_eq : max u1.val v1.val = max u2.val v2.val := by
        have hm := congrArg (· % n) htie_eq
        dsimp only [tie] at hm
        rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hmx1,
            Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hmx2] at hm
        exact hm
      by_cases h1 : u1.val ≤ v1.val <;> by_cases h2 : u2.val ≤ v2.val
      · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  }
  refine ⟨φ, fun ⟨ws, ⟨htr, hnd⟩, hlen⟩ => ?_⟩
  have hadj := isIncTrail_adj_getElem htr
  have hrk := isIncTrail_rank_getElem htr
  have hlt : ∀ t (ht : t + 2 < ws.length),
      ρ (ws[t]'(by omega)) (ws[t + 1]'(by omega)) <
      ρ (ws[t + 1]'(by omega)) (ws[t + 2]'ht) := by
    intro t ht
    have hstep := hrk t ht
    have hne : ws[t]'(by omega) ≠ ws[t + 2]'ht :=
      nodup_getElem_ne hnd (by omega) ht (by omega)
    let r1 := ρ (ws[t]'(by omega)) (ws[t + 1]'(by omega))
    let r2 := ρ (ws[t + 1]'(by omega)) (ws[t + 2]'ht)
    have hρne : r1 ≠ r2 := hprop _ _ _ (hadj t (by omega)) (hadj (t + 1) ht) hne
    have hlt1 := htie_lt (ws[t]'(by omega)) (ws[t + 1]'(by omega))
    have hlt2 := htie_lt (ws[t + 1]'(by omega)) (ws[t + 2]'ht)
    dsimp only [φ] at hstep
    by_cases hgt : r2 < r1
    · have hmul : (r2 + 1) * M ≤ r1 * M := Nat.mul_le_mul_right M hgt
      rw [Nat.succ_mul] at hmul
      change r1 * M + tie (ws[t]'(by omega)) (ws[t + 1]'(by omega)) <
             r2 * M + tie (ws[t + 1]'(by omega)) (ws[t + 2]'ht) at hstep
      omega
    · change r1 < r2; omega
  exact hno ws hlen hnd hadj hlt

end HypercubeAltitude
