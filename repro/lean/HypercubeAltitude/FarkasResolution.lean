-- Copyright (c) 2026 Keven Crick. SPDX-License-Identifier: Apache-2.0
import Init
namespace ExactCert.FarkasResolution
abbrev V := Nat → Int
def dot : Nat → V → V → Int
  | 0, _, _ => 0
  | n+1, a, b => dot n a b + a n * b n

def pair (u v : Int) : V := fun i => if i = 0 then u else v
def accept (a b y : V) : Bool := decide (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ dot 2 y a = 0 ∧ dot 2 y b < 0)

theorem checks : dot 2 (pair 3 4) (pair 7 9) = 57 ∧
    accept (pair 2 (-2)) (pair 1 (-3)) (pair 1 1) = true ∧
    accept (pair 2 (-3)) (pair 1 (-3)) (pair 1 1) = false ∧
    accept (pair 2 (-2)) (pair 1 (-1)) (pair 1 1) = false ∧
    accept (pair 2 2) (pair 3 1) (pair (-1) 1) = false ∧
    accept (pair 2 2) (pair 1 3) (pair 1 (-1)) = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
def res (a b : Clause) : Option Clause := match a,b with
  | (p,s)::xs, (q,t)::ys => if p = q ∧ s ≠ t then some (xs ++ ys) else none
  | _,_ => none

theorem signs : res [(1,true),(2,true)] [(1,false),(3,false)] = some [(2,true),(3,false)] ∧
    res [(1,false)] [(1,true)] = some [] ∧ res [(1,true)] [(1,true)] = none ∧
    res [(1,true)] [(2,false)] = none ∧ res [] [] = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

def Sat (w : Nat → Bool) (c : Clause) := ∃ l ∈ c, w l.1 = l.2

theorem appendRes (w : Nat → Bool) (p : Nat) (s : Bool) (xs ys : Clause)
    (a : Sat w ((p,s)::xs)) (b : Sat w ((p,!s)::ys)) : Sat w (xs ++ ys) := by
  simp only [Sat,List.mem_cons,List.mem_append] at *
  obtain ⟨l,hl,el⟩ := a
  obtain ⟨m,hm,em⟩ := b
  rcases hl with rfl | hl
  · rcases hm with rfl | hm
    · change w p = s at el
      change w p = (!s) at em
      cases s <;> simp [el] at em
    · exact ⟨m,.inr hm,em⟩
  · exact ⟨l,.inl hl,el⟩

inductive Derives (db : List Clause) : Clause → Prop where
  | input (c) : c ∈ db → Derives db c
  | step (p s xs ys) : Derives db ((p,s)::xs) → Derives db ((p,!s)::ys) → Derives db (xs ++ ys)

theorem chain (db : List Clause) (w : Nat → Bool) (h : ∀ c ∈ db, Sat w c)
    (c : Clause) (d : Derives db c) : Sat w c := by
  induction d with
  | input c hc => exact h c hc
  | step p s xs ys _ _ a b => exact appendRes w p s xs ys a b

theorem emptyClause (db : List Clause) (d : Derives db []) : ¬ ∃ w, ∀ c ∈ db, Sat w c := by
  rintro ⟨w,h⟩
  have e := chain db w h [] d
  simp [Sat] at e

theorem linear (n : Nat) (a b x : V) (c : Int) :
    dot n (fun i => a i + c * b i) x = dot n a x + c * dot n b x := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot,ih,Int.add_mul,Int.mul_add,Int.mul_assoc]
    omega

theorem dotZero (n : Nat) (a x : V) (z : ∀ i < n, a i = 0) : dot n a x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot,ih (fun i l => z i (by omega)),z n (by omega)]

theorem transpose (m n : Nat) (A : Nat → V) (y x : V) :
    dot m y (fun i => dot n (A i) x) = dot n (fun j => dot m y (fun i => A i j)) x := by
  induction m with
  | zero => exact (dotZero n _ x (fun _ _ => rfl)).symm
  | succ m ih =>
    rw [dot,ih]
    exact (linear n (fun j => dot m y (fun i => A i j)) (A m) x (y m)).symm

theorem mono (m : Nat) (y a b : V) (pos : ∀ i < m, 0 ≤ y i) (le : ∀ i < m, a i ≤ b i) :
    dot m y a ≤ dot m y b := by
  induction m with
  | zero => exact Int.le_refl _
  | succ m ih =>
    exact Int.add_le_add (ih (fun i l => pos i (by omega)) (fun i l => le i (by omega)))
      (Int.mul_le_mul_of_nonneg_left (le m (by omega)) (pos m (by omega)))

theorem farkas (m n : Nat) (A : Nat → V) (b y : V) (pos : ∀ i < m, 0 ≤ y i)
    (zero : ∀ j < n, dot m y (fun i => A i j) = 0) (neg : dot m y b < 0) :
    ¬ ∃ x : V, ∀ i < m, dot n (A i) x ≤ b i := by
  rintro ⟨x,h⟩
  have u := mono m y (fun i => dot n (A i) x) b pos h
  rw [transpose,dotZero n _ x zero] at u
  omega

theorem concrete (M : Int) :
    M * 3 ≤ 3*M ∧ (-M-1)*3 ≤ -3*M-3 ∧
    dot 2 (pair 1 1) (pair M (-M-1)) = -1 ∧ dot 2 (pair 1 1) (pair M (-M)) = 0 ∧
    dot 2 (pair 1 1) (pair (3*M) (-3*M-3)) = -3 := by
  simp [dot,pair] <;> omega
end ExactCert.FarkasResolution
