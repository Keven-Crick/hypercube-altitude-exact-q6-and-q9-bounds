import HypercubeAltitude.ForkSpec

namespace HypercubeAltitude.Fork

inductive Tree where
  | stop (vs ts : List Nat)
  | more (walks : List Tree) (forks : List Tree)

/-- Both lists in increasing direction-slot order, including a trivial dummy for any used edge. -/
def verify (ok : Nat → Bool) (rel : Nat → Nat → Bool) : Nat →
    List Nat → Nat → Nat → List (Nat × Nat) → Option Nat → Tree → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, word, cur, slots, es, pivot, tree =>
    match tree with
    | .stop vs ts => checkKill slots es vs ts
    | .more walks forks =>
      let good := match pivot with
        | none => ok (sig word)
        | some i => rel (left word i) (right word i)
      good && (List.range (slots+1)).all fun c =>
        let next := flipBit cur c
        let ns := if c == slots then slots+1 else slots
        let newEs := es ++ [(cur,next)]
        let ww := word ++ [c]
        edgeUsedBool es cur next ||
          ((match walks[c]? with
            | some t => verify ok rel fuel ww next ns newEs pivot t
            | none => false) &&
          (match pivot with
            | some _ => true
            | none => match forks[c]? with
              | some t => verify ok rel fuel ww cur ns newEs (some word.length) t
              | none => false))

end HypercubeAltitude.Fork
