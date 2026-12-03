import Mathlib.Logic.Relation

/-!
# Abstract Turing machine

Directions, the two states, the 18-symbol alphabet (blank = Cephalid), the
transition function (`none` = halt), configurations, `step`, and `Halts`.

Layout of this file:
1. Generic machines: `Dir`, `Machine`, `Config`, `step`, `Halts`.
2. Rogozhin's (2,18) UTM: `State`, `Sym`, `blank`, `table`.

Sourced from "Rogozhin's program" in Table II of the paper.
-/

namespace MTG

/-! ## 1. Generic machine -/

/-- Head movement direction. -/
inductive Dir where | L | R
  deriving DecidableEq, Repr

/-- A Turing machine with tape alphabet `Alphabet` and set of states `States`.
`transition q a = none` means the machine halts when reading `a` in state `q`. -/
structure Machine (Alphabet States : Type) where
  blank : Alphabet
  transition : States → Alphabet → Option (Alphabet × Dir × States)

/-- A configuration. Both sides of the tape are listed **nearest the head first**;
cells beyond the end of a list are blank. -/
structure Config (Alphabet States : Type) where
  state : States
  left : List Alphabet
  head : Alphabet
  right : List Alphabet
  deriving DecidableEq, Repr

namespace Machine

variable {Alphabet States : Type}

/-- One step of the machine; `none` if it halts.
Write the new symbol under the head, then move. Moving off the end of a side
pulls in `M.blank`. -/
def step (M : Machine Alphabet States) (c : Config Alphabet States) :
    Option (Config Alphabet States) :=
  match M.transition c.state c.head with
  | none => none
  | some (out_sym, .L, next_state) =>
    some {
      state := next_state
      left := List.tail c.left
      head := List.headD c.left M.blank
      right := out_sym :: c.right
    }
  | some (out_sym, .R, next_state) =>
    some {
      state := next_state
      left := out_sym :: c.left
      head := List.headD c.right M.blank
      right := List.tail c.right
    }

/-- The step relation, for use with `Relation.ReflTransGen`:
stepping `M` from `c` gives `c'`. -/
def Step (M : Machine Alphabet States) (c c' : Config Alphabet States) : Prop :=
  M.step c = some c'

/-- `M` halts from `c`: it reaches a configuration with no step. -/
def Halts (M : Machine Alphabet States) (c : Config Alphabet States) : Prop :=
  ∃ c', Relation.ReflTransGen M.Step c c' ∧ M.step c' = none

end Machine

/-! ## 2. Rogozhin's (2,18) UTM -/

/-- The two states (q1 = paper's State A, q2 = State B). -/
inductive State where | q1 | q2
  deriving DecidableEq, Repr

/-- The 18 tape symbols. -/
inductive Sym where
  | one | oneR | oneL | one1R | one1L
  | b | bR | bL | b1R | b1L | b2 | b3
  | c | cR | cL | c1R | c1L | c2
  deriving DecidableEq, Repr

/-- The blank symbol (Rogozhin's 1←, creature type Cephalid). -/
def blank : Sym := .oneL

/-- Rogozhin's transition table, transcribed from the left half of Table II.
Exactly one row (q1, c1L) is `none`. -/
def table : State → Sym → Option (Sym × Dir × State)
  | .q1, .one => some (.c2, .L, .q1)
  | .q1, .oneR => some (.one1L, .R, .q1)
  | .q1, .oneL => some (.c2, .L, .q1)
  | .q1, .one1R => some (.one, .R, .q1)
  | .q1, .one1L => some (.one1R, .L, .q1)
  | .q1, .b => some (.bL, .R, .q1)
  | .q1, .bR => some (.b1L, .R, .q1)
  | .q1, .bL => some (.b, .L, .q1)
  | .q1, .b1R => some (.b, .R, .q1)
  | .q1, .b1L => some (.b1R, .L, .q1)
  | .q1, .b2 => some (.b3, .L, .q2)
  | .q1, .b3 => some (.b1R, .L, .q2)
  | .q1, .c => some (.oneR, .L, .q2)
  | .q1, .cR => some (.cL, .R, .q1)
  | .q1, .cL => some (.c1R, .L, .q1)
  | .q1, .c1R => some (.c1L, .R, .q2)
  | .q1, .c1L => none
  | .q1, .c2 => some (.oneL, .R, .q1)
  | .q2, .one => some (.oneL, .R, .q2)
  | .q2, .oneR => some (.oneL, .R, .q2)
  | .q2, .oneL => some (.oneR, .L, .q2)
  | .q2, .one1R => some (.one1L, .R, .q2)
  | .q2, .one1L => some (.one, .L, .q2)
  | .q2, .b => some (.b2, .R, .q1)
  | .q2, .bR => some (.bL, .R, .q2)
  | .q2, .bL => some (.bR, .L, .q2)
  | .q2, .b1R => some (.b1L, .R, .q2)
  | .q2, .b1L => some (.bR, .L, .q2)
  | .q2, .b2 => some (.b, .R, .q1)
  | .q2, .b3 => some (.b1L, .R, .q2)
  | .q2, .c => some (.cL, .R, .q2)
  | .q2, .cR => some (.cL, .R, .q2)
  | .q2, .cL => some (.cR, .L, .q2)
  | .q2, .c1R => some (.c2, .R, .q2)
  | .q2, .c1L => some (.c2, .L, .q1)
  | .q2, .c2 => some (.c, .L, .q2)

/-- Rogozhin's (2,18) universal Turing machine. -/
def rogozhin : Machine Sym State where
  blank := blank
  transition := table

end MTG
