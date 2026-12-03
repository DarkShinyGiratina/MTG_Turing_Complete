import MTGTuringComplete.Board

/-!
# Cards that Perform Turing Machinery (the program)

Cards derived from the transition function, the paper's Table II transcribed as a
list, and an exhaustive check that they agree.

Layout of this file:
1. `Card`: what one Rotlung Reanimator / Xathrid Necromancer says.
2. `card q s`: the card *derived* from Rogozhin's `table` (via `creature`).
3. `tableII q`: the card text of Table II, *transcribed* independently.
4. The cross-check, and the halting entry.

The cross-check verifies that we've properly transcribed everything so that we represent
the paper accurately.
-/

namespace MTG

/-! ## 1. Cards -/

/-- One card of Table II: "Whenever a `trigger` dies, create a [tapped] 2/2 `color`
`creates`." A tapped token means the card is a Xathrid Necromancer (state change);
untapped means a Rotlung Reanimator.

The halting card fits the same shape: it creates an untapped blue Assassin. -/
structure Card where
  trigger : Creature
  creates_type : Creature
  creates_color : Color
  creates_tapped : Bool
  deriving DecidableEq, Repr

/-- The token a card creates: a 2/2 of its creature type and color. -/
def Card.token (c : Card) : Token := ⟨c.creates_type, c.creates_color, 2⟩

/-! ## 2. Cards derived from the transition table -/

/-- The color of the created token encodes the head movement:
white = move left, green = move right (paper Section III.B).
-/
def dirColor : Dir → Color
| .L => .White
| .R => .Green

/-- The card the construction uses for reading `s` in state `q`.
- `table q s = some (w, d, q')`: creates a `creature w` of color `dirColor d`,
  entering tapped iff `q' ≠ q`.
- `table q s = none`: creates an untapped blue Assassin.
-/
def card (q : State) (s : Sym) : Card :=
  match table q s with
  | none => ⟨creature s, .Assassin, .Blue, false⟩
  | some (writing, moving, q') =>
    ⟨creature s, creature writing, dirColor moving, q' != q⟩

/-- All 18 symbols, in Table II's order. -/
def allSyms : List Sym :=
  [.one, .oneR, .oneL, .one1R, .one1L,
   .b, .bR, .bL, .b1R, .b1L, .b2, .b3,
   .c, .cR, .cL, .c1R, .c1L, .c2]

/-- `allSyms` lists every symbol, so the cross-check below covers the whole table. -/
theorem mem_allSyms (s : Sym) : s ∈ allSyms := by
  cases s <;> decide

/-! ## 3. Table II, transcribed from the card text -/

/-- The card text of Table II for the Reanimators/Necromancers phased in during `q`. -/
def tableII : State → List Card
  | .q1 => [⟨.Aetherborn, .Sliver, .White, false⟩,
            ⟨.Basilisk, .Elf, .Green, false⟩,
            ⟨.Cephalid, .Sliver, .White, false⟩,
            ⟨.Demon, .Aetherborn, .Green, false⟩,
            ⟨.Elf, .Demon, .White, false⟩,
            ⟨.Faerie, .Harpy, .Green, false⟩,
            ⟨.Giant, .Juggernaut, .Green, false⟩,
            ⟨.Harpy, .Faerie, .White, false⟩,
            ⟨.Illusion, .Faerie, .Green, false⟩,
            ⟨.Juggernaut, .Illusion, .White, false⟩,
            ⟨.Kavu, .Leviathan, .White, true⟩,
            ⟨.Leviathan, .Illusion, .White, true⟩,
            ⟨.Myr, .Basilisk, .White, true⟩,
            ⟨.Noggle, .Orc, .Green, false⟩,
            ⟨.Orc, .Pegasus, .White, false⟩,
            ⟨.Pegasus, .Rhino, .Green, true⟩,
            ⟨.Rhino, .Assassin, .Blue, false⟩,
            ⟨.Sliver, .Cephalid, .Green, false⟩]
  | .q2 => [⟨.Aetherborn, .Cephalid, .Green, false⟩,
            ⟨.Basilisk, .Cephalid, .Green, false⟩,
            ⟨.Cephalid, .Basilisk, .White, false⟩,
            ⟨.Demon, .Elf, .Green, false⟩,
            ⟨.Elf, .Aetherborn, .White, false⟩,
            ⟨.Faerie, .Kavu, .Green, true⟩,
            ⟨.Giant, .Harpy, .Green, false⟩,
            ⟨.Harpy, .Giant, .White, false⟩,
            ⟨.Illusion, .Juggernaut, .Green, false⟩,
            ⟨.Juggernaut, .Giant, .White, false⟩,
            ⟨.Kavu, .Faerie, .Green, true⟩,
            ⟨.Leviathan, .Juggernaut, .Green, false⟩,
            ⟨.Myr, .Orc, .Green, false⟩,
            ⟨.Noggle, .Orc, .Green, false⟩,
            ⟨.Orc, .Noggle, .White, false⟩,
            ⟨.Pegasus, .Sliver, .Green, false⟩,
            ⟨.Rhino, .Sliver, .White, true⟩,
            ⟨.Sliver, .Myr, .White, false⟩]

/-! ## 4. Cross-check and halting entry -/

/-- **The cross-check.** For each state, the transcribed card text is exactly the
derived card for each symbol, in order. -/
theorem tableII_eq (q : State) : tableII q = allSyms.map (card q) := by
  cases q <;> decide

/-- The only halting entry is q1 reading c1L (Rhino), so the Assassin is created
only when the machine halts. Used by the halt lemma: the machine never halts on a blank. -/
theorem table_eq_none_iff (q : State) (s : Sym) :
    table q s = none ↔ q = .q1 ∧ s = .c1L := by
  cases q <;> cases s <;> decide

end MTG
