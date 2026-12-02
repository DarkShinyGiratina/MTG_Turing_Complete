import MTGTuringComplete.MacroSteps

/-!
# Core lemmas

The toolkit the forward lemma is built from. Everything here is about arbitrary tapes,
so most proofs are by induction on the list of cells rather than by computation.

Layout of this file:
1. Facts about one side of the tape, including the index-shift lemma.
2. Facts about encoded boards: everything is at toughness ≥ 2, and there is no Assassin.
3. `read` on each of the three shapes of `Encodes`.

Strategy: state things about `List`s, where `side` lives, and move multiset goals to
list goals with `Multiset.map_coe`, `Multiset.filter_coe` and `Multiset.coe_add`.
`beam` and `snuff` are maps of `Token.beam` and `Token.shift`, so after unfolding them
the side lemmas below apply directly.
-/

namespace MTG

/-! ## 1. One side of the tape -/

/-- `side` is built from the front. Already true by definition. -/
theorem side_cons (col : Color) (n : ℤ) (s : Sym) (cells : List Sym) :
    side col n (s :: cells) = ⟨creature s, col, n⟩ :: side col (n + 1) cells := rfl

/-- Every token of `side col n cells` has color `col` and toughness at least `n`.
TODO: induction on `cells`, generalizing `n`. -/
theorem mem_side {col : Color} {n : ℤ} {cells : List Sym} {t : Token}
    (h : t ∈ side col n cells) : t.color = col ∧ n ≤ t.toughness := by
  sorry -- TODO

/-- **The index-shift lemma.** Shifting every token on one side by `k` is the same side
starting at `n + k`. TODO: induction on `cells`, generalizing `n`; the cons case needs
`n + 1 + k = n + k + 1` (`ring` or `omega`). -/
theorem side_shift (col : Color) (n k : ℤ) (cells : List Sym) :
    (side col n cells).map (Token.shift k) = side col (n + k) cells := by
  sorry -- TODO

/-- Cleansing Beam on the side of its own color: every token +2. TODO: like `side_shift`. -/
theorem side_beam_same (col : Color) (n : ℤ) (cells : List Sym) :
    (side col n cells).map (Token.beam col) = side col (n + 2) cells := by
  sorry -- TODO

/-- Cleansing Beam on the other side: nothing changes. TODO: induction, or `List.map_congr_left`
with `mem_side`. -/
theorem side_beam_other {col col' : Color} (hc : col' ≠ col) (n : ℤ) (cells : List Sym) :
    (side col' n cells).map (Token.beam col) = side col' n cells := by
  sorry -- TODO

/-- Infest kills nothing on a side that starts at 3 or more. TODO: `List.filter_eq_nil_iff`
with `mem_side`. -/
theorem side_filter_dead {col : Color} {n : ℤ} (hn : 3 ≤ n) (cells : List Sym) :
    (side col n cells).filter (·.toughness ≤ 2) = [] := by
  sorry -- TODO

/-- ...and every token on it survives. TODO: `List.filter_eq_self` with `mem_side`. -/
theorem side_filter_alive {col : Color} {n : ℤ} (hn : 3 ≤ n) (cells : List Sym) :
    (side col n cells).filter (·.toughness > 2) = side col n cells := by
  sorry -- TODO

/-! ## 2. Encoded boards -/

/-- A tape symbol is never encoded as the Assassin or an end marker.
TODO: `cases s <;> decide` (state it as `∧` or split into three lemmas if you prefer). -/
theorem creature_ne (s : Sym) :
    creature s ≠ .Assassin ∧ creature s ≠ .Lhurgoyf ∧ creature s ≠ .Rat := by
  sorry -- TODO

/-- **No early win.** An encoded board has no Assassin on it.
TODO: case on the three shapes; `mem_side` gives nothing about creatures, so you may want
a `creature`-version of it, or induction directly. -/
theorem encodes_no_assassin {b : Board} {c : Config Sym State} (h : Encodes b c) :
    ∀ t ∈ b, t.creature ≠ .Assassin := by
  sorry -- TODO

/-- Every token on an encoded board is at toughness 2 or more. TODO: case on the shapes,
then `mem_side` for the sides. -/
theorem encodes_two_le {b : Board} {c : Config Sym State} (h : Encodes b c) :
    ∀ t ∈ b, 2 ≤ t.toughness := by
  sorry -- TODO

/-! ## 3. `read` on encoded boards

One lemma per shape of `Encodes`. Each says exactly one token dies, which card fires,
and what the board is afterwards, written in the order `read` builds it (new token,
then survivors, then the recreated marker) so the proofs need no reordering.

TODO (all three): unfold `read`; rewrite the filters with `Multiset.filter_coe`,
`List.filter_append`, `side_filter_dead`/`side_filter_alive`; the dead multiset becomes a
singleton, so `Multiset.only?_singleton` applies; then `fired_tape` (or a direct
`cases q <;> rfl` for the markers) and `creature_ne` for `new_marker`. -/

/-- Shape 1: the head token dies and fires its symbol's card. -/
theorem read_shape1 (q : State) (L R : List Sym) (h : Sym) (col : Color) :
    read q ↑(side .Green 3 L ++ leftEnd (3 + L.length) ::
        ⟨creature h, col, 2⟩ :: side .White 3 R ++ [rightEnd (3 + R.length)]) =
      some (card q h, (card q h).token ::ₘ
        ↑(side .Green 3 L ++ leftEnd (3 + L.length) :: side .White 3 R ++
          [rightEnd (3 + R.length)])) := by
  sorry -- TODO

/-- Shape 2: the Lhurgoyf dies, fires the blank card, and comes back at 3. -/
theorem read_shape2 (q : State) (R : List Sym) :
    read q ↑(leftEnd 2 :: side .White 3 R ++ [rightEnd (3 + R.length)]) =
      some (card q blank, (card q blank).token ::ₘ
        ↑(side .White 3 R ++ [rightEnd (3 + R.length)]) + ↑[leftEnd 3]) := by
  sorry -- TODO

/-- Shape 3: the Rat dies, fires the blank card, and comes back at 3. -/
theorem read_shape3 (q : State) (L : List Sym) :
    read q ↑(side .Green 3 L ++ [leftEnd (3 + L.length), rightEnd 2]) =
      some (card q blank, (card q blank).token ::ₘ
        ↑(side .Green 3 L ++ [leftEnd (3 + L.length)]) + ↑[rightEnd 3]) := by
  sorry -- TODO

end MTG
