import MTGTuringComplete.CoreLemmas
import Mathlib.Tactic.Ring

/-!
# Game state cycle lemmas

If `b` encodes `c` and `c` steps to `c'`, then one `cycle` from `⟨c.state, b⟩` gives a game
state that encodes `c'`.

Layout of this file:
1. `EncodesGame`: a game state encodes a configuration (state and board both match).
2. Glue: what the machine's `step` does, and the next state from a card's tapped flag.
3. Moving: `snuff ∘ beam` on one side of the tape.
4. One lemma per shape of `Encodes` and direction of the move.
5. The forward lemma.

Net effect of a cycle, for a move to the left (the new token is white):
- `beam .White` then `snuff`: every white token +1, every green token −1.
- The new token goes 2 → 4 → 3 and becomes the first right cell.
- The nearest left cell goes 3 → 2 and becomes the new head. If there is no left cell,
  the Lhurgoyf goes to 2 instead, which is shape 2 (head is a blank off the left end).
A move to the right is the mirror image, with green and white swapped.

The result of a cycle is a multiset whose list is in a different order from the one
`Encodes` asks for (the new token is in front), so each shape lemma ends with a
permutation goal: `Multiset.coe_eq_coe` turns it into `List.Perm`.
-/

namespace MTG

/-! ## 1. Encoding a game state -/

/-- A game state encodes a configuration: same machine state, and the board encodes it. -/
def EncodesGame (g : GameState) (c : Config Sym State) : Prop :=
  g.state = c.state ∧ Encodes g.board c

/-! ## 2. Glue -/

/-- What one step of the machine does, in each direction. TODO: unfold `rogozhin`,
`Machine.step`, then `split at hs` on the `match`. In each branch use
`simp only [Option.some.injEq] at hs` (plain `simp` also rewrites `headD` into
`head?.getD`, which no longer matches the statement). -/
theorem step_cases {c c' : Config Sym State} (hs : rogozhin.step c = some c') :
    ∃ w q', (table c.state c.head = some (w, .L, q') ∧
        c' = ⟨q', c.left.tail, c.left.headD blank, w :: c.right⟩) ∨
      (table c.state c.head = some (w, .R, q') ∧
        c' = ⟨q', w :: c.left, c.right.headD blank, c.right.tail⟩) := by
  sorry -- TODO

/-- The tapped flag gives the right next state: flip exactly when `q' ≠ q`. -/
@[simp] theorem next_state (q q' : State) : (if q' = q then q else q.flip) = q' := by
  cases q <;> cases q' <;> decide

/-! ## 3. Moving -/

/-- The side of the new token's color moves one cell away from the head. -/
@[simp] theorem side_move_same (col : Color) (n : ℤ) (cells : List Sym) :
    (side col n cells).map (Token.shift (-1) ∘ Token.beam col) = side col (n + 1) cells := by
  rw[← List.map_map]
  simp[side_beam_same, side_shift]
  congr 1
  omega

/-- The other side moves one cell towards the head. -/
@[simp] theorem side_move_other {col col' : Color} (hc : col' ≠ col) (n : ℤ) (cells : List Sym) :
    (side col' n cells).map (Token.shift (-1) ∘ Token.beam col) = side col' (n - 1) cells := by
  rw[← List.map_map]
  simp[side_beam_other hc, side_shift]
  congr 1

/-! ## 4. One lemma per shape and direction
Prove that moving from shape n in either direction creates a board state that encodes
the result we would see in our machine: new state, written symbol over head,
left and right sides adjusted accordingly.
 -/

/-- Shape 1, moving left. `L = []` ends in shape 2, `L = l :: ls` in shape 1. -/
theorem forward_shape1_L {q q' : State} {L R : List Sym} {h w : Sym} {col : Color}
    (ht : table q h = some (w, .L, q')) :
    ∃ g', cycle ⟨q, ↑(side .Green 3 L ++ leftEnd (3 + L.length) ::
        ⟨creature h, col, 2⟩ :: side .White 3 R ++ [rightEnd (3 + R.length)])⟩ = some g' ∧
      EncodesGame g' ⟨q', L.tail, L.headD blank, w :: R⟩ := by
      unfold cycle
      rw [read_shape1]
      simp [card, ht, snuff, beam, dirColor, EncodesGame, Card.token,
      Token.beam, Token.shift, leftEnd, rightEnd]
      cases L with
      | nil =>
        right; left -- we want shape 2: the case of reading end-marker
        refine ⟨rfl, rfl, ?_⟩
        simp [side, leftEnd, rightEnd]
        ring_nf
        rw [List.perm_iff_count]
        intro x
        simp [List.count_cons]
        omega
      | cons l ls =>
        left -- we want shape 1, since this is a normal case
        refine ⟨Color.Green, ?_⟩
        simp [side, leftEnd, rightEnd]
        ring_nf
        rw [List.perm_iff_count]
        intro x
        simp [List.count_cons]
        omega
/-- Shape 1, moving right. `R = []` ends in shape 3, `R = r :: rs` in shape 1. -/
theorem forward_shape1_R {q q' : State} {L R : List Sym} {h w : Sym} {col : Color}
    (ht : table q h = some (w, .R, q')) :
    ∃ g', cycle ⟨q, ↑(side .Green 3 L ++ leftEnd (3 + L.length) ::
        ⟨creature h, col, 2⟩ :: side .White 3 R ++ [rightEnd (3 + R.length)])⟩ = some g' ∧
      EncodesGame g' ⟨q', w :: L, R.headD blank, R.tail⟩ := by
      unfold cycle
      rw [read_shape1]
      simp [card, ht, snuff, beam, dirColor, EncodesGame, Card.token,
      Token.beam, Token.shift, leftEnd, rightEnd]
      cases R with
      | nil =>
        right; right -- we want shape 3: the case of reading end-marker
        refine ⟨rfl, rfl, ?_⟩
        simp [side, leftEnd, rightEnd]
        ring_nf
        rw [List.perm_iff_count]
        intro x
        simp [List.count_cons]
      | cons r rs =>
        left -- we want shape 1, since this is a normal case
        refine ⟨Color.White, ?_⟩
        simp [side, leftEnd, rightEnd]
        ring_nf
        rw [List.perm_iff_count]
        intro x
        simp [List.count_cons]


/-- Shape 2 (blank off the left end), moving left. Ends in shape 2 again: the Lhurgoyf
comes back at 3 and `snuff` brings it to 2. -/
theorem forward_shape2_L {q q' : State} {R : List Sym} {w : Sym}
    (ht : table q blank = some (w, .L, q')) :
    ∃ g', cycle ⟨q, ↑(leftEnd 2 :: side .White 3 R ++ [rightEnd (3 + R.length)])⟩ = some g' ∧
      EncodesGame g' ⟨q', [], blank, w :: R⟩ := by
      unfold cycle
      rw [read_shape2]
      simp [card, ht, snuff, beam, dirColor, EncodesGame, Card.token,
      Token.beam, Token.shift, leftEnd, rightEnd]
      right; left -- we will be moving back into shape 2
      refine ⟨rfl, rfl, ?_⟩
      simp [side, leftEnd, rightEnd]
      ring_nf
      rw [← Multiset.coe_singleton, Multiset.coe_add, Multiset.coe_eq_coe]
      rw [List.perm_iff_count]
      intro x
      simp [List.count_cons]
      omega

/-- Shape 2, moving right. `R = []` ends in shape 3, `R = r :: rs` in shape 1. -/
theorem forward_shape2_R {q q' : State} {R : List Sym} {w : Sym}
    (ht : table q blank = some (w, .R, q')) :
    ∃ g', cycle ⟨q, ↑(leftEnd 2 :: side .White 3 R ++ [rightEnd (3 + R.length)])⟩ = some g' ∧
      EncodesGame g' ⟨q', [w], R.headD blank, R.tail⟩ := by
      unfold cycle
      rw [read_shape2]
      simp [card, ht, snuff, beam, dirColor, EncodesGame, Card.token,
      Token.beam, Token.shift, leftEnd, rightEnd]
      cases R with
      | nil =>
        right; right -- we want shape 3: the case of reading end-marker
        refine ⟨rfl, rfl, ?_⟩
        simp [side, leftEnd, rightEnd]
        ring_nf
        rw [← Multiset.coe_singleton, Multiset.coe_add, Multiset.coe_eq_coe]
        rw [List.perm_iff_count]
        intro x
        simp [List.count_cons]
        omega
      | cons r rs =>
        left -- we want shape 1, since this is a normal case
        refine ⟨Color.White, ?_⟩
        simp [side, leftEnd, rightEnd]
        ring_nf
        rw [← Multiset.coe_singleton, Multiset.coe_add, Multiset.coe_eq_coe]
        rw [List.perm_iff_count]
        intro x
        simp [List.count_cons]
        omega


/-- Shape 3 (blank off the right end), moving left. `L = []` ends in shape 2,
`L = l :: ls` in shape 1. -/
theorem forward_shape3_L {q q' : State} {L : List Sym} {w : Sym}
    (ht : table q blank = some (w, .L, q')) :
    ∃ g', cycle ⟨q, ↑(side .Green 3 L ++ [leftEnd (3 + L.length), rightEnd 2])⟩ = some g' ∧
      EncodesGame g' ⟨q', L.tail, L.headD blank, [w]⟩ := by
      unfold cycle
      rw [read_shape3]
      simp [card, ht, snuff, beam, dirColor, EncodesGame, Card.token,
      Token.beam, Token.shift, leftEnd, rightEnd]
      cases L with
      | nil =>
        right; left -- we want shape 2: the case of reading end-marker
        refine ⟨rfl, rfl, ?_⟩
        simp [side, leftEnd, rightEnd]
        ring_nf
        rw [← Multiset.coe_singleton, Multiset.coe_add, Multiset.coe_eq_coe]
        rw [List.perm_iff_count]
        intro x
        simp [List.count_cons]
        omega
      | cons l ls =>
        left -- we want shape 1, since this is a normal case
        refine ⟨Color.Green, ?_⟩
        simp [side, leftEnd, rightEnd]
        ring_nf
        rw [← Multiset.coe_singleton, Multiset.coe_add, Multiset.coe_eq_coe]
        rw [List.perm_iff_count]
        intro x
        simp [List.count_cons]
        omega

/-- Shape 3, moving right. Ends in shape 3 again. -/
theorem forward_shape3_R {q q' : State} {L : List Sym} {w : Sym}
    (ht : table q blank = some (w, .R, q')) :
    ∃ g', cycle ⟨q, ↑(side .Green 3 L ++ [leftEnd (3 + L.length), rightEnd 2])⟩ = some g' ∧
      EncodesGame g' ⟨q', w :: L, blank, []⟩ := by
      unfold cycle
      rw [read_shape3]
      simp [card, ht, snuff, beam, dirColor, EncodesGame, Card.token,
      Token.beam, Token.shift, leftEnd, rightEnd]
      right; right -- we will be moving back into shape 3
      refine ⟨rfl, rfl, ?_⟩
      simp [side, leftEnd, rightEnd]
      ring_nf
      rw [← Multiset.coe_singleton, Multiset.coe_add, Multiset.coe_eq_coe]
      rw [List.perm_iff_count]
      intro x
      simp [List.count_cons]

/-! ## 5. The forward lemma -/

/-- **Forward lemma.** One cycle of the game follows one step of the machine. -/
theorem forward {b : Board} {c c' : Config Sym State} (h : Encodes b c)
    (hs : rogozhin.step c = some c') :
    ∃ g', cycle ⟨c.state, b⟩ = some g' ∧ EncodesGame g' c' := by
    obtain ⟨q, L, hd, R⟩ := c
    obtain ⟨w, q', ⟨ht, rfl⟩ | ⟨ht, rfl⟩⟩ := step_cases hs
    · rcases h with ⟨col, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact forward_shape1_L ht
      · exact forward_shape2_L ht
      · exact forward_shape3_L ht
    · rcases h with ⟨col, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact forward_shape1_R ht
      · exact forward_shape2_R ht
      · exact forward_shape3_R ht
end MTG
