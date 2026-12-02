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

/-- Every token of `side col n cells` has color `col` and toughness at least `n`. -/
theorem mem_side {col : Color} {n : ℤ} {cells : List Sym} {t : Token}
    (h : t ∈ side col n cells) : t.color = col ∧ n ≤ t.toughness := by
  induction cells generalizing n with
  | nil => simp [side] at h
  | cons s rest ih =>
    simp [side] at h
    rcases h with rfl | h
    · simp
    · have h2 := ih h
      exact ⟨h2.left, by omega⟩



/-- **The index-shift lemma.** Shifting every token on one side by `k` is the same side
starting at `n + k`. -/
theorem side_shift (col : Color) (n k : ℤ) (cells : List Sym) :
    (side col n cells).map (Token.shift k) = side col (n + k) cells := by
    induction cells generalizing n with
    | nil => rfl
    | cons s rest ih => simp [side, Token.shift, ih, Int.add_right_comm]

/-- Cleansing Beam on the side of its own color: every token +2. -/
theorem side_beam_same (col : Color) (n : ℤ) (cells : List Sym) :
    (side col n cells).map (Token.beam col) = side col (n + 2) cells := by
    induction cells generalizing n with
    | nil => rfl
    | cons s rest ih => simp [side, Token.beam, Token.shift, ih, Int.add_right_comm]

/-- Cleansing Beam on the other side: nothing changes. -/
theorem side_beam_other {col col' : Color} (hc : col' ≠ col) (n : ℤ) (cells : List Sym) :
    (side col' n cells).map (Token.beam col) = side col' n cells := by
    conv_rhs => rw [← List.map_id (side col' n cells)]
    apply List.map_congr_left
    intro t ht
    simp [Token.beam, (mem_side ht).left, hc]



/-- Infest kills nothing on a side that starts at 3 or more. -/
@[simp] theorem side_filter_dead {col : Color} {n : ℤ} (hn : 3 ≤ n) (cells : List Sym) :
    (side col n cells).filter (·.toughness ≤ 2) = [] := by
  rw[List.filter_eq_nil_iff]
  intro t ht
  have h := (mem_side ht).right
  simp
  omega

/-- ...and every token on it survives. -/
@[simp] theorem side_filter_alive {col : Color} {n : ℤ} (hn : 3 ≤ n) (cells : List Sym) :
    (side col n cells).filter (·.toughness > 2) = side col n cells := by
  rw[List.filter_eq_self]
  intro t ht
  have h := (mem_side ht).right
  simp
  omega

/-! ## 2. Encoded boards -/

/-- A tape symbol is never encoded as the Assassin or an end marker. -/
@[simp] theorem creature_ne (s : Sym) :
    creature s ≠ .Assassin ∧ creature s ≠ .Lhurgoyf ∧ creature s ≠ .Rat := by
  cases s <;> decide

/-- If a token is on some side of the board, it is reprensented by some creature type. -/
theorem side_creature {col : Color} {n : ℤ} {cells : List Sym} {t : Token}
    (h : t ∈ side col n cells) : ∃ s, t.creature = creature s := by
  induction cells generalizing n with
  | nil => simp [side] at h
  | cons s rest ih =>
    simp [side] at h
    rcases h with rfl | h
    · exact ⟨s, rfl⟩
    · exact ih h

/-- If a token is on some side of the board, it is not an Assassin. -/
theorem side_no_assassin {col : Color} {n : ℤ} {cells : List Sym} {t : Token}
    (h : t ∈ side col n cells) : t.creature ≠ .Assassin := by
  obtain ⟨s, hs⟩ := side_creature h
  simp [hs]

/-- **No early win.** An encoded board has no Assassin on it. -/
theorem encodes_no_assassin {b : Board} {c : Config Sym State} (h : Encodes b c) :
    ∀ t ∈ b, t.creature ≠ .Assassin := by
  rcases h with ⟨col, rfl⟩ | ⟨hl, hh, rfl⟩ | ⟨hr, hh, rfl⟩
    <;> simp [or_imp, forall_and, leftEnd, rightEnd]
    <;> and_intros
    <;> intro t ht
    <;> exact side_no_assassin ht

/-- If a token is on a side starting at 2 or more, its toughness is at least 2. -/
theorem side_two_le {col : Color} {n : ℤ} {cells : List Sym} {t : Token} (hn : 2 ≤ n)
    (h : t ∈ side col n cells) : 2 ≤ t.toughness := by
  have := (mem_side h).right
  omega

/-- Every token on an encoded board is at toughness 2 or more. -/
theorem encodes_two_le {b : Board} {c : Config Sym State} (h : Encodes b c) :
    ∀ t ∈ b, 2 ≤ t.toughness := by
  rcases h with ⟨col, rfl⟩ | ⟨hl, hh, rfl⟩ | ⟨hr, hh, rfl⟩
    <;> simp [or_imp, forall_and, leftEnd, rightEnd]
    <;> and_intros
    <;> first
      | omega
      | intro t ht
        exact side_two_le (by omega) ht

/-! ## 3. `read` on encoded boards

Lemmas for the result of read: normally, the token under the head gets replaced by a new one,
and nothing else changes. In edge cases, the result of reading a blank is inserted
and the edge marker is moved one over. -/

/-- Shape 1: the head token dies and is replaced by the token made by the new card. -/
theorem read_shape1 (q : State) (L R : List Sym) (h : Sym) (col : Color) :
    read q ↑(side .Green 3 L ++ leftEnd (3 + L.length) ::
        ⟨creature h, col, 2⟩ :: side .White 3 R ++ [rightEnd (3 + R.length)]) =
      some (card q h, (card q h).token ::ₘ
        ↑(side .Green 3 L ++ leftEnd (3 + L.length) :: side .White 3 R ++
          [rightEnd (3 + R.length)])) := by
  have hL : 2 < 3 + (L.length : ℤ) := by omega
  have hR : 2 < 3 + (R.length : ℤ) := by omega
  simp [read, leftEnd, rightEnd, hL, hR]


/-- Shape 2: the Lhurgoyf dies, fires the blank card, and comes back at 3. -/
theorem read_shape2 (q : State) (R : List Sym) :
    read q ↑(leftEnd 2 :: side .White 3 R ++ [rightEnd (3 + R.length)]) =
      some (card q blank, (card q blank).token ::ₘ
        ↑(side .White 3 R ++ [rightEnd (3 + R.length)]) + ↑[leftEnd 3]) := by
  have hR : 2 < 3 + (R.length : ℤ) := by omega
  have hf : fired q (leftEnd 2) = some (card q blank) := by cases q <;> rfl
  simp [read, leftEnd, rightEnd] at hf ⊢
  simp [hR, hf]
  rw [← Multiset.coe_singleton, Multiset.coe_add]
  simp

/-- Shape 3: the Rat dies, fires the blank card, and comes back at 3. -/
theorem read_shape3 (q : State) (L : List Sym) :
    read q ↑(side .Green 3 L ++ [leftEnd (3 + L.length), rightEnd 2]) =
      some (card q blank, (card q blank).token ::ₘ
        ↑(side .Green 3 L ++ [leftEnd (3 + L.length)]) + ↑[rightEnd 3]) := by
  have hL : 2 < 3 + (L.length : ℤ) := by omega
  have hf : fired q (rightEnd 2) = some (card q blank) := by cases q <;> rfl
  simp [read, leftEnd, rightEnd] at hf ⊢
  simp [hL, hf]
  rw [← Multiset.coe_singleton, Multiset.coe_add]
  simp

end MTG
