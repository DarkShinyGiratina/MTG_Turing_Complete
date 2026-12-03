import MTGTuringComplete.Forward

/-!
# Halt lemma and main theorem

Starting from a board that encodes `c`, the machine halts from `c` exactly when the game
reaches a state where Alice wins (an Assassin is on the board). If the machine never
halts, the game never gets stuck: there is always another cycle.

The tape ends are handled by the markers (`leftEnd`, `rightEnd`) and the three shapes of
`Encodes`, so there is no bounded-tape assumption.

Layout of this file:
1. Running the game: `GameStep` (one cycle) and `AliceWins`.
2. One cycle from an encoded game state: a step of the machine, or the halt lemma.
3. Many cycles: runs of the machine and runs of the game match.
4. The main theorem.
-/

namespace MTG

open Relation

/-! ## 1. Running the game -/

/-- One cycle of the game takes `g` to `g'`. Runs of the game are `ReflTransGen GameStep`. -/
def GameStep (g g' : GameState) : Prop :=
  cycle g = some g'

/-- Alice wins: an Assassin token is on the board (Coalition Victory). -/
def AliceWins (g : GameState) : Prop :=
  ∃ t ∈ g.board, t.creature = .Assassin

/-! ## 2. One cycle

`forward` and the halt lemma are stated for a board and `c.state`; these versions are
stated for a game state, which is what the run lemmas in section 3 work with. -/

/-- The starting game state encodes `c`. Lean cannot work out the game state in `⟨rfl, h⟩`
by itself, so this states it once. -/
theorem encodesGame_start {b : Board} {c : Config Sym State} (h : Encodes b c) :
    EncodesGame ⟨c.state, b⟩ c :=
  ⟨rfl, h⟩

/-- `forward` for a game state. -/
theorem forward_game {g : GameState} {c c' : Config Sym State} (h : EncodesGame g c)
    (hs : rogozhin.step c = some c') :
    ∃ g', GameStep g g' ∧ EncodesGame g' c' := by
  obtain ⟨q, b⟩ := g
  obtain ⟨rfl, hb⟩ := h
  exact forward hb hs

/-- **Halt lemma.** If the machine has no step, the next cycle puts an Assassin on the board. -/
theorem halt {b : Board} {c : Config Sym State} (h : Encodes b c)
    (hs : rogozhin.step c = none) :
    ∃ g', GameStep ⟨c.state, b⟩ g' ∧ AliceWins g' := by
  have ht : table c.state c.head = none := by
    unfold rogozhin Machine.step at hs
    split at hs <;> simp_all
  obtain ⟨q, L, hd, R⟩ := c
  rcases h with ⟨col, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · -- the card is the Assassin card: a blue Assassin goes 2 → 4 (`beam .Blue`) → 3 (`snuff`)
    dsimp only at ht ⊢
    unfold GameStep cycle
    rw [read_shape1]
    simp [card, ht, AliceWins, snuff, beam, Card.token, Token.beam, Token.shift]
  -- shapes 2 and 3: the head is `blank`, and the machine never halts reading a blank
  all_goals simp [table_eq_none_iff, blank] at ht

/-- The halt lemma for a game state. -/
theorem halt_game {g : GameState} {c : Config Sym State} (h : EncodesGame g c)
    (hs : rogozhin.step c = none) :
    ∃ g', GameStep g g' ∧ AliceWins g' := by
  obtain ⟨q, b⟩ := g
  obtain ⟨rfl, hb⟩ := h
  exact halt hb hs

/-! ## 3. Many cycles -/

/-- Every run of the machine is followed by a run of the game. -/
theorem run_forward {g : GameState} {c c' : Config Sym State}
    (hr : ReflTransGen rogozhin.Step c c') (h : EncodesGame g c) :
    ∃ g', ReflTransGen GameStep g g' ∧ EncodesGame g' c' := by
  induction hr with
  | refl => exact ⟨g, .refl, h⟩
  | tail _ hs ih =>
    obtain ⟨g₁, hr₁, h₁⟩ := ih
    obtain ⟨g₂, hs₂, h₂⟩ := forward_game h₁ hs
    exact ⟨g₂, hr₁.tail hs₂, h₂⟩

/-- If the machine never halts, every game state reached from `g` encodes a configuration
the machine reaches. -/
theorem run_back {g g' : GameState} {c : Config Sym State} (hn : ¬ rogozhin.Halts c)
    (h : EncodesGame g c) (hr : ReflTransGen GameStep g g') :
    ∃ c', ReflTransGen rogozhin.Step c c' ∧ EncodesGame g' c' := by
  induction hr with
  | refl => exact ⟨c, .refl, h⟩
  | tail _ hs ih =>
    obtain ⟨c₁, hr₁, h₁⟩ := ih
    cases hstep : rogozhin.step c₁ with
    | none => exact absurd ⟨c₁, hr₁, hstep⟩ hn -- the machine would halt at `c₁`
    | some c₂ =>
      obtain ⟨g₂, hs₂, h₂⟩ := forward_game h₁ hstep
      -- `cycle` is a function, so its result `g₂` is the game state the run reached
      have : _ = g₂ := Option.some.inj (hs.symm.trans hs₂)
      subst this
      exact ⟨c₂, hr₁.tail hstep, h₂⟩

/-! ## 4. The main theorem -/

/-- **Main theorem.** From a board that encodes `c`, the machine halts iff the game reaches
an Alice win. -/
theorem halts_iff_wins {b : Board} {c : Config Sym State} (h : Encodes b c) :
    rogozhin.Halts c ↔ ∃ g, ReflTransGen GameStep ⟨c.state, b⟩ g ∧ AliceWins g := by
  constructor
  · -- follow the machine to its halting configuration, then one more cycle
    rintro ⟨c', h_reach, h_none⟩
    obtain ⟨g₁, h_reach₁, h_enc₁⟩ := run_forward h_reach (encodesGame_start h)
    obtain ⟨g₂, h_step₂, h_win⟩ := halt_game h_enc₁ h_none
    exact ⟨g₂, h_reach₁.tail h_step₂, h_win⟩
  · -- if the machine never halted, the winning board would encode a configuration
    rintro ⟨g, h_reach, t, ht, ha⟩
    by_contra hn
    obtain ⟨c', -, -, hb⟩ := run_back hn (encodesGame_start h) h_reach
    exact encodes_no_assassin hb t ht ha

/-- If the machine never halts, the game never gets stuck: every reachable game state has a
next cycle. With `halts_iff_wins`, no reachable state is a win either, so the game loops
forever (a draw). -/
theorem runs_forever {b : Board} {c : Config Sym State} {g : GameState} (h : Encodes b c)
    (hn : ¬ rogozhin.Halts c) (hr : ReflTransGen GameStep ⟨c.state, b⟩ g) :
    ∃ g', GameStep g g' := by
  obtain ⟨c', h_reach, h_enc⟩ := run_back hn (encodesGame_start h) hr
  cases hstep : rogozhin.step c' with
  | none => exact absurd ⟨c', h_reach, hstep⟩ hn
  | some c₂ =>
    obtain ⟨g', h_step, -⟩ := forward_game h_enc hstep
    exact ⟨g', h_step⟩

end MTG
