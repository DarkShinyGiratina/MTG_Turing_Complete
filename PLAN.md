# Lean 4 Formalization Plan: Magic: The Gathering Turing Machine Construction

Source paper: Churchill, Biderman, Herrick, *Magic: The Gathering is Turing Complete* (arXiv 1904.09828). A copy is in the accompanying zip. Read Sections III and IV and Tables I and II before starting.

## Goal

Formalize the paper's construction in Lean 4 (with Mathlib) at the granularity of the paper's own steps, and prove it tracks Rogozhin's (2,18) universal Turing machine in lockstep. This is a final project for a formal proofs course with roughly 6 weeks available, so scope discipline matters more than ambition.

## What we are proving (plain terms)

Start from the paper's board. Run the game one cycle at a time. At every point the board is a picture of the machine's current configuration, and Alice wins exactly when the machine halts.

Concretely, the deliverable theorems are:

1. **Forward (cycle) lemma.** If board `b` encodes configuration `c` and the machine steps from `c` to `c'`, then one game cycle takes `b` to a board encoding `c'`.
2. **Halt lemma.** If `b` encodes `c` and the machine has no step from `c` (halt rule), then one game cycle produces the winning marker (the blue Assassin token).
3. **No early win.** Any board encoding some configuration contains no Assassin.
4. **Main theorem.** Given the starting board encodes the starting configuration, the machine halts iff the game reaches an Alice win. Non-halting corresponds to an endless loop (a draw in the real rules).

Notation convention used throughout: `b` is a board, `c` is a machine configuration, primes mean "one step later".

## Direction of the reduction (keep wording precise)

This is a reduction **from** the halting problem **to** Magic outcome evaluation, giving a lower bound only. The paper does not prove a matching upper bound. Do not claim "Magic is equivalent to halting". Also, the paper only *conjectures* (Conjecture 4) that optimal play is harder than halting, and leaves open (Conjecture 1) whether the next-state function is computable. The main theorem here is the *correctness half* of the reduction, not the full reduction (see Optional extras).

## Trust boundary (must be written up explicitly)

Lean will certify that the *model* of the construction is correct. These are assumptions or modeling choices, to be listed one by one in the writeup and tied to Comprehensive Rules sections or paper sections where possible:

- Rogozhin's (2,18) table is a universal Turing machine (cite, do not prove).
- Each macro-step (Infest, Cleansing Beam with Vigor, Soul Snuffers with Dread of Night) does what the paper says.
- State-based action: toughness 0 or less means the creature dies (CR 704.5f).
- A dying token fires its triggers once and then ceases to exist.
- Phasing parity: a state change shortens the cycle from 4 turns to 3, which flips which half of the program is active.
- The support permanents (Vigor, Choke, Blazing Archon, Wild Evocation, etc.) survive every cycle. They are not on the modeled board.
- The setup phase (paper Table III) reaches the starting board. We start from the post-setup board.
- An unbroken deterministic loop is a draw (CR 104.4b), and an Assassin token means Alice wins via Coalition Victory.

## Design decisions

- **Board is a multiset of tape tokens**, not a list. Magic has no geometry, so tape order must come only from each token's power/toughness. Each token carries: symbol (creature type), color (green = left side, white = right side), and power/toughness.
- **Encoding is a relation** (`Encodes board config`), not a function, because the head token's color is irrelevant.
- **Tape layout:** head token at toughness 2; cells to the left are green tokens at toughness 3, 4, 5, ... nearest first; cells to the right are white tokens at 3, 4, 5, ... nearest first.
- **Machine state is tracked beside the board**, as a field of the game state. The game state is the pair (state, board). This models phasing parity without modeling phasing.
- **Symbols** are the 18 creature types in order (Aetherborn through Sliver). Symbol 3 (Cephalid) is the blank. The halting output uses an extra non-tape symbol (Assassin), so the symbol type may need an extra constructor.
- **Determinism:** every move in the construction is forced, so the cycle is a function. This means one direction of simulation plus the halt lemma suffices, and the iff version of the cycle theorem is optional.
- **Infest as an atomic operation:** apply -2/-2, run the state-based action filter, then restore survivors' numbers. Document that this is how "until end of turn" is modeled.
- Prefer reducing multiset goals to list goals via the coercion from lists, so standard multiset map/filter lemmas apply and sorting is never needed.

## Implementation steps

### Step 1: Abstract machine
- Define directions, the two states, the 18-symbol type, and the blank.
- Define a transition function returning an optional (write symbol, direction, next state), where none means halt.
- Define configurations (state, left cells nearest-first, head symbol, right cells nearest-first) and a step function that pulls the blank when a side is empty.
- Define "halts" via the reflexive-transitive closure of the step relation ending in a configuration with no step.
- Transcribe the transition table from the paper's Table II. **The PDF text extraction of Table II is garbled** (arrow notation), so cross-check each row against Rogozhin's original paper or the PDF's visual layout.
- Sanity test everything first on a tiny 2-symbol machine before using the real table.

### Step 2: Board and encoding
- Define tokens and the board as a multiset.
- Define the helper that turns a list of symbols into tokens of a given color with toughness starting at 3.
- Define `Encodes` as: there exists a head-token color such that the board equals the multiset of left tokens, head token at toughness 2, and right tokens.

### Step 3: Card table as data
- Define a card record: trigger symbol, written symbol, color of the created token (white = move left, green = move right), and a tapped flag (tapped means state change, i.e. a Xathrid Necromancer).
- Derive the card for each (state, symbol) pair from the transition function, and separately transcribe the paper's Table II as a list.
- Prove the two agree by exhaustive checking. Also check that exactly 7 of the 36 entries are state-changing (4 from q1 to q2, 3 from q2 to q1) and that the total is 36 = 29 + 7, matching Table I.

### Step 4: Macro-steps
- `read`: remove the unique toughness-2 token and add the replacement token (written symbol, direction color, toughness 2).
- `beam`: add 2 to the toughness of every token sharing the new token's color (Cleansing Beam plus Vigor turning damage into counters).
- `snuff`: subtract 1 from every token's toughness (Soul Snuffers with Dread of Night).
- State-based action filter: keep tokens with positive toughness. Make this an explicit definition rather than hiding it in `read`.
- `cycle`: compose read, beam aimed at the new token's color, snuff, and update the machine state from the card's tapped flag.

### Step 5: Core lemmas (do these first, in this order)
1. **Index-shift lemma** (the heart of the proof): shifting every toughness in an encoded side by +1 or -1 corresponds to adding or dropping one cell at the front of the list. Prove by induction on the list. Make it generic over color so the right-move case follows from the left-move case.
2. **Unique head:** in an encoded board, exactly one token has toughness 2, because all others are at least 3.
3. **No collateral deaths:** after Infest's -2, every non-head tape token is still positive; after beam and snuff, nothing on the tape drops to 0 or below.
4. **No Assassin in an encoded board.**

### Step 6: Forward lemma
- Unpack the encoding and the table entry, case split on direction.
- Net effect of beam plus snuff on a left move: every white token +1, every green token -1 (right move is the mirror image). Check that the new token goes 2 to 4 to 3 and becomes the first right cell, the old nearest-left token becomes the new head at toughness 2, and everything else shifts by one index.
- Match the result against the machine's step function, including pulling the blank when a side is empty (see Step 8).

### Step 7: Halt lemma and main theorem
- Halt lemma: the halting rule (Rhino read in q1) makes `read` produce the Assassin token, which is alive when Coalition Victory is checked.
- Induction on the number of cycles: if the machine has not halted within n steps, the board after n cycles encodes the machine's configuration after n steps.
- Halts implies Alice wins: apply the halt lemma at the halting configuration.
- Alice wins implies halts: before the halting step every board encodes a configuration and so contains no Assassin, so a win can only occur after the machine halts.
- Non-halting implies no win, by the contrapositive; the game then loops forever.

### Step 8: Tape ends (do last, cut first if time is short)
- The real construction uses a green Lhurgoyf and a white Rat as end-of-tape markers (paper Section IV.E). When Infest kills a marker, a chain of triggers fires: Bob's Reanimator recreates the marker, Alice's makes a black Cephalid that dies immediately (0/0 via Dread of Night), and that death triggers a normal Reanimator as if a blank were read. The ordering matters (Bob's trigger before Alice's).
- **Fallback if time is short:** state the theorem for a bounded or padded tape, meaning runs that never reach the edge of the initialized region. Be explicit in the writeup that this is weaker than the paper's reduction, because machines needing unbounded tape are not covered.

## Suggested timeline (6 weeks)

- Weeks 1-2: Steps 1-2, tested on a toy machine. Get comfortable with the reflexive-transitive closure and multiset-to-list reasoning.
- Week 3: Steps 3-4 and the exhaustive table checks.
- Weeks 4-5: Steps 5-7, starting with the index-shift lemma.
- Week 6: Step 8 (or the bounded-tape fallback) and the writeup with the assumption list.

## Optional extras (in rough order of value)

1. Model phasing parity explicitly: track a phase bit and a turn counter, and prove that cycle length parity equals "state changed". This turns one assumption into a theorem and needs no rules engine.
2. Derive one macro-step from a small formal rules model (for example state-based actions, or Vigor's damage-to-counters replacement), moving it from assumption to proof.
3. Uniqueness of the decoding (a board determines its configuration), giving an iff version of the cycle theorem. Not needed for the main theorem.
4. Computability of the board-building map, plus the final contrapositive using Mathlib's halting-problem undecidability result, to state "undecidable" as a corollary. Check the current Mathlib names before relying on any.

## Known risks and pitfalls

- Off-by-one errors in the toughness encoding. These are exactly what the formalization is meant to catch, so expect to adjust the index arithmetic.
- Transcription errors in the transition table, which Lean will not catch. Use the cross-check in Step 3.
- Mathlib name drift (for example the list-with-index helper has been renamed across versions). Check names against the installed version.
- Overclaiming. The proof is relative to the modeling choices above. The writeup should say "the construction, modeled at macro-step granularity, is correct", not "Magic is proven Turing complete in Lean".
- None of the design above has been compiled. Treat it as a plan, and expect to adjust definitions once the compiler pushes back.
