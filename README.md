# MTG_Turing_Complete

[Repo link](https://github.com/DarkShinyGiratina/MTG_Turing_Complete)

This project serves as a formalization (and thereby proof, given assumptions I mention later in this README) of the argument in [this paper](https://arxiv.org/pdf/1904.09828) that the trading card game Magic: the Gathering is Turing complete. The paper does this by setting up an encoding of a Turing machine within the game that halts if and only if Alice, one of the players, wins the game.

## Design Choices

There are several design choices I made, but almost everything sprung from one major choice I made at the very beginning of the project! 

I didn't model the rules engine of the game at all—in other words, I took the paper's description of the game objects, and verified with my own game knowledge that the steps described by the authors would work as they intend under the rules of the game. My reasoning for this is that Magic is an incredibly complex game (the rules are over 300 pages long), and modeling that is very out of scope for this project. However, under the assumption that the descriptions of the card effects are correct, we can still prove the authors' claims.

Another similar design choice that sprouted from the above is that, since I didn't model the actual game, I had to model card effects in broad strokes by their outcome on the board. I couldn't just, for example, have Cleansing Beam actually deal 2 damage to all creatures of a given color, which then gets replaced with 2 +1/+1 counters by Vigor's replacement effect. Instead, I defined `beam`, which is a function that just gives every token on the board of the given color +2/+2. 

I could go on about the effects this had on the overall design, but even just that last one took a lot of explanation about the game that I can't guarantee the reader knows: long story short, I abstracted out basically every game mechanic as an assumption (independently verified by my own game knowledge).


## Motivation behind Definitions

I defined my data in such a way to make it easy to map the game to the Turing machine, and vice versa. For example, I have type definitions of the Turing machine's symbols and the game's creature types that represent those symbols, and a function `creature` that converts a symbol to a type. 

Also, since I represented the board as a multiset rather than a list (the game has no inherent geometry), but the symbols to the left and right of the head on a Turing machine as lists (those do have inherent order), I had to have a way of converting lists to the representation the board expects, which is why I wrote `side` as a function that converts a list of Turing machine symbols to a list of their in-game representations. These lists later get coerced into a multiset in my proofs. One major point here is that since Magic doesn't have any notion of "distance", the authors used a rather clever scheme for encoding it: creatures have stats, and the larger their toughness stat is, the further away they are from the head of the machine. This is what all of our "distance" metrics are based on!

To formally link the game to the Turing machine, I wrote an `Encodes` relation that tells you if a given board precisely encodes the given Turing machine configuration. In other words, the head is the game's encoding of the head, and the left and right sides of the tape are correct (this is why `side` was so important). 

## Main Theorems

There are many supporting lemmas in every other file, but the main theorems that actually describe the behavior of MTG's Turing completeness are in `Forward.lean` and `Main.lean`. First, there's `forward`, which is the final theorem in `Forward.lean`. This theorem states that if we have a board encoding some configuration `c` of our Turing machine, and a computational step that takes us from `c` to `c'` in the Turing machine, one game cycle takes our board from encoding `c` to encoding `c'`. This allows us to prove that the game's setup actually does indeed represent the Turing machine that the authors claim it does, at least from one state to the next.

Next, we have `run_forward` and `run_back`, which generalize this idea to multiple steps using a reflexive transitive closure over the Turing machine (`run_forward`) and the game states (`run_back`). These theorems tell us that the game matches the machine, and the machine matches the game. 

With that, we can prove our truly "main" theorem: starting from a board encoding some initial configuration `c`, Alice wins the game if and only if the Turing machine halts from that configuration. We also prove `runs_forever`, which is the counterpart to this theorem: if the machine *doesn't* halt, then the game never ends (more specifically, there always exists a "next state" for the game to progress to). 

# AI Acknowledgement

I came up with the core ideas of how to prove the theorem through back-and-forth conversation with AI. After finalizing my plan, I had AI write me skeleton Lean files containing the theorem statements, which I then went on to prove myself. I don't want to leave the AI contributions unacknowledged, so I'm writing this briefly for the sake of transparency.