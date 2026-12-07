# The transversal achievement game lasts exactly 2n+3 plies

Proof of Conjecture 14 of Kevin Guan, *The transversal achievement game on a square grid*, arXiv:2608.13501.

- `paper/transversal_length.pdf` (source `.tex`): the paper. It contains the statement on the use of AI tools.
- `proof_zh.md`: the original proof draft (in Chinese) that the paper is based on; the scripts below refer to it as `证明.md`.
- `lean/`: Lean 4 formalisation of the lower bound and of the exact game length.
- `scripts/`: exhaustive solvers and strategy checkers (Python 3, standard library only).

## Lean

The four files `LowerBoundGeometry.lean`, `LowerBoundThreats.lean`, `LowerBound.lean` and `Optimal.lean` extend Kevin Guan's Lean project, which defines the game (`Game.lean`) and proves the upper bound. Guan's code is **not** included here. To check the proof:

```bash
git clone https://github.com/keverage-guan/transversal.git
cd transversal
git checkout ac53958
# copy the four files into lean_verification/project/
cd lean_verification
lake exe cache get
lake build
lake env lean <path-to>/Check.lean   # prints the axioms used
```

Main theorems (namespace `Transversal`):

- `lower_bound`: for all n ≥ 4, ¬ `XCanWin (n+1)` from the empty board;
- `optimal_length`: for all n ≥ 4, n+2 is the least k such that `XCanWin k` from the empty board, i.e. the game lasts 2n+3 plies.

No `sorry`; only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. Guan's files are unchanged. The side result on the variant without O-wins (Proposition `prop:needO` in the paper) is not formalised.

## Scripts

| Script | Purpose |
|---|---|
| `xcanwin.py` | Memoised minimax solver, a direct translation of Guan's `XCanWin`; confirms the exact length for n = 4, 5 |
| `xcanwin_noOwin.py` | Same, for the variant in which O's transversals do not end the game |
| `verify_defense.py` | Plays the explicit O defence against every X line up to X's (n+1)-st stone |
| `indep_defense.py`, `indep_defense_fast.py` | Independent re-implementation of the defence, written only from the proof text |

Usage: `python <script> n` (see each docstring). n = 5 takes about 10–15 minutes.
