# AI-assisted solutions to three open conjectures

Author: **Zihong Wei** (ORCID [0009-0004-4624-7065](https://orcid.org/0009-0004-4624-7065))

This repository contains three results on published open conjectures, together with their papers or proof drafts, computer-assisted certificates and Lean 4 formalisations. **The mathematical work was done mainly by AI systems.** See [Use of AI](#use-of-ai) below before relying on anything here.

| Folder | Conjecture | Result | Status |
|---|---|---|---|
| [`qb-heralded-purity/`](qb-heralded-purity/) | Quesada–Brańczyk, Phys. Rev. A **98**, 043813 (2018): for a non-Gaussian phase-matching function, the purity-optimal pump is Gaussian | **Disproved**, with rigorous counterexamples (interval/rational-arithmetic certificates) and a quantitative analysis of the gap | Preprint (paper + certificates) |
| [`transversal-game/`](transversal-game/) | Kevin Guan, arXiv:2608.13501, Conjecture 14: the transversal achievement game lasts exactly 2n+3 plies | **Proved** for all n ≥ 4; lower bound formalised in Lean 4 | Preprint (paper + Lean + solvers) |
| [`entanglement-potential/`](entanglement-potential/) | Li et al., Sci. Rep. **13**, 11722 (2023): for two-mode Gaussian states, the entanglement potential equals h₀ of the squeezing | **Proof draft**; finite-dimensional algebraic steps formalised in Lean 4 (43 statements) | Draft only, no paper yet |

None of this work has been peer-reviewed, and none of it has yet been checked by an independent human expert.

## Use of AI

The author started the project, asked AI systems to search the literature for open conjectures, chose which ones to pursue, and made the decisions about scope and publication. The derivations, proofs, code, Lean formalisations and manuscripts were produced mainly by:

- **Claude** (Anthropic, Claude Opus 5.5): literature search, initial numerics and derivations, line-by-line cross-checking, independent re-implementations, Lean formalisation of the entanglement-potential algebra, and drafting of all texts;
- **OpenAI Codex** (GPT-6.2 Astra and GPT-6.2 Sol): rigorous proofs and certificates, the transversal-game proof, and its Lean formalisation;
- an agent based on a **DeepSeek-V4-series** model: independent read-only reviews.

Correctness currently rests on cross-review among these systems, on the computer-assisted certificates, and on the Lean kernel (for the parts that are formalised). The author is still working through the arguments. Each paper contains a detailed statement of AI use. No AI system is listed as an author; the author takes responsibility for the content.

## Lean

Both Lean projects use Lean 4.28.0 and Mathlib v4.28.0. All headline theorems are free of `sorry` and depend only on `propext`, `Classical.choice` and `Quot.sound`. Lean only certifies that the proof matches the formal statement; whether the formal statements faithfully express the intended mathematics still needs independent human review.

- `transversal-game/lean/` contains only the **four new files**. They build on Kevin Guan's project [keverage-guan/transversal](https://github.com/keverage-guan/transversal), which is not redistributed here; see that folder's README.
- `entanglement-potential/lean/` is a self-contained Lake project.

## License

- Code (Python, Lean): MIT License, see [`LICENSE`](LICENSE).
- Papers and proof texts: Creative Commons Attribution 4.0 International (CC BY 4.0).

## Contact and feedback

Comments, corrections and reports of errors are very welcome. Please open an issue.
