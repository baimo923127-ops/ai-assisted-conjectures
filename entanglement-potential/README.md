# Entanglement potential of two-mode Gaussian states

Conjecture of Li et al., *On the equivalence between squeezing and entanglement potential for two-mode Gaussian states*, Sci. Rep. **13**, 11722 (2023), arXiv:2307.10386: for a two-mode Gaussian state σ, the entanglement potential equals P(σ) = h₀[S(σ)], where S is the squeezing of σ.

**Status: proof draft, no paper yet.** The proof was produced by OpenAI Codex (GPT-6.2 Astra), checked section by section by Claude (Anthropic), and reviewed read-only by a DeepSeek-V4-series agent. It has not been checked by a human expert.

- `proof/proof_zh.md`: full proof draft (in Chinese).
- `proof/check.py`: numerical spot checks of the key steps.
- `lean/`: Lean 4 formalisation of **all finite-dimensional algebraic steps** of the proof (43 statements, about 700 lines, no `sorry`, only standard axioms). The README there lists, step by step, what is and is not formalised. Gaussian states, symplectic eigenvalues, the PPT criterion and the KKT/convexity arguments are **not** formalised, because Mathlib does not yet provide them.

Build: `cd lean && lake exe cache get && lake build && lake env lean Check.lean`.
