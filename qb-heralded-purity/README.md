# Code and data for "Non-Gaussian pumps can beat Gaussian ones: disproof and quantitative analysis of the Quesada–Brańczyk conjecture"

This folder contains the computer-assisted proofs (certificates), the numerical searches and the independent check scripts behind the paper in `paper/`.

## Requirements

- Python 3.10 or later. Tested with Python 3.13.9.
- Packages:
  - `sympy` (tested with 1.14.0), used by the exact and interval certificates;
  - `numpy` (tested with 2.3.5) and `scipy` (tested with 1.16.3), used by the numerical searches and checks.
- The rigorous certificates use only exact rational arithmetic: Python's `fractions`, plus SymPy polynomials and real-root counting. No floating-point comparison enters a certified inequality.

## Map from the paper to the code

| Claim in the paper | Script | Expected output |
|---|---|---|
| Theorem `thm:counter`, two-level input (rigorous, CA) | `certificates/certificate_fock.py` | `certificate_fock.log`, ends with `PASS` |
| Theorem `thm:counter`, sinc phase matching (rigorous, CA): Gaussian supremum ≤ 0.80226, explicit pump ≥ 0.8031693 | `certificates/certificate_sinc.py` | `certificate_sinc.log`, ends with `PASS` |
| Theorem `thm:counter`, finite balanced example: $P(f,f)=2203883/5120000$, $P_G<383/1000$, $R>0.0768$ (rigorous, CA) | `balanced/certificate.py` | `balanced/certificate.log` |
| Table `tab:num`, numerical search at $\theta=\pi/4,\pi/6,\pi/10$ (not certified) | `balanced/search.py` → `refine.py` → `families.py` → `verify.py` → `finish.py` (argument: 4, 6 or 10), then `cover.py` | `*.log`, `final*.json`, `verified*.json`, `cover.json`; candidate states are in `balanced/angle*/R.txt` and `D.txt` |
| Proposition `prop:tf` (time–frequency form), and numbers quoted in the text: perturbative bound at $\pi/10$, witness gains, spectral upper estimate 28.644% | `checks/review_check.py` | prints the case table and the quoted numbers |
| Proposition `prop:tf`, grid-based cross-check (shows discretisation error) | `checks/qb_l4_check.py` | SVD, $\chi$-formula and $2\|f\|_{U^3}^8$ columns |
| Independent re-implementations of the counterexamples and of the balanced candidate | `checks/qb_verify_A.py`, `checks/qb_verify_B.py` | see script docstrings |
| Initial numerics: counterexample search, leading-order perturbation check, sinc pump optimisation | `numerics/qb_check.py`, `qb_pert.py`, `qb_sinc.py`, `qb_sinc_smooth.py`, `qb_box.py`; shared core in `qb_fast.py` | `*.log` |

## How to reproduce

Run each script from the folder that contains it, because the scripts import their neighbours and read files by relative path.

```bash
cd certificates && python certificate_fock.py && python certificate_sinc.py && cd ..
cd balanced && python certificate.py && cd ..
cd checks && python review_check.py && python qb_l4_check.py && python qb_verify_A.py && python qb_verify_B.py && cd ..
```

On a laptop the three certificates finish in under one second, and `qb_verify_B.py` takes about one minute.

The full balanced search pipeline is run by `balanced/rerun.ps1` (PowerShell). An equivalent bash loop is:

```bash
cd balanced
for d in 4 6 10; do for s in search refine families verify finish; do python -u $s.py $d > $s$d.log; done; done
python -u cover.py > cover.log && python -u certificate.py > certificate.log
```

The pipeline uses fixed seeds. In our run it finished within about half an hour, with the three angles processed in parallel. The `.npz` files in `angle*/` are its intermediate states, kept so that `verify.py`, `finish.py` and `cover.py` can be rerun without repeating the search.

## Notes

- `numerics/qb_sinc_smooth.py` reads `qb_sinc_gamma_n240.npy`, which is written by `numerics/qb_sinc.py` and is not included.
- Values labelled "numerical" in the paper (Table `tab:num`) rely on floating-point optimisation and are not certified. Only the three certificates above are rigorous.
- Use of AI tools: this code was written with substantial assistance from AI systems (Anthropic Claude, OpenAI Codex), as described in the paper's statement on the use of AI tools.

## License

- Code: MIT License (see `../LICENSE`).
- Paper (`paper/`): Creative Commons Attribution 4.0 International (CC BY 4.0).
