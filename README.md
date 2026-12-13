# Formal Lean 4 Spherical Code Bounds, Bachoc–Vallentin 3-Point SDP, and Sharp Kissing Numbers ($\tau_8 \le 240$, $\tau_{24} \le 196\,560$)

Self-contained **Lean 4** formalization (`Lean v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) certifying **30 declarations**:
1. **General Gegenbauer Positive Definiteness & Delsarte Bound** (`Spherical.normalized`, `Spherical.gegenbauer_psd`, `Spherical.delsarte`): Valid for every dimension $d \ge 2$ and every degree $k \ge 0$ on finite subsets of $S^{d-1} \subset \mathbb{R}^d$.
2. **Bachoc–Vallentin 3-Point Semidefinite Machinery** (`Spherical.bv_positive`, `Spherical.bv_bound`): Positivity of projected three-point Gegenbauer blocks and rank-one SDP upper bound under explicit triple conditions.
3. **25 Exact Rational Spherical Code & Kissing-Number Upper Bounds**:
   - **Sharp kissing-number bounds**: **`Spherical.tau8`** ($\tau_8 \le 240$, $E_8$ lattice) and **`Spherical.tau24`** ($\tau_{24} \le 196\,560$, Leech lattice), plus two-point Delsarte bounds for every dimension $d \in \{4, \dots, 24\}$.
   - **Sharp spherical codes at other angles**: `Spherical.angle6` ($27$ at $c = 1/4$), `Spherical.angle7` ($56$ at $c = 1/3$), `Spherical.angle22` ($275$ at $c = 1/6$), `Spherical.angle23` ($4\,600$ at $c = 1/3$).

## Scope and Honesty Notes

- **30 comparator declarations**: 5 structural theorems + 21 kissing-number upper bounds (`tau4`..`tau24`) + 4 sharp spherical code bounds (`angle6`, `angle7`, `angle22`, `angle23`).
- **No new world records claimed**: All 25 bounds match or lie above known classical values (the 21 kissing bounds match the sharp optima at $d = 8$ and $d = 24$ and give two-point Delsarte bounds in the other 19 dimensions; no lower-bound lattice constructions or strict improvements over Henry Cohn's tables are claimed).
- **Zero `sorry` and standard axioms**: Zero `sorry` occurrences and strictly `{propext, Classical.choice, Quot.sound}` refer specifically to the checked proof modules (`Solution.lean`, `SphericalCodes.lean`, `SphericalCodes/*.lean`). `Challenge.lean` (105 lines, 4.8 KiB) intentionally contains **30 deliberate `sorry` placeholders** as the Palomar audit surface.

## Reproducible Verification

Pinned environment:
- Lean: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`)

```bash
# 1. Fetch precompiled Mathlib oleans and build all Lean proof modules
lake exe cache get
lake build

# 2. Run Lean 4 comparator against Challenge.lean and Solution.lean (30 declarations)
lake comparator --config comparator.json

# 3. Independently verify all 25 exact rational certificates and 435 mutation rejections
python3 -B deliverable/verify_v1.py
```

## Accompanying Note and Deliverables

- Accompanying note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) (source [`paper/PAPER_NOTE.tex`](paper/PAPER_NOTE.tex))
- 25 exact rational certificates & verifier: [`deliverable/spherical_certs_v1.json`](deliverable/spherical_certs_v1.json) · [`deliverable/verify_v1.py`](deliverable/verify_v1.py)

## Author and License

- Author & Maintainer: **Romain Kocupyr**
- License: **Apache-2.0** (see [`LICENSE`](LICENSE))
