# `quantum-qldpc-lean4`

Zero-Mathlib, pure-`Init` Lean 4 (`v4.37.0-rc1`) formal verification of bivariate-bicycle qLDPC CSS codes, Walsh–Fourier safe-syndrome dominance, reversible finite-field decoder primitives, discrete metric-tensor circuit routing bounds, and Temperley–Lieb / Yang–Baxter braided gate compression.

- **Author:** Ishan Gupta (`ig1039@rit.edu`), Rochester Institute of Technology
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`0` external dependencies, `100%` pure Lean `Init`)
- **Companion Proof Auditor:** [`intutic/lean-proof-audit`](https://github.com/intutic/lean-proof-audit)
- **License:** MIT (see [LICENSE](LICENSE))

---

## Verified Theorems (`Challenge.lean` -> `SolutionQuantum.lean`)

All eight theorems in self-contained zero-import [Challenge.lean](Challenge.lean) are proved in [SolutionQuantum.lean](SolutionQuantum.lean) (`0 sorry`, `{propext, Quot.sound, Classical.choice}` only) and verified via `lake comparator --config comparator.json --paranoid`:

| Theorem (`CryptProofsChallenge.*`) | Summary |
|---|---|
| `ibm_gross_144_12_12_and_steane_7_1_3_css` | Row/column weights (`6`/`3`), CSS commutation, rank-`6` stabilizer nullspaces, and `12` weight-`>= 12` symplectic logical operator pairs of IBM's `[[144, 12, 12]]` Gross bivariate-bicycle qLDPC code, plus `[[7, 1, 3]]` Steane self-orthogonality and exact distance `d = 3`. |
| `walsh_fourier_coset_dominance_and_safe_witness` | Exact $\mathbb{N}/\mathbb{Z}$ Walsh–Fourier coset dominance, uniform-weight witness-pool Gibbs union bound, linear parity-check syndrome-image closure, and exhaustive `128`-word Steane witness protection. |
| `decoder_optimizer_algebraic_soundness` | `4-T / 0-T` dynamic temporary-AND clean-ancilla semantics and reverse round-trip, plus finite-field inverse/domain/factorization soundness over $\mathrm{GF}(151)$, $\mathrm{GF}(2^8)$ (`0x11d`), and $\mathrm{GF}(2^4)$ (`0x13`). |
| `quantum_tensor_geometry_bits_times_meters_routing` | Discrete metric-tensor (`"bits x meters"`) cross-cut routing lower bound, 3-terminal Steiner half-perimeter inequality, degree-bounded hardware no-zero-SWAP obstruction, and `[[144, 12, 12]]` Gross 2D Manhattan wire-reach separation (`1,224` vs. `432`). |
| `quantum_utility_cultivation_and_dna_codec` | Rayleigh subspace monotonicity and spin-sector closure, exact-weight Hamming-projection optimality and elitist CVaR monotonicity, and parity-dinucleotide DNA codec (`GC = 50%`, max homopolymer `<= 2`, distance doubling $d_{\mathrm{nt}} = 2 d_{\mathrm{H}}$). |
| `quantum_singleton_starling_framing_and_parity_lp_collapse` | Quantum Singleton `156Q` fault-tolerant bound, `198`-logical-qubit zero-Stage-2 `p = 10⁻³` magic-state cultivation survival, `35,673^9 > 2^136` mixed-radix framing round-trip, universal constant-weight parity-LP `100%` fractional collapse, and `13+13` `A(26, 4, 9)` outer-layer optimality. |
| `quantum_yang_baxter_temperley_lieb_and_positive_interp` | `3`-qubit singlet Temperley–Lieb $TL_3(2)$ Hamming-weight conservation and non-commutativity/entangling witnesses on $J(3, 1)$, arbitrary-dimension $\mathbb{Z}[i]$ parametric Yang–Baxter equation, scaled unitarity, Kauffman-bracket $B_3$ representation, `5 -> 1` braided triangle gate compression, and positive-kernel Cauchy–Schwarz attainment. |
| `quantum_tableau_toffoli_elim_and_seven_pillar_escape` | Entangled `±Z_a Z_b` / `+X_t` stabilizer-tableau Toffoli & temporary-AND elimination (`tableauElim` exact semantics, dynamic `T`-count monotonicity, `+X_t` statevector invariance, and `12 T -> 0 T` Bell/Dicke cascade collapse) plus finite-size 7-pillar `UniformP` classical-simulation escape witnesses (`Excitation`, `SymSubspace`, degree-3 heavy-hex `Matchgate` 1D wire distance `>= 2`, and `HTHBarrier` non-collapse). |

---

## Reproducible Multi-Kernel Verification

```sh
# 1. Build pure-Init challenge and solution (zero external packages, ~15 s)
LEAN_NUM_THREADS=2 lake build Challenge SolutionQuantum

# 2. Run 6-kernel paranoid comparator replay (Linux with bubblewrap; add --inadvisably-no-sandbox on macOS)
lake comparator --config comparator.json --paranoid
```
