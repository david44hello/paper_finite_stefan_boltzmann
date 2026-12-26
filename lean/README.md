<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Each of the seven numbered results of version 1 of the paper has a Lean theorem in the library (8 named declarations: 2 without external cited inputs and 6 given cited classical theorems and explicit field equations, energy identities, orientation data and convergence hypotheses listed below; no custom axioms are declared), and 4 core theorems (Theorems 1–3) are compared with Comparator; the parts and numerical constants (including 4.39, 3.16, 4.03, 2.71, and 0.309215) listed below are not formalized.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the library compiles and checks every proof in Lean's kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the four compared theorems that are proved are exactly the ones stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_finite_stefan_boltzmann/
<!-- LIVE-LINKS-END -->

# Multipole Sum Rules and Finite-Size Stefan-Boltzmann Bounds from Passive Scattering and Airy Estimates: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_finite_stefan_boltzmann).

Theorem numbers as in version 1 of the paper.

Each of the seven numbered results of version 1 of the paper (Lemma 1, Theorems 1–5, and Corollary 4.1) has a Lean declaration in `FiniteStefanBoltzmann/Paper/Statements.lean` (8 named declarations; Lemma 1 and Theorem 3 Parts (i)–(iii), without boundedness, need no cited external input; the others are conditional; the parts listed below are not formalized):
- **2 declarations without external cited inputs**: `lemma_1_hankel_properties` (Lemma 1, unconditional) and `theorem_3_unconditional` (Theorem 3, Parts (i)–(iii) without boundedness; the FDT power-ceiling clauses take per-channel feasibility `IsFeasibleSpectrum`, which Theorems 1 and 2 yield under `HerglotzNevanlinnaInput` and the body inputs, while the combined power bound for a body is not a separate Lean theorem).
- **6 declarations conditional on explicit typed input structures** (passed as theorem parameters rather than proved in Lean; no custom axioms are declared): `theorem_1_multipole_causal_sum_rule` (Theorem 1), `theorem_2_nonmagnetic_te_causal_law` (Theorem 2), `theorem_3_universal_stefan_boltzmann_law` (Theorem 3, Part (iv) and global boundedness), `theorem_4_purcell_unified_law` (Theorem 4), `corollary_4_1_thinfilm_ceiling` (Corollary 4.1), and `theorem_5_nonequilibrium_and_twobody` (Theorem 5).

The explicit inputs are:
- **Theorems 1–3 (compared):** Bernland–Luger–Gustafsson (2011a) Herglotz–Nevanlinna integral representation (`HerglotzNevanlinnaInput`); Youla (1959) / Wohlers (1965) passive contraction data (`PassiveContractionData`) and, for abstract loads, the weak-operator `r ↑ 1` scattering limit (`PassiveBodyInput.scat_from_reg`); for enclosing-sphere body data on `B_{R+ε}` (`PhysicalBodyInput`, `PhysicalNonMagneticBodyInput`), passive contraction data for every `ε > 0` whose scattering operator is the same `S` after rescaling (`enclosing_scat`) and existence of unregularized boundary fields satisfying the exact coupled scattering equations (`HasEllipticRegBdry`, from which Lean proves convergence of the `r ↑ 1` scattering matrix elements and the `ε ↓ 0` Fatou passage); for Theorem 2 (`NonMagneticBodyInput`), an exact real coupled TE solution at every positive Laplace frequency `s > 0` (`real_coupled_sol`), the tested real-Laplace Maxwell energy identity, vacuum orthogonality, and interior vacuum VSW energy diagonalization (`maxwell_energy`), and an abstract form-domain permittivity energy `epsEnergy s E ≥ ‖E‖^2` for all `s > 0` (the counterpart of `(ε + ε^T)/2 ≥ I`; intended to include regular media and singular PEC inclusions, with no material or PEC instance built in Lean; the vacuum variational inequality and `r ↑ 1` limit are internal steps of the proof); and DLMF 10.20.2, 10.20.4–6, and 9.7.5–8 / Olver (1954) uniform turning-point Airy modulus estimates (`OlverAiryInput`). None of the body inputs is derived in Lean from (H1)–(H2) or from Maxwell's equations. Chu–Grosswald Hurwitz stability and exterior positive-realness, Watson's strict Bessel modulus inequality (`Theorem3Airy.lean`), and the Ohmic-sphere Mie admittance asymptotics are proved unconditionally in Lean rather than assumed.
- **Theorem 4, Corollary 4.1, and Theorem 5 (library declarations outside the comparison):** `OlverAiryInput` (large-`ξ` limits in Theorems 4 and 5); directional extinction sum rule (unmixed electric/magnetic case in Sohl–Gustafsson–Kristensson 2007, eq. (2.8), extended with magnetoelectric cross terms as an explicit directional input from the paper) and uniform finite-multipole truncation convergence (`L → ∞`) of the directional VSW extinction expansion (Mishchenko–Travis–Lacis 2002, p. 119 eq. (5.18a)) on `(Ω, μ)` plus supplied `SO(3)` orientation moments (including the vanishing mixed electric–magnetic moment) and supplied normalized incident-wave covariance (`PurcellSohlInput`); unevaluated exterior/interior Green's first identities at `s > 0` with nonnegative form-domain energies, dipole/higher-harmonic boundary decomposition on `∂B_R`, and `s → 0⁺` static limits (`StaticPolarizabilityInput`, from which Lean derives the explicit sphere integral `4π R^3 - α(s)_{ii}` and PEC comparison); form-domain real-Laplace magnetostatic equations (`NonMagStaticInput`); Lipton's (1993) electrostatic trace inequality (`LiptonTraceInput`); and, where stated in Theorem 4(ii)–(iii), Corollary 4.1, and Theorem 5, per-channel feasibility (`IsFeasibleSpectrum`), global Kirchhoff balance (`HasGlobalKirchhoff` in Theorem 5(i)), and the corresponding nonlinear Purcell budgets (`HasPurcellBudget`, proved conditionally in Theorem 4(i)).

`RegistryChallenge.lean` is the one file with open proofs. It states the 4 compared core theorems (`theorem_1_multipole_causal_sum_rule`, `theorem_2_nonmagnetic_te_causal_law`, `theorem_3_unconditional`, and `theorem_3_universal_stefan_boltzmann_law`) together with their definitions, for independent verification with `lake comparator` and `nanoda`.

Not formalized: numerical values (global peak constants `4.39`, `3.16`, `4.03`, `2.71`, decimal approximation `C_Airy ≈ 0.309215`, and Table 1 landmarks); physical realization of Theorem 1 sharpness as a `PhysicalBodyInput` witness (proved for an abstract `PassiveBodyInput` resistive shell) or of Theorem 2's Ohmic sharpness limit as a `NonMagneticBodyInput` witness (proved, given `HerglotzNevanlinnaInput`, for the scalar formula `ohmicMieTEAdmittance`); the paper's parenthetical remark deriving `(ε + ε^T)/2 ≥ I` from positive-realness plus the vacuum limit (TeX line 320, outside the formal proof); a separate compared geometric bound `C · q^n` for `PsiNonMag` (the compared statement states `C · q^n` for `PsiGen`, while `Theorem3Core.lean` proves polynomial-times-geometric control and summability for both `PsiGen` and `PsiNonMag`); separate dimensional `R^3 T^5` power statements and Lambert `W_0` notation `u_5 = 5 + W_0(-5 e^{-5})` (the formal `Psi` slopes yield the dimensional power forms by substitution); full quadratic-form static polarizability comparisons beyond the diagonal/trace caps; derivation of the orientation- and parity-averaged two-body far-field exchange formula from helicity amplitudes (Theorem 5(ii) assumes only `0 < d` in the algebraic formula, whereas the paper applies it in the physical far-field regime with `d` large compared with both `R_1 + R_2` and the thermal wavelength at `T_1`); and numerical Mie and tabulated-material benchmarks. The [proof guide](WHAT_TO_READ.md) and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) list every statement, hypothesis, and scope note.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 8 distinct declarations across 8 mapped rows (0 unmapped).
PASS Build, source scan and mapped declaration audit.
```

Every statement depends only on Lean's three standard axioms. To print the kernel axioms for all 8 headline declarations, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
