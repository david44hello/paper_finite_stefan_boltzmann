<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The library has eight mapped declarations covering parts of the seven numbered results. Two need no outside theorem input. Six are conditional on the inputs below, including two short steps of this paper. The proof takes preservation of real power under the hybrid port exchange and the orientation averages, including the vanishing mixed moment, as given. It declares no custom axioms. Comparator checks four statements from Theorems 1–3. The numerical ceiling 4.39 and the other exclusions below remain outside Lean.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the library compiles and checks every proof in Lean's kernel | passed |
| nanoda | Version 0.4.32 checked the full library export locally and the four selected proofs in a separate Comparator run. | passed |
| Comparator | the four compared theorems that are proved are exactly the ones stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_finite_stefan_boltzmann/
<!-- LIVE-LINKS-END -->

# Multipole Sum Rules and Finite-Size Stefan-Boltzmann Bounds from Passive Scattering and Airy Estimates: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_finite_stefan_boltzmann).

Theorem numbers as in version 1 of the paper.

[Statements.lean](FiniteStefanBoltzmann/Paper/Statements.lean) gives eight declarations for Lemma 1, Theorems 1–5 and Corollary 4.1. The list below distinguishes the conclusions proved in Lean from the assumptions and exclusions.
- **Two declarations without outside theorem inputs.** `lemma_1_hankel_properties` proves Lemma 1. `theorem_3_unconditional` treats Theorem 3(i)–(iii) without global boundedness. Its power bounds take feasible spectra (`IsFeasibleSpectrum`). Theorems 1 and 2 supply feasibility under the stated inputs. Combining these for a body is a separate application outside the formal statements.
- **Six conditional declarations.** Theorem 1 is `theorem_1_multipole_causal_sum_rule`, Theorem 2 is `theorem_2_nonmagnetic_te_causal_law` and Theorem 3(iv) with global boundedness is `theorem_3_universal_stefan_boltzmann_law`. The library also contains `theorem_4_purcell_unified_law`, `corollary_4_1_thinfilm_ceiling` and `theorem_5_nonequilibrium_and_twobody`. The hypotheses are theorem parameters.

## Inputs and deductions

**Theorems 1–3.** The proofs use the Herglotz–Nevanlinna integral representation of Bernland, Luger and Gustafsson (2011a) and passive contraction data in the sense of Youla (1959) and Wohlers (1965). Abstract loads supply the weak-operator scattering limit as `r ↑ 1`. The enclosing-sphere inputs supply contraction data for every positive enlargement, the same rescaled scattering operator and exact unregularized boundary fields (`HasEllipticRegBdry`). Lean derives convergence of scattering matrix elements and the limiting inequality as the enlargement shrinks to zero.

For Theorem 2, `NonMagneticBodyInput` also requires `HasEllipticRegBdry`, a real coupled transverse electric (TE) solution at each positive Laplace frequency and the energy bound `epsEnergy s E ≥ ‖E‖²`. Its `maxwell_energy` field supplies the tested Maxwell identity in hybrid coordinates, vacuum orthogonality and the diagonal vacuum energy expansion with the TE admittance. This incorporates the paper's real-power identity `Re ⟨u_in, j⟩ = Re ⟨v, i_L⟩` and, for the real TE data, `v_α = j_α`. The first follows by conjugate symmetry when the TE ports are exchanged. The second is the definition of the TE component of `j`. Lean takes those identifications in the supplied data and proves the vacuum variational inequality and the regularization limit. It does not construct material or perfect-conductor instances or derive the body inputs from Maxwell's equations or (H1)–(H2).

The large-size analysis takes the uniform turning-point Airy estimates in `OlverAiryInput` (Olver 1954 and DLMF 10.20.2, 10.20.4–6 and 9.7.5–8). The library proves Chu–Grosswald stability, exterior positive-realness, Watson's strict Bessel modulus inequality and the scalar Ohmic-sphere admittance asymptotics.

**Theorem 4 and Corollary 4.1.** The following inputs are explicit.

- `PurcellSohlInput.dir_sum_rule` includes both magnetoelectric cross terms. This is a supplied directional inequality of the paper. Sohl, Gustafsson and Kristensson (2007), equation (2.8), give the unmixed case.
- Mishchenko, Travis and Lacis (2002), p. 119, equation (5.18a), give the directional extinction expansion. Separately, `dir_optical` assumes that for almost every positive wavenumber the real finite-multipole sums converge essentially uniformly over orientations as the cutoff tends to infinity. The [guide](WHAT_TO_READ.md) gives the argument for physical plane waves using Theorem 1 outside Lean. The cited expansion alone does not supply that convergence.
- The probability space supplies the electric and magnetic orientation moments, the vanishing mixed moment and the normalized incident-wave covariance. These inputs include the paper's symmetry argument that reversing propagation at fixed electric polarization cancels the mixed moment. Lean uses the moments, integrates finite optical sums and passes to the limit to prove the averaged identity and trace bound.
- `StaticPolarizabilityInput` supplies the unevaluated interior and exterior Green identities at positive Laplace frequency, nonnegative energies, the dipole and higher-harmonic decomposition and static limits. Lean evaluates the sphere integral `4π R³ − α(s)ᵢᵢ` and derives the conducting-sphere comparison. `NonMagStaticInput` supplies the magnetic dipole relation, curl integration by parts, excess dielectric energy relation, its nonnegativity and the diagonal static limits. Lean derives the eddy-current identity and magnetic trace sign. Corollary 4.1 also takes Lipton's (1993) electrostatic trace inequality.
- The later bounds use per-channel feasibility, nonlinear Purcell budgets and the Airy estimates where stated. Theorem 4(i) derives the budget conditionally.

**Theorem 5.** The bath result uses feasible spectra and global Kirchhoff balance. It gives equilibrium vanishing, the Herglotz–Chu heat-flux bound in both temperature orders and the forward entropy bound. With a supplied nonlinear budget, the additional unified Purcell flux bound in the statement is for `T₁ > T₂ > 0` only. The derivative at equilibrium varies the body temperature at fixed emissivity and absorptivity spectra. The ordinary conductance bound uses `PsiG`, with limit one at large thermal size given the Airy estimates. The unified results include the exact small-size slope for `PsiGUnifDual` at the nonmagnetic budget `Π = 4π` and a linear bound at every size given `HasPurcellBudget (2π)`. The two-body estimates start from the averaged far-field functional for feasible spectra.

`RegistryChallenge.lean` contains the four open goals for Comparator. The proof library does not import those goals.

## Limits of the formalization

Theorem 5(i) does not state the reverse unified Purcell bath ceiling for `T₁ < T₂`, a separate unified entropy ceiling, the general unified conductance ceiling for arbitrary `Π` or its large-size limit. The physical derivation of the uniform optical cutoff tail in Theorem 4 is outside Lean.

Other exclusions include numerical peaks `4.39`, `3.16`, `4.03` and `2.71`, the decimal approximation `C_Airy ≈ 0.309215`, Table 1 landmarks, numerical Mie calculations and material benchmarks. The sharpness witnesses are an abstract resistive load and, given the Herglotz representation, the scalar Ohmic sphere formula. The package does not construct the corresponding physical bodies. It also omits the sufficient-condition argument for the permittivity bound preceding Theorem 2.

The compared geometric bound `C · q^n` applies to `PsiGen`. The library proves polynomial-times-geometric control and summability for both `PsiGen` and `PsiNonMag`. Separate dimensional `R³ T⁵` statements, the Lambert W expression for the optimizing parameter and full static matrix inequalities beyond the diagonal and trace caps remain outside Lean.

The derivation of the orientation- and parity-averaged two-body formula from helicity amplitudes is outside Lean. The formula takes positive distance. Its physical use requires a separation large compared with both the sum of the radii and the thermal wavelength at the hotter temperature. See the [proof guide](WHAT_TO_READ.md) and [claim map](CLAIM_MAP.tsv).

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

To inspect kernel dependencies of the eight declarations, run `lake env lean PrintAxioms.lean`. Only Lean's three standard axioms occur. The six conditional declarations still require their stated inputs.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
