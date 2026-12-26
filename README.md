# Causality and Passivity Cap Total Far-Field Thermal Radiation Below 4.39 Times the Bounding-Sphere Blackbody Limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/VMGFP.XKFXJ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25651595  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25644380

## Abstract

The Stefan–Boltzmann law caps the total thermal power radiated by a macroscopic body of convex surface area A at temperature T by σ A T⁴, but it fails for wavelength-scale and subwavelength bodies, where resonant multipoles exceed geometric cross sections and earlier single-frequency analyses concluded that finite passive bodies admit no material-independent upper bound on far-field thermal emission. We prove that relativistic causality and electromagnetic passivity alone impose an exact, material-independent, universal ceiling on the total broadband thermal radiation power emitted into vacuum by any passive, causal, linear, time-invariant three-dimensional body enclosed in a sphere of radius R at uniform temperature T, regardless of spatial inhomogeneity, anisotropy, magnetism, nonlocality, nanostructuring, or nonreciprocity. Using a hybrid vector-spherical-harmonic immittance formulation and a Cayley-transform reflection operator, we prove an exact nonlinear Herglotz–Kramers–Kronig sum rule for every multipole channel α = (ℓ, m, p) (ℓ ≥ 1, p ∈ {TM, TE}), ∫₀^∞ |h_ℓ^(1)(x)|² (1 - √(1 - e_α(x))) dx ≤ π/ℓ (x = ωR/c), together with the identical bound for absorptivity a_α(x) without assuming reciprocity, and a strictly tighter full-wave bound ≤ π/(2ℓ+1) on every TE channel of any non-bianisotropic, non-magnetic (μ ≡ μ₀) passive body with (1/2)(ε(s) + ε(s)ᵀ) ≽ I on s > 0; both constants are analytically sharp as boundary-port limits. Exact convex optimization against the Planck spectrum proves a universal finite-size Stefan–Boltzmann law P_rad(T) ≤ 4π R² σ T⁴ Ψ(ξ) in the single dimensionless variable ξ = R k_B T / (ħ c) ∈ (0, ∞). The universal function Ψ(ξ) establishes: (i) a global super-Planckian ceiling Ψ_gen(ξ) ≤ Ψ_max^gen ≈ 4.389 (≤ 4.39) for general passive bodies and Ψ_{μ=1}(ξ) ≤ Ψ_max^{μ=1} ≈ 3.154 (≤ 3.16) for such non-magnetic bodies (tightening to ≤ 4.03 and ≤ 2.71, respectively, for spatially causal non-bianisotropic bodies with relativistic front speed ≤ c and electrically/magnetically passive response (1/2)(ε(s)+ε(s)ᵀ) ≽ I, (1/2)(μ(s)+μ(s)ᵀ) ≽ I on s > 0), refuting unbounded broadband far-field thermal emission; (ii) an exact subwavelength R³ T⁵ law below a universal critical radius ξ_crit where broadband super-Planckian emission relative to the bounding sphere is strictly impossible; and (iii) exact macroscopic recovery Ψ(ξ) = 1 + C_Airy ξ^(-2/3) (ln ξ)^(2/3) (1 + o(1)) as ξ → ∞ with C_Airy = (15/π⁴) 2^(-2/3) Γ(10/3) ζ(10/3) ≈ 0.3092. Combining these multipole laws with an exact nonlinear extension of the Purcell–Sohl–Gustafsson–Kristensson static-polarizability sum rule yields a unified all-scale ceiling that also caps arbitrarily slender geometries such as nanoribbons via their static polarizability, and extends to radiative thermal conductance, entropy production, and orientation- and parity-averaged (or achiral) two-body heat exchange in the far-field single-scattering regime. Single-body ceilings are tested against full-wave Mie calculations (ξ ≲ 9), passive dispersive synthesis, tabulated optical constants (SiC, SiO₂, Si₃N₄, Au, Ag, W, and interstellar dust-grain models), and scale comparisons with published super-Planckian thermal-emission studies.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_finite_stefan_boltzmann/tree/main/lean (see the [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md)). Lean 4 and a separate local run of `nanoda` 0.4.32 checked the full proof library. The four statements checked by `lake comparator` concern Theorems 1–3. The library has eight mapped declarations and no custom axioms. Two need no outside theorem input. They cover Lemma 1 and the optimization, continuity and small-size estimates of Theorem 3 for feasible spectra. The other six take explicit inputs. These include two short steps of this paper, preservation of real power under the hybrid port exchange and the orientation averages, including cancellation of the mixed moment. Other inputs include the Herglotz representation, passive scattering and boundary data, tested field and vacuum identities in hybrid coordinates, the permittivity bound and Airy estimates. Sharpness concerns an abstract resistive load and the scalar Ohmic sphere formula. Theorem 4, Corollary 4.1 and Theorem 5 have [conditional results](lean/README.md) outside the comparison. Inputs include a directional extinction inequality with mixed terms, essentially uniform optical cutoff convergence in orientation for almost every positive frequency, static field identities and limits, a trace bound and, where needed, spectral feasibility, Kirchhoff balance and nonlinear budgets. The conductance derivative holds at fixed emissivity and absorptivity spectra. The library gives the ordinary bath bound in both directions and the unified Purcell flux bound for the hotter body radiating into a cooler bath. It omits the reverse unified bound, the general unified conductance ceiling and its large-size limit. The optical tail argument, numerical peaks 4.39, 3.16, 4.03 and 2.71, material benchmarks, construction of physical bodies from Maxwell’s equations, full matrix polarizability comparisons and derivation of the two-body far-field formula from scattering amplitudes remain outside Lean.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_finite_stefan_boltzmann/

## Contents

- `paper/finite_stefan_boltzmann_law_v2.pdf`: the paper (v2, 26 pages).
- `paper/finite_stefan_boltzmann_law_v2.tex`: its LaTeX source.
- `paper/fig1_universal_curves.pdf, paper/fig2_multipole_saturation.pdf, paper/fig3_real_materials_experiments.pdf, paper/fig4_airy_asymptotics_two_body.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_finite_stefan_boltzmann/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_finite_stefan_boltzmann/blob/main/timestamps/v1.01/SHA256SUMS.txt) (26 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 08:05:03 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 08:05 UTC`)
- **`v1.02`** — [`timestamps/v1.02/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_finite_stefan_boltzmann/blob/main/timestamps/v1.02/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.02/SHA256SUMS.txt`](https://github.com/david44hello/paper_finite_stefan_boltzmann/blob/main/timestamps/v1.02/SHA256SUMS.txt) (26 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 09:18:41 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 09:18 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_finite_stefan_boltzmann/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_finite_stefan_boltzmann/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 01:28:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981628** (`2026-12-26 01:58:56 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_finite_stefan_boltzmann/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_finite_stefan_boltzmann/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 09:55:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981674** (`2026-12-26 10:15:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
