# No Passive Body Radiates More Than 4.39 Times as Much as Its Enclosing Blackbody Sphere

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/VMGFP.XKFXJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25735898  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25644380  
**Hexagon Math:** https://hexagonmath.org/2612.08335

## Abstract

The Stefan–Boltzmann law limits the heat that a body much larger than the thermal wavelength can radiate. Smaller bodies can radiate more than a blackbody of their size, and it was open whether a single limit holds for every size and every material. We prove that one does. Whatever its material, a linear, time-invariant, causal and passive body at uniform temperature radiates into empty space at most 4.39 times as much power as an enclosing black sphere at the same temperature. The limit is a universal function of the radius of this sphere in units of the thermal wavelength, and 4.39 is its computed maximum. If no signal in the body travels faster than light, as in every real body, the number drops to 4.03. For small bodies the limit becomes proportional to the radius, like the one that Purcell found in 1969 for small non-magnetic grains. For large bodies it tends to 1, the value of the Stefan–Boltzmann law. The proof uses causality, which ties the emission at one frequency to the emission at all others, separately for each multipole.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_finite_stefan_boltzmann/tree/main/lean (see the [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md)). Lean 4 and a separate local run of `nanoda` 0.4.32 checked the full proof library. The four statements checked by `lake comparator` concern Theorems 1–3. The library has eight mapped declarations and no custom axioms. Two need no outside theorem input. They cover Lemma 1 and the optimization, continuity and small-size estimates of Theorem 3 for feasible spectra. The other six take explicit inputs as theorem parameters. Lean leaves these inputs unproved. These include two short steps of this paper, preservation of real power under the hybrid port exchange and the orientation averages, including cancellation of the mixed moment. Other inputs include the Herglotz representation, passive scattering and boundary data, tested field and vacuum identities in hybrid coordinates, the permittivity bound and Airy estimates. Sharpness concerns an abstract resistive load and the scalar Ohmic sphere formula. Theorem 4, Corollary 4.1 and Theorem 5 have [conditional results](lean/README.md) outside the comparison. Theorem 4(i) in version 3 retains the front-speed assumption (H4) and removes the extra material restrictions from the bound Π/2 ≤ 4π. Lean derives that bound from the static-field identities, nonnegative energies and polarizability limits used in the second argument in Appendix C. Inputs include a directional extinction inequality with mixed terms, essentially uniform optical cutoff convergence in orientation for almost every positive frequency, static field identities and limits, a trace bound and, where needed, spectral feasibility, Kirchhoff balance and nonlinear budgets. The library proves the exact small-size slopes of Theorem 4(iii). The conductance derivative holds at fixed emissivity and absorptivity spectra. In Theorem 5(i), Lean proves that the ordinary normalized conductance bound tends to one at large sizes for both general and non-magnetic bodies. The library gives the ordinary bath bound in both directions and the unified Purcell flux bound for the hotter body radiating into a cooler bath. The reverse unified flux bound, the general unified conductance ceiling and its large-size limit remain outside Lean. The optical tail argument, numerical peaks 4.39, 3.154, 4.03 and 2.71, material benchmarks, construction of physical bodies from Maxwell’s equations, full matrix polarizability comparisons and derivation of the two-body far-field formula from scattering amplitudes remain outside Lean.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_finite_stefan_boltzmann/

## Contents

- `paper/finite_stefan_boltzmann_law_v3.pdf`: the paper (v3, 35 pages).
- `paper/finite_stefan_boltzmann_law_v3.tex`: its LaTeX source.
- `paper/fig1_front.pdf, paper/fig2_multipole_saturation.pdf, paper/fig3_real_materials_experiments.pdf, paper/fig1_universal_curves.pdf, paper/fig4_airy_asymptotics_two_body.pdf`: the figures.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_finite_stefan_boltzmann/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_finite_stefan_boltzmann/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 02:35:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982091** (`2026-12-29 02:40:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
