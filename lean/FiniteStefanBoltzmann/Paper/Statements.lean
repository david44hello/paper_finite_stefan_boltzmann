-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FiniteStefanBoltzmann.Defs
import FiniteStefanBoltzmann.Proofs.Lemma1Hankel
import FiniteStefanBoltzmann.Proofs.PlanckIntegrals
import FiniteStefanBoltzmann.Proofs.Theorem1General
import FiniteStefanBoltzmann.Proofs.Theorem2NonMag
import FiniteStefanBoltzmann.Proofs.Theorem3Core
import FiniteStefanBoltzmann.Proofs.Theorem3Airy
import FiniteStefanBoltzmann.Proofs.Theorem4Part1
import FiniteStefanBoltzmann.Proofs.Theorem4Duality
import FiniteStefanBoltzmann.Proofs.Theorem5TwoBody

/-!
# Headline Statements
Exact formal statements of all 7 numbered results in Version 1 of the paper:
1. `lemma_1_hankel_properties` — Lemma 1 (`lem:hankel`)
2. `theorem_1_multipole_causal_sum_rule` — Theorem 1 (`thm:general`)
3. `theorem_2_nonmagnetic_te_causal_law` — Theorem 2 (`thm:nonmag`)
4. `theorem_3_universal_stefan_boltzmann_law` — Theorem 3 (`thm:psi`)
5. `theorem_4_purcell_unified_law` — Theorem 4 (`thm:purcell`)
6. `corollary_4_1_thinfilm_ceiling` — Corollary 4.1 (`cor:thinfilm`)
7. `theorem_5_nonequilibrium_and_twobody` — Theorem 5 (`thm:twobody`)
Every comment above a compared theorem names all hypotheses of its statement.
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology
open Filter MeasureTheory Set Asymptotics

/-- **Lemma 1 (`lem:hankel`, Properties of `|h_ℓ^{(1)}(x)|^2`).** Unconditional (pure Mathlib,
zero external inputs). For every integer `ℓ ≥ 1`: Rayleigh's finite positive expansion, `1 ≤ x^2
|h_ℓ^{(1)}(x)|^2`, strict positivity and strict decrease on `(0, ∞)`, Watson's strict modulus
inequality `|h_ℓ^{(1)}(x)|^2 < (x √(x^2 - (ℓ+1/2)^2))^{-1}` for `x > ℓ + 1/2`, and the exact `x →
0⁺` and `x → ∞` asymptotics. -/
theorem lemma_1_hankel_properties (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (∀ x : ℝ, 0 < x → x ^ 2 * hankelSq ℓ x = rayleighSum ℓ x) ∧
    (∀ x : ℝ, 0 < x → 1 ≤ x ^ 2 * hankelSq ℓ x) ∧
    (∀ x : ℝ, 0 < x → 0 < hankelSq ℓ x) ∧
    StrictAntiOn (hankelSq ℓ) (Ioi (0 : ℝ)) ∧
    (∀ x : ℝ, (ℓ : ℝ) + 1 / 2 < x →
      hankelSq ℓ x < (x * Real.sqrt (x ^ 2 - ((ℓ : ℝ) + 1 / 2) ^ 2))⁻¹) ∧
    ((fun x : ℝ => hankelSq ℓ x -
        ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2)))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(2 * (ℓ : ℤ))))) ∧
    ((fun x : ℝ => hankelSq ℓ x - x ^ (-(2 : ℤ)))
      =O[atTop] (fun x : ℝ => x ^ (-(4 : ℤ)))) := by
  have h1 := lemma_1_hankel_properties_proof ℓ hℓ
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, fun x hx => watson_hankelSq ℓ hℓ x hx,
    h1.2.2.2.2.1, h1.2.2.2.2.2⟩
/-- **Theorem 1 (`thm:general`, Exact Nonlinear Multipole Causal Sum Rule).** Assumes the
Bernland--Luger--Gustafsson (2011a) Herglotz--Nevanlinna representation `hHN :
HerglotzNevanlinnaInput` (Chu--Grosswald Hurwitz and exterior positive-realness are proved
unconditionally in Lean). Proves: (1) for every abstract passive boundary-port load `body :
PassiveBodyInput` (Youla/Wohlers contraction + WOT `r ↑ 1` scattering limit `scat_from_reg`), a.e.
contractivity `‖S(x)‖ ≤ 1`, nonlinear sum rules `≤ π/ℓ`, linear corollaries `≤ 2π/ℓ`, and global
Kirchhoff `HasGlobalKirchhoff`; (2) for every physical 3D body in `B̄_R` (`body : PhysicalBodyInput`,
assuming Youla/Wohlers contraction data and existence of unregularized boundary fields satisfying
the exact coupled scattering equations `HasEllipticRegBdry` on each enclosing sphere `B_{R+ε}`,
without assuming `scat_from_reg`), proves convergence of the `r ↑ 1` scattering matrix elements and
the `ε ↓ 0` Fatou passage yielding contractivity, nonlinear sum rules `≤ π/ℓ`, linear corollaries
`≤ 2π/ℓ`, and `HasGlobalKirchhoff` directly on `B_R`; (3) exact sharpness witnessed by an explicit
`PassiveBodyInput` resistive shell for every `R_0 > 0`. -/
theorem theorem_1_multipole_causal_sum_rule
    (hHN : HerglotzNevanlinnaInput) :
    (∀ body : PassiveBodyInput,
      (∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖body.scatOp x‖ ≤ 1) ∧
      (∀ α : MultipoleChannel,
        IsFeasibleSpectrum α.ell (budgetGen α.ell α.pol)
          (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
        IsFeasibleSpectrum α.ell (budgetGen α.ell α.pol)
          (fun x : ℝ => channelAbsorptivity (body.scatOp x) α)) ∧
      (∀ α : MultipoleChannel,
        IntegrableOn (fun x : ℝ => hankelSq α.ell x *
          channelEmissivity (body.scatOp x) α) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
          channelEmissivity (body.scatOp x) α) ≤ 2 * Real.pi / (α.ell : ℝ) ∧
        IntegrableOn (fun x : ℝ => hankelSq α.ell x *
          channelAbsorptivity (body.scatOp x) α) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
          channelAbsorptivity (body.scatOp x) α) ≤ 2 * Real.pi / (α.ell : ℝ)) ∧
      HasGlobalKirchhoff
        (fun α x => channelEmissivity (body.scatOp x) α)
        (fun α x => channelAbsorptivity (body.scatOp x) α)) ∧
    -- Physical 3D bodies in B̄_R: full r ↑ 1 scattering-limit & B_{R+ε} Fatou reduction (NO scat_from_reg)
    (∀ body : PhysicalBodyInput,
      (∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖body.scatOp x‖ ≤ 1) ∧
      (∀ α : MultipoleChannel,
        IsFeasibleSpectrum α.ell (budgetGen α.ell α.pol)
          (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
        IsFeasibleSpectrum α.ell (budgetGen α.ell α.pol)
          (fun x : ℝ => channelAbsorptivity (body.scatOp x) α)) ∧
      (∀ α : MultipoleChannel,
        IntegrableOn (fun x : ℝ => hankelSq α.ell x *
          channelEmissivity (body.scatOp x) α) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
          channelEmissivity (body.scatOp x) α) ≤ 2 * Real.pi / (α.ell : ℝ) ∧
        IntegrableOn (fun x : ℝ => hankelSq α.ell x *
          channelAbsorptivity (body.scatOp x) α) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
          channelAbsorptivity (body.scatOp x) α) ≤ 2 * Real.pi / (α.ell : ℝ)) ∧
      HasGlobalKirchhoff
        (fun α x => channelEmissivity (body.scatOp x) α)
        (fun α x => channelAbsorptivity (body.scatOp x) α)) ∧
    -- Exact sharpness via explicit PassiveBodyInput resistive shell witness
    (∀ (ℓ : ℕ), 1 ≤ ℓ →
      let eRes (R0 x : ℝ) : ℝ :=
        4 * R0 * exteriorResistance ℓ x /
          ‖(R0 : ℂ) + exteriorImpedance ℓ (-Complex.I * (x : ℂ))‖ ^ 2
      (∀ R0 : ℝ, 0 < R0 →
        ∃ w : PassiveBodyInput,
          (∀ α : MultipoleChannel, α.ell = ℓ →
            ∀ x : ℝ, 0 < x →
              channelEmissivity (w.scatOp x) α = eRes R0 x ∧
              channelAbsorptivity (w.scatOp x) α = eRes R0 x) ∧
          IntegrableOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - eRes R0 x))) (Ioi (0 : ℝ)) ∧
          IntegrableOn (fun x : ℝ => hankelSq ℓ x * eRes R0 x) (Ioi (0 : ℝ))) ∧
      Tendsto (fun R0 : ℝ =>
        ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eRes R0 x)))
        atTop (𝓝 (Real.pi / (ℓ : ℝ))) ∧
      Tendsto (fun R0 : ℝ =>
        ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * eRes R0 x)
        atTop (𝓝 (2 * Real.pi / (ℓ : ℝ)))) :=
  theorem_1_multipole_causal_sum_rule_proof hHN
/-- **Theorem 2 (`thm:nonmag`, Exact Full-Wave Non-Magnetic TE Multipole Causal Law).** Assumes
`hHN : HerglotzNevanlinnaInput` (Bernland--Luger--Gustafsson 2011a) and: (i-a) for a non-magnetic
passive 3D body strictly inside `B_1` (`NonMagneticBodyInput`, assuming Youla/Wohlers passivity,
existence of unregularized boundary fields satisfying the exact scattering equations
`HasEllipticRegBdry`, an exact real coupled TE solution at every `s > 0` `real_coupled_sol`, the
tested real-Laplace Maxwell energy identity, vacuum orthogonality, and interior vacuum VSW energy
diagonalization `maxwell_energy`, and form-domain permittivity energy `epsEnergy s E ≥ ‖E‖^2`
covering regular and singular PEC media), proves the vacuum variational inequality, `r ↑ 1`
convergence, and `IsFeasibleSpectrum α.ell (π/(2ℓ+1))` for every TE channel `α`; (i-b) for any
physical 3D non-magnetic body supported in `B̄_R` (`PhysicalNonMagneticBodyInput`, enclosing in
`B_{R+ε}` with `NonMagneticBodyInput` data and proving the `ε ↓ 0` Fatou passage in Lean), proves
a.e. contractivity `‖S(x)‖ ≤ 1` and full non-magnetic feasibility
`IsFeasibleSpectrum α.ell (budgetNonMag α.ell α.pol)` for every channel `α` (TM and TE); (ii)
exact Mie sharpness integral limit `π/(2ℓ+1)` as `σ → ∞` directly for `ohmicMieTEAdmittance ℓ σ`
(without exhibiting a `NonMagneticBodyInput` witness). -/
theorem theorem_2_nonmagnetic_te_causal_law
    (hHN : HerglotzNevanlinnaInput) :
    (∀ body : NonMagneticBodyInput,
      ∀ α : MultipoleChannel, α.pol = Polarization.TE →
        IsFeasibleSpectrum α.ell (budgetNonMag α.ell Polarization.TE)
          (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
        IsFeasibleSpectrum α.ell (budgetNonMag α.ell Polarization.TE)
          (fun x : ℝ => channelAbsorptivity (body.scatOp x) α)) ∧
    -- Physical 3D non-magnetic bodies in B̄_R: full B_{R+ε} Fatou passage for TM & TE channels
    (∀ body : PhysicalNonMagneticBodyInput,
      (∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖body.scatOp x‖ ≤ 1) ∧
      (∀ α : MultipoleChannel,
        IsFeasibleSpectrum α.ell (budgetNonMag α.ell α.pol)
          (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
        IsFeasibleSpectrum α.ell (budgetNonMag α.ell α.pol)
          (fun x : ℝ => channelAbsorptivity (body.scatOp x) α))) ∧
    (∀ (ℓ : ℕ), 1 ≤ ℓ →
      let eOhm (σ x : ℝ) : ℝ :=
        4 * (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re * exteriorResistance ℓ x /
          ‖ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ)) +
            exteriorImpedance ℓ (-Complex.I * (x : ℂ))‖ ^ 2
      (∀ σ : ℝ, 0 < σ →
        (∀ x : ℝ, 0 < x → 0 ≤ eOhm σ x ∧ eOhm σ x ≤ 1) ∧
        IntegrableOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x))) (Ioi (0 : ℝ))) ∧
      Tendsto (fun σ : ℝ =>
        ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x)))
        atTop (𝓝 (Real.pi / (2 * (ℓ : ℝ) + 1)))) := by
  have hBase := theorem_2_nonmagnetic_te_causal_law_proof hHN
    (fun d hEll => thm1_bridge_of_real_bound hHN (passiveBodyOfEllipticReg d hEll))
  refine ⟨hBase.1, ?_, hBase.2⟩
  intro body
  let physGen : PhysicalBodyInput := {
    R := body.R
    R_pos := body.R_pos
    scatOp := body.scatOp
    scat_measurable := body.scat_measurable
    enclosing := fun ε hε => (body.enclosing ε hε).toPassiveContractionData
    enclosing_scat := body.enclosing_scat
    enclosing_reg := fun ε hε => (body.enclosing ε hε).elliptic_reg_bdry
  }
  have hT1 := (theorem_1_multipole_causal_sum_rule_proof hHN).2.1 physGen
  refine ⟨hT1.1, fun α => ?_⟩
  cases hpol : α.pol with
  | TM =>
    simpa only [budgetNonMag, budgetGen, hpol] using hT1.2.1 α
  | TE =>
    have hT1α := hT1.2.1 α
    have hBpos : 0 < budgetNonMag α.ell Polarization.TE := by
      unfold budgetNonMag; positivity
    refine ⟨enlarged_sphere_scale_pass body.R body.R_pos α.ell α.ell_pos
        (budgetNonMag α.ell Polarization.TE) hBpos
        (fun x => channelEmissivity (body.scatOp x) α)
        hT1α.1.1 hT1α.1.2.1 fun ε hε => ?_,
      enlarged_sphere_scale_pass body.R body.R_pos α.ell α.ell_pos
        (budgetNonMag α.ell Polarization.TE) hBpos
        (fun x => channelAbsorptivity (body.scatOp x) α)
        hT1α.2.1 hT1α.2.2.1 fun ε hε => ?_⟩
    · have h := (hBase.1 (body.enclosing ε hε) α hpol).1
      simpa only [body.enclosing_scat ε hε] using h
    · have h := (hBase.1 (body.enclosing ε hε) α hpol).2
      simpa only [body.enclosing_scat ε hε] using h
/-- **Theorem 3 (`thm:psi`, Parts (i)–(iii) — Pure Mathlib Optimization & Small-`ξ` Law).** Uses
no external cited inputs; the two FDT power ceilings take per-channel feasibility
`IsFeasibleSpectrum` (supplied for physical passive bodies by Theorems 1 and 2). Proves: (i) exact
closed-form convex optimization for every `ℓ ≥ 1`, `ξ > 0`, `B > 0` with unique positive root `λ*`
of the constraint equation, feasibility, integrability, continuity, compact support, a.e.
uniqueness of `optEmissivity`, and universal FDT power ceilings for feasible `gen` and `μ=1`
spectra; (ii) exponential convergence of the series for every `ξ > 0`, continuity, and strict
positivity; (iii) exact characterization of `M_5` (`u_5 = 5(1 - e^{-u_5})`), exact small-`ξ`
asymptotics `(90 M_5 / π^3) ξ + O(ξ^3)` (`gen`) and `(60 M_5 / π^3) ξ + O(ξ^3)` (`μ=1`), and
universal critical radii `ξ_crit > 0`. -/
theorem theorem_3_unconditional :
    (∀ (ℓ : ℕ) (ξ B : ℝ), 1 ≤ ℓ → 0 < ξ → 0 < B →
      (∃! lam : ℝ, 0 < lam ∧
        (∫ x in Ioi (0 : ℝ), hankelSq ℓ x *
          max 0 (1 - lam * hankelSq ℓ x / (2 * planckWeight ξ x))) = B) ∧
      ∀ lam : ℝ, 0 < lam →
        (∫ x in Ioi (0 : ℝ), hankelSq ℓ x *
          max 0 (1 - lam * hankelSq ℓ x / (2 * planckWeight ξ x))) = B →
        IsFeasibleSpectrum ℓ B (optEmissivity ℓ ξ lam) ∧
        IntegrableOn (fun x : ℝ => planckWeight ξ x * optEmissivity ℓ ξ lam x) (Ioi (0 : ℝ)) ∧
        channelOpt ℓ ξ B =
          ∫ x in Ioi (0 : ℝ), planckWeight ξ x * optEmissivity ℓ ξ lam x ∧
        ContinuousOn (optEmissivity ℓ ξ lam) (Ioi (0 : ℝ)) ∧
        (∃ a b : ℝ, 0 < a ∧ a < b ∧
          ∀ x : ℝ, 0 < x → (x < a ∨ b < x) → optEmissivity ℓ ξ lam x = 0) ∧
        (∀ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e →
          IntegrableOn (fun x : ℝ => planckWeight ξ x * e x) (Ioi (0 : ℝ)) →
          (∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x) = channelOpt ℓ ξ B →
          ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), e x = optEmissivity ℓ ξ lam x)) ∧
    (∀ (R hbar kB c T : ℝ) (e : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (budgetGen α.ell α.pol) (e α)) →
      radiatedPower R hbar kB c T e ≤
        4 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 4 *
          PsiGen (thermalSize R kB T hbar c)) ∧
    (∀ (R hbar kB c T : ℝ) (e : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (budgetNonMag α.ell α.pol) (e α)) →
      radiatedPower R hbar kB c T e ≤
        4 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 4 *
          PsiNonMag (thermalSize R kB T hbar c)) ∧
    -- (ii) Exponential convergence, continuity, positivity
    ((∀ ξ : ℝ, 0 < ξ → ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
        ∀ n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TM) +
           channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TE)) ≤ C * q ^ n) ∧
      ContinuousOn PsiGen (Ioi (0 : ℝ)) ∧ ContinuousOn PsiNonMag (Ioi (0 : ℝ)) ∧
      (∀ ξ : ℝ, 0 < ξ → 0 < PsiGen ξ ∧ 0 < PsiNonMag ξ)) ∧
    -- (iii) Exact M_5 characterization, R^3 T^5 law, and critical radii
    ((∃! u5 : ℝ, 0 < u5 ∧ u5 = 5 * (1 - Real.exp (-u5))) ∧
      (∀ u5 : ℝ, 0 < u5 → u5 = 5 * (1 - Real.exp (-u5)) →
        u5 ^ 5 / (Real.exp u5 - 1) = M5Const) ∧
      ((fun ξ : ℝ => PsiGen ξ - (90 * M5Const / Real.pi ^ 3) * ξ)
        =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3)) ∧
      ((fun ξ : ℝ => PsiNonMag ξ - (60 * M5Const / Real.pi ^ 3) * ξ)
        =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3)) ∧
      (∃ ξc : ℝ, 0 < ξc ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξc → PsiGen ξ < 1) ∧
      (∃ ξc : ℝ, 0 < ξc ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξc → PsiNonMag ξ < 1)) :=
  theorem_3_unconditional_proof
/-- **Theorem 3 (`thm:psi`, Full Statement including Part (iv) Airy-Caustic Recovery & Global
Boundedness).** Assumes only `hOlver : OlverAiryInput` (DLMF 10.20.4--6 uniform turning-point Airy
modulus estimate; Watson's inequality is proved in Lemma 1). Proves global boundedness `BddAbove`
of `PsiGen` and `PsiNonMag` on `(0, ∞)` and exact macroscopic Airy-caustic recovery `(Ψ(ξ) - 1) /
(ξ^{-2/3} (ln ξ)^{2/3}) → C_Airy` for both `Ψ_gen` and `Ψ_{μ=1}`. -/
theorem theorem_3_universal_stefan_boltzmann_law
    (hOlver : OlverAiryInput) :
    BddAbove (PsiGen '' Ioi (0 : ℝ)) ∧ BddAbove (PsiNonMag '' Ioi (0 : ℝ)) ∧
    Tendsto (fun ξ : ℝ => (PsiGen ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 CAiry) ∧
    Tendsto (fun ξ : ℝ => (PsiNonMag ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 CAiry) := by
  have hUnc := theorem_3_unconditional_proof
  have hContGen : ContinuousOn PsiGen (Ioi (0 : ℝ)) := hUnc.2.2.2.1.2.1
  have hContNM : ContinuousOn PsiNonMag (Ioi (0 : ℝ)) := hUnc.2.2.2.1.2.2.1
  have hZeroOfO : ∀ (f : ℝ → ℝ) (c : ℝ),
      (fun ξ : ℝ => f ξ - c * ξ) =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3) →
      Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    intro f c hO
    have hpow : Tendsto (fun ξ : ℝ => ξ ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have := ((continuous_pow 3).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    have hsub : Tendsto (fun ξ : ℝ => f ξ - c * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      hO.trans_tendsto hpow
    have hlin : Tendsto (fun ξ : ℝ => c * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have := ((continuous_const_mul c).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    have hadd := hsub.add hlin
    simpa [sub_add_cancel] using hadd
  have hZeroGen : Tendsto PsiGen (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    hZeroOfO PsiGen (90 * M5Const / Real.pi ^ 3) hUnc.2.2.2.2.2.2.1
  have hZeroNM : Tendsto PsiNonMag (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    hZeroOfO PsiNonMag (60 * M5Const / Real.pi ^ 3) hUnc.2.2.2.2.2.2.2.1
  have hBdd := thm3_bddAbove hContGen hContNM hZeroGen hZeroNM hOlver
  have hLim := thm3_airy_limit hOlver
  exact ⟨hBdd.1, hBdd.2, hLim.1, hLim.2⟩
/-- **Theorem 4 (`thm:purcell`, Nonlinear Purcell Sum Rule and Unified All-Scale Law).** Assumes
`hOlver : OlverAiryInput` (used only for the `ξ → ∞` limit `PsiUnifDual → 1`), and locally takes
`PurcellSohlInput` (general `SO(3)` probability space + directional Sohl--Gustafsson--Kristensson
+ uniform finite-multipole truncation convergence of the directional VSW optical theorem as
`L → ∞` + supplied `SO(3)` orientation moments including the vanishing mixed electric--magnetic
moment and supplied normalized incident-wave covariance), `StaticPolarizabilityInput` (unevaluated
exterior/interior Green's first identities at `s > 0` with nonnegative form-domain energies,
dipole + higher-harmonic boundary decomposition on `∂B_R`, and `s → 0⁺` static limits, from which
Lean explicitly computes `∂_r φ_PEC|_{r=R} = -3 cos θ`, evaluates the sphere surface integral
`4π R^3 - α(s)_{ii}`, and proves the PEC comparison), and `NonMagStaticInput` (real-Laplace
magnetostatic equations with nonnegative form-domain excess dielectric dissipation) in Part (i);
Parts (ii) and (iii) assume per-channel feasibility and the nonlinear Purcell budget
`HasPurcellBudget` (proved conditionally in Part (i)) where stated. Proves: (i) nonlinear global
polarizability sum rule `HasPurcellBudget (Π/2)` for `e_α` and `a_α` (deriving the
orientation-averaged optical theorem via `L → ∞` finite-multipole passage and trace formula from
the supplied moments and normalized covariance), plus bounding-sphere caps `Π/2 ≤ 4π` and
`Π/2 ≤ 2π` & `Tr α_m ≤ 0`; (ii) strong convex duality `PsiUnifPrimal = PsiUnifDual`, dual
attainment, unified power ceiling (for feasible spectra with `HasPurcellBudget (Π/2)`), optimal
profile `optEmissivityUnif` with complementary slackness, and vanishing at `HasPurcellBudget 0`;
(iii) all-temperature shape-dependent `T^5` ceiling (assuming
`HasPurcellBudget (trAlphaSum / (6 R^3))`), exact small-`ξ` slopes `60 M_5 / π^3` at `Π = 8π` for
general bodies and `30 M_5 / π^3` at `Π = 4π` for non-magnetic bodies, `PsiUnifDual ≤ Psi`, and
`PsiUnifDual → 1` as `ξ → ∞`. -/
theorem theorem_4_purcell_unified_law
    (hOlver : OlverAiryInput) :
    -- (i-a) Nonlinear Purcell sum rule (from directional Sohl--Gustafsson--Kristensson + HasSum)
    (∀ (R : ℝ) (S : ℝ → VSHSpace →L[ℂ] VSHSpace)
      (alphaE alphaM alphaEM alphaME : Fin 3 → Fin 3 → ℝ),
      (∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖S x‖ ≤ 1) →
      (∀ α β : MultipoleChannel,
        Measurable (fun x : ℝ => @inner ℂ VSHSpace _ (basisVec α) (S x (basisVec β)))) →
      PurcellSohlInput R S alphaE alphaM alphaEM alphaME →
      let Pi_val : ℝ := ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) / (3 * R ^ 3)
      HasPurcellBudget (Pi_val / 2) (fun α x => channelEmissivity (S x) α) ∧
      HasPurcellBudget (Pi_val / 2) (fun α x => channelAbsorptivity (S x) α)) ∧
    -- (i-b) Bounding-sphere caps proved from quasi-static Green & eddy-current identities
    (∀ (R : ℝ) (alphaE alphaM : Fin 3 → Fin 3 → ℝ),
      StaticPolarizabilityInput R alphaE alphaM →
      let trE : ℝ := ∑ i : Fin 3, alphaE i i
      let trM : ℝ := ∑ i : Fin 3, alphaM i i
      let Pi_val : ℝ := (trE + trM) / (3 * R ^ 3)
      trE ≤ 12 * Real.pi * R ^ 3 ∧ trM ≤ 12 * Real.pi * R ^ 3 ∧ Pi_val / 2 ≤ 4 * Real.pi ∧
      (NonMagStaticInput alphaM → trM ≤ 0 ∧ Pi_val / 2 ≤ 2 * Real.pi)) ∧
    -- (ii-a) Strong duality, dual attainment, optimal profile + complementary slackness, power ceiling
    (∀ (B : ℕ → Polarization → ℝ), (B = budgetGen ∨ B = budgetNonMag) →
      ∀ (ξ Pi_val : ℝ), 0 < ξ → 0 < Pi_val →
        PsiUnifPrimal B ξ Pi_val = PsiUnifDual B ξ Pi_val ∧
        ∃ (muP : ℝ) (lam : ℕ → Polarization → ℝ),
          0 ≤ muP ∧ (∀ ℓ p, 0 ≤ lam ℓ p) ∧
          unifDualRaw (planckWeight ξ) B Pi_val = unifDualObj (planckWeight ξ) B Pi_val muP ∧
          (∀ α : MultipoleChannel,
            let eStar := optEmissivityUnif α.ell (planckWeight ξ) (lam α.ell α.pol) muP
            IsFeasibleSpectrum α.ell (B α.ell α.pol) eStar ∧
            ContinuousOn eStar (Ioi (0 : ℝ)) ∧
            (∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ x : ℝ, 0 < x → (x < a ∨ b < x) → eStar x = 0) ∧
            lam α.ell α.pol * (B α.ell α.pol -
              ∫ x in Ioi (0 : ℝ), hankelSq α.ell x * (1 - Real.sqrt (1 - eStar x))) = 0) ∧
          HasPurcellBudget (Pi_val / 2)
            (fun α => optEmissivityUnif α.ell (planckWeight ξ) (lam α.ell α.pol) muP) ∧
          muP * (Pi_val / 2 - ∑' α : MultipoleChannel,
            ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 -
              optEmissivityUnif α.ell (planckWeight ξ) (lam α.ell α.pol) muP x)) / x ^ 4) = 0 ∧
          unifPrimalRaw (planckWeight ξ) B Pi_val = ∑' α : MultipoleChannel,
            ∫ x in Ioi (0 : ℝ), planckWeight ξ x *
              optEmissivityUnif α.ell (planckWeight ξ) (lam α.ell α.pol) muP x) ∧
    (∀ (B : ℕ → Polarization → ℝ), (B = budgetGen ∨ B = budgetNonMag) →
      ∀ (R hbar kB c T Pi_val : ℝ) (e : MultipoleChannel → ℝ → ℝ),
        0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T → 0 < Pi_val →
        (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) →
        HasPurcellBudget (Pi_val / 2) e →
        radiatedPower R hbar kB c T e ≤
          4 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 4 *
            PsiUnifDual B (thermalSize R kB T hbar c) Pi_val) ∧
    -- (ii-b) Vanishing at Π = 0
    (∀ (R hbar kB c T : ℝ) (e : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T →
      HasPurcellBudget 0 e →
      (∀ α : MultipoleChannel, ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), e α x = 0) ∧
      radiatedPower R hbar kB c T e = 0) ∧
    -- (iii) All-temperature shape-dependent T^5 ceiling, small-ξ slopes, large-ξ recovery
    (∀ (R hbar kB c T trAlphaSum : ℝ) (e : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T → 0 ≤ trAlphaSum →
      HasPurcellBudget (trAlphaSum / (6 * R ^ 3)) e →
      radiatedPower R hbar kB c T e ≤
        (M5Const / (6 * Real.pi)) * trAlphaSum * (kB * T) ^ 5 / (hbar ^ 4 * c ^ 3)) ∧
    (Tendsto (fun ξ : ℝ => PsiUnifDual budgetGen ξ (8 * Real.pi) / ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 (60 * M5Const / Real.pi ^ 3)) ∧
      Tendsto (fun ξ : ℝ => PsiUnifDual budgetNonMag ξ (4 * Real.pi) / ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 (30 * M5Const / Real.pi ^ 3)) ∧
      (∀ (ξ Pi_val : ℝ), 0 < ξ → 0 < Pi_val →
        PsiUnifDual budgetGen ξ Pi_val ≤ PsiGen ξ ∧
        PsiUnifDual budgetNonMag ξ Pi_val ≤ PsiNonMag ξ) ∧
      (∀ Pi_val : ℝ, 0 < Pi_val →
        Tendsto (fun ξ : ℝ => PsiUnifDual budgetGen ξ Pi_val) atTop (𝓝 1) ∧
        Tendsto (fun ξ : ℝ => PsiUnifDual budgetNonMag ξ Pi_val) atTop (𝓝 1))) := by
  have hAiry := thm3_airy_limit hOlver
  have hScaleZero : Tendsto (fun ξ : ℝ => ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
    have hlog : Tendsto (fun ξ : ℝ => Real.log ξ / ξ) atTop (𝓝 (0 : ℝ)) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hmul : Tendsto (fun ξ : ℝ => (Real.log ξ / ξ) ^ (2 / 3 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      have h0 := (Real.continuous_rpow_const (q := (2 / 3 : ℝ)) (by norm_num)).continuousAt
        (x := (0 : ℝ)) |>.tendsto.comp hlog
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using h0
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ξ hξ
    have hξ0 : 0 < ξ := by linarith
    have hl0 : 0 ≤ Real.log ξ := Real.log_nonneg (le_of_lt hξ)
    rw [Real.div_rpow hl0 (le_of_lt hξ0), div_eq_mul_inv, mul_comm, ← Real.rpow_neg (le_of_lt hξ0)]
  have hTendstoOne : ∀ f : ℝ → ℝ,
      Tendsto (fun ξ : ℝ => (f ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)))
        atTop (𝓝 CAiry) →
      Tendsto f atTop (𝓝 (1 : ℝ)) := by
    intro f hf
    have hprod : Tendsto (fun ξ : ℝ => f ξ - 1) atTop (𝓝 (0 : ℝ)) := by
      have h1 := hf.mul hScaleZero
      simp only [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with ξ hξ
      have hξ0 : 0 < ξ := by linarith
      have hl0 : 0 < Real.log ξ := Real.log_pos hξ
      have hne : ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) ≠ 0 :=
        mul_ne_zero (Real.rpow_pos_of_pos hξ0 _).ne' (Real.rpow_pos_of_pos hl0 _).ne'
      exact div_mul_cancel₀ _ hne
    have h2 := hprod.add tendsto_const_nhds (b := (1 : ℝ))
    simpa [sub_add_cancel] using h2
  have hIn : Thm4Inputs := {
    watson := fun ℓ x hℓ hx => watson_hankelSq ℓ hℓ x hx
    psiGen_tendsto_one := hTendstoOne PsiGen hAiry.1
    psiNonMag_tendsto_one := hTendstoOne PsiNonMag hAiry.2
  }
  exact ⟨thm4_part_ia_purcell_sum_rule, thm4_part_ib_bounding_sphere_caps,
    thm4_part_ii_strong_duality_and_attainment, thm4_part_ii_power_ceiling,
    thm4_part_ii_zero_pi, thm4_part_iii_shape_t5, thm4_part_iii_small_xi_and_large_xi hIn⟩
/-- **Corollary 4.1 (`cor:thinfilm`, Dielectric-Volume and Thin-Film Broadband Ceiling).** Assumes
only the classical Lipton (1993) / Sohl (2007) electrostatic trace inequality `hL :
LiptonTraceInput V epsS (∑ i, alphaE i i)` together with the non-magnetic static eddy input `hNM :
NonMagStaticInput alphaM` (which yields `Tr α_m ≤ 0` via Theorem 4(i)) and the nonlinear Purcell
budget `HasPurcellBudget ((Tr α_e + Tr α_m) / (6 R^3)) e`. Proves: (i) dielectric-volume broadband
ceiling for arbitrary volume `V ≥ 0` (without slab parameters); (ii) exact shape-independent
thin-film ratio ceiling when `V = t * Aface` (`t, Aface > 0`). -/
theorem corollary_4_1_thinfilm_ceiling
    (R hbar kB c T V epsS : ℝ) (alphaE alphaM : Fin 3 → Fin 3 → ℝ)
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT : 0 < T)
    (hL : LiptonTraceInput V epsS (∑ i : Fin 3, alphaE i i))
    (hNM : NonMagStaticInput alphaM)
    (e : MultipoleChannel → ℝ → ℝ)
    (he_purcell : HasPurcellBudget
      (((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) / (6 * R ^ 3)) e) :
    radiatedPower R hbar kB c T e ≤
      (M5Const / (6 * Real.pi)) * V * (epsS - 1) * (2 + epsS⁻¹) *
        (kB * T) ^ 5 / (hbar ^ 4 * c ^ 3) ∧
    (∀ t Aface : ℝ, 0 < t → 0 < Aface → V = t * Aface →
      radiatedPower R hbar kB c T e /
          (2 * Aface * stefanBoltzmannConst kB hbar c * T ^ 4) ≤
        (5 * M5Const / Real.pi ^ 3) * (epsS - 1) * (2 + epsS⁻¹) *
          (t / (hbar * c / (kB * T)))) :=
  corollary_4_1_thinfilm_ceiling_proof R hbar kB c T V epsS alphaE alphaM
    hR hhbar hkB hc hT hL hNM e he_purcell
/-- **Theorem 5 (`thm:twobody`, Nonequilibrium Radiative Exchange and Two-Body Far-Field
Ceiling).** Assumes `hOlver : OlverAiryInput` (used for the large-`ξ` limits `Ψ_G → 1` and
macroscopic two-body recovery); the finite-`ξ` and subwavelength bounds take per-channel
feasibility `IsFeasibleSpectrum`, global Kirchhoff `HasGlobalKirchhoff`, and (for unified Purcell
bath/conductance bounds) `HasPurcellBudget` as explicit hypotheses. Proves: (i) Single body in a
thermal bath: equilibrium vanishing at `T_1 = T_2`; Herglotz--Chu and unified Purcell
(`netPowerMaxUnif`, assuming `HasPurcellBudget (Π/2)`) bath flux & entropy production ceilings for
`T_1 > T_2` (and reverse bound for `T_1 < T_2`); linear-response conductance `HasDerivAt` at fixed emissivity and absorptivity spectra and ceiling
`16π R^2 σ T^3 Ψ_G(ξ)`; `Ψ_G → 1` as `ξ → ∞`; exact subwavelength slopes `45 M_6/(2π^3)` (`gen`),
`15 M_6/π^3` (`μ=1` HC), and exact unified slope `PsiGUnifDual budgetNonMag ξ (4π) / ξ →
15 M_6/(2π^3)`, plus all-`ξ` Purcell conductance ceiling assuming `HasPurcellBudget (2π)`;
(ii) Orientation- and parity-averaged two-body far-field exchange (for feasible emitter/receiver
spectra `e1, a2`): finiteness (summability of high-mode series in `twoBodyJHalf` and integrability
of `twoBodyExchangeFF`), Cauchy--Schwarz + Minkowski bound for any `L^2(dμ)` cutoffs (including
admissibility of `L_j(k) = ⌊k R_j⌋` and `L_j ≡ 0`), macroscopic recovery `≤ 1 + O(ξ_min^{-1/3}
(ln ξ_min)^{1/3})` at `L_j(k) = ⌊k R_j⌋`, subwavelength co-resonant ceiling (`M_4'`) at
`L_1 = L_2 = 0`, cold-receiver tightening (`M_3`, `T_2 = 0`), and reduction factor
`(1 + 1/√3)^2 / 4 = (2 + √3)/6` when both bodies are non-magnetic. -/
theorem theorem_5_nonequilibrium_and_twobody
    (hOlver : OlverAiryInput) :
    -- (i-a) Equilibrium vanishing and Herglotz--Chu / unified Purcell bath flux & entropy ceilings
    (∀ (R hbar kB c T : ℝ) (B : ℕ → Polarization → ℝ) (e a : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T → (B = budgetGen ∨ B = budgetNonMag) →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (a α)) →
      HasGlobalKirchhoff e a →
      netRadiatedPower R hbar kB c T T e a = 0 ∧
      netRadiatedPower R hbar kB c T T e a * (T⁻¹ - T⁻¹) = 0) ∧
    (∀ (R hbar kB c T1 T2 : ℝ) (B : ℕ → Polarization → ℝ)
      (e a : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T2 → T2 < T1 →
      (B = budgetGen ∨ B = budgetNonMag) →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (a α)) →
      HasGlobalKirchhoff e a →
      netRadiatedPower R hbar kB c T1 T2 e a ≤ netPowerMax R hbar kB c T1 T2 B ∧
      netRadiatedPower R hbar kB c T1 T2 e a * (T2⁻¹ - T1⁻¹) ≤
        netPowerMax R hbar kB c T1 T2 B * (T2⁻¹ - T1⁻¹) ∧
      |netRadiatedPower R hbar kB c T2 T1 e a| ≤ netPowerMax R hbar kB c T1 T2 B ∧
      (∀ Pi_val : ℝ, 0 < Pi_val → HasPurcellBudget (Pi_val / 2) e →
        netRadiatedPower R hbar kB c T1 T2 e a ≤
          netPowerMaxUnif R hbar kB c T1 T2 B Pi_val)) ∧
    -- (i-b) Conductance HasDerivAt, Herglotz--Chu ceiling, large-ξ & exact small-ξ M_6 slopes
    (∀ (R hbar kB c T : ℝ) (B : ℕ → Polarization → ℝ) (e a : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T → (B = budgetGen ∨ B = budgetNonMag) →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (a α)) →
      HasGlobalKirchhoff e a →
      let ξ : ℝ := thermalSize R kB T hbar c
      let Grad : ℝ := (kB * c / (2 * Real.pi * R)) *
        ∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x)
      HasDerivAt (fun T1 : ℝ => netRadiatedPower R hbar kB c T1 T e a) Grad T ∧
      Grad ≤ 16 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 3 * PsiG B ξ) ∧
    (Tendsto (PsiG budgetGen) atTop (𝓝 1) ∧
      Tendsto (PsiG budgetNonMag) atTop (𝓝 1) ∧
      Tendsto (fun ξ : ℝ => PsiG budgetGen ξ / ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 (45 * M6Const / (2 * Real.pi ^ 3))) ∧
      Tendsto (fun ξ : ℝ => PsiG budgetNonMag ξ / ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 (15 * M6Const / Real.pi ^ 3)) ∧
      Tendsto (fun ξ : ℝ => PsiGUnifDual budgetNonMag ξ (4 * Real.pi) / ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 (15 * M6Const / (2 * Real.pi ^ 3)))) ∧
    -- (i-c) All-ξ unified Purcell conductance ceiling under Π/2 ≤ 2π
    (∀ (R hbar kB c T : ℝ) (e : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T →
      HasPurcellBudget (2 * Real.pi) e →
      let ξ : ℝ := thermalSize R kB T hbar c
      let Grad : ℝ := (kB * c / (2 * Real.pi * R)) *
        ∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x)
      Grad ≤ 16 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 3 *
        ((15 * M6Const / (2 * Real.pi ^ 3)) * ξ)) ∧
    -- (ii-a) Two-body far-field finiteness + Cauchy--Schwarz/Minkowski bound
    (∀ (R1 R2 d hbar kB c T1 T2 : ℝ) (B1 B2 : ℕ → Polarization → ℝ)
      (L1 L2 : ℝ → ℕ) (e1 a2 : MultipoleChannel → ℝ → ℝ),
      0 < R1 → 0 < R2 → 0 < d → 0 < hbar → 0 < kB → 0 < c → 0 ≤ T2 → T2 < T1 →
      (B1 = budgetGen ∨ B1 = budgetNonMag) → (B2 = budgetGen ∨ B2 = budgetNonMag) →
      Measurable L1 → Measurable L2 →
      IntegrableOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω *
        ((2 * (L1 (ω / c) : ℝ) * ((L1 (ω / c) : ℝ) + 2)) ^ 2)) (Ioi (0 : ℝ)) →
      IntegrableOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω *
        ((2 * (L2 (ω / c) : ℝ) * ((L2 (ω / c) : ℝ) + 2)) ^ 2)) (Ioi (0 : ℝ)) →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B1 α.ell α.pol) (e1 α)) →
      (∀ β : MultipoleChannel, IsFeasibleSpectrum β.ell (B2 β.ell β.pol) (a2 β)) →
      IntegrableOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω *
        (∑' α : MultipoleChannel, e1 α (ω * R1 / c)) *
        (∑' β : MultipoleChannel, a2 β (ω * R2 / c))) (Ioi (0 : ℝ)) ∧
      Summable (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (Real.sqrt (channelOptWeight (n + 1)
            (fun x : ℝ => if L1 (x / R1) < n + 1 then
              (c / R1) * twoBodyDensity hbar kB c T1 T2 (c * x / R1) else 0)
            (B1 (n + 1) Polarization.TM)) +
         Real.sqrt (channelOptWeight (n + 1)
            (fun x : ℝ => if L1 (x / R1) < n + 1 then
              (c / R1) * twoBodyDensity hbar kB c T1 T2 (c * x / R1) else 0)
            (B1 (n + 1) Polarization.TE)))) ∧
      twoBodyExchangeFF R1 R2 d hbar kB c T1 T2 e1 a2 ≤
        (1 / (8 * d ^ 2)) *
          twoBodyJHalf R1 hbar kB c T1 T2 B1 L1 *
          twoBodyJHalf R2 hbar kB c T1 T2 B2 L2) ∧
    -- (ii-b) Macroscopic recovery at L_j(k) = ⌊k R_j⌋ (plus floor-cutoff admissibility)
    ((∀ (R hbar kB c T1 T2 : ℝ),
        0 < R → 0 < hbar → 0 < kB → 0 < c → 0 ≤ T2 → T2 < T1 →
        IntegrableOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω *
          ((2 * ((Nat.floor ((ω / c) * R) : ℕ) : ℝ) *
            (((Nat.floor ((ω / c) * R) : ℕ) : ℝ) + 2)) ^ 2)) (Ioi (0 : ℝ))) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ (R1 R2 d hbar kB c T1 T2 : ℝ) (B1 B2 : ℕ → Polarization → ℝ),
          0 < R1 → 0 < R2 → 0 < d → 0 < hbar → 0 < kB → 0 < c → 0 ≤ T2 → T2 < T1 →
          (B1 = budgetGen ∨ B1 = budgetNonMag) → (B2 = budgetGen ∨ B2 = budgetNonMag) →
          let ξmin : ℝ := min (thermalSize R1 kB T1 hbar c) (thermalSize R2 kB T1 hbar c)
          2 ≤ ξmin →
          ((1 / (8 * d ^ 2)) *
            twoBodyJHalf R1 hbar kB c T1 T2 B1 (fun k : ℝ => Nat.floor (k * R1)) *
            twoBodyJHalf R2 hbar kB c T1 T2 B2 (fun k : ℝ => Nat.floor (k * R2))) /
            twoBodyBlackbodyFF R1 R2 d hbar kB c T1 T2 ≤
              1 + C * ξmin ^ (-(1 / 3 : ℝ)) * (Real.log ξmin) ^ (1 / 3 : ℝ)) ∧
    -- (ii-c) Subwavelength co-resonant ceiling at L_j ≡ 0 (M_4', cold-receiver M_3, (2+√3)/6 factor)
    ((∃ C : ℝ, 0 < C ∧
      ∀ (R1 R2 d hbar kB c T1 T2 : ℝ),
        0 < R1 → 0 < R2 → 0 < d → 0 < hbar → 0 < kB → 0 < c → 0 ≤ T2 → T2 < T1 →
        let ξmax : ℝ := max (thermalSize R1 kB T1 hbar c) (thermalSize R2 kB T1 hbar c)
        ξmax ≤ 1 / 4 →
        (1 / (8 * d ^ 2)) *
          twoBodyJHalf R1 hbar kB c T1 T2 budgetGen (fun _ : ℝ => 0) *
          twoBodyJHalf R2 hbar kB c T1 T2 budgetGen (fun _ : ℝ => 0) ≤
            (3 * M4PrimeConst / (2 * d ^ 2)) * (R1 * R2) ^ (3 / 2 : ℝ) *
              (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c)) * (1 + C * ξmax) ∧
        (1 / (8 * d ^ 2)) *
          twoBodyJHalf R1 hbar kB c T1 T2 budgetNonMag (fun _ : ℝ => 0) *
          twoBodyJHalf R2 hbar kB c T1 T2 budgetNonMag (fun _ : ℝ => 0) ≤
            ((2 + Real.sqrt 3) / 6) *
              (3 * M4PrimeConst / (2 * d ^ 2)) * (R1 * R2) ^ (3 / 2 : ℝ) *
                (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c)) * (1 + C * ξmax)) ∧
      (∃ C : ℝ, 0 < C ∧
        ∀ (R1 R2 d hbar kB c T1 : ℝ),
          0 < R1 → 0 < R2 → 0 < d → 0 < hbar → 0 < kB → 0 < c → 0 < T1 →
          let ξmax : ℝ := max (thermalSize R1 kB T1 hbar c) (thermalSize R2 kB T1 hbar c)
          ξmax ≤ 1 / 4 →
          (1 / (8 * d ^ 2)) *
            twoBodyJHalf R1 hbar kB c T1 0 budgetGen (fun _ : ℝ => 0) *
            twoBodyJHalf R2 hbar kB c T1 0 budgetGen (fun _ : ℝ => 0) ≤
              (9 * M3Const / (2 * d ^ 2)) * (R1 * R2) ^ (3 / 2 : ℝ) *
                (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c)) * (1 + C * ξmax) ∧
          (1 / (8 * d ^ 2)) *
            twoBodyJHalf R1 hbar kB c T1 0 budgetNonMag (fun _ : ℝ => 0) *
            twoBodyJHalf R2 hbar kB c T1 0 budgetNonMag (fun _ : ℝ => 0) ≤
              ((2 + Real.sqrt 3) / 6) *
                (9 * M3Const / (2 * d ^ 2)) * (R1 * R2) ^ (3 / 2 : ℝ) *
                  (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c)) * (1 + C * ξmax)) ∧
      ((1 + 1 / Real.sqrt 3) ^ 2 / 4 = (2 + Real.sqrt 3) / 6)) :=
  theorem_5_nonequilibrium_and_twobody_proof hOlver

end FiniteStefanBoltzmann
