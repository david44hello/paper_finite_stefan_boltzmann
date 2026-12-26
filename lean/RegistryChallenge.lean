-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Core Definitions, Classical Cited Inputs, and Compared Theorems (Theorems 1--3)
Definitions and cited classical input structures for the four compared headline theorems
of Version 1 of the paper (`theorem_1_multipole_causal_sum_rule`,
`theorem_2_nonmagnetic_te_causal_law`, `theorem_3_unconditional`, and
`theorem_3_universal_stefan_boltzmann_law`). Lemma 1 (unconditional) and conditional library
versions of Theorem 4, Corollary 4.1, and Theorem 5 are also proved in the library
(`FiniteStefanBoltzmann/Paper/Statements.lean`; see `WHAT_TO_READ.md` for their additional
hypotheses).
Chu--Grosswald Hurwitz/positive-realness, Watson's strict Bessel modulus inequality,
and the Ohmic-sphere Mie admittance asymptotics are all proved from scratch in Lean.
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology
open Filter MeasureTheory Set Asymptotics

/-! ### 1. Multipole channels and Hilbert space `H = ℓ²(MultipoleChannel)` -/
/-- Electromagnetic spherical-wave polarization (`TM` or `TE`). -/
inductive Polarization : Type | TM | TE deriving DecidableEq, Repr
/-- Vector spherical harmonic channel `α = (ℓ, m, p)` with `ℓ ≥ 1`, `|m| ≤ ℓ`, `p ∈ {TM, TE}`. -/
structure MultipoleChannel : Type where
  ell : ℕ
  ell_pos : 1 ≤ ell
  m : ℤ
  m_le : m.natAbs ≤ ell
  pol : Polarization
  deriving DecidableEq
/-- Separable complex Hilbert space `ℓ²` of tangential VSH boundary amplitudes on `∂B_R`. -/
abbrev VSHSpace : Type := lp (fun _ : MultipoleChannel => ℂ) 2
/-- Standard orthonormal basis vector `e_α ∈ VSHSpace` supported at channel `α`. -/
noncomputable def basisVec (α : MultipoleChannel) : VSHSpace := lp.single 2 α (1 : ℂ)
/-- Diagonal unitary sign flip between standard and hybrid VSH wave bases (`-1` TM, `+1` TE). -/
def polSign : Polarization → ℂ | .TM => -1 | .TE => 1
/-- Open right half-plane `ℂ_+ = {s ∈ ℂ | Re s > 0}`. -/
def rightHalfPlane : Set ℂ := {s : ℂ | 0 < s.re}

/-! ### 2. Spherical Hankel functions and wave immittances -/
/-- Reverse Bessel polynomial `P_ℓ(w) = ∑_{k=0}^ℓ ((ℓ+k)! / (2^k k! (ℓ-k)!)) w^k`. -/
noncomputable def reverseBesselPoly (ℓ : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (ℓ + 1),
    ((Nat.factorial (ℓ + k) : ℂ) /
      ((2 : ℂ) ^ k * (Nat.factorial k : ℂ) * (Nat.factorial (ℓ - k) : ℂ))) * w ^ k
/-- Derivative `P_ℓ'(w)` of the reverse Bessel polynomial. -/
noncomputable def reverseBesselPolyDeriv (ℓ : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range ℓ,
    (((k + 1 : ℕ) : ℂ) * (Nat.factorial (ℓ + k + 1) : ℂ) /
      ((2 : ℂ) ^ (k + 1) * (Nat.factorial (k + 1) : ℂ) * (Nat.factorial (ℓ - (k + 1)) : ℂ))) *
      w ^ k
/-- Spherical Hankel function `h_ℓ^{(1)}(z)` (Rayleigh closed form, DLMF 10.49.6) for `z ≠ 0`. -/
noncomputable def sphericalHankel1 (ℓ : ℕ) (z : ℂ) : ℂ :=
  (-Complex.I) ^ (ℓ + 1) * Complex.exp (Complex.I * z) *
    reverseBesselPoly ℓ (Complex.I / z) / z
/-- Riccati--Hankel function `Ĥ_ℓ^{(1)}(z) = z h_ℓ^{(1)}(z)`. -/
noncomputable def riccatiHankel1 (ℓ : ℕ) (z : ℂ) : ℂ :=
  z * sphericalHankel1 ℓ z
/-- Squared modulus `|h_ℓ^{(1)}(x)|^2` for real `x`. -/
noncomputable def hankelSq (ℓ : ℕ) (x : ℝ) : ℝ :=
  ‖sphericalHankel1 ℓ (x : ℂ)‖ ^ 2
/-- Normalized outgoing TM spherical wave impedance `Z_ℓ^{TM}(s) = 1 + P_ℓ'(1/s)/(s^2 P_ℓ(1/s))`. -/
noncomputable def exteriorImpedance (ℓ : ℕ) (s : ℂ) : ℂ :=
  1 + reverseBesselPolyDeriv ℓ (1 / s) / (s ^ 2 * reverseBesselPoly ℓ (1 / s))
/-- Exterior radiation resistance `R_{ext,ℓ}(x) = (x^2 |h_ℓ^{(1)}(x)|^2)^{-1}` (eq. (7)). -/
noncomputable def exteriorResistance (ℓ : ℕ) (x : ℝ) : ℝ :=
  (x ^ 2 * hankelSq ℓ x)⁻¹
/-- Unimodular phase factor `d_α(x) = Ĥ_ℓ^{(1)}(x) / |Ĥ_ℓ^{(1)}(x)|` on `x > 0`. -/
noncomputable def hankelPhase (ℓ : ℕ) (x : ℝ) : ℂ :=
  riccatiHankel1 ℓ (x : ℂ) / (‖riccatiHankel1 ℓ (x : ℂ)‖ : ℂ)
/-- Even power series `z^{-ℓ} i_ℓ(z)` in `w = z^2` for the modified spherical Bessel function. -/
noncomputable def besselISeries (ℓ : ℕ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, w ^ k /
    (((2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1)) : ℕ) : ℂ)
/-- Even power series `z^{-ℓ} (d/dz)[z i_ℓ(z)]` in `w = z^2`. -/
noncomputable def besselIDerivSeries (ℓ : ℕ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, ((ℓ + 2 * k + 1 : ℕ) : ℂ) * w ^ k /
    (((2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1)) : ℕ) : ℂ)
/-- Interior vacuum TE admittance `Y_{vac,ℓ}^{TE}(s) = s^{-1} (d/ds [s i_ℓ(s)]) / i_ℓ(s)` on `s > 0`. -/
noncomputable def vacuumTEAdmittance (ℓ : ℕ) (s : ℝ) : ℝ :=
  (∑' k : ℕ, ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) /
      (((2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1)) : ℕ) : ℝ)) /
    (s * ∑' k : ℕ, s ^ (2 * k) /
      (((2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1)) : ℕ) : ℝ))
/-- Exact Mie TE admittance `Y_{L,ℓ}^{TE}(σ, s) = s^{-1} [z i_ℓ(z)]' / i_ℓ(z)` at `z^2 = s^2 + σ
s` for a uniform non-magnetic Ohmic sphere `ε(s) = 1 + σ/s` (branch-cut-free even ratio). -/
noncomputable def ohmicMieTEAdmittance (ℓ : ℕ) (σ : ℝ) (s : ℂ) : ℂ :=
  besselIDerivSeries ℓ (s ^ 2 + (σ : ℂ) * s) / (s * besselISeries ℓ (s ^ 2 + (σ : ℂ) * s))

/-! ### 3. Planck kernels, dimensionless parameters, and universal constants -/
/-- Stefan--Boltzmann constant `σ = π^2 k_B^4 / (60 ℏ^3 c^2)`. -/
noncomputable def stefanBoltzmannConst (kB hbar c : ℝ) : ℝ :=
  Real.pi ^ 2 * kB ^ 4 / (60 * hbar ^ 3 * c ^ 2)
/-- Dimensionless thermal size parameter `ξ = R k_B T / (ℏ c)`. -/
noncomputable def thermalSize (R kB T hbar c : ℝ) : ℝ := R * kB * T / (hbar * c)
/-- Planck modal energy `Θ(ω, T) = ℏ ω / (exp(ℏ ω / (k_B T)) - 1)` for `T > 0`, `0` for `T ≤ 0`. -/
noncomputable def modalEnergy (hbar kB T ω : ℝ) : ℝ :=
  if T ≤ 0 then 0 else hbar * ω / (Real.exp (hbar * ω / (kB * T)) - 1)
/-- Dimensionless Planck kernel `w_ξ(x) = x / (exp(x / ξ) - 1)`. -/
noncomputable def planckWeight (ξ x : ℝ) : ℝ := x / (Real.exp (x / ξ) - 1)
/-- Universal constant `M_5 = sup_{u > 0} u^5 / (e^u - 1)`. -/
noncomputable def M5Const : ℝ := sSup {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ 5 / (Real.exp u - 1)}
/-- Real Riemann zeta value `ζ(s) = ∑_{n=0}^∞ (n + 1)^{-s}` for `s > 1`. -/
noncomputable def realZeta (s : ℝ) : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)
/-- Exact Airy-caustic constant `C_Airy = (15 / π^4) 2^{-2/3} Γ(10/3) ζ(10/3)`. -/
noncomputable def CAiry : ℝ :=
  (15 / Real.pi ^ 4) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ)

/-! ### 4. Emissivity, absorptivity, and convex optimization functionals -/
/-- Outgoing channel emissivity `e_α = 1 - ∑_β |S_{αβ}|^2` of a scattering operator `S`. -/
noncomputable def channelEmissivity (S : VSHSpace →L[ℂ] VSHSpace) (α : MultipoleChannel) : ℝ :=
  1 - ∑' β : MultipoleChannel, ‖@inner ℂ VSHSpace _ (basisVec α) (S (basisVec β))‖ ^ 2
/-- Incoming channel absorptivity `a_α = 1 - ∑_β |S_{βα}|^2` of a scattering operator `S`. -/
noncomputable def channelAbsorptivity (S : VSHSpace →L[ℂ] VSHSpace) (α : MultipoleChannel) : ℝ :=
  1 - ∑' β : MultipoleChannel, ‖@inner ℂ VSHSpace _ (basisVec β) (S (basisVec α))‖ ^ 2
/-- Per-channel causal budget `B_{ℓ,p} = π/ℓ` for the general passive class (`gen`). -/
noncomputable def budgetGen (ℓ : ℕ) (_p : Polarization) : ℝ := Real.pi / (ℓ : ℝ)
/-- Per-channel causal budget for the non-magnetic class (`μ=1`): `π/ℓ` (TM), `π/(2ℓ+1)` (TE). -/
noncomputable def budgetNonMag (ℓ : ℕ) : Polarization → ℝ
  | .TM => Real.pi / (ℓ : ℝ)
  | .TE => Real.pi / (2 * (ℓ : ℝ) + 1)
/-- Feasible emissivity spectrum for channel degree `ℓ` and causal budget `B` (a.e. in `[0, 1]`). -/
def IsFeasibleSpectrum (ℓ : ℕ) (B : ℝ) (e : ℝ → ℝ) : Prop :=
  Measurable e ∧
  (∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ e x ∧ e x ≤ 1) ∧
  IntegrableOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) (Ioi (0 : ℝ)) ∧
  (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) ≤ B
/-- Global finite nonreciprocal Kirchhoff identity `∑'_α e_α(x) = ∑'_α a_α(x)` a.e. on `(0, ∞)`. -/
def HasGlobalKirchhoff (e a : MultipoleChannel → ℝ → ℝ) : Prop :=
  ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
    Summable (fun α : MultipoleChannel => e α x) ∧
    Summable (fun α : MultipoleChannel => a α x) ∧
    (∑' α : MultipoleChannel, e α x) = (∑' α : MultipoleChannel, a α x)
/-- Channel optimum `I_ℓ(w; B)` for a weight `w : ℝ → ℝ`. -/
noncomputable def channelOptWeight (ℓ : ℕ) (w : ℝ → ℝ) (B : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
    IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) ∧
    val = ∫ x in Ioi (0 : ℝ), w x * e x}
/-- Channel optimum `I_ℓ(ξ; B)` against the Planck weight `w_ξ`. -/
noncomputable def channelOpt (ℓ : ℕ) (ξ B : ℝ) : ℝ :=
  channelOptWeight ℓ (planckWeight ξ) B
/-- Closed-form optimal emissivity profile `e^*_{ℓ,p}(x) = [1 - (λ |h_ℓ|^2 / (2 w(x)))^2]_+`
(returning `0` where `w(x) ≤ 0`). -/
noncomputable def optEmissivityWeight (ℓ : ℕ) (w : ℝ → ℝ) (lam x : ℝ) : ℝ :=
  if w x ≤ 0 then 0 else max 0 (1 - (lam * hankelSq ℓ x / (2 * w x)) ^ 2)
/-- Closed-form optimal emissivity profile for the Planck weight `w_ξ`. -/
noncomputable def optEmissivity (ℓ : ℕ) (ξ lam x : ℝ) : ℝ :=
  optEmissivityWeight ℓ (planckWeight ξ) lam x
/-- Universal finite-size Stefan--Boltzmann ceiling `Ψ_gen(ξ)` (Theorem 3, `gen`). -/
noncomputable def PsiGen (ξ : ℝ) : ℝ :=
  (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
    ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TM) +
       channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TE))
/-- Universal finite-size Stefan--Boltzmann ceiling `Ψ_{μ=1}(ξ)` (Theorem 3, `μ=1`). -/
noncomputable def PsiNonMag (ξ : ℝ) : ℝ :=
  (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
    ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TM) +
       channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TE))
/-- Total radiated thermal power `P_rad(T)` via the FDT formula (eq. (5), Kruger 2012). -/
noncomputable def radiatedPower (R hbar kB c T : ℝ) (e : MultipoleChannel → ℝ → ℝ) : ℝ :=
  ∫ ω in Ioi (0 : ℝ), (1 / (2 * Real.pi)) * modalEnergy hbar kB T ω *
    (∑' α : MultipoleChannel, e α (ω * R / c))

/-! ### 5. Classical Cited External Inputs -/
/-- Real-axis consequence of the Herglotz--Nevanlinna integral representation and boundary
inversion theorem (Bernland--Luger--Gustafsson 2011a) for a conjugate-symmetric positive-real
holomorphic function `y` on `ℂ_+` with normal boundary real part `f(x)` on `(0, ∞)`. -/
structure HerglotzNevanlinnaInput : Prop where
  rep : ∀ (y : ℂ → ℂ) (f : ℝ → ℝ),
    DifferentiableOn ℂ y rightHalfPlane →
    (∀ s : ℂ, 0 < s.re → 0 ≤ (y s).re) →
    (∀ s : ℂ, 0 < s.re → y (star s) = star (y s)) →
    Measurable f →
    (∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x) →
    (∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun σ : ℝ => (y ((σ : ℂ) - Complex.I * (x : ℂ))).re) (𝓝[>] (0 : ℝ)) (𝓝 (f x))) →
    ∃ (aInf a0 : ℝ) (νSing : Measure ℝ),
      0 ≤ aInf ∧ 0 ≤ a0 ∧
      (Tendsto (fun s : ℝ => (y (s : ℂ)).re / s) atTop (𝓝 aInf)) ∧
      ((ContinuousOn y {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} ∧
          ∀ x : ℝ, 0 < x → f x = (y (-Complex.I * (x : ℂ))).re) →
        νSing = 0) ∧
      (∀ s : ℝ, 0 < s →
        IntegrableOn (fun x : ℝ => (s / (s ^ 2 + x ^ 2)) * f x) (Ioi (0 : ℝ)) ∧
        IntegrableOn (fun x : ℝ => s / (s ^ 2 + x ^ 2)) (Ioi (0 : ℝ)) νSing ∧
        (y (s : ℂ)).re = aInf * s + a0 / s +
          (2 / Real.pi) * (∫ x in Ioi (0 : ℝ), (s / (s ^ 2 + x ^ 2)) * f x) +
          (2 / Real.pi) * (∫ x in Ioi (0 : ℝ), s / (s ^ 2 + x ^ 2) ∂νSing))
/-- Classical Youla--Castriota--Carlin (1959) / Wohlers--Beltrami (1965) passive boundary-port
contraction data `Γ_L(s)` on `ℂ_+` with normal boundary value `Γ_L(-ix)` and physical scattering
operator `S(x)`. -/
structure PassiveContractionData where
  gammaL : ℂ → (VSHSpace →L[ℂ] VSHSpace)
  gammaLb : ℝ → (VSHSpace →L[ℂ] VSHSpace)
  scatOp : ℝ → (VSHSpace →L[ℂ] VSHSpace)
  holomorphic : ∀ α β : MultipoleChannel, DifferentiableOn ℂ (fun s : ℂ => @inner ℂ VSHSpace _ (basisVec α) (gammaL s (basisVec β))) rightHalfPlane
  contraction : ∀ s : ℂ, 0 < s.re → ‖gammaL s‖ ≤ 1
  conj_symm : ∀ (s : ℂ) (α β : MultipoleChannel), 0 < s.re →
    @inner ℂ VSHSpace _ (basisVec α) (gammaL (star s) (basisVec β)) = star (@inner ℂ VSHSpace _ (basisVec α) (gammaL s (basisVec β)))
  gammaL_bdry : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖gammaLb x‖ ≤ 1 ∧ ∀ β : MultipoleChannel,
    Tendsto (fun σ : ℝ => gammaL ((σ : ℂ) - Complex.I * (x : ℂ)) (basisVec β)) (𝓝[>] (0 : ℝ)) (𝓝 (gammaLb x (basisVec β)))
  bdry_measurable : ∀ α β : MultipoleChannel, Measurable (fun x : ℝ => @inner ℂ VSHSpace _ (basisVec α) (gammaLb x (basisVec β)))
  scat_measurable : ∀ α β : MultipoleChannel, Measurable (fun x : ℝ => @inner ℂ VSHSpace _ (basisVec α) (scatOp x (basisVec β)))
/-- Classical vacuum Maxwell elliptic regularity on a surrounding shell `R < |r| < R + ε`
(Colton & Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*, Thm. 6.6; Monk 2003,
Thm. 3.50): unregularized boundary fields `(u, j) ∈ H × H` exist on `∂B_{R+ε}` for a.e. `x > 0`.
Lean proves the `r ↑ 1` scattering-operator limit `S^{(r)}(x) → S(x)` directly from this. -/
def HasEllipticRegBdry (d : PassiveContractionData) : Prop :=
  ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ β : MultipoleChannel, ∃ u j : VSHSpace,
    (∀ γ : MultipoleChannel, @inner ℂ VSHSpace _ (basisVec γ) u +
        exteriorImpedance γ.ell (-Complex.I * (x : ℂ)) * @inner ℂ VSHSpace _ (basisVec γ) j =
      2 * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) * star (hankelPhase γ.ell x) *
        (polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) (basisVec β))) ∧
    j - u = d.gammaLb x (j + u) ∧
    ∀ γ : MultipoleChannel, polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) (d.scatOp x (basisVec β)) =
      star (hankelPhase γ.ell x) * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) * @inner ℂ VSHSpace _ (basisVec γ) j -
        (star (hankelPhase γ.ell x)) ^ 2 * (polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) (basisVec β))
/-- Abstract passive boundary-port load on `∂B_R` (Theorem 1, Step 7, second bullet):
Youla/Wohlers contraction data together with the weak-operator `r ↑ 1` scattering limit `S(x)`. -/
structure PassiveBodyInput extends PassiveContractionData where
  scat_from_reg : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ (Sreg : ℝ → VSHSpace →L[ℂ] VSHSpace),
    (∀ r : ℝ, 0 < r → r < 1 → ∀ a : VSHSpace, ∃ u j : VSHSpace,
      (∀ γ : MultipoleChannel, @inner ℂ VSHSpace _ (basisVec γ) u +
          exteriorImpedance γ.ell (-Complex.I * (x : ℂ)) * @inner ℂ VSHSpace _ (basisVec γ) j =
        2 * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) * star (hankelPhase γ.ell x) *
          (polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) a)) ∧
      j - u = (r : ℂ) • gammaLb x (j + u) ∧
      ∀ γ : MultipoleChannel, polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) (Sreg r a) =
        star (hankelPhase γ.ell x) * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) * @inner ℂ VSHSpace _ (basisVec γ) j -
          (star (hankelPhase γ.ell x)) ^ 2 * (polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) a)) →
    ∀ α β : MultipoleChannel, Tendsto (fun r : ℝ => @inner ℂ VSHSpace _ (basisVec α) (Sreg r (basisVec β)))
      (𝓝[<] (1 : ℝ)) (𝓝 (@inner ℂ VSHSpace _ (basisVec α) (scatOp x (basisVec β))))
/-- Physical 3D passive body supported in `B̄_R` (`R > 0`, Theorem 1, Step 7, first bullet):
for every `ε > 0`, enclosing in `B_{R+ε}` yields Youla/Wohlers contraction data with the same physical
`S(k)` and vacuum Maxwell elliptic regularity on `R < |r| < R + ε` (Colton & Kress Thm. 6.6; Monk
2003 Thm. 3.50). Both the `r ↑ 1` scattering limit and `ε ↓ 0` Fatou passage are proved in Lean. -/
structure PhysicalBodyInput where
  R : ℝ
  R_pos : 0 < R
  scatOp : ℝ → (VSHSpace →L[ℂ] VSHSpace)
  scat_measurable : ∀ α β : MultipoleChannel, Measurable (fun x : ℝ => @inner ℂ VSHSpace _ (basisVec α) (scatOp x (basisVec β)))
  enclosing : ∀ ε : ℝ, 0 < ε → PassiveContractionData
  enclosing_scat : ∀ (ε : ℝ) (hε : 0 < ε) (y : ℝ), (enclosing ε hε).scatOp y = scatOp (y / (1 + ε / R))
  enclosing_reg : ∀ (ε : ℝ) (hε : 0 < ε), HasEllipticRegBdry (enclosing ε hε)
/-- Non-bianisotropic, non-magnetic (`μ ≡ μ_0`) passive 3D body strictly inside `B_1` with
form-domain permittivity energy `epsEnergy s E ≥ ‖E‖^2` on `s > 0` (covering both regular media
with `(ε(s)+ε(s)^T)/2 ⪰ I` and singular PEC inclusions via the finite-energy domain `E = 0` on
`Ω_PEC`). Takes Youla/Wohlers passivity, existence of unregularized boundary fields satisfying the
exact coupled scattering equations (`HasEllipticRegBdry`), the tested real-Laplace Maxwell energy
identity, vacuum orthogonality, and interior vacuum VSW energy diagonalization (`maxwell_energy`),
and an exact real coupled TE solution at every `s > 0` (`real_coupled_sol`). Lean proves the
vacuum variational inequality and `r ↑ 1` convergence from these inputs. -/
structure NonMagneticBodyInput extends PassiveContractionData where
  elliptic_reg_bdry : HasEllipticRegBdry toPassiveContractionData
  E_space : Type
  instNormed : NormedAddCommGroup E_space
  instInner : InnerProductSpace ℝ E_space
  epsEnergy : ℝ → E_space → ℝ
  eps_ge_norm_sq : ∀ (s : ℝ), 0 < s → ∀ E : E_space, ‖E‖ ^ 2 ≤ epsEnergy s E
  /-- Real-Laplace Maxwell curl IBP & weak vacuum equation (Monk 2003 Thm. 3.31 p. 62) + interior
  vacuum VSW energy diagonalization (Jackson 3rd ed. §9.7 / Stratton Ch. 7). -/
  maxwell_energy : ∀ (s : ℝ), 0 < s → ∀ (u j : VSHSpace),
    (∀ β : MultipoleChannel, (@inner ℂ VSHSpace _ (basisVec β) u).im = 0 ∧ (@inner ℂ VSHSpace _ (basisVec β) j).im = 0) →
    j - u = gammaL (s : ℂ) (j + u) →
    ∃ (E curlE Evac curlEvac : E_space) (Yvac vMode : MultipoleChannel → ℝ),
      s * (@inner ℂ VSHSpace _ u j).re = ‖curlE‖ ^ 2 + s ^ 2 * epsEnergy s E ∧
      @inner ℝ E_space instInner.toInner curlEvac (curlE - curlEvac) + s ^ 2 * @inner ℝ E_space instInner.toInner Evac (E - Evac) = 0 ∧
      HasSum (fun β : MultipoleChannel => s * Yvac β * (vMode β) ^ 2) (‖curlEvac‖ ^ 2 + s ^ 2 * ‖Evac‖ ^ 2) ∧
      (∀ β : MultipoleChannel, 0 ≤ Yvac β) ∧
      (∀ α : MultipoleChannel, α.pol = Polarization.TE →
        Yvac α = vacuumTEAdmittance α.ell s ∧ vMode α = (@inner ℂ VSHSpace _ (basisVec α) j).re)
  /-- Unregularized real TE coupled field `(u, j)` at `s > 0` (Colton & Kress Thm. 6.6; `j^{(r)} → j` proved). -/
  real_coupled_sol : ∀ (α : MultipoleChannel), α.pol = Polarization.TE → ∀ (s : ℝ), 0 < s → ∃ u j : VSHSpace,
    (∀ β : MultipoleChannel, (@inner ℂ VSHSpace _ (basisVec β) u).im = 0 ∧ (@inner ℂ VSHSpace _ (basisVec β) j).im = 0) ∧
    (∀ β : MultipoleChannel, @inner ℂ VSHSpace _ (basisVec β) u +
      exteriorImpedance β.ell (s : ℂ) * @inner ℂ VSHSpace _ (basisVec β) j = if β = α then (1 : ℂ) else 0) ∧
    j - u = gammaL (s : ℂ) (j + u)
/-- Physical 3D non-bianisotropic, non-magnetic (`μ ≡ μ_0`) passive body supported in `B̄_R`
(`R > 0`, Theorem 2, Step 3): for every `ε > 0`, enclosing in `B_{R+ε}` yields a
`NonMagneticBodyInput` with the same physical scattering operator `S(k)` (covering sharp PEC
edges touching `∂B_R` and singular PEC inclusions via the `ε ↓ 0` Fatou passage proved in Lean). -/
structure PhysicalNonMagneticBodyInput where
  R : ℝ
  R_pos : 0 < R
  scatOp : ℝ → (VSHSpace →L[ℂ] VSHSpace)
  scat_measurable : ∀ α β : MultipoleChannel, Measurable (fun x : ℝ => @inner ℂ VSHSpace _ (basisVec α) (scatOp x (basisVec β)))
  enclosing : ∀ ε : ℝ, 0 < ε → NonMagneticBodyInput
  enclosing_scat : ∀ (ε : ℝ) (hε : 0 < ε) (y : ℝ), (enclosing ε hε).scatOp y = scatOp (y / (1 + ε / R))
/-- Classical DLMF 10.20.4--6 / Olver (1954) pointwise uniform Airy turning-point modulus estimate
for `|h_ℓ^{(1)}(x)|^2` in `x = ν - (ν/2)^{1/3} t` (`ν = ℓ + 1/2`, Theorem 3 Step 5).
Watson's Bessel inequality, turning-point log-slope bounds, and sub-caustic integrals are proved. -/
structure OlverAiryInput : Prop where
  olver_transition : ∃ (L0 : ℕ) (C : ℝ), 1 ≤ L0 ∧ 0 < C ∧ ∀ ℓ : ℕ, L0 ≤ ℓ →
    let ν : ℝ := (ℓ : ℝ) + 1 / 2
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → hankelSq ℓ (ν - (ν / 2) ^ (1 / 3 : ℝ) * t) ≤ C * ν ^ (-(5 / 3 : ℝ))
  olver_pointwise : ∃ (L0 : ℕ) (C : ℝ), 1 ≤ L0 ∧ 0 < C ∧ ∀ ℓ : ℕ, L0 ≤ ℓ →
    let ν : ℝ := (ℓ : ℝ) + 1 / 2
    ∀ t : ℝ, 1 ≤ t → t ≤ ν ^ (1 / 4 : ℝ) →
      let x : ℝ := ν - (ν / 2) ^ (1 / 3 : ℝ) * t
      let main : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))
      let err : ℝ := C * (t ^ (-(3 / 2 : ℝ)) + t ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ)))
      (1 - err) * main ≤ hankelSq ℓ x ∧ hankelSq ℓ x ≤ (1 + err) * main

/-! ### 6. Compared Headline Theorems (Theorems 1--3) -/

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
        atTop (𝓝 (2 * Real.pi / (ℓ : ℝ)))) := by
  sorry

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
  sorry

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
      (∃ ξc : ℝ, 0 < ξc ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξc → PsiNonMag ξ < 1)) := by
  sorry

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
  sorry

end FiniteStefanBoltzmann
