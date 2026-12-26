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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Core Definitions and Classical Cited Inputs
Definitions and cited classical input structures for the 7 numbered results of the paper:
Lemma 1 (`lem:hankel`), Theorem 1 (`thm:general`), Theorem 2 (`thm:nonmag`),
Theorem 3 (`thm:psi`), Theorem 4 (`thm:purcell`), Corollary 4.1 (`cor:thinfilm`),
and Theorem 5 (`thm:twobody`).
Chu--Grosswald Hurwitz/positive-realness, Watson's strict Bessel modulus inequality,
and the Ohmic-sphere Mie admittance asymptotics are all proved from scratch in Lean
(not assumed). The definitions used by Theorems 1--3 appear verbatim in `RegistryChallenge.lean`.
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology
open Filter MeasureTheory Set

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
/-- Finite set of all multipole channels `α = (ℓ, m, p)` with `1 ≤ ℓ ≤ L`. -/
def multipoleShellUpTo (L : ℕ) : Finset MultipoleChannel :=
  (Finset.Icc 1 L).biUnion fun ℓ =>
    (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).biUnion fun m =>
      if h : 1 ≤ ℓ ∧ m.natAbs ≤ ℓ then
        {⟨ℓ, h.1, m, h.2, Polarization.TM⟩, ⟨ℓ, h.1, m, h.2, Polarization.TE⟩}
      else ∅
/-- Diagonal unitary sign flip between standard and hybrid VSH wave bases (`-1` TM, `+1` TE). -/
def polSign : Polarization → ℂ | .TM => -1 | .TE => 1
/-- Open right half-plane `ℂ_+ = {s ∈ ℂ | Re s > 0}`. -/
def rightHalfPlane : Set ℂ := {s : ℂ | 0 < s.re}

/-! ### 2. Spherical Hankel functions, Rayleigh sum, and wave immittances -/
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
/-- Rayleigh's finite positive expansion for `x^2 |h_ℓ^{(1)}(x)|^2` (eq. (4)). -/
noncomputable def rayleighSum (ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (ℓ + 1),
    (((Nat.factorial (2 * k) * Nat.factorial (ℓ + k) : ℕ) : ℝ) /
      ((2 : ℝ) ^ (2 * k) * ((Nat.factorial k : ℝ) ^ 2) * (Nat.factorial (ℓ - k) : ℝ))) *
      x ^ (-(2 * (k : ℤ)))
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
/-- Modified spherical Bessel function `i_ℓ(z) = √(π/(2z)) I_{ℓ+1/2}(z)`. -/
noncomputable def modifiedSphericalBesselI (ℓ : ℕ) (z : ℂ) : ℂ :=
  z ^ ℓ * besselISeries ℓ (z ^ 2)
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
/-- Dimensionless conductance kernel `w_ξ^{(G)}(x) = (x/ξ)^2 exp(x/ξ) / (exp(x/ξ) - 1)^2`. -/
noncomputable def planckConductanceWeight (ξ x : ℝ) : ℝ :=
  (x / ξ) ^ 2 * Real.exp (x / ξ) / (Real.exp (x / ξ) - 1) ^ 2
/-- Universal constant `M_5 = sup_{u > 0} u^5 / (e^u - 1)`. -/
noncomputable def M5Const : ℝ := sSup {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ 5 / (Real.exp u - 1)}
/-- Universal constant `M_6 = sup_{u > 0} u^6 e^u / (e^u - 1)^2`. -/
noncomputable def M6Const : ℝ :=
  sSup {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ 6 * Real.exp u / (Real.exp u - 1) ^ 2}
/-- Universal constant `M_4' = sup_{u > 0} u^4 e^u / (e^u - 1)^2`. -/
noncomputable def M4PrimeConst : ℝ :=
  sSup {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ 4 * Real.exp u / (Real.exp u - 1) ^ 2}
/-- Universal constant `M_3 = sup_{u > 0} u^3 / (e^u - 1)`. -/
noncomputable def M3Const : ℝ := sSup {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ 3 / (Real.exp u - 1)}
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
/-- Nonlinear global Purcell polarizability budget `∑'_α ∫_0^∞ (1 - √(1 - e_α(x))) / x^4 dx ≤ p`. -/
def HasPurcellBudget (p : ℝ) (e : MultipoleChannel → ℝ → ℝ) : Prop :=
  (∀ α : MultipoleChannel, Measurable (e α) ∧
    ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ e α x ∧ e α x ≤ 1) ∧
  (∀ α : MultipoleChannel,
    IntegrableOn (fun x : ℝ => (1 - Real.sqrt (1 - e α x)) / x ^ 4) (Ioi (0 : ℝ))) ∧
  Summable (fun α : MultipoleChannel =>
    ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) ∧
  (∑' α : MultipoleChannel,
    ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) ≤ p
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
/-- Unified optimal emissivity profile `e^*_{ℓ,p}(x) = [1 - ((λ|h_ℓ|^2 + μ_P x^{-4})/(2w(x)))^2]_+`. -/
noncomputable def optEmissivityUnif (ℓ : ℕ) (w : ℝ → ℝ) (lam muP x : ℝ) : ℝ :=
  if w x ≤ 0 then 0 else max 0 (1 - ((lam * hankelSq ℓ x + muP * x ^ (-(4 : ℤ))) / (2 * w x)) ^ 2)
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
/-- Penalized per-channel optimum `Î_ℓ(w, μ_P; B)` for a weight `w`. -/
noncomputable def channelOptPenalizedWeight (ℓ : ℕ) (w : ℝ → ℝ) (muP B : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
    IntegrableOn (fun x : ℝ => w x * e x -
      muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x))) (Ioi (0 : ℝ)) ∧
    val = ∫ x in Ioi (0 : ℝ), (w x * e x -
      muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x)))}
/-- Penalized per-channel optimum `Î_ℓ(ξ, μ_P; B)` for `w_ξ`. -/
noncomputable def channelOptPenalized (ℓ : ℕ) (ξ muP B : ℝ) : ℝ :=
  channelOptPenalizedWeight ℓ (planckWeight ξ) muP B
/-- Unnormalized unified primal optimum for a general weight `w`, budgets `B`, and Purcell cap `Pi_val`. -/
noncomputable def unifPrimalRaw (w : ℝ → ℝ) (B : ℕ → Polarization → ℝ) (Pi_val : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ e : MultipoleChannel → ℝ → ℝ,
    (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) ∧
    HasPurcellBudget (Pi_val / 2) e ∧
    (∀ α : MultipoleChannel, IntegrableOn (fun x : ℝ => w x * e α x) (Ioi (0 : ℝ))) ∧
    Summable (fun α : MultipoleChannel => ∫ x in Ioi (0 : ℝ), w x * e α x) ∧
    val = ∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), w x * e α x}
/-- Unnormalized 1D convex dual objective at multiplier `muP ≥ 0` for weight `w`. -/
noncomputable def unifDualObj (w : ℝ → ℝ) (B : ℕ → Polarization → ℝ) (Pi_val muP : ℝ) : ℝ :=
  muP * Pi_val / 2 +
    ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (channelOptPenalizedWeight (n + 1) w muP (B (n + 1) Polarization.TM) +
       channelOptPenalizedWeight (n + 1) w muP (B (n + 1) Polarization.TE))
/-- Unnormalized 1D convex dual optimum `inf_{μ_P ≥ 0} unifDualObj`. -/
noncomputable def unifDualRaw (w : ℝ → ℝ) (B : ℕ → Polarization → ℝ) (Pi_val : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ muP : ℝ, 0 ≤ muP ∧ val = unifDualObj w B Pi_val muP}
/-- Unified primal ceiling `Ψ_unif^{primal}(ξ; Π)`. -/
noncomputable def PsiUnifPrimal (B : ℕ → Polarization → ℝ) (ξ Pi_val : ℝ) : ℝ :=
  (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * unifPrimalRaw (planckWeight ξ) B Pi_val
/-- Unified all-scale ceiling `Ψ_unif(ξ; Π)` via the 1D convex dual (eq. (12)). -/
noncomputable def PsiUnifDual (B : ℕ → Polarization → ℝ) (ξ Pi_val : ℝ) : ℝ :=
  (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * unifDualRaw (planckWeight ξ) B Pi_val
/-- Universal radiative conductance ceiling `Ψ_G(ξ)` (Theorem 5(i)). -/
noncomputable def PsiG (B : ℕ → Polarization → ℝ) (ξ : ℝ) : ℝ :=
  (15 / (8 * Real.pi ^ 4 * ξ ^ 3)) *
    ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TM) +
       channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TE))
/-- Unified Purcell radiative conductance functional `Ψ_G^{unif}(ξ; Π)`. Theorem 5(i) gives its
non-magnetic small-size slope at `Π = 4π`. -/
noncomputable def PsiGUnifDual (B : ℕ → Polarization → ℝ) (ξ Pi_val : ℝ) : ℝ :=
  (15 / (8 * Real.pi ^ 4 * ξ ^ 3)) * unifDualRaw (planckConductanceWeight ξ) B Pi_val
/-- Total radiated thermal power `P_rad(T)` via the FDT formula (eq. (5), Kruger 2012). -/
noncomputable def radiatedPower (R hbar kB c T : ℝ) (e : MultipoleChannel → ℝ → ℝ) : ℝ :=
  ∫ ω in Ioi (0 : ℝ), (1 / (2 * Real.pi)) * modalEnergy hbar kB T ω *
    (∑' α : MultipoleChannel, e α (ω * R / c))
/-- Net outward radiative power `P_net(T_1, T_2)` of a body at `T_1` in a bath at `T_2`. -/
noncomputable def netRadiatedPower (R hbar kB c T1 T2 : ℝ) (e a : MultipoleChannel → ℝ → ℝ) : ℝ :=
  ∫ ω in Ioi (0 : ℝ), (1 / (2 * Real.pi)) *
    (modalEnergy hbar kB T1 ω * (∑' α : MultipoleChannel, e α (ω * R / c)) -
     modalEnergy hbar kB T2 ω * (∑' α : MultipoleChannel, a α (ω * R / c)))
/-- Bath net-flux Herglotz--Chu ceiling `P_net^{max}(R, T_1, T_2)` for `T_1 > T_2 > 0`. -/
noncomputable def netPowerMax (R hbar kB c T1 T2 : ℝ) (B : ℕ → Polarization → ℝ) : ℝ :=
  (hbar * c ^ 2 / (2 * Real.pi * R ^ 2)) *
    ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (channelOptWeight (n + 1)
          (fun x : ℝ => planckWeight (thermalSize R kB T1 hbar c) x -
            planckWeight (thermalSize R kB T2 hbar c) x)
          (B (n + 1) Polarization.TM) +
       channelOptWeight (n + 1)
          (fun x : ℝ => planckWeight (thermalSize R kB T1 hbar c) x -
            planckWeight (thermalSize R kB T2 hbar c) x)
          (B (n + 1) Polarization.TE))
/-- Unified Purcell bath net-flux ceiling `P_net^{max,unif}(R, T_1, T_2; Π)`. -/
noncomputable def netPowerMaxUnif (R hbar kB c T1 T2 : ℝ) (B : ℕ → Polarization → ℝ)
    (Pi_val : ℝ) : ℝ :=
  (hbar * c ^ 2 / (2 * Real.pi * R ^ 2)) *
    unifDualRaw
      (fun x : ℝ => planckWeight (thermalSize R kB T1 hbar c) x -
        planckWeight (thermalSize R kB T2 hbar c) x)
      B Pi_val
/-- Two-body far-field weighted frequency measure density `dμ(ω)/dω` (Theorem 5(ii)). -/
noncomputable def twoBodyDensity (hbar kB c T1 T2 ω : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (modalEnergy hbar kB T1 ω - modalEnergy hbar kB T2 ω) / (ω / c) ^ 2
/-- Orientation- and parity-averaged far-field two-body heat exchange functional (eq. (15)). -/
noncomputable def twoBodyExchangeFF (R1 R2 d hbar kB c T1 T2 : ℝ)
    (e1 a2 : MultipoleChannel → ℝ → ℝ) : ℝ :=
  (1 / (8 * d ^ 2)) *
    ∫ ω in Ioi (0 : ℝ), twoBodyDensity hbar kB c T1 T2 ω *
      (∑' α : MultipoleChannel, e1 α (ω * R1 / c)) *
      (∑' β : MultipoleChannel, a2 β (ω * R2 / c))
/-- Macroscopic blackbody view-factor far-field exchange `π R_1^2 R_2^2 σ (T_1^4 - T_2^4) / d^2`. -/
noncomputable def twoBodyBlackbodyFF (R1 R2 d hbar kB c T1 T2 : ℝ) : ℝ :=
  Real.pi * R1 ^ 2 * R2 ^ 2 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4) / d ^ 2
/-- Per-body causal functional `J_j^{1/2}` with measurable cutoff `L : ℝ → ℕ` (Theorem 5(ii)). -/
noncomputable def twoBodyJHalf (R hbar kB c T1 T2 : ℝ) (B : ℕ → Polarization → ℝ)
    (L : ℝ → ℕ) : ℝ :=
  Real.sqrt
      (∫ ω in Ioi (0 : ℝ), twoBodyDensity hbar kB c T1 T2 ω *
        ((2 * (L (ω / c) : ℝ) * ((L (ω / c) : ℝ) + 2)) ^ 2)) +
    ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (Real.sqrt (channelOptWeight (n + 1)
          (fun x : ℝ => if L (x / R) < n + 1 then
            (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
          (B (n + 1) Polarization.TM)) +
       Real.sqrt (channelOptWeight (n + 1)
          (fun x : ℝ => if L (x / R) < n + 1 then
            (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
          (B (n + 1) Polarization.TE)))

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
/-- Youla (1959) / Wohlers (1965) Hilbert-space passive boundary-port contraction data in `VSHSpace`:
holomorphic conjugate-symmetric contraction `Γ_L(s)` on `ℂ_+`, normal boundary limit `Γ_Lb(x)`, and
measurable scattering operator `S(x)`. -/
structure PassiveContractionData where
  gammaL : ℂ → (VSHSpace →L[ℂ] VSHSpace)
  gammaLb : ℝ → (VSHSpace →L[ℂ] VSHSpace)
  scatOp : ℝ → (VSHSpace →L[ℂ] VSHSpace)
  holomorphic : ∀ α β : MultipoleChannel,
    DifferentiableOn ℂ (fun s : ℂ => @inner ℂ VSHSpace _ (basisVec α) (gammaL s (basisVec β))) rightHalfPlane
  contraction : ∀ s : ℂ, 0 < s.re → ‖gammaL s‖ ≤ 1
  conj_symm : ∀ (s : ℂ) (α β : MultipoleChannel), 0 < s.re →
    @inner ℂ VSHSpace _ (basisVec α) (gammaL (star s) (basisVec β)) =
      star (@inner ℂ VSHSpace _ (basisVec α) (gammaL s (basisVec β)))
  gammaL_bdry : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖gammaLb x‖ ≤ 1 ∧ ∀ β : MultipoleChannel,
    Tendsto (fun σ : ℝ => gammaL ((σ : ℂ) - Complex.I * (x : ℂ)) (basisVec β)) (𝓝[>] (0 : ℝ)) (𝓝 (gammaLb x (basisVec β)))
  bdry_measurable : ∀ α β : MultipoleChannel, Measurable (fun x : ℝ => @inner ℂ VSHSpace _ (basisVec α) (gammaLb x (basisVec β)))
  scat_measurable : ∀ α β : MultipoleChannel, Measurable (fun x : ℝ => @inner ℂ VSHSpace _ (basisVec α) (scatOp x (basisVec β)))
/-- Classical vacuum Maxwell elliptic regularity on an enclosing sphere (Colton & Kress Thm. 6.6;
Monk 2003 Thm. 3.50): at a.e. `x > 0` and every incoming mode `e_β`, an unregularized (`r = 1`)
boundary-coupled pair `(u, j) ∈ VSHSpace × VSHSpace` exists and obeys the VSW scattering relation. -/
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
/-- Directional extinction sum rule (unmixed electric/magnetic case in Purcell 1969 and Sohl--
Gustafsson--Kristensson 2007, J. Phys. A 40, pp. 11168--11169, eq. (2.8); extended here with both
magnetoelectric cross terms `alphaEM`, `alphaME` as an explicit directional input from the paper),
directional VSW extinction expansion (Mishchenko--Travis--Lacis 2002, p. 119 eq. (5.18a)) with
explicit uniform finite-multipole truncation convergence (`L → ∞`) on `(Ω, μ)` for a.e. `k > 0`
(`dir_optical`, retained explicitly as an assumption in Lean; see `WHAT_TO_READ.md` for its a.e.-`k`
physical applicability argument), and supplied `SO(3)` orientation moments (including the vanishing
mixed electric--magnetic moment) and normalized incident-wave covariance (cf. Mishchenko--Travis--
Lacis 2002, p. 120 eq. (5.25) for plane-wave shell rotation invariance) on a general probability
space `(Ω, μ)`. Lean derives the orientation-averaged VSW optical theorem (via finite-multipole
`L → ∞` passage) and trace formula from these inputs. -/
structure PurcellSohlInput (R : ℝ) (S : ℝ → VSHSpace →L[ℂ] VSHSpace)
    (alphaE alphaM alphaEM alphaME : Fin 3 → Fin 3 → ℝ) where
  R_pos : 0 < R
  Ω : Type
  [instMeas : MeasurableSpace Ω]
  μ : Measure Ω
  [instProb : IsProbabilityMeasure μ]
  eVec : Ω → Fin 3 → ℝ
  hVec : Ω → Fin 3 → ℝ
  aInc : Ω → MultipoleChannel → ℂ
  sigmaExtDir : Ω → ℝ → ℝ
  sigmaExt_meas : Measurable (Function.uncurry sigmaExtDir)
  sigmaExt_nonneg : ∀ ω k, 0 ≤ sigmaExtDir ω k
  eVec_int : ∀ i j : Fin 3, Integrable (fun ω => eVec ω i * eVec ω j) μ
  hVec_int : ∀ i j : Fin 3, Integrable (fun ω => hVec ω i * hVec ω j) μ
  eh_int : ∀ i j : Fin 3, Integrable (fun ω => eVec ω i * hVec ω j) μ
  eVec_moment : ∀ i j : Fin 3, (∫ ω, eVec ω i * eVec ω j ∂μ) = if i = j then 1 / 3 else 0
  hVec_moment : ∀ i j : Fin 3, (∫ ω, hVec ω i * hVec ω j ∂μ) = if i = j then 1 / 3 else 0
  eh_moment : ∀ i j : Fin 3, (∫ ω, eVec ω i * hVec ω j ∂μ) = 0
  aInc_int : ∀ α β : MultipoleChannel, Integrable (fun ω => star (aInc ω α) * aInc ω β) μ
  aInc_schur : ∀ α β : MultipoleChannel, (∫ ω, star (aInc ω α) * aInc ω β ∂μ) = if α = β then (1 / 2 : ℂ) else 0
  dir_sum_rule : ∀ᵐ ω ∂μ, IntegrableOn (fun k : ℝ => sigmaExtDir ω k / k ^ 2) (Ioi (0 : ℝ)) ∧
    (2 / Real.pi) * (∫ k in Ioi (0 : ℝ), sigmaExtDir ω k / k ^ 2) ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      (eVec ω i * alphaE i j * eVec ω j + hVec ω i * alphaM i j * hVec ω j +
        eVec ω i * alphaEM i j * hVec ω j + hVec ω i * alphaME i j * eVec ω j)
  dir_optical : ∀ᵐ k : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
    let T : MultipoleChannel → MultipoleChannel → ℂ := fun α β =>
      (if α = β then (1 : ℂ) else 0) - @inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec β))
    let extTrunc : ℕ → Ω → ℝ := fun L ω =>
      ∑ α ∈ multipoleShellUpTo L, ∑ β ∈ multipoleShellUpTo L, (star (aInc ω α) * T α β * aInc ω β).re
    ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
      ∀ᵐ ω ∂μ, |extTrunc L ω - (k ^ 2 / (2 * Real.pi)) * sigmaExtDir ω k| ≤ ε
/-- Unevaluated electrostatic/magnetostatic Green's first identities on `ℝ^3 \ B_R` and `B_R`
(Jackson 3rd ed. §1.8 eq. (1.34)) plus the standard dipole + higher-harmonic boundary
decomposition on `∂B_R` (Jackson §4.1 eq. (4.10)) at positive Laplace parameter `s > 0`, with
nonnegative form-domain energies `elecEnergy`, `magEnergy` (covering dielectrics, Ohmic/Drude/PEC
conductors, and superconductors without bounded-operator restrictions) and `s → 0⁺` static limits.
Lean explicitly computes `∂_r φ_PEC|_{r=R} = -3 cos θ`, evaluates the sphere surface integral
`∫_{∂B_R} φ · ∂_r φ_PEC dS = 4π R^3 - α(s)_{ii}`, and derives the PEC comparison identity and
bounding-sphere caps `Tr α_e, Tr α_m ≤ 12π R^3`, `Π/2 ≤ 4π`. -/
structure StaticPolarizabilityInput (R : ℝ) (alphaE alphaM : Fin 3 → Fin 3 → ℝ) where
  R_pos : 0 < R
  E_space : Type
  instNormed : NormedAddCommGroup E_space
  instInner : InnerProductSpace ℝ E_space
  elecEnergy : ℝ → E_space → ℝ
  magEnergy : ℝ → E_space → ℝ
  elecEnergy_nonneg : ∀ (s : ℝ), 0 < s → ∀ E : E_space, 0 ≤ elecEnergy s E
  magEnergy_nonneg : ∀ (s : ℝ), 0 < s → ∀ H : E_space, 0 ≤ magEnergy s H
  alphaE_s : ℝ → Fin 3 → Fin 3 → ℝ
  alphaM_s : ℝ → Fin 3 → Fin 3 → ℝ
  alphaE_tendsto : ∀ i : Fin 3, Tendsto (fun s : ℝ => alphaE_s s i i) (𝓝[>] (0 : ℝ)) (𝓝 (alphaE i i))
  alphaM_tendsto : ∀ i : Fin 3, Tendsto (fun s : ℝ => alphaM_s s i i) (𝓝[>] (0 : ℝ)) (𝓝 (alphaM i i))
  elec_green : ∀ (s : ℝ), 0 < s → ∀ i : Fin 3,
    ∃ (gradDiff gradPhi : E_space) (phiBdy dnPhi phiHigher : ℝ → ℝ → ℝ),
      let phiPEC : ℝ → ℝ → ℝ := fun r θ => (-r + R ^ 3 / r ^ 2) * Real.cos θ
      let dnPhiPEC : ℝ → ℝ → ℝ := fun θ _ => deriv (fun r => phiPEC r θ) R
      IntegrableOn (fun p : ℝ × ℝ => phiBdy p.1 p.2 * dnPhiPEC p.1 p.2 * (R ^ 2 * Real.sin p.1))
        (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)) ∧
      IntegrableOn (fun p : ℝ × ℝ => phiBdy p.1 p.2 * dnPhi p.1 p.2 * (R ^ 2 * Real.sin p.1))
        (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)) ∧
      IntegrableOn (fun p : ℝ × ℝ => phiHigher p.1 p.2 * Real.cos p.1 * Real.sin p.1)
        (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)) ∧
      ‖gradDiff‖ ^ 2 = ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi),
        phiBdy p.1 p.2 * (dnPhiPEC p.1 p.2 - dnPhi p.1 p.2) * (R ^ 2 * Real.sin p.1) ∧
      (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi),
        phiBdy p.1 p.2 * dnPhi p.1 p.2 * (R ^ 2 * Real.sin p.1)) = elecEnergy s gradPhi ∧
      (∀ θ ∈ Ioo 0 Real.pi, ∀ φ ∈ Ioo 0 (2 * Real.pi),
        phiBdy θ φ = (-R + alphaE_s s i i / (4 * Real.pi * R ^ 2)) * Real.cos θ + phiHigher θ φ) ∧
      (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi),
        phiHigher p.1 p.2 * Real.cos p.1 * Real.sin p.1) = 0
  mag_green : ∀ (s : ℝ), 0 < s → ∀ i : Fin 3,
    ∃ (gradDiff gradPsi : E_space) (psiBdy dnPsi psiHigher : ℝ → ℝ → ℝ),
      let psiPEC : ℝ → ℝ → ℝ := fun r θ => (-r + R ^ 3 / r ^ 2) * Real.cos θ
      let dnPsiPEC : ℝ → ℝ → ℝ := fun θ _ => deriv (fun r => psiPEC r θ) R
      IntegrableOn (fun p : ℝ × ℝ => psiBdy p.1 p.2 * dnPsiPEC p.1 p.2 * (R ^ 2 * Real.sin p.1))
        (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)) ∧
      IntegrableOn (fun p : ℝ × ℝ => psiBdy p.1 p.2 * dnPsi p.1 p.2 * (R ^ 2 * Real.sin p.1))
        (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)) ∧
      IntegrableOn (fun p : ℝ × ℝ => psiHigher p.1 p.2 * Real.cos p.1 * Real.sin p.1)
        (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)) ∧
      ‖gradDiff‖ ^ 2 = ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi),
        psiBdy p.1 p.2 * (dnPsiPEC p.1 p.2 - dnPsi p.1 p.2) * (R ^ 2 * Real.sin p.1) ∧
      (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi),
        psiBdy p.1 p.2 * dnPsi p.1 p.2 * (R ^ 2 * Real.sin p.1)) = magEnergy s gradPsi ∧
      (∀ θ ∈ Ioo 0 Real.pi, ∀ φ ∈ Ioo 0 (2 * Real.pi),
        psiBdy θ φ = (-R + alphaM_s s i i / (4 * Real.pi * R ^ 2)) * Real.cos θ + psiHigher θ φ) ∧
      (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi),
        psiHigher p.1 p.2 * Real.cos p.1 * Real.sin p.1) = 0
/-- Non-magnetic (`μ ≡ μ_0`) real-Laplace magnetostatic equations at `s > 0` on the finite-energy
domain (covering dielectrics, Ohmic/Drude/PEC conductors, and superconductors without bounded-operator
restrictions on `ε(s)`): dipole moment `-α_m(s)_{ii} = ⟨Ẽ_0, J_ind⟩` (Jackson 3rd ed. §5.6
eq. (5.54)), curl IBP `‖H_sc‖^2 + ⟨Ẽ_sc, J_ind⟩ = 0` (Monk 2003 Thm. 3.31 p. 62), and nonnegative
excess dielectric dissipation `⟨Ẽ_0 + Ẽ_sc, J_ind⟩ = s^2 epsExcess s (Ẽ_0 + Ẽ_sc) ≥ 0`. The
eddy-current identity, `s → 0⁺` limit `Tr α_m ≤ 0`, and `Π/2 ≤ 2π` are proved in Lean. -/
structure NonMagStaticInput (alphaM : Fin 3 → Fin 3 → ℝ) where
  E_space : Type
  instNormed : NormedAddCommGroup E_space
  instInner : InnerProductSpace ℝ E_space
  epsExcess : ℝ → E_space → ℝ
  epsExcess_nonneg : ∀ (s : ℝ), 0 < s → ∀ E : E_space, 0 ≤ epsExcess s E
  alphaM_s : ℝ → Fin 3 → Fin 3 → ℝ
  alphaM_tendsto : ∀ i : Fin 3, Tendsto (fun s : ℝ => alphaM_s s i i) (𝓝[>] (0 : ℝ)) (𝓝 (alphaM i i))
  magnetostatic_eq : ∀ (s : ℝ), 0 < s → ∀ i : Fin 3, ∃ Etilde0 EtildeSc Hsc Jind : E_space,
    -(alphaM_s s i i) = @inner ℝ E_space instInner.toInner Etilde0 Jind ∧
    ‖Hsc‖ ^ 2 + @inner ℝ E_space instInner.toInner EtildeSc Jind = 0 ∧
    @inner ℝ E_space instInner.toInner (Etilde0 + EtildeSc) Jind = s ^ 2 * epsExcess s (Etilde0 + EtildeSc)
/-- Classical Lipton (1993) / Sohl (2007) Hashin--Shtrikman electrostatic trace inequality for a
dielectric body of volume `V ≥ 0` with `I ⪯ ε(0^+) ⪯ ε_s I` (`ε_s ≥ 1`). (Does NOT assume `Tr α_m
≤ 0`; that comes from `NonMagStaticInput` / Theorem 4.) -/
structure LiptonTraceInput (V epsS trAlphaE : ℝ) : Prop where
  V_nonneg : 0 ≤ V
  epsS_ge_one : 1 ≤ epsS
  trAlphaE_le : trAlphaE ≤ V * (epsS - 1) * (2 + epsS⁻¹)

end FiniteStefanBoltzmann
