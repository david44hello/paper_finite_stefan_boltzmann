-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FiniteStefanBoltzmann.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues

/-!
# Planck / Bose--Einstein Integrals, Universal `M_p` Constants, and Vacuum TE Admittance

This file establishes the analytic integral identities, universal supremum constants,
Planck weight properties, and vacuum TE admittance bounds used throughout the library:

1. **Bose--Einstein / Gamma--Zeta integrals on `(0, ∞)`**:
   * `integral_rpow_div_exp_sub_one`: `∫_0^∞ u^(p-1) / (e^u - 1) du = Γ(p) ζ(p)` for `p > 1`
   * `integral_cube_div_exp_sub_one`: `∫_0^∞ u^3 / (e^u - 1) du = π^4 / 15`
   * `integral_seven_thirds_div_exp_sub_one`: `∫_0^∞ u^(7/3) / (e^u - 1) du = Γ(10/3) ζ(10/3)`
   * `integral_conductance_u4`: `∫_0^∞ u^4 e^u / (e^u - 1)^2 du = 4 π^4 / 15`
   * Scaled Planck weight integrals `integral_planckWeight_mul_sq`,
     `integral_planckWeight_mul_rpow`, `integral_planckConductanceWeight_mul_sq`.
2. **Universal constants `M_5`, `M_6`, `M_4'`, `M_3`**:
   positivity, pointwise upper bounds, attainment on `(0, ∞)`, and general boundedness.
3. **Planck weights and modal energy**:
   positivity, bounds, continuity, monotonicity, integrability, exponential tail bounds,
   and temperature derivative of `modalEnergy`.
4. **Vacuum TE admittance `vacuumTEAdmittance`**:
   lower bound `(ℓ + 1) / s ≤ Y_{vac,ℓ}^{TE}(s)`, positivity, and low-frequency limit.
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology
open Filter MeasureTheory Set

/-! ### Section 1: Bose--Einstein / Gamma--Zeta Integrals -/

private lemma tsum_integrable_and_integral_of_nonneg
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf_meas : ∀ n, Measurable (f n))
    (hg_aemeas : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hf_nonneg : ∀ n u, 0 < u → 0 ≤ f n u)
    (hf_int : ∀ n, IntegrableOn (f n) (Ioi (0 : ℝ)))
    (hsum_fn : ∀ u, 0 < u → HasSum (fun n => f n u) (g u))
    (hsum_int : Summable (fun n => ∫ u in Ioi (0 : ℝ), f n u)) :
    IntegrableOn g (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), g u) = ∑' n : ℕ, ∫ u in Ioi (0 : ℝ), f n u := by
  have hg_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u := fun u hu =>
    (hsum_fn u hu).nonneg (fun n => hf_nonneg n u hu)
  have hg_eq : EqOn g (fun u => ∑' n, f n u) (Ioi (0 : ℝ)) := fun u hu =>
    ((hsum_fn u hu).tsum_eq).symm
  have h_int_nonneg : ∀ n, 0 ≤ ∫ u in Ioi (0 : ℝ), f n u := fun n =>
    setIntegral_nonneg measurableSet_Ioi (fun u hu => hf_nonneg n u hu)
  have hlint : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u) =
      ENNReal.ofReal (∑' n : ℕ, ∫ u in Ioi (0 : ℝ), f n u) := by
    have h1 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u) =
        ∫⁻ u in Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (f n u) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      rw [hg_eq hu, ENNReal.ofReal_tsum_of_nonneg (fun n => hf_nonneg n u hu) (hsum_fn u hu).summable]
    rw [h1, lintegral_tsum (fun n => (hf_meas n).ennreal_ofReal.aemeasurable)]
    have h2 : ∀ n, (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (f n u)) =
        ENNReal.ofReal (∫ u in Ioi (0 : ℝ), f n u) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hf_int n)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => hf_nonneg n u hu))).symm
    simp_rw [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg h_int_nonneg hsum_int]
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := by
    refine ⟨hg_aemeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ u in Ioi (0 : ℝ), ‖g u‖ₑ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      rw [Real.eNorm_eq_ofReal (hg_nonneg u hu)]
    rw [hnorm, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  have h3 : ENNReal.ofReal (∫ u in Ioi (0 : ℝ), g u) =
      ENNReal.ofReal (∑' n : ℕ, ∫ u in Ioi (0 : ℝ), f n u) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hg_nonneg)), hlint]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi hg_nonneg)
    (tsum_nonneg h_int_nonneg)).mp h3

theorem summable_realZeta (p : ℝ) (hp : 1 < p) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-p)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
    (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n => ?_
  rw [Real.rpow_neg (by positivity)]

theorem realZeta_pos (p : ℝ) (hp : 1 < p) : 0 < realZeta p := by
  unfold realZeta
  refine Summable.tsum_pos (summable_realZeta p hp) (fun n => by positivity) 0 ?_
  simp

theorem realZeta_four : realZeta 4 = Real.pi ^ 4 / 90 := by
  unfold realZeta
  have h4 := hasSum_zeta_four
  have hshift : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
    have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 4 = 0 := by simp
    have hadd := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4)).mpr h4
    simpa [h0] using hadd
  have hcongr : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(4 : ℝ))) =
      (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) := by
    ext n
    rw [Real.rpow_neg (by positivity), one_div]
    norm_cast
  rw [hcongr]
  exact hshift.tsum_eq

theorem integral_rpow_mul_exp_neg_mul (p a : ℝ) (hp : 0 < p) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u ^ (p - 1) * Real.exp (-a * u)) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), u ^ (p - 1) * Real.exp (-a * u)) = a ^ (-p) * Real.Gamma p := by
  have hG : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (p - 1)) (Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent hp
  have hcomp : IntegrableOn (fun u : ℝ => Real.exp (-(a * u)) * (a * u) ^ (p - 1)) (Ioi (0 : ℝ)) := by
    have h1 := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ => Real.exp (-t) * t ^ (p - 1)) 0 ha).mpr (by simpa [mul_zero] using hG)
    exact h1
  have hscale : IntegrableOn
      (fun u : ℝ => a ^ (-(p - 1)) * (Real.exp (-(a * u)) * (a * u) ^ (p - 1))) (Ioi (0 : ℝ)) :=
    hcomp.const_mul _
  have heq : EqOn (fun u : ℝ => a ^ (-(p - 1)) * (Real.exp (-(a * u)) * (a * u) ^ (p - 1)))
      (fun u : ℝ => u ^ (p - 1) * Real.exp (-a * u)) (Ioi (0 : ℝ)) := by
    intro u hu
    have hu' : 0 < u := hu
    dsimp only
    rw [Real.mul_rpow ha.le hu'.le]
    have hmul : a ^ (-(p - 1)) * a ^ (p - 1) = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    calc a ^ (-(p - 1)) * (Real.exp (-(a * u)) * (a ^ (p - 1) * u ^ (p - 1)))
        = (a ^ (-(p - 1)) * a ^ (p - 1)) * (u ^ (p - 1) * Real.exp (-a * u)) := by
          rw [neg_mul]; ring
      _ = u ^ (p - 1) * Real.exp (-a * u) := by rw [hmul, one_mul]
  refine ⟨IntegrableOn.congr_fun hscale heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi (fun t : ℝ => Real.exp (-t) * t ^ (p - 1)) 0 ha
  rw [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hp] at hsub
  rw [hsub]
  have hpow : a ^ (-(p - 1)) * a⁻¹ = a ^ (-p) := by
    rw [← Real.rpow_neg_one a, ← Real.rpow_add ha]
    congr 1; ring
  rw [← mul_assoc, hpow]

private lemma hasSum_inv_exp_sub_one {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => Real.exp (-((n + 1 : ℕ) : ℝ) * u)) (1 / (Real.exp u - 1)) := by
  have hr_nonneg : 0 ≤ Real.exp (-u) := (Real.exp_pos (-u)).le
  have hr_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hgeom := (hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left (Real.exp (-u))
  have hterm : (fun n : ℕ => Real.exp (-u) * Real.exp (-u) ^ n) =
      (fun n : ℕ => Real.exp (-((n + 1 : ℕ) : ℝ) * u)) := by
    ext n
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hval : Real.exp (-u) * (1 - Real.exp (-u))⁻¹ = 1 / (Real.exp u - 1) := by
    have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hsub_ne : Real.exp u - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu).ne'
    have h1 : 1 - Real.exp (-u) = (Real.exp u - 1) / Real.exp u := by
      rw [Real.exp_neg]
      field_simp [hexp_ne]
    rw [h1, Real.exp_neg]
    field_simp [hexp_ne, hsub_ne]
  rwa [hterm, hval] at hgeom

theorem integral_rpow_div_exp_sub_one (p : ℝ) (hp : 1 < p) :
    IntegrableOn (fun u : ℝ => u ^ (p - 1) / (Real.exp u - 1)) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), u ^ (p - 1) / (Real.exp u - 1)) = Real.Gamma p * realZeta p := by
  have hp0 : 0 < p := by linarith
  let f : ℕ → ℝ → ℝ := fun n u => u ^ (p - 1) * Real.exp (-((n + 1 : ℕ) : ℝ) * u)
  have hf_meas : ∀ n, Measurable (f n) := fun n =>
    (measurable_id.pow_const (p - 1)).mul ((measurable_const.mul measurable_id).exp)
  have hf_nonneg : ∀ n u, 0 < u → 0 ≤ f n u := fun n u hu =>
    mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  have hf_int_eq : ∀ n, IntegrableOn (f n) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), f n u) = ((n + 1 : ℕ) : ℝ) ^ (-p) * Real.Gamma p := fun n =>
    integral_rpow_mul_exp_neg_mul p ((n + 1 : ℕ) : ℝ) hp0 (by positivity)
  have hg_aemeas : AEMeasurable (fun u : ℝ => u ^ (p - 1) / (Real.exp u - 1))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((measurable_id.pow_const (p - 1)).div (Real.measurable_exp.sub measurable_const)).aemeasurable
  have hsum_fn : ∀ u, 0 < u → HasSum (fun n => f n u) (u ^ (p - 1) / (Real.exp u - 1)) := by
    intro u hu
    have h := (hasSum_inv_exp_sub_one hu).mul_left (u ^ (p - 1))
    simpa [f, div_eq_mul_inv] using h
  have hsum_int : Summable (fun n : ℕ => ∫ u in Ioi (0 : ℝ), f n u) := by
    simp_rw [(hf_int_eq _).2]
    exact (summable_realZeta p hp).mul_right (Real.Gamma p)
  obtain ⟨hint, heq⟩ := tsum_integrable_and_integral_of_nonneg
    hf_meas hg_aemeas hf_nonneg (fun n => (hf_int_eq n).1) hsum_fn hsum_int
  refine ⟨hint, ?_⟩
  rw [heq]
  simp_rw [(hf_int_eq _).2]
  rw [tsum_mul_right, mul_comm]
  rfl

theorem integrableOn_cube_div_exp_sub_one :
    IntegrableOn (fun u : ℝ => u ^ 3 / (Real.exp u - 1)) (Ioi (0 : ℝ)) := by
  have h := (integral_rpow_div_exp_sub_one 4 (by norm_num)).1
  refine IntegrableOn.congr_fun h (fun u _ => ?_) measurableSet_Ioi
  have h3 : (4 : ℝ) - 1 = (3 : ℕ) := by norm_num
  rw [h3, Real.rpow_natCast]

theorem integral_cube_div_exp_sub_one :
    (∫ u in Ioi (0 : ℝ), u ^ 3 / (Real.exp u - 1)) = Real.pi ^ 4 / 15 := by
  have h := (integral_rpow_div_exp_sub_one 4 (by norm_num)).2
  have hcongr : (∫ u in Ioi (0 : ℝ), u ^ 3 / (Real.exp u - 1)) =
      (∫ u in Ioi (0 : ℝ), u ^ ((4 : ℝ) - 1) / (Real.exp u - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    have h3 : (4 : ℝ) - 1 = (3 : ℕ) := by norm_num
    rw [h3, Real.rpow_natCast]
  rw [hcongr, h, realZeta_four]
  have hG4 : Real.Gamma 4 = 6 := by
    have : (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hG4]
  ring

theorem integrableOn_seven_thirds_div_exp_sub_one :
    IntegrableOn (fun u : ℝ => u ^ (7 / 3 : ℝ) / (Real.exp u - 1)) (Ioi (0 : ℝ)) := by
  have h := (integral_rpow_div_exp_sub_one (10 / 3 : ℝ) (by norm_num)).1
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  norm_num

theorem integral_seven_thirds_div_exp_sub_one :
    (∫ u in Ioi (0 : ℝ), u ^ (7 / 3 : ℝ) / (Real.exp u - 1)) =
      Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) := by
  have h := (integral_rpow_div_exp_sub_one (10 / 3 : ℝ) (by norm_num)).2
  have h73 : (10 / 3 : ℝ) - 1 = 7 / 3 := by norm_num
  rwa [h73] at h

private lemma hasSum_exp_div_exp_sub_one_sq {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u))
      (Real.exp u / (Real.exp u - 1) ^ 2) := by
  have hr_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hr_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hnorm : ‖Real.exp (-u)‖ < 1 := by
    rw [Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have hsum := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hshift : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-u) ^ (n + 1))
      (Real.exp (-u) / (1 - Real.exp (-u)) ^ 2) := by
    have h0 : ((0 : ℕ) : ℝ) * Real.exp (-u) ^ 0 = 0 := by simp
    have hadd := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (n : ℝ) * Real.exp (-u) ^ n)).mpr hsum
    simpa [h0] using hadd
  have hterm : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-u) ^ (n + 1)) =
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u)) := by
    ext n
    rw [← Real.exp_natCast_mul]
    congr 2
    ring
  have hval : Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 = Real.exp u / (Real.exp u - 1) ^ 2 := by
    have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hsub_ne : Real.exp u - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu).ne'
    rw [Real.exp_neg]
    field_simp [hexp_ne, hsub_ne]
  rwa [hterm, hval] at hshift

theorem integral_conductance_u4 :
    IntegrableOn (fun u : ℝ => u ^ 4 * Real.exp u / (Real.exp u - 1) ^ 2) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), u ^ 4 * Real.exp u / (Real.exp u - 1) ^ 2) = 4 * Real.pi ^ 4 / 15 := by
  let f : ℕ → ℝ → ℝ := fun n u =>
    u ^ 4 * (((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * u))
  have hf_meas : ∀ n, Measurable (f n) := fun n =>
    (measurable_id.pow_const 4).mul (measurable_const.mul ((measurable_const.mul measurable_id).exp))
  have hf_nonneg : ∀ n u, 0 < u → 0 ≤ f n u := fun n u hu => by positivity
  have hG5 : Real.Gamma 5 = 24 := by
    have : (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hf_int_eq : ∀ n, IntegrableOn (f n) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), f n u) = ((n + 1 : ℕ) : ℝ) ^ (-(4 : ℝ)) * 24 := by
    intro n
    have ha : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨hi, he⟩ := integral_rpow_mul_exp_neg_mul 5 ((n + 1 : ℕ) : ℝ) (by norm_num) ha
    have hcongr : EqOn (fun u : ℝ => ((n + 1 : ℕ) : ℝ) * (u ^ ((5 : ℝ) - 1) *
        Real.exp (-((n + 1 : ℕ) : ℝ) * u))) (f n) (Ioi (0 : ℝ)) := by
      intro u _
      have h4 : (5 : ℝ) - 1 = (4 : ℕ) := by norm_num
      simp only [f, h4, Real.rpow_natCast]
      ring
    refine ⟨IntegrableOn.congr_fun (hi.const_mul _) hcongr measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, he, hG5]
    have hpow : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(5 : ℝ)) =
        ((n + 1 : ℕ) : ℝ) ^ (-(4 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add ha]
      norm_num
    rw [← mul_assoc, hpow]
  have hg_aemeas : AEMeasurable (fun u : ℝ => u ^ 4 * Real.exp u / (Real.exp u - 1) ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((measurable_id.pow_const 4).mul Real.measurable_exp).div
      ((Real.measurable_exp.sub measurable_const).pow_const 2)).aemeasurable
  have hsum_fn : ∀ u, 0 < u →
      HasSum (fun n => f n u) (u ^ 4 * Real.exp u / (Real.exp u - 1) ^ 2) := by
    intro u hu
    have h := (hasSum_exp_div_exp_sub_one_sq hu).mul_left (u ^ 4)
    simpa [f, mul_div_assoc] using h
  have hsum_int : Summable (fun n : ℕ => ∫ u in Ioi (0 : ℝ), f n u) := by
    simp_rw [(hf_int_eq _).2]
    exact (summable_realZeta 4 (by norm_num)).mul_right 24
  obtain ⟨hint, heq⟩ := tsum_integrable_and_integral_of_nonneg
    hf_meas hg_aemeas hf_nonneg (fun n => (hf_int_eq n).1) hsum_fn hsum_int
  refine ⟨hint, ?_⟩
  rw [heq]
  simp_rw [(hf_int_eq _).2]
  rw [tsum_mul_right]
  change realZeta 4 * 24 = 4 * Real.pi ^ 4 / 15
  rw [realZeta_four]
  ring

theorem integrableOn_planckWeight_mul_sq (ξ : ℝ) (hξ : 0 < ξ) :
    IntegrableOn (fun x : ℝ => x ^ 2 * planckWeight ξ x) (Ioi (0 : ℝ)) := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => u ^ 3 / (Real.exp u - 1)) 0 (inv_pos.mpr hξ)).mpr
    (by simpa [mul_zero] using integrableOn_cube_div_exp_sub_one)
  refine IntegrableOn.congr_fun (hcomp.const_mul (ξ ^ 3)) (fun x _ => ?_) measurableSet_Ioi
  simp only [planckWeight]
  have hξne : ξ ≠ 0 := hξ.ne'
  rw [inv_mul_eq_div]
  field_simp [hξne]

theorem integral_planckWeight_mul_sq (ξ : ℝ) (hξ : 0 < ξ) :
    (∫ x in Ioi (0 : ℝ), x ^ 2 * planckWeight ξ x) = (Real.pi ^ 4 / 15) * ξ ^ 4 := by
  have heq : EqOn (fun x : ℝ => x ^ 2 * planckWeight ξ x)
      (fun x : ℝ => ξ ^ 3 * ((ξ⁻¹ * x) ^ 3 / (Real.exp (ξ⁻¹ * x) - 1))) (Ioi (0 : ℝ)) := by
    intro x _
    simp only [planckWeight]
    have hξne : ξ ≠ 0 := hξ.ne'
    rw [inv_mul_eq_div]
    field_simp [hξne]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ 3 / (Real.exp u - 1)) 0 (inv_pos.mpr hξ)
  rw [mul_zero, inv_inv, smul_eq_mul, integral_cube_div_exp_sub_one] at hsub
  rw [hsub]
  ring

theorem integrableOn_planckWeight_mul_rpow (ξ : ℝ) (hξ : 0 < ξ) :
    IntegrableOn (fun x : ℝ => x ^ (4 / 3 : ℝ) * planckWeight ξ x) (Ioi (0 : ℝ)) := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => u ^ (7 / 3 : ℝ) / (Real.exp u - 1)) 0 (inv_pos.mpr hξ)).mpr
    (by simpa [mul_zero] using integrableOn_seven_thirds_div_exp_sub_one)
  refine IntegrableOn.congr_fun (hcomp.const_mul (ξ ^ (7 / 3 : ℝ))) (fun x hx => ?_) measurableSet_Ioi
  have hx' : 0 < x := hx
  simp only [planckWeight]
  rw [inv_mul_eq_div, Real.div_rpow hx'.le hξ.le]
  have hξpow : ξ ^ (7 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hξ _).ne'
  have hxpow : x ^ (4 / 3 : ℝ) * x = x ^ (7 / 3 : ℝ) := by
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx']
    norm_num
  have hsimp : ξ ^ (7 / 3 : ℝ) * (x ^ (7 / 3 : ℝ) / ξ ^ (7 / 3 : ℝ) / (Real.exp (x / ξ) - 1)) =
      x ^ (7 / 3 : ℝ) / (Real.exp (x / ξ) - 1) := by
    field_simp [hξpow]
  rw [hsimp, ← hxpow, mul_div_assoc]

theorem integral_planckWeight_mul_rpow (ξ : ℝ) (hξ : 0 < ξ) :
    (∫ x in Ioi (0 : ℝ), x ^ (4 / 3 : ℝ) * planckWeight ξ x) =
      Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) * ξ ^ (10 / 3 : ℝ) := by
  have heq : EqOn (fun x : ℝ => x ^ (4 / 3 : ℝ) * planckWeight ξ x)
      (fun x : ℝ => ξ ^ (7 / 3 : ℝ) * ((ξ⁻¹ * x) ^ (7 / 3 : ℝ) / (Real.exp (ξ⁻¹ * x) - 1)))
      (Ioi (0 : ℝ)) := by
    intro x hx
    have hx' : 0 < x := hx
    dsimp only
    simp only [planckWeight]
    rw [inv_mul_eq_div, Real.div_rpow hx'.le hξ.le]
    have hξpow : ξ ^ (7 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hξ _).ne'
    have hxpow : x ^ (4 / 3 : ℝ) * x = x ^ (7 / 3 : ℝ) := by
      nth_rw 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx']
      norm_num
    have hsimp : ξ ^ (7 / 3 : ℝ) * (x ^ (7 / 3 : ℝ) / ξ ^ (7 / 3 : ℝ) / (Real.exp (x / ξ) - 1)) =
        x ^ (7 / 3 : ℝ) / (Real.exp (x / ξ) - 1) := by
      field_simp [hξpow]
    rw [hsimp, ← hxpow, mul_div_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ (7 / 3 : ℝ) / (Real.exp u - 1)) 0 (inv_pos.mpr hξ)
  rw [mul_zero, inv_inv, smul_eq_mul, integral_seven_thirds_div_exp_sub_one] at hsub
  rw [hsub]
  have hξ10 : ξ ^ (7 / 3 : ℝ) * ξ = ξ ^ (10 / 3 : ℝ) := by
    nth_rw 2 [← Real.rpow_one ξ]
    rw [← Real.rpow_add hξ]
    norm_num
  calc ξ ^ (7 / 3 : ℝ) * (ξ * (Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ)))
      = Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) * (ξ ^ (7 / 3 : ℝ) * ξ) := by ring
    _ = Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) * ξ ^ (10 / 3 : ℝ) := by rw [hξ10]

theorem integrableOn_planckConductanceWeight_mul_sq (ξ : ℝ) (hξ : 0 < ξ) :
    IntegrableOn (fun x : ℝ => x ^ 2 * planckConductanceWeight ξ x) (Ioi (0 : ℝ)) := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => u ^ 4 * Real.exp u / (Real.exp u - 1) ^ 2) 0 (inv_pos.mpr hξ)).mpr
    (by simpa [mul_zero] using integral_conductance_u4.1)
  refine IntegrableOn.congr_fun (hcomp.const_mul (ξ ^ 2)) (fun x _ => ?_) measurableSet_Ioi
  simp only [planckConductanceWeight]
  have hξne : ξ ≠ 0 := hξ.ne'
  rw [inv_mul_eq_div]
  field_simp [hξne]

theorem integral_planckConductanceWeight_mul_sq (ξ : ℝ) (hξ : 0 < ξ) :
    (∫ x in Ioi (0 : ℝ), x ^ 2 * planckConductanceWeight ξ x) = (4 * Real.pi ^ 4 / 15) * ξ ^ 3 := by
  have heq : EqOn (fun x : ℝ => x ^ 2 * planckConductanceWeight ξ x)
      (fun x : ℝ => ξ ^ 2 * ((ξ⁻¹ * x) ^ 4 * Real.exp (ξ⁻¹ * x) / (Real.exp (ξ⁻¹ * x) - 1) ^ 2))
      (Ioi (0 : ℝ)) := by
    intro x _
    simp only [planckConductanceWeight]
    have hξne : ξ ≠ 0 := hξ.ne'
    rw [inv_mul_eq_div]
    field_simp [hξne]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ 4 * Real.exp u / (Real.exp u - 1) ^ 2) 0 (inv_pos.mpr hξ)
  rw [mul_zero, inv_inv, smul_eq_mul, integral_conductance_u4.2] at hsub
  rw [hsub]
  ring

theorem CAiry_pos : 0 < CAiry := by
  unfold CAiry
  have hG : 0 < Real.Gamma (10 / 3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hZ : 0 < realZeta (10 / 3 : ℝ) := realZeta_pos (10 / 3 : ℝ) (by norm_num)
  positivity

/-! ### Section 2: Universal `M_p` Constants -/

/-- Any continuous positive function on `(0, ∞)` vanishing at `0⁺` and `+∞` attains its
global supremum on `(0, ∞)`. -/
private lemma exists_max_of_continuousOn_tendsto_zero {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ioi (0 : ℝ)))
    (hpos : ∀ u, 0 < u → 0 < h u)
    (h0 : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hinf : Tendsto h atTop (𝓝 0)) :
    BddAbove {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = h u} ∧
      0 < sSup {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = h u} ∧
      (∀ u : ℝ, 0 < u → h u ≤ sSup {y : ℝ | ∃ v : ℝ, 0 < v ∧ y = h v}) ∧
      ∃ u : ℝ, 0 < u ∧ h u = sSup {y : ℝ | ∃ v : ℝ, 0 < v ∧ y = h v} := by
  let S : Set ℝ := {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = h u}
  set c := h 1 with hc_def
  have hc : 0 < c := hpos 1 one_pos
  have ha_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ), h u < c := h0.eventually (gt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ha_ev
  obtain ⟨δ, hδ, hδ_lt⟩ := ha_ev
  set a := min (δ / 2) (1 / 2)
  have ha_pos : 0 < a := lt_min (half_pos hδ) (by norm_num)
  have ha_le_one : a ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have ha_small : ∀ u, 0 < u → u < a → h u ≤ c := by
    intro u hu hua
    have hdist : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu]
      calc u < a := hua
        _ ≤ δ / 2 := min_le_left _ _
        _ < δ := half_lt_self hδ
    exact (hδ_lt hdist hu).le
  have hb_ev : ∀ᶠ u in atTop, h u < c := hinf.eventually (gt_mem_nhds hc)
  rw [eventually_atTop] at hb_ev
  obtain ⟨B, hB⟩ := hb_ev
  set b := max B 1
  have hb_ge_one : 1 ≤ b := le_max_right B 1
  have hab : a ≤ b := le_trans ha_le_one hb_ge_one
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le ha_pos hu.1
  have hne : (Icc a b).Nonempty := ⟨1, ha_le_one, hb_ge_one⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn hne (hcont.mono hsub)
  have hu₀_pos : 0 < u₀ := hsub hu₀_mem
  have hc_le : c ≤ h u₀ := hu₀_max ⟨ha_le_one, hb_ge_one⟩
  have hall : ∀ u, 0 < u → h u ≤ h u₀ := by
    intro u hu
    by_cases h1 : u < a
    · exact le_trans (ha_small u hu h1) hc_le
    · by_cases h2 : b < u
      · exact le_trans (hB u (le_trans (le_max_left B 1) h2.le)).le hc_le
      · exact hu₀_max ⟨not_lt.mp h1, not_lt.mp h2⟩
  have hbdd : BddAbove S := ⟨h u₀, by rintro _ ⟨u, hu, rfl⟩; exact hall u hu⟩
  have hS_ne : S.Nonempty := ⟨h u₀, u₀, hu₀_pos, rfl⟩
  have hsup_eq : sSup S = h u₀ :=
    le_antisymm (csSup_le hS_ne (by rintro _ ⟨u, hu, rfl⟩; exact hall u hu))
      (le_csSup hbdd ⟨u₀, hu₀_pos, rfl⟩)
  refine ⟨hbdd, ?_, ?_, u₀, hu₀_pos, hsup_eq.symm⟩
  · rw [hsup_eq]; exact hpos u₀ hu₀_pos
  · intro u hu; rw [hsup_eq]; exact hall u hu

theorem continuousOn_pow_div_exp_sub_one (n : ℕ) :
    ContinuousOn (fun u : ℝ => u ^ n / (Real.exp u - 1)) (Ioi (0 : ℝ)) := by
  refine ContinuousOn.div (continuous_pow n).continuousOn
    (Real.continuous_exp.sub continuous_const).continuousOn (fun u hu => ?_)
  exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu).ne'

theorem continuousOn_pow_mul_exp_div_sq (n : ℕ) :
    ContinuousOn (fun u : ℝ => u ^ n * Real.exp u / (Real.exp u - 1) ^ 2) (Ioi (0 : ℝ)) := by
  refine ContinuousOn.div ((continuous_pow n).mul Real.continuous_exp).continuousOn
    ((Real.continuous_exp.sub continuous_const).pow 2).continuousOn (fun u hu => ?_)
  exact pow_ne_zero 2 (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu).ne')

private lemma exp_sub_one_ge_half_exp {u : ℝ} (hu : 1 ≤ u) :
    Real.exp u / 2 ≤ Real.exp u - 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp u := by
    have := Real.add_one_le_exp u
    linarith
  linarith

private lemma properties_pow_div_exp_sub_one (n : ℕ) (hn : 2 ≤ n) :
    BddAbove {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ n / (Real.exp u - 1)} ∧
      0 < sSup {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ n / (Real.exp u - 1)} ∧
      (∀ u : ℝ, 0 < u →
        u ^ n / (Real.exp u - 1) ≤ sSup {y : ℝ | ∃ v : ℝ, 0 < v ∧ y = v ^ n / (Real.exp v - 1)}) ∧
      ∃ u : ℝ, 0 < u ∧
        u ^ n / (Real.exp u - 1) = sSup {y : ℝ | ∃ v : ℝ, 0 < v ∧ y = v ^ n / (Real.exp v - 1)} := by
  refine exists_max_of_continuousOn_tendsto_zero (continuousOn_pow_div_exp_sub_one n)
    (fun u hu => div_pos (pow_pos hu n) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))) ?_ ?_
  · have h_upper : Tendsto (fun u : ℝ => u ^ (n - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlim := ((continuous_pow (n - 1)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [zero_pow (by omega : n - 1 ≠ 0)] using hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (div_pos (pow_pos hu n) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))).le
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hexp : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
      calc u ^ n / (Real.exp u - 1)
          ≤ u ^ n / u := div_le_div_of_nonneg_left (pow_nonneg hu.le n) hu hexp
        _ = u ^ (n - 1) := by
          have : n = (n - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          exact mul_div_cancel_right₀ _ hu.ne'
  · have h_upper : Tendsto (fun u : ℝ => 2 * (u ^ n * Real.exp (-u))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact (div_pos (pow_pos hu n) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 < u := by linarith
      have hexp : Real.exp u / 2 ≤ Real.exp u - 1 := exp_sub_one_ge_half_exp hu
      calc u ^ n / (Real.exp u - 1)
          ≤ u ^ n / (Real.exp u / 2) :=
            div_le_div_of_nonneg_left (pow_nonneg hu0.le n) (half_pos (Real.exp_pos u)) hexp
        _ = 2 * (u ^ n * Real.exp (-u)) := by
          rw [Real.exp_neg]; ring

private lemma properties_pow_mul_exp_div_sq (n : ℕ) (hn : 3 ≤ n) :
    BddAbove {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ n * Real.exp u / (Real.exp u - 1) ^ 2} ∧
      0 < sSup {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ n * Real.exp u / (Real.exp u - 1) ^ 2} ∧
      (∀ u : ℝ, 0 < u →
        u ^ n * Real.exp u / (Real.exp u - 1) ^ 2 ≤
          sSup {y : ℝ | ∃ v : ℝ, 0 < v ∧ y = v ^ n * Real.exp v / (Real.exp v - 1) ^ 2}) ∧
      ∃ u : ℝ, 0 < u ∧
        u ^ n * Real.exp u / (Real.exp u - 1) ^ 2 =
          sSup {y : ℝ | ∃ v : ℝ, 0 < v ∧ y = v ^ n * Real.exp v / (Real.exp v - 1) ^ 2} := by
  refine exists_max_of_continuousOn_tendsto_zero (continuousOn_pow_mul_exp_div_sq n)
    (fun u hu => div_pos (mul_pos (pow_pos hu n) (Real.exp_pos u))
      (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) 2)) ?_ ?_
  · have h_upper : Tendsto (fun u : ℝ => u ^ (n - 2) * Real.exp u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun u : ℝ => u ^ (n - 2) * Real.exp u) :=
        (continuous_pow (n - 2)).mul Real.continuous_exp
      have hlim := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [zero_pow (by omega : n - 2 ≠ 0)] using hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (div_pos (mul_pos (pow_pos hu n) (Real.exp_pos u))
        (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) 2)).le
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : 0 < u := hu
      have hexp : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
      have hsq : u ^ 2 ≤ (Real.exp u - 1) ^ 2 := by nlinarith
      calc u ^ n * Real.exp u / (Real.exp u - 1) ^ 2
          ≤ u ^ n * Real.exp u / u ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hu'.le n) (Real.exp_pos u).le)
              (pow_pos hu' 2) hsq
        _ = u ^ (n - 2) * Real.exp u := by
          have : n = (n - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
          field_simp [hu'.ne']
  · have h_upper : Tendsto (fun u : ℝ => 4 * (u ^ n * Real.exp (-u))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact (div_pos (mul_pos (pow_pos hu n) (Real.exp_pos u))
        (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) 2)).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 < u := by linarith
      have hexp : Real.exp u / 2 ≤ Real.exp u - 1 := exp_sub_one_ge_half_exp hu
      have hsq : (Real.exp u / 2) ^ 2 ≤ (Real.exp u - 1) ^ 2 := by
        nlinarith [Real.exp_pos u]
      calc u ^ n * Real.exp u / (Real.exp u - 1) ^ 2
          ≤ u ^ n * Real.exp u / (Real.exp u / 2) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hu0.le n) (Real.exp_pos u).le)
              (pow_pos (half_pos (Real.exp_pos u)) 2) hsq
        _ = 4 * (u ^ n * Real.exp (-u)) := by
          have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
          rw [Real.exp_neg]
          field_simp [hexp_ne]
          norm_num

theorem bddAbove_pow_div_exp_sub_one (n : ℕ) (hn : 2 ≤ n) :
    BddAbove {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ n / (Real.exp u - 1)} :=
  (properties_pow_div_exp_sub_one n hn).1

theorem exists_attains_pow_div_exp_sub_one (n : ℕ) (hn : 2 ≤ n) :
    ∃ u : ℝ, 0 < u ∧
      u ^ n / (Real.exp u - 1) =
        sSup {y : ℝ | ∃ v : ℝ, 0 < v ∧ y = v ^ n / (Real.exp v - 1)} :=
  (properties_pow_div_exp_sub_one n hn).2.2.2

theorem bddAbove_pow_mul_exp_div_sq (n : ℕ) (hn : 3 ≤ n) :
    BddAbove {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u ^ n * Real.exp u / (Real.exp u - 1) ^ 2} :=
  (properties_pow_mul_exp_div_sq n hn).1

theorem M5Const_pos : 0 < M5Const :=
  (properties_pow_div_exp_sub_one 5 (by norm_num)).2.1

theorem M6Const_pos : 0 < M6Const :=
  (properties_pow_mul_exp_div_sq 6 (by norm_num)).2.1

theorem M4PrimeConst_pos : 0 < M4PrimeConst :=
  (properties_pow_mul_exp_div_sq 4 (by norm_num)).2.1

theorem M3Const_pos : 0 < M3Const :=
  (properties_pow_div_exp_sub_one 3 (by norm_num)).2.1

theorem pow_five_div_exp_sub_one_le_M5 {u : ℝ} (hu : 0 < u) :
    u ^ 5 / (Real.exp u - 1) ≤ M5Const :=
  (properties_pow_div_exp_sub_one 5 (by norm_num)).2.2.1 u hu

theorem pow_six_mul_exp_div_sq_le_M6 {u : ℝ} (hu : 0 < u) :
    u ^ 6 * Real.exp u / (Real.exp u - 1) ^ 2 ≤ M6Const :=
  (properties_pow_mul_exp_div_sq 6 (by norm_num)).2.2.1 u hu

theorem pow_four_mul_exp_div_sq_le_M4Prime {u : ℝ} (hu : 0 < u) :
    u ^ 4 * Real.exp u / (Real.exp u - 1) ^ 2 ≤ M4PrimeConst :=
  (properties_pow_mul_exp_div_sq 4 (by norm_num)).2.2.1 u hu

theorem pow_three_div_exp_sub_one_le_M3 {u : ℝ} (hu : 0 < u) :
    u ^ 3 / (Real.exp u - 1) ≤ M3Const :=
  (properties_pow_div_exp_sub_one 3 (by norm_num)).2.2.1 u hu

theorem exists_attains_M5 : ∃ u : ℝ, 0 < u ∧ u ^ 5 / (Real.exp u - 1) = M5Const :=
  (properties_pow_div_exp_sub_one 5 (by norm_num)).2.2.2

theorem exists_attains_M6 :
    ∃ u : ℝ, 0 < u ∧ u ^ 6 * Real.exp u / (Real.exp u - 1) ^ 2 = M6Const :=
  (properties_pow_mul_exp_div_sq 6 (by norm_num)).2.2.2

theorem exists_attains_M4Prime :
    ∃ u : ℝ, 0 < u ∧ u ^ 4 * Real.exp u / (Real.exp u - 1) ^ 2 = M4PrimeConst :=
  (properties_pow_mul_exp_div_sq 4 (by norm_num)).2.2.2

theorem exists_attains_M3 : ∃ u : ℝ, 0 < u ∧ u ^ 3 / (Real.exp u - 1) = M3Const :=
  (properties_pow_div_exp_sub_one 3 (by norm_num)).2.2.2

/-! ### Section 3: Planck Weights and Modal Energy -/

theorem planckWeight_pos {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) : 0 < planckWeight ξ x := by
  unfold planckWeight
  exact div_pos hx (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hx hξ)))

theorem planckWeight_le_xi {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) : planckWeight ξ x ≤ ξ := by
  unfold planckWeight
  have hu : 0 < x / ξ := div_pos hx hξ
  have hexp : x / ξ ≤ Real.exp (x / ξ) - 1 := by linarith [Real.add_one_le_exp (x / ξ)]
  calc x / (Real.exp (x / ξ) - 1)
      ≤ x / (x / ξ) := div_le_div_of_nonneg_left hx.le hu hexp
    _ = ξ := by field_simp [hx.ne', hξ.ne']

theorem planckWeight_le_two_mul_exp {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    planckWeight ξ x ≤ 2 * ξ * Real.exp (-x / (2 * ξ)) := by
  unfold planckWeight
  set u := x / ξ
  have hu : 0 < u := div_pos hx hξ
  have hhalf : u / 2 ≤ Real.exp (u / 2) - 1 := by linarith [Real.add_one_le_exp (u / 2)]
  have hfac : Real.exp u - 1 = (Real.exp (u / 2) + 1) * (Real.exp (u / 2) - 1) := by
    have : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have hlb : (u / 2) * Real.exp (u / 2) ≤ Real.exp u - 1 := by
    rw [hfac]
    have h1 : Real.exp (u / 2) ≤ Real.exp (u / 2) + 1 := by linarith
    have h2 : 0 < Real.exp (u / 2) := Real.exp_pos _
    nlinarith
  have hden_pos : 0 < (u / 2) * Real.exp (u / 2) := mul_pos (half_pos hu) (Real.exp_pos _)
  calc x / (Real.exp u - 1)
      ≤ x / ((u / 2) * Real.exp (u / 2)) := div_le_div_of_nonneg_left hx.le hden_pos hlb
    _ = 2 * ξ * Real.exp (-x / (2 * ξ)) := by
      have hneg : -x / (2 * ξ) = -(u / 2) := by simp only [u]; ring
      rw [hneg, Real.exp_neg]
      simp only [u]
      have hxne : x ≠ 0 := hx.ne'
      have hξne : ξ ≠ 0 := hξ.ne'
      have hene : Real.exp (x / ξ / 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hxne, hξne, hene]

theorem planckWeight_continuousOn {ξ : ℝ} (hξ : 0 < ξ) :
    ContinuousOn (planckWeight ξ) (Ioi (0 : ℝ)) := by
  unfold planckWeight
  refine ContinuousOn.div continuousOn_id
    ((Real.continuous_exp.comp (continuous_id.div_const ξ)).sub continuous_const).continuousOn
    (fun x hx => sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (div_pos hx hξ)).ne')

theorem planckWeight_strictAntiOn {ξ : ℝ} (hξ : 0 < ξ) :
    StrictAntiOn (planckWeight ξ) (Ioi (0 : ℝ)) := by
  have hderiv_unit : StrictAntiOn (fun u : ℝ => u / (Real.exp u - 1)) (Ioi (0 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
      (by simpa [pow_one] using continuousOn_pow_div_exp_sub_one 1) ?_
    intro u hu
    rw [interior_Ioi] at hu
    have hu_pos : 0 < u := hu
    have hsub_ne : Real.exp u - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu_pos).ne'
    have hd : HasDerivAt (fun t : ℝ => t / (Real.exp t - 1))
        ((1 * (Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2) u :=
      (hasDerivAt_id' u).div ((Real.hasDerivAt_exp u).sub_const 1) hsub_ne
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos)) 2)
    have hlt : 1 - u < Real.exp (-u) := by
      have := Real.add_one_lt_exp (neg_ne_zero.mpr hu_pos.ne')
      linarith
    have hmul : (1 - u) * Real.exp u < 1 := by
      calc (1 - u) * Real.exp u
          < Real.exp (-u) * Real.exp u := mul_lt_mul_of_pos_right hlt (Real.exp_pos u)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  intro x hx y hy hxy
  have h1 : planckWeight ξ x = ξ * ((x / ξ) / (Real.exp (x / ξ) - 1)) := by
    unfold planckWeight; field_simp [hξ.ne']
  have h2 : planckWeight ξ y = ξ * ((y / ξ) / (Real.exp (y / ξ) - 1)) := by
    unfold planckWeight; field_simp [hξ.ne']
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left
    (hderiv_unit (div_pos hx hξ) (div_pos hy hξ) (div_lt_div_of_pos_right hxy hξ)) hξ

theorem planckWeight_integrableOn {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (planckWeight ξ) (Ioi (0 : ℝ)) := by
  have ha : -(1 / (2 * ξ)) < 0 := neg_lt_zero.mpr (by positivity)
  have hdom : IntegrableOn (fun x : ℝ => 2 * ξ * Real.exp (-(1 / (2 * ξ)) * x)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul (2 * ξ)
  refine hdom.mono' ((planckWeight_continuousOn hξ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (planckWeight_pos hξ hx).le]
  have h := planckWeight_le_two_mul_exp hξ hx
  have heq : -x / (2 * ξ) = -(1 / (2 * ξ)) * x := by ring
  rwa [heq] at h

theorem planckWeight_tail_bound {ξ : ℝ} (hξ : 0 < ξ) (x0 : ℝ) (hx0 : 0 < x0) :
    IntegrableOn (planckWeight ξ) (Ioi x0) ∧
      (∫ x in Ioi x0, planckWeight ξ x) ≤ 4 * ξ ^ 2 * Real.exp (-x0 / (2 * ξ)) := by
  have hsub : Ioi x0 ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hx0.le
  have hint : IntegrableOn (planckWeight ξ) (Ioi x0) :=
    (planckWeight_integrableOn hξ).mono_set hsub
  refine ⟨hint, ?_⟩
  have ha : -(1 / (2 * ξ)) < 0 := neg_lt_zero.mpr (by positivity)
  have hdom : IntegrableOn (fun x : ℝ => 2 * ξ * Real.exp (-(1 / (2 * ξ)) * x)) (Ioi x0) :=
    (integrableOn_exp_mul_Ioi ha x0).const_mul (2 * ξ)
  have hle : (∫ x in Ioi x0, planckWeight ξ x) ≤
      ∫ x in Ioi x0, 2 * ξ * Real.exp (-(1 / (2 * ξ)) * x) := by
    refine setIntegral_mono_on hint hdom measurableSet_Ioi (fun x hx => ?_)
    have h := planckWeight_le_two_mul_exp hξ (hsub hx)
    have heq : -x / (2 * ξ) = -(1 / (2 * ξ)) * x := by ring
    rwa [heq] at h
  refine le_trans hle ?_
  rw [integral_const_mul, integral_exp_mul_Ioi ha x0]
  have heq : -(1 / (2 * ξ)) * x0 = -x0 / (2 * ξ) := by ring
  rw [heq]
  have hξne : ξ ≠ 0 := hξ.ne'
  refine le_of_eq ?_
  field_simp [hξne]
  ring

theorem planckConductanceWeight_pos {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    0 < planckConductanceWeight ξ x := by
  unfold planckConductanceWeight
  have hu : 0 < x / ξ := div_pos hx hξ
  exact div_pos (mul_pos (pow_pos hu 2) (Real.exp_pos _))
    (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) 2)

theorem planckConductanceWeight_le_one {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    planckConductanceWeight ξ x ≤ 1 := by
  unfold planckConductanceWeight
  set u := x / ξ
  have hu : 0 < u := div_pos hx hξ
  have hsub_pos : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  rw [div_le_one (pow_pos hsub_pos 2)]
  -- Show u ≤ exp(u/2) - exp(-u/2) via derivative of φ(t) = exp(t/2) - exp(-t/2) - t
  have hsinh : u ≤ Real.exp (u / 2) - Real.exp (-(u / 2)) := by
    let φ : ℝ → ℝ := fun t => Real.exp (t / 2) - Real.exp (-(t / 2)) - t
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (Real.exp (t / 2) * (1 / 2) - Real.exp (-(t / 2)) * (-(1 / 2)) - 1) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).div_const 2).exp
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(s / 2)))
          (Real.exp (-(t / 2)) * (-(1 / 2))) t := by
        simpa [div_eq_mul_inv] using (((hasDerivAt_id' t).div_const 2).neg).exp
      exact (h1.sub h2).sub (hasDerivAt_id' t)
    have hφ_mono : MonotoneOn φ (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
          (Real.continuous_exp.comp ((continuous_id.div_const 2).neg))).sub continuous_id
          |>.continuousOn
      · intro t _
        exact (hφ_deriv t).differentiableAt.differentiableWithinAt
      · intro t _
        rw [(hφ_deriv t).deriv]
        have hsq : 0 ≤ (Real.exp (t / 4) - Real.exp (-(t / 4))) ^ 2 := sq_nonneg _
        have hsum : 2 ≤ Real.exp (t / 2) + Real.exp (-(t / 2)) := by
          have ha : Real.exp (t / 4) ^ 2 = Real.exp (t / 2) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have hb : Real.exp (-(t / 4)) ^ 2 = Real.exp (-(t / 2)) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have hab : Real.exp (t / 4) * Real.exp (-(t / 4)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          nlinarith
        linarith
    have h0 : φ 0 ≤ φ u := hφ_mono (le_refl 0) hu.le hu.le
    simp only [φ, zero_div, neg_zero, Real.exp_zero, sub_self] at h0
    linarith
  have hsq : u ^ 2 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := by nlinarith
  have heq : (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 * Real.exp u = (Real.exp u - 1) ^ 2 := by
    have h1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 * Real.exp u
        = ((Real.exp (u / 2) - Real.exp (-(u / 2))) * Real.exp (u / 2)) ^ 2 := by
          rw [mul_pow, ← h1]; ring
      _ = (Real.exp u - 1) ^ 2 := by rw [sub_mul, h1, h2]
  calc u ^ 2 * Real.exp u
      ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 * Real.exp u :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos u).le
    _ = (Real.exp u - 1) ^ 2 := heq

theorem planckConductanceWeight_le_nine_mul_exp {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    planckConductanceWeight ξ x ≤ 9 * Real.exp (-x / (3 * ξ)) := by
  unfold planckConductanceWeight
  set u := x / ξ
  have hu : 0 < u := div_pos hx hξ
  have hthird : u / 3 ≤ Real.exp (u / 3) - 1 := by linarith [Real.add_one_le_exp (u / 3)]
  have hfac : Real.exp u - 1 =
      (Real.exp (u / 3) - 1) * (Real.exp (2 * u / 3) + Real.exp (u / 3) + 1) := by
    have h1 : Real.exp (u / 3) * Real.exp (2 * u / 3) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (u / 3) * Real.exp (u / 3) = Real.exp (2 * u / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  have hlb : (u / 3) * Real.exp (2 * u / 3) ≤ Real.exp u - 1 := by
    rw [hfac]
    have h1 : Real.exp (2 * u / 3) ≤ Real.exp (2 * u / 3) + Real.exp (u / 3) + 1 := by
      linarith [Real.exp_pos (u / 3)]
    nlinarith [Real.exp_pos (2 * u / 3)]
  have hlb_pos : 0 < (u / 3) * Real.exp (2 * u / 3) := mul_pos (by linarith) (Real.exp_pos _)
  have hsq : ((u / 3) * Real.exp (2 * u / 3)) ^ 2 ≤ (Real.exp u - 1) ^ 2 := by nlinarith
  calc u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2
      ≤ u ^ 2 * Real.exp u / ((u / 3) * Real.exp (2 * u / 3)) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg u) (Real.exp_pos u).le)
          (pow_pos hlb_pos 2) hsq
    _ = 9 * Real.exp (-x / (3 * ξ)) := by
      have hexp4 : Real.exp (2 * u / 3) ^ 2 = Real.exp (4 * u / 3) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hexp_ratio : Real.exp u / Real.exp (4 * u / 3) = Real.exp (-x / (3 * ξ)) := by
        rw [← Real.exp_sub]; congr 1; simp only [u]; ring
      rw [mul_pow, hexp4]
      have hu_ne : u ≠ 0 := hu.ne'
      have he_ne : Real.exp (4 * u / 3) ≠ 0 := (Real.exp_pos _).ne'
      rw [← hexp_ratio]
      field_simp [hu_ne, he_ne]
      norm_num

theorem planckConductanceWeight_continuousOn {ξ : ℝ} (hξ : 0 < ξ) :
    ContinuousOn (planckConductanceWeight ξ) (Ioi (0 : ℝ)) := by
  unfold planckConductanceWeight
  refine ContinuousOn.div
    (((continuous_id.div_const ξ).pow 2).mul
      (Real.continuous_exp.comp (continuous_id.div_const ξ))).continuousOn
    (((Real.continuous_exp.comp (continuous_id.div_const ξ)).sub continuous_const).pow 2).continuousOn
    (fun x hx => pow_ne_zero 2 (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (div_pos hx hξ)).ne'))

theorem planckConductanceWeight_integrableOn {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (planckConductanceWeight ξ) (Ioi (0 : ℝ)) := by
  have ha : -(1 / (3 * ξ)) < 0 := neg_lt_zero.mpr (by positivity)
  have hdom : IntegrableOn (fun x : ℝ => 9 * Real.exp (-(1 / (3 * ξ)) * x)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul 9
  refine hdom.mono' ((planckConductanceWeight_continuousOn hξ).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (planckConductanceWeight_pos hξ hx).le]
  have h := planckConductanceWeight_le_nine_mul_exp hξ hx
  have heq : -x / (3 * ξ) = -(1 / (3 * ξ)) * x := by ring
  rwa [heq] at h

theorem planckConductanceWeight_tail_bound {ξ : ℝ} (hξ : 0 < ξ) (x0 : ℝ) (hx0 : 0 < x0) :
    IntegrableOn (planckConductanceWeight ξ) (Ioi x0) ∧
      (∫ x in Ioi x0, planckConductanceWeight ξ x) ≤ 27 * ξ * Real.exp (-x0 / (3 * ξ)) := by
  have hsub : Ioi x0 ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hx0.le
  have hint : IntegrableOn (planckConductanceWeight ξ) (Ioi x0) :=
    (planckConductanceWeight_integrableOn hξ).mono_set hsub
  refine ⟨hint, ?_⟩
  have ha : -(1 / (3 * ξ)) < 0 := neg_lt_zero.mpr (by positivity)
  have hdom : IntegrableOn (fun x : ℝ => 9 * Real.exp (-(1 / (3 * ξ)) * x)) (Ioi x0) :=
    (integrableOn_exp_mul_Ioi ha x0).const_mul 9
  have hle : (∫ x in Ioi x0, planckConductanceWeight ξ x) ≤
      ∫ x in Ioi x0, 9 * Real.exp (-(1 / (3 * ξ)) * x) := by
    refine setIntegral_mono_on hint hdom measurableSet_Ioi (fun x hx => ?_)
    have h := planckConductanceWeight_le_nine_mul_exp hξ (hsub hx)
    have heq : -x / (3 * ξ) = -(1 / (3 * ξ)) * x := by ring
    rwa [heq] at h
  refine le_trans hle ?_
  rw [integral_const_mul, integral_exp_mul_Ioi ha x0]
  have heq : -(1 / (3 * ξ)) * x0 = -x0 / (3 * ξ) := by ring
  rw [heq]
  have hξne : ξ ≠ 0 := hξ.ne'
  refine le_of_eq ?_
  field_simp [hξne]
  ring

theorem modalEnergy_hasDerivAt_T {hbar kB T ω : ℝ}
    (hhbar : 0 < hbar) (hkB : 0 < kB) (hT : 0 < T) (hω : 0 < ω) :
    HasDerivAt (fun t : ℝ => modalEnergy hbar kB t ω)
      (kB * planckConductanceWeight (kB * T / hbar) ω) T := by
  have hev : (fun t : ℝ => modalEnergy hbar kB t ω) =ᶠ[𝓝 T]
      (fun t : ℝ => hbar * ω / (Real.exp (hbar * ω / (kB * t)) - 1)) := by
    filter_upwards [lt_mem_nhds hT] with t ht
    simp [modalEnergy, not_le.mpr ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hu_pos : 0 < hbar * ω / (kB * T) := div_pos (mul_pos hhbar hω) (mul_pos hkB hT)
  have hsub_ne : Real.exp (hbar * ω / (kB * T)) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu_pos).ne'
  have harg : HasDerivAt (fun t : ℝ => hbar * ω / (kB * t))
      (-(hbar * ω / (kB * T ^ 2))) T := by
    have h1 : (fun t : ℝ => hbar * ω / (kB * t)) = (fun t : ℝ => (hbar * ω / kB) * t⁻¹) := by
      ext t; ring
    rw [h1]
    have hinv := (hasDerivAt_inv hT.ne').const_mul (hbar * ω / kB)
    convert hinv using 1
    ring
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (hbar * ω / (kB * t)) - 1)
      (Real.exp (hbar * ω / (kB * T)) * (-(hbar * ω / (kB * T ^ 2)))) T := by
    simpa using ((Real.hasDerivAt_exp _).comp T harg).sub_const 1
  have hquot := (hasDerivAt_const T (hbar * ω)).div hexp hsub_ne
  convert hquot using 1
  unfold planckConductanceWeight
  have hrat : ω / (kB * T / hbar) = hbar * ω / (kB * T) := by
    field_simp [hhbar.ne', hkB.ne', hT.ne']
  rw [hrat]
  field_simp [hkB.ne', hT.ne', hsub_ne]
  ring

theorem modalEnergy_hasDerivAt_T_thermalSize {R hbar kB c T ω : ℝ}
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT : 0 < T) (hω : 0 < ω) :
    HasDerivAt (fun t : ℝ => modalEnergy hbar kB t ω)
      (kB * planckConductanceWeight (thermalSize R kB T hbar c) (ω * R / c)) T := by
  have h := modalEnergy_hasDerivAt_T hhbar hkB hT hω
  convert h using 2
  unfold planckConductanceWeight thermalSize
  have hrat : ω * R / c / (R * kB * T / (hbar * c)) = ω / (kB * T / hbar) := by
    field_simp [hR.ne', hhbar.ne', hkB.ne', hc.ne', hT.ne']
  rw [hrat]

theorem modalEnergy_strictMono_T {hbar kB ω : ℝ}
    (hhbar : 0 < hbar) (hkB : 0 < kB) (hω : 0 < ω) :
    StrictMonoOn (fun T : ℝ => modalEnergy hbar kB T ω) (Ioi (0 : ℝ)) := by
  intro T2 hT2 T1 hT1 hlt
  have hT2' : 0 < T2 := hT2
  have hT1' : 0 < T1 := hT1
  simp only [modalEnergy, not_le.mpr hT2', not_le.mpr hT1', ↓reduceIte]
  have harg : hbar * ω / (kB * T1) < hbar * ω / (kB * T2) :=
    div_lt_div_of_pos_left (mul_pos hhbar hω) (mul_pos hkB hT2')
      (mul_lt_mul_of_pos_left hlt hkB)
  have hden : Real.exp (hbar * ω / (kB * T1)) - 1 < Real.exp (hbar * ω / (kB * T2)) - 1 :=
    sub_lt_sub_right (Real.exp_lt_exp.mpr harg) 1
  have hden_pos : 0 < Real.exp (hbar * ω / (kB * T1)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hhbar hω) (mul_pos hkB hT1')))
  exact div_lt_div_of_pos_left (mul_pos hhbar hω) hden_pos hden

theorem modalEnergy_lt_of_lt {hbar kB T1 T2 ω : ℝ}
    (hhbar : 0 < hbar) (hkB : 0 < kB) (hω : 0 < ω) (hT2 : 0 < T2) (hT : T2 < T1) :
    modalEnergy hbar kB T2 ω < modalEnergy hbar kB T1 ω :=
  modalEnergy_strictMono_T hhbar hkB hω hT2 (lt_trans hT2 hT) hT

/-! ### Section 4: Vacuum TE Admittance -/

private lemma doubleFactorial_pos (m : ℕ) : 0 < Nat.doubleFactorial m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [Nat.doubleFactorial]
    | 1 => simp [Nat.doubleFactorial]
    | k + 2 =>
      rw [Nat.doubleFactorial_add_two]
      exact Nat.mul_pos (Nat.succ_pos _) (ih k (by omega))

private lemma le_doubleFactorial (m : ℕ) : m ≤ Nat.doubleFactorial m := by
  match m with
  | 0 => simp [Nat.doubleFactorial]
  | 1 => simp [Nat.doubleFactorial]
  | k + 2 =>
    rw [Nat.doubleFactorial_add_two]
    exact Nat.le_mul_of_pos_right (k + 2) (doubleFactorial_pos k)

private def vacDenomCoeff (ℓ k : ℕ) : ℝ :=
  (((2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1)) : ℕ) : ℝ)

private lemma vacDenomCoeff_pos (ℓ k : ℕ) : 0 < vacDenomCoeff ℓ k := by
  unfold vacDenomCoeff
  have h1 : 0 < 2 ^ k := by positivity
  have h2 : 0 < Nat.factorial k := Nat.factorial_pos k
  have h3 : 0 < Nat.doubleFactorial (2 * (ℓ + k) + 1) := doubleFactorial_pos _
  exact_mod_cast Nat.mul_pos (Nat.mul_pos h1 h2) h3

private lemma vacDenomTerm_le_pow_div_factorial (ℓ k : ℕ) (s : ℝ) :
    s ^ (2 * k) / vacDenomCoeff ℓ k ≤ (s ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  rw [← pow_mul]
  have hnum : 0 ≤ s ^ (2 * k) := by rw [pow_mul]; positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  refine div_le_div_of_nonneg_left hnum hfac_pos ?_
  unfold vacDenomCoeff
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have h3 : 1 ≤ Nat.doubleFactorial (2 * (ℓ + k) + 1) := doubleFactorial_pos _
  have hnat : Nat.factorial k ≤ 2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1) := by
    calc Nat.factorial k = 1 * Nat.factorial k * 1 := by ring
      _ ≤ 2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1) := by gcongr
  exact_mod_cast hnat

private lemma vacNumTerm_le_pow_div_factorial (ℓ k : ℕ) (s : ℝ) :
    ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) / vacDenomCoeff ℓ k ≤
      (s ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  rw [← pow_mul]
  have hnum : 0 ≤ s ^ (2 * k) := by rw [pow_mul]; positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hden_pos : 0 < vacDenomCoeff ℓ k := vacDenomCoeff_pos ℓ k
  rw [div_le_div_iff₀ hden_pos hfac_pos]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have h2 : ℓ + 2 * k + 1 ≤ Nat.doubleFactorial (2 * (ℓ + k) + 1) :=
    le_trans (by omega) (le_doubleFactorial (2 * (ℓ + k) + 1))
  have hnat : (ℓ + 2 * k + 1) * Nat.factorial k ≤
      2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1) := by
    calc (ℓ + 2 * k + 1) * Nat.factorial k
        = 1 * Nat.factorial k * (ℓ + 2 * k + 1) := by ring
      _ ≤ 2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1) := by gcongr
  have hreal : ((ℓ + 2 * k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) ≤ vacDenomCoeff ℓ k := by
    unfold vacDenomCoeff
    exact_mod_cast hnat
  calc ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) * (Nat.factorial k : ℝ)
      = s ^ (2 * k) * (((ℓ + 2 * k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) := by ring
    _ ≤ s ^ (2 * k) * vacDenomCoeff ℓ k := mul_le_mul_of_nonneg_left hreal hnum

private lemma summable_vacDenomSeries (ℓ : ℕ) (s : ℝ) :
    Summable (fun k : ℕ => s ^ (2 * k) / vacDenomCoeff ℓ k) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => vacDenomTerm_le_pow_div_factorial ℓ k s)
    (Real.summable_pow_div_factorial (s ^ 2))
  exact div_nonneg (by rw [pow_mul]; positivity) (vacDenomCoeff_pos ℓ k).le

private lemma summable_vacNumSeries (ℓ : ℕ) (s : ℝ) :
    Summable (fun k : ℕ => ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) / vacDenomCoeff ℓ k) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => vacNumTerm_le_pow_div_factorial ℓ k s)
    (Real.summable_pow_div_factorial (s ^ 2))
  exact div_nonneg (mul_nonneg (by positivity) (by rw [pow_mul]; positivity))
    (vacDenomCoeff_pos ℓ k).le

private lemma vacDenomSeries_pos (ℓ : ℕ) (s : ℝ) :
    0 < ∑' k : ℕ, s ^ (2 * k) / vacDenomCoeff ℓ k := by
  refine Summable.tsum_pos (summable_vacDenomSeries ℓ s) (fun k => ?_) 0 ?_
  · exact div_nonneg (by rw [pow_mul]; positivity) (vacDenomCoeff_pos ℓ k).le
  · simpa using div_pos one_pos (vacDenomCoeff_pos ℓ 0)

theorem vacuumTEAdmittance_ge (ℓ : ℕ) (s : ℝ) (hs : 0 < s) :
    ((ℓ + 1 : ℕ) : ℝ) / s ≤ vacuumTEAdmittance ℓ s := by
  unfold vacuumTEAdmittance
  change ((ℓ + 1 : ℕ) : ℝ) / s ≤
    (∑' k : ℕ, ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) / vacDenomCoeff ℓ k) /
      (s * ∑' k : ℕ, s ^ (2 * k) / vacDenomCoeff ℓ k)
  have hden_pos : 0 < ∑' k : ℕ, s ^ (2 * k) / vacDenomCoeff ℓ k := vacDenomSeries_pos ℓ s
  have hsum_le : ((ℓ + 1 : ℕ) : ℝ) * (∑' k : ℕ, s ^ (2 * k) / vacDenomCoeff ℓ k) ≤
      ∑' k : ℕ, ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) / vacDenomCoeff ℓ k := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_)
      ((summable_vacDenomSeries ℓ s).mul_left _) (summable_vacNumSeries ℓ s)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (vacDenomCoeff_pos ℓ k).le
    have hcoeff : ((ℓ + 1 : ℕ) : ℝ) ≤ ((ℓ + 2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ℓ + 1 ≤ ℓ + 2 * k + 1)
    exact mul_le_mul_of_nonneg_right hcoeff (by rw [pow_mul]; positivity)
  rw [div_le_div_iff₀ hs (mul_pos hs hden_pos)]
  calc ((ℓ + 1 : ℕ) : ℝ) * (s * ∑' k : ℕ, s ^ (2 * k) / vacDenomCoeff ℓ k)
      = s * (((ℓ + 1 : ℕ) : ℝ) * ∑' k : ℕ, s ^ (2 * k) / vacDenomCoeff ℓ k) := by ring
    _ ≤ s * ∑' k : ℕ, ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) / vacDenomCoeff ℓ k :=
      mul_le_mul_of_nonneg_left hsum_le hs.le
    _ = (∑' k : ℕ, ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) / vacDenomCoeff ℓ k) * s := by ring

theorem vacuumTEAdmittance_pos (ℓ : ℕ) (s : ℝ) (hs : 0 < s) :
    0 < vacuumTEAdmittance ℓ s := by
  have h1 : 0 < ((ℓ + 1 : ℕ) : ℝ) / s := div_pos (by positivity) hs
  exact lt_of_lt_of_le h1 (vacuumTEAdmittance_ge ℓ s hs)

theorem vacuumTEAdmittance_low_freq (ℓ : ℕ) :
    Tendsto (fun s : ℝ => s * vacuumTEAdmittance ℓ s) (𝓝[>] (0 : ℝ)) (𝓝 ((ℓ + 1 : ℕ) : ℝ)) := by
  let num : ℝ → ℝ := fun s =>
    ∑' k : ℕ, ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) / vacDenomCoeff ℓ k
  let den : ℝ → ℝ := fun s => ∑' k : ℕ, s ^ (2 * k) / vacDenomCoeff ℓ k
  have hnum_cont : ContinuousOn num (Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun k : ℕ => (1 : ℝ) / (Nat.factorial k : ℝ))
      (fun k => (((continuous_pow (2 * k)).const_mul _).div_const _).continuousOn)
      (by simpa using Real.summable_pow_div_factorial (1 : ℝ)) (fun k s hs => ?_)
    have hnn : 0 ≤ ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) / vacDenomCoeff ℓ k :=
      div_nonneg (mul_nonneg (by positivity) (by rw [pow_mul]; positivity))
        (vacDenomCoeff_pos ℓ k).le
    rw [Real.norm_of_nonneg hnn]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    calc ((ℓ + 2 * k + 1 : ℕ) : ℝ) * s ^ (2 * k) / vacDenomCoeff ℓ k
        ≤ (s ^ 2) ^ k / (Nat.factorial k : ℝ) := vacNumTerm_le_pow_div_factorial ℓ k s
      _ ≤ 1 ^ k / (Nat.factorial k : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg s) hs2 k) (by positivity)
      _ = 1 / (Nat.factorial k : ℝ) := by rw [one_pow]
  have hden_cont : ContinuousOn den (Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun k : ℕ => (1 : ℝ) / (Nat.factorial k : ℝ))
      (fun k => ((continuous_pow (2 * k)).div_const _).continuousOn)
      (by simpa using Real.summable_pow_div_factorial (1 : ℝ)) (fun k s hs => ?_)
    have hnn : 0 ≤ s ^ (2 * k) / vacDenomCoeff ℓ k :=
      div_nonneg (by rw [pow_mul]; positivity) (vacDenomCoeff_pos ℓ k).le
    rw [Real.norm_of_nonneg hnn]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    calc s ^ (2 * k) / vacDenomCoeff ℓ k
        ≤ (s ^ 2) ^ k / (Nat.factorial k : ℝ) := vacDenomTerm_le_pow_div_factorial ℓ k s
      _ ≤ 1 ^ k / (Nat.factorial k : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg s) hs2 k) (by positivity)
      _ = 1 / (Nat.factorial k : ℝ) := by rw [one_pow]
  have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hnum_at0 : ContinuousAt num 0 := hnum_cont.continuousAt hmem
  have hden_at0 : ContinuousAt den 0 := hden_cont.continuousAt hmem
  have hden0 : den 0 = 1 / vacDenomCoeff ℓ 0 := by
    simp only [den]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      have : 2 * k ≠ 0 := by omega
      simp [zero_pow this]
  have hnum0 : num 0 = ((ℓ + 1 : ℕ) : ℝ) / vacDenomCoeff ℓ 0 := by
    simp only [num]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      have : 2 * k ≠ 0 := by omega
      simp [zero_pow this]
  have hden0_ne : den 0 ≠ 0 := by
    rw [hden0]
    exact (div_pos one_pos (vacDenomCoeff_pos ℓ 0)).ne'
  have hratio : Tendsto (fun s : ℝ => num s / den s) (𝓝[>] (0 : ℝ)) (𝓝 (num 0 / den 0)) :=
    (hnum_at0.tendsto.div hden_at0.tendsto hden0_ne).mono_left nhdsWithin_le_nhds
  have hval : num 0 / den 0 = ((ℓ + 1 : ℕ) : ℝ) := by
    rw [hnum0, hden0]
    have hc_ne : vacDenomCoeff ℓ 0 ≠ 0 := (vacDenomCoeff_pos ℓ 0).ne'
    field_simp [hc_ne]
  rw [hval] at hratio
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_ne : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
  unfold vacuumTEAdmittance
  change num s / den s = s * (num s / (s * den s))
  field_simp [hs_ne]

end FiniteStefanBoltzmann
