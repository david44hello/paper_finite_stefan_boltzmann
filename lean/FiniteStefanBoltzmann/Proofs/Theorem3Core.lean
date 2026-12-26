-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FiniteStefanBoltzmann.Defs
public import FiniteStefanBoltzmann.Proofs.Lemma1Hankel
public import FiniteStefanBoltzmann.Proofs.PlanckIntegrals
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Theorem 3 Core (Unconditional): Convex Optimization, FDT Ceiling, Continuity/Positivity,
Exponential Convergence, Exact `M_5` Characterization, and Small-`ξ` `R^3 T^5` Law

Proves `theorem_3_unconditional_proof` (matching `theorem_3_unconditional` in `Statements.lean`),
plus reusable public theorems `channelOptWeight_opt`, `thm3_split_bound`, and
`thm3_part_ii_bddAbove` (used by `Theorem3Airy` and `Theorem5`).
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology
open Filter MeasureTheory Set

/-! ### 0. Internal Instantiation of Lemma 1 + Planck Inputs -/

lemma hankelSq_one_eq {x : ℝ} (hx : 0 < x) :
    hankelSq 1 x = x ^ (-(4 : ℤ)) + x ^ (-(2 : ℤ)) := by
  have hray := x_sq_mul_hankelSq_eq_rayleighSum 1 hx
  have hsum : rayleighSum 1 x = 1 + x ^ (-(2 : ℤ)) := by
    unfold rayleighSum
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Nat.factorial]
    norm_num
  rw [hsum] at hray
  have hx2 : x ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hx)
  have hxne : x ≠ 0 := ne_of_gt hx
  have hdiv : hankelSq 1 x = (1 + x ^ (-(2 : ℤ))) / x ^ 2 := by
    rw [eq_div_iff hx2, mul_comm]
    exact hray
  rw [hdiv]
  rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  field_simp [hxne]
  ring

lemma hankelSq_pos_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) :
    0 < hankelSq ℓ x :=
  (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx

lemma hankelSq_strictAntiOn {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    StrictAntiOn (hankelSq ℓ) (Ioi (0 : ℝ)) :=
  (lemma_1_hankel_properties_proof ℓ hℓ).2.2.2.1

lemma hankelSq_ge_inv_sq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) :
    x ^ (-(2 : ℤ)) ≤ hankelSq ℓ x := by
  have hge1 := (lemma_1_hankel_properties_proof ℓ hℓ).2.1 x hx
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hinv : x ^ (-(2 : ℤ)) = (x ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  rw [hinv, inv_le_iff_one_le_mul₀ hx2]
  linarith

/-! ### 1. Elementary Helpers for `hankelSq`, `planckWeight`, and Feasibility -/

lemma measurable_reverseBesselPoly (ℓ : ℕ) : Measurable (reverseBesselPoly ℓ) := by
  unfold reverseBesselPoly
  refine Finset.measurable_sum _ fun k _ => ?_
  exact measurable_const.mul (measurable_id.pow_const k)

lemma measurable_hankelSq (ℓ : ℕ) : Measurable (hankelSq ℓ) := by
  unfold hankelSq sphericalHankel1
  have h1 : Measurable (fun x : ℝ => (x : ℂ)) := Complex.continuous_ofReal.measurable
  have h2 : Measurable (fun x : ℝ =>
      (-Complex.I) ^ (ℓ + 1) * Complex.exp (Complex.I * (x : ℂ)) *
        reverseBesselPoly ℓ (Complex.I / (x : ℂ)) / (x : ℂ)) := by
    refine (((measurable_const.mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul h1))).mul
      ((measurable_reverseBesselPoly ℓ).comp (measurable_const.div h1))).div h1)
  exact (h2.norm).pow_const 2

lemma measurable_planckWeight (ξ : ℝ) : Measurable (planckWeight ξ) := by
  unfold planckWeight
  exact measurable_id.div
    ((Real.continuous_exp.measurable.comp (measurable_id.div_const ξ)).sub measurable_const)

lemma planckWeight_nonneg {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) : 0 ≤ planckWeight ξ x :=
  le_of_lt (planckWeight_pos hξ hx)

lemma exp_sub_one_ge_half_mul_exp_half {u : ℝ} (hu : 0 < u) :
    (u / 2) * Real.exp (u / 2) ≤ Real.exp u - 1 := by
  set t := u / 2
  have ht : 0 < t := half_pos hu
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : t ≤ Real.exp t - Real.exp (-t) := by linarith
  have h4 : t * Real.exp t ≤ (Real.exp t - Real.exp (-t)) * Real.exp t :=
    mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.exp_pos t))
  have h5 : (Real.exp t - Real.exp (-t)) * Real.exp t = Real.exp u - 1 := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    have htu : t + t = u := add_halves u
    rw [htu, neg_add_cancel, Real.exp_zero]
  linarith

lemma planckWeight_le_exp {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    planckWeight ξ x ≤ 2 * ξ * Real.exp (-(x / (2 * ξ))) := by
  unfold planckWeight
  have hu : 0 < x / ξ := div_pos hx hξ
  have hge := exp_sub_one_ge_half_mul_exp_half hu
  have hpos : 0 < Real.exp (x / ξ) - 1 := by
    have := Real.one_lt_exp_iff.mpr hu
    linarith
  have hhalf : x / ξ / 2 = x / (2 * ξ) := by ring
  rw [hhalf] at hge
  rw [div_le_iff₀ hpos, Real.exp_neg]
  have hmul : 2 * ξ * (Real.exp (x / (2 * ξ)))⁻¹ * (Real.exp (x / ξ) - 1) ≥
      2 * ξ * (Real.exp (x / (2 * ξ)))⁻¹ * ((x / (2 * ξ)) * Real.exp (x / (2 * ξ))) := by
    gcongr
  have hsimp : 2 * ξ * (Real.exp (x / (2 * ξ)))⁻¹ * ((x / (2 * ξ)) * Real.exp (x / (2 * ξ))) = x := by
    have hexp_ne : Real.exp (x / (2 * ξ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hξ_ne : ξ ≠ 0 := ne_of_gt hξ
    field_simp
  linarith

lemma integrableOn_exp_neg_div {ξ x0 : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (fun x : ℝ => Real.exp (-(x / (2 * ξ)))) (Ioi x0) := by
  have ha : -(1 / (2 * ξ)) < 0 := by
    rw [neg_lt_zero]
    positivity
  have h := integrableOn_exp_mul_Ioi ha x0
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  ring_nf

lemma integral_exp_neg_div_Ioi {ξ x0 : ℝ} (hξ : 0 < ξ) :
    (∫ x in Ioi x0, Real.exp (-(x / (2 * ξ)))) = 2 * ξ * Real.exp (-(x0 / (2 * ξ))) := by
  have ha : -(1 / (2 * ξ)) < 0 := by
    rw [neg_lt_zero]
    positivity
  have heq : (fun x : ℝ => Real.exp (-(x / (2 * ξ)))) =
      (fun x : ℝ => Real.exp (-(1 / (2 * ξ)) * x)) := by
    ext x; congr 1; ring
  rw [heq, integral_exp_mul_Ioi ha x0]
  have hξ_ne : ξ ≠ 0 := ne_of_gt hξ
  have h1 : -(1 / (2 * ξ)) * x0 = -(x0 / (2 * ξ)) := by ring
  rw [h1]
  field_simp

lemma integrableOn_planckWeight_Ioi {ξ x0 : ℝ} (hξ : 0 < ξ) (hx0 : 0 ≤ x0) :
    IntegrableOn (planckWeight ξ) (Ioi x0) := by
  have hdom : IntegrableOn (fun x : ℝ => 2 * ξ * Real.exp (-(x / (2 * ξ)))) (Ioi x0) :=
    (integrableOn_exp_neg_div hξ).const_mul (2 * ξ)
  refine hdom.mono' (measurable_planckWeight ξ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := lt_of_le_of_lt hx0 hx
  rw [Real.norm_of_nonneg (planckWeight_nonneg hξ hxpos)]
  exact planckWeight_le_exp hξ hxpos

lemma integral_planckWeight_Ioi_le {ξ x0 : ℝ} (hξ : 0 < ξ) (hx0 : 0 ≤ x0) :
    (∫ x in Ioi x0, planckWeight ξ x) ≤ 4 * ξ ^ 2 * Real.exp (-(x0 / (2 * ξ))) := by
  have hdom : IntegrableOn (fun x : ℝ => 2 * ξ * Real.exp (-(x / (2 * ξ)))) (Ioi x0) :=
    (integrableOn_exp_neg_div hξ).const_mul (2 * ξ)
  calc (∫ x in Ioi x0, planckWeight ξ x)
      ≤ ∫ x in Ioi x0, 2 * ξ * Real.exp (-(x / (2 * ξ))) := by
        refine setIntegral_mono_on (integrableOn_planckWeight_Ioi hξ hx0) hdom measurableSet_Ioi ?_
        intro x hx
        exact planckWeight_le_exp hξ (lt_of_le_of_lt hx0 hx)
    _ = 2 * ξ * ∫ x in Ioi x0, Real.exp (-(x / (2 * ξ))) := integral_const_mul _ _
    _ = 2 * ξ * (2 * ξ * Real.exp (-(x0 / (2 * ξ)))) := by rw [integral_exp_neg_div_Ioi hξ]
    _ = 4 * ξ ^ 2 * Real.exp (-(x0 / (2 * ξ))) := by ring

lemma integral_planckWeight_scaling {ξ : ℝ} (hξ : 0 < ξ) :
    (∫ x in Ioi (0 : ℝ), planckWeight ξ x) = ξ ^ 2 * ∫ u in Ioi (0 : ℝ), planckWeight 1 u := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ => planckWeight ξ x) (0 : ℝ) hξ
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hpt : (fun u : ℝ => planckWeight ξ (ξ * u)) = (fun u : ℝ => ξ * planckWeight 1 u) := by
    ext u
    unfold planckWeight
    have hξ_ne : ξ ≠ 0 := ne_of_gt hξ
    rw [mul_div_cancel_left₀ u hξ_ne, div_one, mul_div_assoc]
  rw [hpt, integral_const_mul] at hcomp
  have hξ_ne : ξ ≠ 0 := ne_of_gt hξ
  have hmul := congrArg (fun t => ξ * t) hcomp
  rw [← mul_assoc ξ ξ⁻¹, mul_inv_cancel₀ hξ_ne, one_mul] at hmul
  linarith

lemma planckWeight_div_hankelSq_tendsto_zero_right {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun x : ℝ => planckWeight ξ x / hankelSq ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hup : Tendsto (fun x : ℝ => ξ * x ^ (2 * ℓ + 2)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (2 * ℓ + 2)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (2 * ℓ + 2))) :=
      (continuous_pow (2 * ℓ + 2)).continuousAt.tendsto
    rw [zero_pow (by omega)] at hpow
    have hmul : Tendsto (fun x : ℝ => ξ * x ^ (2 * ℓ + 2)) (𝓝 (0 : ℝ)) (𝓝 (ξ * 0)) :=
      tendsto_const_nhds.mul hpow
    rw [mul_zero] at hmul
    exact hmul.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact le_of_lt (div_pos (planckWeight_pos hξ hx) (hankelSq_pos_of_pos hℓ hx))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hlead := hankelSq_ge_leading ℓ hℓ x hx
    have hdf : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
      have hpos : 1 ≤ Nat.doubleFactorial (2 * ℓ - 1) :=
        Nat.succ_le_of_lt (Nat.doubleFactorial_pos _)
      have h1 : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by exact_mod_cast hpos
      nlinarith
    have hge : x ^ (-(2 * (ℓ : ℤ) + 2)) ≤ hankelSq ℓ x := by
      calc x ^ (-(2 * (ℓ : ℤ) + 2))
          = 1 * x ^ (-(2 * (ℓ : ℤ) + 2)) := (one_mul _).symm
        _ ≤ ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) :=
            mul_le_mul_of_nonneg_right hdf (zpow_nonneg (le_of_lt hx) _)
        _ ≤ hankelSq ℓ x := hlead
    have hxp : 0 < x ^ (-(2 * (ℓ : ℤ) + 2)) := zpow_pos hx _
    calc planckWeight ξ x / hankelSq ℓ x
        ≤ ξ / x ^ (-(2 * (ℓ : ℤ) + 2)) :=
          div_le_div₀ (le_of_lt hξ) (planckWeight_le_xi hξ hx) hxp hge
      _ = ξ * x ^ (2 * ℓ + 2) := by
          rw [div_eq_mul_inv, ← zpow_neg]
          have hexp : -( -(2 * (ℓ : ℤ) + 2) ) = ((2 * ℓ + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [hexp, zpow_natCast]

lemma planckWeight_div_hankelSq_tendsto_atTop {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun x : ℝ => planckWeight ξ x / hankelSq ℓ x) atTop (𝓝 (0 : ℝ)) := by
  have hup : Tendsto (fun x : ℝ => 2 * ξ * (x ^ 2 * Real.exp (-(x / (2 * ξ))))) atTop (𝓝 (0 : ℝ)) := by
    have hpow : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-u)) atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hlin : Tendsto (fun x : ℝ => x / (2 * ξ)) atTop atTop :=
      Filter.Tendsto.atTop_div_const (by positivity) tendsto_id
    have hcomp := hpow.comp hlin
    have hmul := (tendsto_const_nhds (x := 2 * ξ * (2 * ξ) ^ 2)).mul hcomp
    rw [mul_zero] at hmul
    refine hmul.congr fun x => ?_
    simp only [Function.comp_apply]
    have hξ_ne : ξ ≠ 0 := ne_of_gt hξ
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact le_of_lt (div_pos (planckWeight_pos hξ hx) (hankelSq_pos_of_pos hℓ hx))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hge := hankelSq_ge_inv_sq hℓ hx
    have hxp : 0 < x ^ (-(2 : ℤ)) := zpow_pos hx _
    calc planckWeight ξ x / hankelSq ℓ x
        ≤ (2 * ξ * Real.exp (-(x / (2 * ξ)))) / x ^ (-(2 : ℤ)) :=
          div_le_div₀ (by positivity) (planckWeight_le_exp hξ hx) hxp hge
      _ = 2 * ξ * (x ^ 2 * Real.exp (-(x / (2 * ξ)))) := by
          rw [zpow_neg, zpow_ofNat, div_inv_eq_mul]; ring

lemma emissivity_le_two_mul_one_sub_sqrt {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y ≤ 2 * (1 - Real.sqrt (1 - y)) := by
  have h1y : 0 ≤ 1 - y := by linarith
  have hsq : Real.sqrt (1 - y) ^ 2 = 1 - y := Real.sq_sqrt h1y
  have hle1 : Real.sqrt (1 - y) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h0le : 0 ≤ 1 - Real.sqrt (1 - y) := by linarith
  nlinarith

lemma feasible_zero {ℓ : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    IsFeasibleSpectrum ℓ B (fun _ => (0 : ℝ)) := by
  refine ⟨measurable_const, Eventually.of_forall fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · simp
  · simp [hB]

lemma integrableOn_weight_mul_feasible {ℓ : ℕ} {B : ℝ} {w e : ℝ → ℝ}
    (hw_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ w x)
    (hw_int : IntegrableOn w (Ioi (0 : ℝ)))
    (he : IsFeasibleSpectrum ℓ B e) :
    IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) := by
  refine hw_int.mono' (hw_int.aestronglyMeasurable.mul he.1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hxe
  have hwe0 : 0 ≤ w x * e x := mul_nonneg (hw_nonneg x hx) hxe.1
  rw [Real.norm_of_nonneg hwe0]
  calc w x * e x ≤ w x * 1 := mul_le_mul_of_nonneg_left hxe.2 (hw_nonneg x hx)
    _ = w x := mul_one _

lemma channelOptWeight_bddAbove {ℓ : ℕ} {B : ℝ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ w x)
    (hw_int : IntegrableOn w (Ioi (0 : ℝ))) :
    BddAbove {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
      IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) ∧
      val = ∫ x in Ioi (0 : ℝ), w x * e x} := by
  refine ⟨∫ x in Ioi (0 : ℝ), w x, ?_⟩
  rintro _ ⟨e, he, hint, rfl⟩
  refine integral_mono_ae hint hw_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hxe
  calc w x * e x ≤ w x * 1 := mul_le_mul_of_nonneg_left hxe.2 (hw_nonneg x hx)
    _ = w x := mul_one _

lemma channelOptWeight_nonempty {ℓ : ℕ} {B : ℝ} {w : ℝ → ℝ} (hB : 0 ≤ B) :
    {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
      IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) ∧
      val = ∫ x in Ioi (0 : ℝ), w x * e x}.Nonempty := by
  refine ⟨0, fun _ => 0, feasible_zero hB, ?_, ?_⟩ <;> simp

lemma channelOptWeight_nonneg {ℓ : ℕ} {B : ℝ} {w : ℝ → ℝ}
    (hB : 0 ≤ B)
    (hw_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ w x)
    (hw_int : IntegrableOn w (Ioi (0 : ℝ))) :
    0 ≤ channelOptWeight ℓ w B := by
  unfold channelOptWeight
  refine le_csSup (channelOptWeight_bddAbove hw_nonneg hw_int) ?_
  refine ⟨fun _ => 0, feasible_zero hB, ?_, ?_⟩ <;> simp

lemma channelOpt_nonneg {ℓ : ℕ} {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 ≤ B) :
    0 ≤ channelOpt ℓ ξ B :=
  channelOptWeight_nonneg hB (fun _ hx => planckWeight_nonneg hξ hx) (planckWeight_integrableOn hξ)

lemma integral_le_channelOptWeight {ℓ : ℕ} {B : ℝ} {w e : ℝ → ℝ}
    (hw_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ w x)
    (hw_int : IntegrableOn w (Ioi (0 : ℝ)))
    (he : IsFeasibleSpectrum ℓ B e) :
    (∫ x in Ioi (0 : ℝ), w x * e x) ≤ channelOptWeight ℓ w B := by
  unfold channelOptWeight
  exact le_csSup (channelOptWeight_bddAbove hw_nonneg hw_int)
    ⟨e, he, integrableOn_weight_mul_feasible hw_nonneg hw_int he, rfl⟩

/-! ### 2. Exact Closed-Form Convex Optimization (`channelOptWeight_opt` & `thm3_part_i_opt`) -/

lemma optEmissivityWeight_of_pos {ℓ : ℕ} {w : ℝ → ℝ} {lam x : ℝ} (hw : 0 < w x) :
    optEmissivityWeight ℓ w lam x = max 0 (1 - (lam * hankelSq ℓ x / (2 * w x)) ^ 2) := by
  unfold optEmissivityWeight
  have hnot : ¬ w x ≤ 0 := not_le.mpr hw
  simp only [hnot, ↓reduceIte]

lemma one_sub_sqrt_one_sub_optEmissivityWeight {ℓ : ℕ} {w : ℝ → ℝ} {lam x : ℝ}
    (hlam : 0 ≤ lam) (hh : 0 ≤ hankelSq ℓ x) (hw : 0 < w x) :
    1 - Real.sqrt (1 - optEmissivityWeight ℓ w lam x) =
      max 0 (1 - lam * hankelSq ℓ x / (2 * w x)) := by
  rw [optEmissivityWeight_of_pos hw]
  set t := lam * hankelSq ℓ x / (2 * w x)
  have ht : 0 ≤ t := by positivity
  by_cases h1 : t ≤ 1
  · have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
    rw [max_eq_right h1t2, max_eq_right (by linarith : 0 ≤ 1 - t)]
    have : 1 - (1 - t ^ 2) = t ^ 2 := by ring
    rw [this, Real.sqrt_sq ht]
  · push Not at h1
    have h1t2 : 1 - t ^ 2 ≤ 0 := by nlinarith
    rw [max_eq_left h1t2, max_eq_left (by linarith : 1 - t ≤ 0)]
    simp

lemma optEmissivityWeight_mem_Icc {ℓ : ℕ} {w : ℝ → ℝ} {lam x : ℝ} :
    0 ≤ optEmissivityWeight ℓ w lam x ∧ optEmissivityWeight ℓ w lam x ≤ 1 := by
  unfold optEmissivityWeight
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    have : 0 ≤ (lam * hankelSq ℓ x / (2 * w x)) ^ 2 := sq_nonneg _
    linarith

lemma lagrangian_pointwise_bound {w_val h_val lam y : ℝ}
    (hw : 0 < w_val) (hh : 0 < h_val) (hlam : 0 < lam)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let e_opt := max 0 (1 - (lam * h_val / (2 * w_val)) ^ 2)
    w_val * (Real.sqrt (1 - y) - Real.sqrt (1 - e_opt)) ^ 2 ≤
      (w_val * e_opt - lam * h_val * (1 - Real.sqrt (1 - e_opt))) -
      (w_val * y - lam * h_val * (1 - Real.sqrt (1 - y))) := by
  intro e_opt
  set t := lam * h_val / (2 * w_val)
  have ht : 0 < t := by positivity
  set r := Real.sqrt (1 - y)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hy_eq : y = 1 - r ^ 2 := by
    have := Real.sq_sqrt (by linarith : 0 ≤ 1 - y)
    linarith
  set r_opt := min 1 t
  have hr_opt_eq : Real.sqrt (1 - e_opt) = r_opt := by
    dsimp only [r_opt]
    by_cases h1 : t ≤ 1
    · have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
      have he : e_opt = 1 - t ^ 2 := max_eq_right h1t2
      rw [he, min_eq_right h1]
      have : 1 - (1 - t ^ 2) = t ^ 2 := by ring
      rw [this, Real.sqrt_sq (le_of_lt ht)]
    · push Not at h1
      have h1t2 : 1 - t ^ 2 ≤ 0 := by nlinarith
      have he : e_opt = 0 := max_eq_left h1t2
      rw [he, min_eq_left (le_of_lt h1)]
      simp
  have he_opt_eq : e_opt = 1 - r_opt ^ 2 := by
    dsimp only [e_opt, r_opt]
    by_cases h1 : t ≤ 1
    · rw [min_eq_right h1]; exact max_eq_right (by nlinarith)
    · push Not at h1
      rw [min_eq_left (le_of_lt h1), max_eq_left (by nlinarith)]
      ring
  have hlamh : lam * h_val = 2 * w_val * t := by
    have hw_ne : w_val ≠ 0 := ne_of_gt hw
    dsimp only [t]; field_simp
  rw [hr_opt_eq, he_opt_eq, hy_eq, hlamh]
  have hcross : 0 ≤ 2 * (r_opt - t) * (r - r_opt) := by
    dsimp only [r_opt]
    by_cases h1 : t ≤ 1
    · rw [min_eq_right h1]; simp
    · push Not at h1
      rw [min_eq_left (le_of_lt h1)]
      nlinarith
  nlinarith

/-- A continuous positive function on `(0, ∞)` vanishing at `0⁺` and `∞` attains its global max. -/
lemma exists_isMaxOn_Ioi_of_tendsto_zero {q : ℝ → ℝ}
    (hq_pos : ∀ x : ℝ, 0 < x → 0 < q x)
    (hq_cont : ContinuousOn q (Ioi (0 : ℝ)))
    (hq_zero : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
    (hq_top : Tendsto q atTop (𝓝 (0 : ℝ))) :
    ∃ x_max : ℝ, 0 < x_max ∧ ∀ x : ℝ, 0 < x → q x ≤ q x_max := by
  have hq1 : 0 < q 1 := hq_pos 1 one_pos
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), q x < q 1 :=
    hq_zero.eventually (gt_mem_nhds hq1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsmall
  rcases hsmall with ⟨δ, hδ, hδ_prop⟩
  set a := min (1 / 2) (δ / 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (half_pos hδ)
  have ha_le1 : a ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hbig : ∀ᶠ x in atTop, q x < q 1 :=
    hq_top.eventually (gt_mem_nhds hq1)
  rw [Filter.eventually_atTop] at hbig
  rcases hbig with ⟨B0, hB0⟩
  set b := max 2 B0
  have hb_ge1 : 1 ≤ b := le_trans (by norm_num) (le_max_left _ _)
  have hcomp : IsCompact (Icc a b) := isCompact_Icc
  have hne : (Icc a b).Nonempty := ⟨1, ha_le1, hb_ge1⟩
  have hcont_ab : ContinuousOn q (Icc a b) :=
    hq_cont.mono fun x hx => lt_of_lt_of_le ha_pos hx.1
  rcases hcomp.exists_isMaxOn hne hcont_ab with ⟨x_max, hx_mem, hx_max⟩
  refine ⟨x_max, lt_of_lt_of_le ha_pos hx_mem.1, fun x hx => ?_⟩
  have h1_le : q 1 ≤ q x_max := hx_max ⟨ha_le1, hb_ge1⟩
  by_cases hxa : x < a
  · have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx]
      calc x < a := hxa
        _ ≤ δ / 2 := min_le_right _ _
        _ < δ := half_lt_self hδ
    exact le_trans (le_of_lt (hδ_prop hdist hx)) h1_le
  · push Not at hxa
    by_cases hxb : b < x
    · have hxB : B0 ≤ x := le_trans (le_max_right _ _) (le_of_lt hxb)
      exact le_trans (le_of_lt (hB0 x hxB)) h1_le
    · push Not at hxb
      exact hx_max ⟨hxa, hxb⟩

/-- Compact support of `max 0 (1 - lam * h / (2w))` and `optEmissivityWeight` for any `lam > 0`. -/
lemma exists_support_bounds_of_tendsto_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {w : ℝ → ℝ}
    (hw_pos : ∀ x : ℝ, 0 < x → 0 < w x)
    (hw_zero : Tendsto (fun x : ℝ => w x / hankelSq ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
    (hw_top : Tendsto (fun x : ℝ => w x / hankelSq ℓ x) atTop (𝓝 (0 : ℝ)))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ x : ℝ, 0 < x → (x < a ∨ b < x) → 1 ≤ lam * hankelSq ℓ x / (2 * w x) := by
  have hq0 : Tendsto (fun x : ℝ => 2 * w x / hankelSq ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).mul hw_zero
    rw [mul_zero] at this
    exact this.congr fun x => by ring
  have hqtop : Tendsto (fun x : ℝ => 2 * w x / hankelSq ℓ x) atTop (𝓝 (0 : ℝ)) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).mul hw_top
    rw [mul_zero] at this
    exact this.congr fun x => by ring
  have hsmall := hq0.eventually (gt_mem_nhds hlam)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsmall
  rcases hsmall with ⟨δ, hδ, hδ_prop⟩
  have hbig := hqtop.eventually (gt_mem_nhds hlam)
  rw [Filter.eventually_atTop] at hbig
  rcases hbig with ⟨B0, hB0⟩
  set a := δ / 2
  set b := max (a + 1) B0
  refine ⟨a, b, half_pos hδ, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun x hx hxor => ?_⟩
  have hq_lt : 2 * w x / hankelSq ℓ x < lam := by
    rcases hxor with hxa | hxb
    · refine hδ_prop ?_ hx
      rw [Real.dist_eq, sub_zero, abs_of_pos hx]
      exact lt_trans hxa (half_lt_self hδ)
    · exact hB0 x (le_trans (le_max_right _ _) (le_of_lt hxb))
  have hw2 : 0 < 2 * w x := by linarith [hw_pos x hx]
  have hh : 0 < hankelSq ℓ x := hankelSq_pos_of_pos hℓ hx
  rw [one_le_div hw2]
  rw [div_lt_iff₀ hh] at hq_lt
  linarith

/-- Integrability of `x ↦ hankelSq ℓ x * max 0 (1 - lam * hankelSq ℓ x / (2 * w x))` on `Ioi 0`. -/
lemma integrableOn_constraint_integrand {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {w : ℝ → ℝ}
    (hw_pos : ∀ x : ℝ, 0 < x → 0 < w x)
    (hw_cont : ContinuousOn w (Ioi (0 : ℝ)))
    (hw_zero : Tendsto (fun x : ℝ => w x / hankelSq ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
    (hw_top : Tendsto (fun x : ℝ => w x / hankelSq ℓ x) atTop (𝓝 (0 : ℝ)))
    {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn
      (fun x : ℝ => hankelSq ℓ x * max 0 (1 - lam * hankelSq ℓ x / (2 * w x)))
      (Ioi (0 : ℝ)) := by
  rcases exists_support_bounds_of_tendsto_zero hℓ hw_pos hw_zero hw_top hlam with
    ⟨a, b, ha, _hab, hsupp⟩
  set f := fun x : ℝ => hankelSq ℓ x * max 0 (1 - lam * hankelSq ℓ x / (2 * w x))
  have hf_cont : ContinuousOn f (Ioi (0 : ℝ)) := by
    refine (hankelSq_continuousOn ℓ).mul
      (ContinuousOn.sup continuousOn_const (continuousOn_const.sub ?_))
    refine ContinuousOn.div (continuousOn_const.mul (hankelSq_continuousOn ℓ))
      (continuousOn_const.mul hw_cont) fun x hx => ?_
    exact ne_of_gt (by linarith [hw_pos x hx])
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
  have hf_ab : IntegrableOn f (Icc a b) := (hf_cont.mono hsub).integrableOn_Icc
  have hms_ab : MeasurableSet (Icc a b) := measurableSet_Icc
  have hind : IntegrableOn ((Icc a b).indicator f) (Ioi (0 : ℝ)) := by
    rw [integrableOn_indicator_iff hms_ab.nullMeasurableSet]
    have hint_eq : Icc a b ∩ Ioi (0 : ℝ) = Icc a b := inter_eq_left.mpr hsub
    rwa [hint_eq]
  refine hind.congr_fun (fun x hx => ?_) measurableSet_Ioi
  by_cases hmem : x ∈ Icc a b
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem]
    have hxor : x < a ∨ b < x := by
      simp only [mem_Icc, not_and_or, not_le] at hmem
      exact hmem
    have h1 := hsupp x hx hxor
    have hmax : max 0 (1 - lam * hankelSq ℓ x / (2 * w x)) = 0 := max_eq_left (by linarith)
    simp [f, hmax]

/-- General closed-form convex optimization for any continuous positive integrable weight `w`
on `(0, ∞)` with `w / |h_ℓ|^2 → 0` at `0⁺` and `∞`. Reusable for Theorem 3 and Theorem 5! -/
theorem channelOptWeight_opt
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hw_meas : Measurable w)
    (hw_pos : ∀ x : ℝ, 0 < x → 0 < w x)
    (hw_cont : ContinuousOn w (Ioi (0 : ℝ)))
    (hw_int : IntegrableOn w (Ioi (0 : ℝ)))
    (hw_zero : Tendsto (fun x : ℝ => w x / hankelSq ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
    (hw_top : Tendsto (fun x : ℝ => w x / hankelSq ℓ x) atTop (𝓝 (0 : ℝ))) :
    (∃! lam : ℝ, 0 < lam ∧
      (∫ x in Ioi (0 : ℝ), hankelSq ℓ x *
        max 0 (1 - lam * hankelSq ℓ x / (2 * w x))) = B) ∧
    ∀ lam : ℝ, 0 < lam →
      (∫ x in Ioi (0 : ℝ), hankelSq ℓ x *
        max 0 (1 - lam * hankelSq ℓ x / (2 * w x))) = B →
      IsFeasibleSpectrum ℓ B (optEmissivityWeight ℓ w lam) ∧
      IntegrableOn (fun x : ℝ => w x * optEmissivityWeight ℓ w lam x) (Ioi (0 : ℝ)) ∧
      channelOptWeight ℓ w B =
        ∫ x in Ioi (0 : ℝ), w x * optEmissivityWeight ℓ w lam x ∧
      ContinuousOn (optEmissivityWeight ℓ w lam) (Ioi (0 : ℝ)) ∧
      (∃ a b : ℝ, 0 < a ∧ a < b ∧
        ∀ x : ℝ, 0 < x → (x < a ∨ b < x) → optEmissivityWeight ℓ w lam x = 0) ∧
      (∀ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e →
        IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) →
        (∫ x in Ioi (0 : ℝ), w x * e x) = channelOptWeight ℓ w B →
        ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), e x = optEmissivityWeight ℓ w lam x) := by
  let q : ℝ → ℝ := fun x => 2 * w x / hankelSq ℓ x
  have hq_pos : ∀ x : ℝ, 0 < x → 0 < q x := fun x hx =>
    div_pos (by linarith [hw_pos x hx]) (hankelSq_pos_of_pos hℓ hx)
  have hq_cont : ContinuousOn q (Ioi (0 : ℝ)) :=
    (continuousOn_const.mul hw_cont).div (hankelSq_continuousOn ℓ) fun x hx =>
      ne_of_gt (hankelSq_pos_of_pos hℓ hx)
  have hq_zero : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).mul hw_zero
    rw [mul_zero] at this
    exact this.congr fun x => by dsimp only [q]; ring
  have hq_top : Tendsto q atTop (𝓝 (0 : ℝ)) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).mul hw_top
    rw [mul_zero] at this
    exact this.congr fun x => by dsimp only [q]; ring
  rcases exists_isMaxOn_Ioi_of_tendsto_zero hq_pos hq_cont hq_zero hq_top with
    ⟨x_max, hx_max_pos, hx_max⟩
  set M := q x_max
  have hM_pos : 0 < M := hq_pos x_max hx_max_pos
  let F : ℝ → ℝ → ℝ := fun lam x =>
    hankelSq ℓ x * max 0 (1 - lam * hankelSq ℓ x / (2 * w x))
  let G : ℝ → ℝ := fun lam => ∫ x in Ioi (0 : ℝ), F lam x
  have hF_int : ∀ lam : ℝ, 0 < lam → IntegrableOn (F lam) (Ioi (0 : ℝ)) := fun lam hlam =>
    integrableOn_constraint_integrand hℓ hw_pos hw_cont hw_zero hw_top hlam
  have hG_zero_of_ge : ∀ lam : ℝ, M ≤ lam → G lam = 0 := by
    intro lam hlam
    have h0 : EqOn (F lam) (fun _ => (0 : ℝ)) (Ioi (0 : ℝ)) := by
      intro x hx
      have hqx : q x ≤ lam := le_trans (hx_max x hx) hlam
      have hh : 0 < hankelSq ℓ x := hankelSq_pos_of_pos hℓ hx
      have hw2 : 0 < 2 * w x := by linarith [hw_pos x hx]
      have h1 : 1 ≤ lam * hankelSq ℓ x / (2 * w x) := by
        rw [one_le_div hw2]
        dsimp only [q] at hqx
        rw [div_le_iff₀ hh] at hqx
        linarith
      simp [F, max_eq_left (by linarith : 1 - lam * hankelSq ℓ x / (2 * w x) ≤ 0)]
    dsimp only [G]
    rw [setIntegral_congr_fun measurableSet_Ioi h0, integral_zero]
  have hG_strictAnti : ∀ lam1 lam2 : ℝ, 0 < lam1 → lam1 < lam2 → lam2 ≤ M →
      G lam2 < G lam1 := by
    intro lam1 lam2 h1 h12 h2M
    set D : ℝ → ℝ := fun x => F lam1 x - F lam2 x
    have hD_int : IntegrableOn D (Ioi (0 : ℝ)) := (hF_int lam1 h1).sub (hF_int lam2 (lt_trans h1 h12))
    have hD_cont : ContinuousOn D (Ioi (0 : ℝ)) := by
      have hcontF : ∀ lam : ℝ, ContinuousOn (F lam) (Ioi (0 : ℝ)) := fun lam =>
        (hankelSq_continuousOn ℓ).mul (ContinuousOn.sup continuousOn_const (continuousOn_const.sub
          ((continuousOn_const.mul (hankelSq_continuousOn ℓ)).div
            (continuousOn_const.mul hw_cont) fun x hx => ne_of_gt (by linarith [hw_pos x hx]))))
      exact (hcontF lam1).sub (hcontF lam2)
    have hD_nonneg : ∀ x : ℝ, x ∈ Ioi (0 : ℝ) → 0 ≤ D x := by
      intro x hx
      have hh : 0 < hankelSq ℓ x := hankelSq_pos_of_pos hℓ hx
      have hw2 : 0 < 2 * w x := by linarith [hw_pos x hx]
      have hle : lam1 * hankelSq ℓ x / (2 * w x) ≤ lam2 * hankelSq ℓ x / (2 * w x) := by
        gcongr
      have hmax : max 0 (1 - lam2 * hankelSq ℓ x / (2 * w x)) ≤
          max 0 (1 - lam1 * hankelSq ℓ x / (2 * w x)) :=
        max_le_max_left 0 (by linarith)
      dsimp only [D, F]
      nlinarith
    have hD_pos_xmax : 0 < D x_max := by
      have hh : 0 < hankelSq ℓ x_max := hankelSq_pos_of_pos hℓ hx_max_pos
      have hw1 : 0 < w x_max := hw_pos x_max hx_max_pos
      have hw2 : 0 < 2 * w x_max := by linarith
      have hM_eq : M * hankelSq ℓ x_max / (2 * w x_max) = 1 := by
        dsimp only [M, q]
        field_simp [ne_of_gt hh, ne_of_gt hw1]
      have ht1 : lam1 * hankelSq ℓ x_max / (2 * w x_max) < 1 := by
        rw [← hM_eq]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (lt_of_lt_of_le h12 h2M) hh) hw2
      have ht12 : lam1 * hankelSq ℓ x_max / (2 * w x_max) <
          lam2 * hankelSq ℓ x_max / (2 * w x_max) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h12 hh) hw2
      have hmax_lt : max 0 (1 - lam2 * hankelSq ℓ x_max / (2 * w x_max)) <
          max 0 (1 - lam1 * hankelSq ℓ x_max / (2 * w x_max)) := by
        rw [max_eq_right (by linarith : 0 ≤ 1 - lam1 * hankelSq ℓ x_max / (2 * w x_max))]
        exact max_lt (by linarith) (by linarith)
      dsimp only [D, F]
      nlinarith
    have hpos_int : 0 < ∫ x in Ioi (0 : ℝ), D x := by
      have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
      have hnhds : ∀ᶠ x in 𝓝 x_max, D x_max / 2 < D x ∧ x ∈ Ioi (0 : ℝ) := by
        have hcont_at : ContinuousAt D x_max :=
          hD_cont.continuousAt (hopen.mem_nhds hx_max_pos)
        exact (hcont_at.eventually (lt_mem_nhds (half_lt_self hD_pos_xmax))).and
          (hopen.mem_nhds hx_max_pos)
      rw [Metric.eventually_nhds_iff] at hnhds
      rcases hnhds with ⟨r, hr, hr_prop⟩
      set s := Icc (x_max - r / 2) (x_max + r / 2)
      have hs_sub : s ⊆ Ioi (0 : ℝ) := fun x hx => by
        refine (hr_prop ?_).2
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      have hs_bound : ∀ x ∈ s, D x_max / 2 ≤ D x := fun x hx => by
        refine le_of_lt (hr_prop ?_).1
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      have hs_int_const : IntegrableOn (fun _ : ℝ => D x_max / 2) s := integrableOn_const
      calc (0 : ℝ)
          < (D x_max / 2) * r := mul_pos (half_pos hD_pos_xmax) hr
        _ = ∫ _ in s, (D x_max / 2) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
            ring
        _ ≤ ∫ x in s, D x :=
            setIntegral_mono_on hs_int_const (hD_int.mono_set hs_sub) measurableSet_Icc hs_bound
        _ ≤ ∫ x in Ioi (0 : ℝ), D x :=
            setIntegral_mono_set hD_int
              (ae_restrict_of_forall_mem measurableSet_Ioi hD_nonneg)
              (Eventually.of_forall hs_sub)
    dsimp only [G]
    have hsub_int : ∫ x in Ioi (0 : ℝ), D x =
        (∫ x in Ioi (0 : ℝ), F lam1 x) - (∫ x in Ioi (0 : ℝ), F lam2 x) :=
      integral_sub (hF_int lam1 h1) (hF_int lam2 (lt_trans h1 h12))
    linarith
  have hG_cont : ContinuousOn G (Ioi (0 : ℝ)) := by
    intro lam0 hlam0
    have hhalf : 0 < lam0 / 2 := half_pos hlam0
    have hcont_ici : ContinuousOn G (Ici (lam0 / 2)) := by
      refine continuousOn_of_dominated (bound := F (lam0 / 2)) ?_ ?_ (hF_int (lam0 / 2) hhalf) ?_
      · intro lam _
        have hF_meas : Measurable (F lam) :=
          (measurable_hankelSq ℓ).mul
            (measurable_const.max (measurable_const.sub
              ((measurable_const.mul (measurable_hankelSq ℓ)).div (measurable_const.mul hw_meas))))
        exact hF_meas.aestronglyMeasurable
      · intro lam hlam
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hh : 0 < hankelSq ℓ x := hankelSq_pos_of_pos hℓ hx
        have hw2 : 0 < 2 * w x := by linarith [hw_pos x hx]
        have hnonneg : 0 ≤ F lam x := mul_nonneg (le_of_lt hh) (le_max_left _ _)
        rw [Real.norm_of_nonneg hnonneg]
        have hle : (lam0 / 2) * hankelSq ℓ x / (2 * w x) ≤ lam * hankelSq ℓ x / (2 * w x) := by
          have : lam0 / 2 ≤ lam := hlam
          gcongr
        exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) (le_of_lt hh)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        refine continuousOn_const.mul (ContinuousOn.sup continuousOn_const (continuousOn_const.sub ?_))
        exact (continuousOn_id.mul continuousOn_const).div_const (2 * w x)
    have hnhds : Ici (lam0 / 2) ∈ 𝓝 lam0 :=
      Filter.mem_of_superset (Icc_mem_nhds (half_lt_self hlam0) (lt_add_one lam0)) fun x hx => hx.1
    exact (hcont_ici.continuousAt hnhds).continuousWithinAt
  have hG_large : ∃ lam1 : ℝ, 0 < lam1 ∧ B < G lam1 := by
    set ε := (2 * B + 2)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
    have hε_lt1 : ε < 1 := by
      dsimp only [ε]
      rw [inv_lt_one₀ (by linarith)]
      linarith
    have hq_cont_Icc : ContinuousOn q (Icc ε 1) :=
      hq_cont.mono fun x hx => lt_of_lt_of_le hε_pos hx.1
    rcases isCompact_Icc.exists_isMinOn ⟨ε, le_rfl, le_of_lt hε_lt1⟩ hq_cont_Icc with
      ⟨x_min, hx_min_mem, hx_min⟩
    set m_ε := q x_min
    have hm_pos : 0 < m_ε := hq_pos x_min (lt_of_lt_of_le hε_pos hx_min_mem.1)
    set lam1 := m_ε / 2
    have hlam1_pos : 0 < lam1 := half_pos hm_pos
    refine ⟨lam1, hlam1_pos, ?_⟩
    have hsub : Icc ε 1 ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hε_pos hx.1
    have hF_ge : ∀ x ∈ Icc ε 1, (1 / 2 : ℝ) * (x ^ 2)⁻¹ ≤ F lam1 x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hε_pos hx.1
      have hh : 0 < hankelSq ℓ x := hankelSq_pos_of_pos hℓ hxpos
      have hw2 : 0 < 2 * w x := by linarith [hw_pos x hxpos]
      have hqm : m_ε ≤ q x := hx_min hx
      have ht_le : lam1 * hankelSq ℓ x / (2 * w x) ≤ 1 / 2 := by
        rw [div_le_iff₀ hw2]
        dsimp only [lam1]
        dsimp only [q] at hqm
        rw [le_div_iff₀ hh] at hqm
        linarith
      have hmax_ge : (1 / 2 : ℝ) ≤ max 0 (1 - lam1 * hankelSq ℓ x / (2 * w x)) :=
        le_trans (by linarith) (le_max_right _ _)
      have hx2_le : (x ^ 2)⁻¹ ≤ hankelSq ℓ x := by
        have h1 := hankelSq_ge_inv_sq hℓ hxpos
        rwa [zpow_neg, zpow_ofNat] at h1
      dsimp only [F]
      calc (1 / 2 : ℝ) * (x ^ 2)⁻¹
          = (x ^ 2)⁻¹ * (1 / 2) := mul_comm _ _
        _ ≤ hankelSq ℓ x * max 0 (1 - lam1 * hankelSq ℓ x / (2 * w x)) :=
            mul_le_mul hx2_le hmax_ge (by norm_num) (le_of_lt hh)
    have hint_inv2 : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) * (x ^ 2)⁻¹) (Icc ε 1) := by
      refine ContinuousOn.integrableOn_Icc ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx => ?_)
      exact ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le hε_pos hx.1))
    have hval_inv2 : (∫ x in Icc ε 1, (1 / 2 : ℝ) * (x ^ 2)⁻¹) = (1 / 2 : ℝ) * (ε⁻¹ - 1) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hε_lt1)]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hpow : (fun x : ℝ => (x ^ 2)⁻¹) = (fun x : ℝ => x ^ (-(2 : ℤ))) := by
        ext x; rw [zpow_neg, zpow_ofNat]
      rw [hpow, integral_zpow (Or.inr ⟨by norm_num, fun h => by
        rcases h with ⟨h1, _⟩
        rw [min_eq_left (le_of_lt hε_lt1)] at h1
        linarith⟩)]
      norm_num
      ring
    have hG_ge : (1 / 2 : ℝ) * (ε⁻¹ - 1) ≤ G lam1 := by
      rw [← hval_inv2]
      calc (∫ x in Icc ε 1, (1 / 2 : ℝ) * (x ^ 2)⁻¹)
          ≤ ∫ x in Icc ε 1, F lam1 x :=
            setIntegral_mono_on hint_inv2 ((hF_int lam1 hlam1_pos).mono_set hsub)
              measurableSet_Icc hF_ge
        _ ≤ ∫ x in Ioi (0 : ℝ), F lam1 x :=
            setIntegral_mono_set (hF_int lam1 hlam1_pos)
              (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
                mul_nonneg (le_of_lt (hankelSq_pos_of_pos hℓ hx)) (le_max_left _ _))
              (Eventually.of_forall hsub)
    have hε_inv : ε⁻¹ = 2 * B + 2 := inv_inv _
    rw [hε_inv] at hG_ge
    linarith
  -- Part 1: unique positive root of G(lam) = B
  have huniq_lam : ∃! lam : ℝ, 0 < lam ∧ G lam = B := by
    rcases hG_large with ⟨lam1, hlam1_pos, hG_lam1⟩
    have hlam1_lt_M : lam1 < M := by
      by_contra hle
      push Not at hle
      have := hG_zero_of_ge lam1 hle
      linarith
    have hG_M : G M = 0 := hG_zero_of_ge M le_rfl
    have hB_mem : B ∈ Icc (G M) (G lam1) := ⟨by linarith, le_of_lt hG_lam1⟩
    have hG_cont_Icc : ContinuousOn G (Icc lam1 M) :=
      hG_cont.mono fun x hx => lt_of_lt_of_le hlam1_pos hx.1
    rcases intermediate_value_Icc' (le_of_lt hlam1_lt_M) hG_cont_Icc hB_mem with
      ⟨lam, hlam_mem, hG_lam⟩
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam1_pos hlam_mem.1
    refine ⟨lam, ⟨hlam_pos, hG_lam⟩, ?_⟩
    rintro lam' ⟨hlam'_pos, hG_lam'⟩
    have hlam'_lt_M : lam' < M := by
      by_contra hge
      push Not at hge
      have := hG_zero_of_ge lam' hge
      linarith
    have hlam_lt_M : lam < M := by
      by_contra hge
      push Not at hge
      have := hG_zero_of_ge lam hge
      linarith
    rcases lt_trichotomy lam' lam with hlt | heq | hgt
    · have := hG_strictAnti lam' lam hlam'_pos hlt (le_of_lt hlam_lt_M)
      linarith
    · exact heq
    · have := hG_strictAnti lam lam' hlam_pos hgt (le_of_lt hlam'_lt_M)
      linarith
  -- Part 2: optimality properties for any positive root lam of G(lam) = B
  refine ⟨huniq_lam, fun lam hlam_pos hG_lam => ?_⟩
  have he_opt_meas : Measurable (optEmissivityWeight ℓ w lam) := by
    unfold optEmissivityWeight
    refine Measurable.ite (measurableSet_le hw_meas measurable_const) measurable_const ?_
    exact measurable_const.max (measurable_const.sub
      (((measurable_const.mul (measurable_hankelSq ℓ)).div
        (measurable_const.mul hw_meas)).pow_const 2))
  have he_opt_cont : ContinuousOn (optEmissivityWeight ℓ w lam) (Ioi (0 : ℝ)) := by
    have hbase : ContinuousOn
        (fun x : ℝ => max 0 (1 - (lam * hankelSq ℓ x / (2 * w x)) ^ 2)) (Ioi (0 : ℝ)) := by
      refine ContinuousOn.sup continuousOn_const (continuousOn_const.sub ?_)
      refine (ContinuousOn.div (continuousOn_const.mul (hankelSq_continuousOn ℓ))
        (continuousOn_const.mul hw_cont) fun x hx => ?_).pow 2
      dsimp only [Pi.mul_apply]
      exact ne_of_gt (by linarith [hw_pos x hx])
    refine hbase.congr fun x hx => optEmissivityWeight_of_pos (hw_pos x hx)
  have he_opt_supp : ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ x : ℝ, 0 < x → (x < a ∨ b < x) → optEmissivityWeight ℓ w lam x = 0 := by
    rcases exists_support_bounds_of_tendsto_zero hℓ hw_pos hw_zero hw_top hlam_pos with
      ⟨a, b, ha, hab, hsupp⟩
    refine ⟨a, b, ha, hab, fun x hx hxor => ?_⟩
    have h1 := hsupp x hx hxor
    rw [optEmissivityWeight_of_pos (hw_pos x hx)]
    exact max_eq_left (by nlinarith)
  have he_opt_constraint_eq : EqOn
      (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - optEmissivityWeight ℓ w lam x)))
      (F lam) (Ioi (0 : ℝ)) := by
    intro x hx
    dsimp only [F]
    rw [one_sub_sqrt_one_sub_optEmissivityWeight (le_of_lt hlam_pos)
      (le_of_lt (hankelSq_pos_of_pos hℓ hx)) (hw_pos x hx)]
  have he_opt_feas : IsFeasibleSpectrum ℓ B (optEmissivityWeight ℓ w lam) := by
    refine ⟨he_opt_meas, Eventually.of_forall fun _ => optEmissivityWeight_mem_Icc, ?_, ?_⟩
    · exact (hF_int lam hlam_pos).congr_fun he_opt_constraint_eq.symm measurableSet_Ioi
    · rw [setIntegral_congr_fun measurableSet_Ioi he_opt_constraint_eq]
      exact le_of_eq hG_lam
  have he_opt_wint : IntegrableOn (fun x : ℝ => w x * optEmissivityWeight ℓ w lam x) (Ioi (0 : ℝ)) :=
    integrableOn_weight_mul_feasible (fun x hx => le_of_lt (hw_pos x hx)) hw_int he_opt_feas
  have hlag_gap : ∀ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e →
      IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) →
      IntegrableOn (fun x : ℝ => w x *
        (Real.sqrt (1 - e x) - Real.sqrt (1 - optEmissivityWeight ℓ w lam x)) ^ 2) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), w x *
        (Real.sqrt (1 - e x) - Real.sqrt (1 - optEmissivityWeight ℓ w lam x)) ^ 2) ≤
        (∫ x in Ioi (0 : ℝ), w x * optEmissivityWeight ℓ w lam x) -
        (∫ x in Ioi (0 : ℝ), w x * e x) := by
    intro e he he_wint
    set Δ : ℝ → ℝ := fun x =>
      w x * (Real.sqrt (1 - e x) - Real.sqrt (1 - optEmissivityWeight ℓ w lam x)) ^ 2
    set L_opt : ℝ → ℝ := fun x =>
      w x * optEmissivityWeight ℓ w lam x -
        lam * (hankelSq ℓ x * (1 - Real.sqrt (1 - optEmissivityWeight ℓ w lam x)))
    set L_e : ℝ → ℝ := fun x =>
      w x * e x - lam * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x)))
    have hL_opt_int : IntegrableOn L_opt (Ioi (0 : ℝ)) :=
      he_opt_wint.sub (he_opt_feas.2.2.1.const_mul lam)
    have hL_e_int : IntegrableOn L_e (Ioi (0 : ℝ)) :=
      he_wint.sub (he.2.2.1.const_mul lam)
    have hΔ_meas : Measurable Δ :=
      hw_meas.mul ((((measurable_const.sub he.1).sqrt).sub
        ((measurable_const.sub he_opt_meas).sqrt)).pow_const 2)
    have hΔ_le : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), Δ x ≤ L_opt x - L_e x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hxe
      have hpt := lagrangian_pointwise_bound (hw_pos x hx) (hankelSq_pos_of_pos hℓ hx)
        hlam_pos hxe.1 hxe.2
      dsimp only [Δ, L_opt, L_e]
      rw [optEmissivityWeight_of_pos (hw_pos x hx)]
      linarith
    have hΔ_int : IntegrableOn Δ (Ioi (0 : ℝ)) := by
      refine (hL_opt_int.sub hL_e_int).mono' hΔ_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hΔ_le] with x hx hle
      have h0 : 0 ≤ Δ x := mul_nonneg (le_of_lt (hw_pos x hx)) (sq_nonneg _)
      rw [Real.norm_of_nonneg h0]
      exact hle
    refine ⟨hΔ_int, ?_⟩
    have hint_le : (∫ x in Ioi (0 : ℝ), Δ x) ≤
        (∫ x in Ioi (0 : ℝ), L_opt x) - (∫ x in Ioi (0 : ℝ), L_e x) := by
      rw [← integral_sub hL_opt_int hL_e_int]
      exact integral_mono_ae hΔ_int (hL_opt_int.sub hL_e_int) hΔ_le
    have hL_opt_val : (∫ x in Ioi (0 : ℝ), L_opt x) =
        (∫ x in Ioi (0 : ℝ), w x * optEmissivityWeight ℓ w lam x) - lam * B := by
      dsimp only [L_opt]
      rw [integral_sub he_opt_wint (he_opt_feas.2.2.1.const_mul lam), integral_const_mul,
        setIntegral_congr_fun measurableSet_Ioi he_opt_constraint_eq, hG_lam]
    have hL_e_val : (∫ x in Ioi (0 : ℝ), L_e x) =
        (∫ x in Ioi (0 : ℝ), w x * e x) -
          lam * (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
      dsimp only [L_e]
      rw [integral_sub he_wint (he.2.2.1.const_mul lam), integral_const_mul]
    have hBudget : lam * (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) ≤
        lam * B := mul_le_mul_of_nonneg_left he.2.2.2 (le_of_lt hlam_pos)
    linarith
  have hopt_val : channelOptWeight ℓ w B =
      ∫ x in Ioi (0 : ℝ), w x * optEmissivityWeight ℓ w lam x := by
    refine le_antisymm ?_ (integral_le_channelOptWeight (fun x hx => le_of_lt (hw_pos x hx))
      hw_int he_opt_feas)
    unfold channelOptWeight
    refine csSup_le (channelOptWeight_nonempty (le_of_lt hB)) ?_
    rintro _ ⟨e, he, he_wint, rfl⟩
    have ⟨_, hgap⟩ := hlag_gap e he he_wint
    have hΔ_nonneg : 0 ≤ ∫ x in Ioi (0 : ℝ), w x *
        (Real.sqrt (1 - e x) - Real.sqrt (1 - optEmissivityWeight ℓ w lam x)) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun x hx =>
        mul_nonneg (le_of_lt (hw_pos x hx)) (sq_nonneg _)
    linarith
  have huniq_e : ∀ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e →
      IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) →
      (∫ x in Ioi (0 : ℝ), w x * e x) = channelOptWeight ℓ w B →
      ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), e x = optEmissivityWeight ℓ w lam x := by
    intro e he he_wint heq
    have ⟨hΔ_int, hgap⟩ := hlag_gap e he he_wint
    have hΔ_nonneg_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun x : ℝ => w x *
          (Real.sqrt (1 - e x) - Real.sqrt (1 - optEmissivityWeight ℓ w lam x)) ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (le_of_lt (hw_pos x hx)) (sq_nonneg _)
    have hΔ_int_zero : (∫ x in Ioi (0 : ℝ), w x *
        (Real.sqrt (1 - e x) - Real.sqrt (1 - optEmissivityWeight ℓ w lam x)) ^ 2) = 0 := by
      have hge0 : 0 ≤ ∫ x in Ioi (0 : ℝ), w x *
          (Real.sqrt (1 - e x) - Real.sqrt (1 - optEmissivityWeight ℓ w lam x)) ^ 2 :=
        integral_nonneg_of_ae hΔ_nonneg_ae
      linarith
    have hΔ_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hΔ_nonneg_ae hΔ_int).mp hΔ_int_zero
    filter_upwards [hΔ_ae_zero, ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx0 hx hxe
    have hsq0 : (Real.sqrt (1 - e x) - Real.sqrt (1 - optEmissivityWeight ℓ w lam x)) ^ 2 = 0 :=
      (mul_eq_zero.mp hx0).resolve_left (ne_of_gt (hw_pos x hx))
    have hsqrt_eq : Real.sqrt (1 - e x) = Real.sqrt (1 - optEmissivityWeight ℓ w lam x) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have h1e : 0 ≤ 1 - e x := by linarith [hxe.2]
    have h1opt : 0 ≤ 1 - optEmissivityWeight ℓ w lam x := by
      linarith [optEmissivityWeight_mem_Icc (ℓ := ℓ) (w := w) (lam := lam) (x := x)]
    have hsq_eq : 1 - e x = 1 - optEmissivityWeight ℓ w lam x := by
      rw [← Real.sq_sqrt h1e, ← Real.sq_sqrt h1opt, hsqrt_eq]
    linarith
  exact ⟨he_opt_feas, he_opt_wint, hopt_val, he_opt_cont, he_opt_supp, huniq_e⟩

/-- **Theorem 3 Part (i) — Closed-form convex optimization** for `planckWeight ξ`. -/
theorem thm3_part_i_opt :
    ∀ (ℓ : ℕ) (ξ B : ℝ), 1 ≤ ℓ → 0 < ξ → 0 < B →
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
          ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), e x = optEmissivity ℓ ξ lam x) := by
  intro ℓ ξ B hℓ hξ hB
  exact channelOptWeight_opt hℓ hB (measurable_planckWeight ξ)
    (fun _ hx => planckWeight_pos hξ hx)
    (planckWeight_continuousOn hξ)
    (planckWeight_integrableOn hξ)
    (planckWeight_div_hankelSq_tendsto_zero_right hℓ hξ)
    (planckWeight_div_hankelSq_tendsto_atTop hℓ hξ)

/-! ### 3. Split Bound, Exponential Convergence, Continuity, Positivity, and FDT Ceiling -/

/-- **Equation (11) split bound**: for every `ℓ ≥ 1`, `ξ > 0`, `B > 0`, `x0 > 0`,
`I_ℓ(ξ; B) ≤ (2 B ξ) / |h_ℓ(x0)|^2 + ∫_{x0}^∞ w_ξ(x) dx`. -/
theorem thm3_split_bound :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (ξ : ℝ), 0 < ξ → ∀ (B : ℝ), 0 < B → ∀ (x0 : ℝ), 0 < x0 →
      channelOpt ℓ ξ B ≤ (2 * B * ξ) / hankelSq ℓ x0 + ∫ x in Ioi x0, planckWeight ξ x := by
  intro ℓ hℓ ξ hξ B hB x0 hx0
  unfold channelOpt channelOptWeight
  refine csSup_le (channelOptWeight_nonempty (le_of_lt hB)) ?_
  rintro _ ⟨e, he, hint, rfl⟩
  have hunion : Ioc (0 : ℝ) x0 ∪ Ioi x0 = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi (le_of_lt hx0)
  have hdisj : Disjoint (Ioc (0 : ℝ) x0) (Ioi x0) := Ioc_disjoint_Ioi_same
  have hsub1 : Ioc (0 : ℝ) x0 ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
  have hsub2 : Ioi x0 ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans hx0 hx
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi (hint.mono_set hsub1) (hint.mono_set hsub2)]
  have hh0 : 0 < hankelSq ℓ x0 := hankelSq_pos_of_pos hℓ hx0
  have hpart1 : (∫ x in Ioc (0 : ℝ) x0, planckWeight ξ x * e x) ≤
      (2 * B * ξ) / hankelSq ℓ x0 := by
    have hconst : IntegrableOn (fun x : ℝ => (2 * ξ / hankelSq ℓ x0) *
        (hankelSq ℓ x * (1 - Real.sqrt (1 - e x)))) (Ioi (0 : ℝ)) :=
      he.2.2.1.const_mul (2 * ξ / hankelSq ℓ x0)
    have hle_pt : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc (0 : ℝ) x0)),
        planckWeight ξ x * e x ≤
          (2 * ξ / hankelSq ℓ x0) * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset hsub1 he.2.1] with x hx hxe
      have hxpos : 0 < x := hx.1
      have hhe : hankelSq ℓ x0 ≤ hankelSq ℓ x := by
        rcases lt_or_eq_of_le hx.2 with hlt | rfl
        · exact le_of_lt (hankelSq_strictAntiOn hℓ hxpos hx0 hlt)
        · exact le_rfl
      have h1le : 1 ≤ hankelSq ℓ x / hankelSq ℓ x0 := (one_le_div hh0).mpr hhe
      have hwe : planckWeight ξ x * e x ≤ ξ * (2 * (1 - Real.sqrt (1 - e x))) :=
        mul_le_mul (planckWeight_le_xi hξ hxpos)
          (emissivity_le_two_mul_one_sub_sqrt hxe.1 hxe.2)
          hxe.1 (le_of_lt hξ)
      have h1s : 0 ≤ 1 - Real.sqrt (1 - e x) := by
        have := Real.sqrt_le_one.mpr (by linarith [hxe.1] : 1 - e x ≤ 1)
        linarith
      calc planckWeight ξ x * e x
          ≤ 2 * ξ * (1 - Real.sqrt (1 - e x)) := by linarith
        _ = (2 * ξ * (1 - Real.sqrt (1 - e x))) * 1 := (mul_one _).symm
        _ ≤ (2 * ξ * (1 - Real.sqrt (1 - e x))) * (hankelSq ℓ x / hankelSq ℓ x0) :=
            mul_le_mul_of_nonneg_left h1le (by positivity)
        _ = (2 * ξ / hankelSq ℓ x0) * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by ring
    have hnn_const : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ (2 * ξ / hankelSq ℓ x0) * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hxe
      have h1s : 0 ≤ 1 - Real.sqrt (1 - e x) := by
        have := Real.sqrt_le_one.mpr (by linarith [hxe.1] : 1 - e x ≤ 1)
        linarith
      have hhx : 0 ≤ hankelSq ℓ x := le_of_lt (hankelSq_pos_of_pos hℓ hx)
      positivity
    calc (∫ x in Ioc (0 : ℝ) x0, planckWeight ξ x * e x)
        ≤ ∫ x in Ioc (0 : ℝ) x0, (2 * ξ / hankelSq ℓ x0) *
            (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) :=
          integral_mono_ae (hint.mono_set hsub1) (hconst.mono_set hsub1) hle_pt
      _ ≤ ∫ x in Ioi (0 : ℝ), (2 * ξ / hankelSq ℓ x0) *
            (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) :=
          setIntegral_mono_set hconst hnn_const (Eventually.of_forall hsub1)
      _ = (2 * ξ / hankelSq ℓ x0) *
            ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) :=
          integral_const_mul _ _
      _ ≤ (2 * ξ / hankelSq ℓ x0) * B :=
          mul_le_mul_of_nonneg_left he.2.2.2 (by positivity)
      _ = (2 * B * ξ) / hankelSq ℓ x0 := by ring
  have hpart2 : (∫ x in Ioi x0, planckWeight ξ x * e x) ≤
      ∫ x in Ioi x0, planckWeight ξ x := by
    refine integral_mono_ae (hint.mono_set hsub2)
      (integrableOn_planckWeight_Ioi hξ (le_of_lt hx0)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae_restrict_of_subset hsub2 he.2.1] with x hx hxe
    have hxpos : 0 < x := lt_trans hx0 hx
    calc planckWeight ξ x * e x
        ≤ planckWeight ξ x * 1 :=
          mul_le_mul_of_nonneg_left hxe.2 (planckWeight_nonneg hξ hxpos)
      _ = planckWeight ξ x := mul_one _
  linarith

lemma factorial_le_doubleFactorial_odd :
    ∀ ℓ : ℕ, 1 ≤ ℓ → Nat.factorial ℓ ≤ Nat.doubleFactorial (2 * ℓ - 1) := by
  intro ℓ hℓ
  induction ℓ with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hih := ih hk1
      have heq : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      rw [heq, Nat.doubleFactorial_add_two, Nat.factorial_succ]
      have hstep : k + 1 ≤ 2 * k - 1 + 2 := by omega
      exact Nat.mul_le_mul hstep hih

lemma pow_div_three_le_doubleFactorial_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((ℓ : ℝ) / 3) ^ ℓ ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by
  have hfac_le_df : (Nat.factorial ℓ : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by
    exact_mod_cast factorial_le_doubleFactorial_odd ℓ hℓ
  have hsum : (ℓ : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) ≤ Real.exp (ℓ : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg ℓ) (ℓ + 1)
    have hmem : ℓ ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self ℓ)
    have h2 : (ℓ : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) ≤
        ∑ k ∈ Finset.range (ℓ + 1), (ℓ : ℝ) ^ k / (Nat.factorial k : ℝ) :=
      Finset.single_le_sum (f := fun k : ℕ => (ℓ : ℝ) ^ k / (Nat.factorial k : ℝ))
        (fun k _ => by positivity) hmem
    exact le_trans h2 h1
  have hexp3 : Real.exp (ℓ : ℝ) ≤ (3 : ℝ) ^ ℓ := by
    have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp (ℓ : ℝ) = Real.exp ((ℓ : ℝ) * 1) := by ring_nf
      _ = (Real.exp 1) ^ ℓ := by rw [Real.exp_natCast_mul]
      _ ≤ (3 : ℝ) ^ ℓ := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 ℓ
  have hfac_pos : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := by positivity
  have hpow3 : (ℓ : ℝ) ^ ℓ / (3 : ℝ) ^ ℓ ≤ (Nat.factorial ℓ : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (ℓ : ℝ) ^ ℓ ≤ (Nat.factorial ℓ : ℝ) * Real.exp (ℓ : ℝ) := by
      have := (div_le_iff₀ hfac_pos).mp hsum
      linarith
    calc (ℓ : ℝ) ^ ℓ ≤ (Nat.factorial ℓ : ℝ) * Real.exp (ℓ : ℝ) := h1
      _ ≤ (Nat.factorial ℓ : ℝ) * (3 : ℝ) ^ ℓ :=
          mul_le_mul_of_nonneg_left hexp3 (le_of_lt hfac_pos)
  rw [div_pow]
  exact le_trans hpow3 hfac_le_df

/-- Exponential decay bound on `channelOpt ℓ ξ B` for all `ℓ ≥ 1`, `ξ > 0`, `B > 0`. -/
lemma channelOpt_exp_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 < B) :
    channelOpt ℓ ξ B ≤
      (2 * B * ξ) * ((ℓ : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ ℓ +
      4 * ξ ^ 2 * (Real.exp (-(1 / (12 * ξ)))) ^ ℓ := by
  set x0 : ℝ := (ℓ : ℝ) / 6
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hx0 : 0 < x0 := by positivity
  have hsplit := thm3_split_bound ℓ hℓ ξ hξ B hB x0 hx0
  have hlead := hankelSq_ge_leading ℓ hℓ x0 hx0
  have hdf := pow_div_three_le_doubleFactorial_odd hℓ
  have hge_hankel : (4 : ℝ) ^ ℓ * (36 / (ℓ : ℝ) ^ 2) ≤ hankelSq ℓ x0 := by
    have hdf2 : ((ℓ : ℝ) / 3) ^ (2 * ℓ) ≤ ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) := by
      rw [pow_mul']
      exact pow_le_pow_left₀ (by positivity) hdf 2
    have hx0_pow : x0 ^ (-(2 * (ℓ : ℤ) + 2)) = (x0 ^ (2 * ℓ + 2))⁻¹ := by
      have hexp : -(2 * (ℓ : ℤ) + 2) = -((2 * ℓ + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast]
    have hprod_eq : ((ℓ : ℝ) / 3) ^ (2 * ℓ) * (x0 ^ (2 * ℓ + 2))⁻¹ =
        (4 : ℝ) ^ ℓ * (36 / (ℓ : ℝ) ^ 2) := by
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
      have hx0_eq : x0 = (ℓ : ℝ) / 6 := rfl
      rw [hx0_eq, pow_add, div_pow, div_pow, div_pow]
      have h6 : (6 : ℝ) ^ (2 * ℓ) = (3 : ℝ) ^ (2 * ℓ) * (4 : ℝ) ^ ℓ := by
        calc (6 : ℝ) ^ (2 * ℓ) = (3 * 2 : ℝ) ^ (2 * ℓ) := by norm_num
          _ = (3 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (2 * ℓ) := mul_pow _ _ _
          _ = (3 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ 2) ^ ℓ := by rw [pow_mul (2 : ℝ)]
          _ = (3 : ℝ) ^ (2 * ℓ) * (4 : ℝ) ^ ℓ := by norm_num
      field_simp [hℓ_ne]
      rw [h6]
      ring
    calc (4 : ℝ) ^ ℓ * (36 / (ℓ : ℝ) ^ 2)
        = ((ℓ : ℝ) / 3) ^ (2 * ℓ) * (x0 ^ (2 * ℓ + 2))⁻¹ := hprod_eq.symm
      _ = ((ℓ : ℝ) / 3) ^ (2 * ℓ) * x0 ^ (-(2 * (ℓ : ℤ) + 2)) := by rw [hx0_pow]
      _ ≤ ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x0 ^ (-(2 * (ℓ : ℤ) + 2)) :=
          mul_le_mul_of_nonneg_right hdf2 (zpow_nonneg (le_of_lt hx0) _)
      _ ≤ hankelSq ℓ x0 := hlead
  have hterm1 : (2 * B * ξ) / hankelSq ℓ x0 ≤
      (2 * B * ξ) * ((ℓ : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ ℓ := by
    have hpos_lhs : 0 < (4 : ℝ) ^ ℓ * (36 / (ℓ : ℝ) ^ 2) := by positivity
    calc (2 * B * ξ) / hankelSq ℓ x0
        ≤ (2 * B * ξ) / ((4 : ℝ) ^ ℓ * (36 / (ℓ : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hpos_lhs hge_hankel
      _ = (2 * B * ξ) * ((ℓ : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ ℓ := by
          rw [one_div, inv_pow]
          have hℓ_ne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
          field_simp [hℓ_ne]
  have hterm2 : (∫ x in Ioi x0, planckWeight ξ x) ≤
      4 * ξ ^ 2 * (Real.exp (-(1 / (12 * ξ)))) ^ ℓ := by
    have h1 := integral_planckWeight_Ioi_le hξ (le_of_lt hx0)
    have hexp_eq : Real.exp (-(x0 / (2 * ξ))) = (Real.exp (-(1 / (12 * ξ)))) ^ ℓ := by
      rw [← Real.exp_natCast_mul]
      congr 1
      dsimp only [x0]
      ring
    rw [hexp_eq] at h1
    exact h1
  linarith

lemma summable_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) ^ k) * r ^ n) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  exact summable_pow_mul_geometric_of_norm_lt_one k hnorm

/-- Exponentially decaying summable majorant for the `Psi` series on any bounded `ξ ≤ ξ_max`. -/
lemma summable_psi_majorant {ξ_max : ℝ} (hξm : 0 < ξ_max) :
    Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 *
        ((2 * Real.pi * ξ_max) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) +
        4 * ξ_max ^ 2 * (Real.exp (-(1 / (12 * ξ_max)))) ^ (n + 1)))) := by
  set r : ℝ := Real.exp (-(1 / (12 * ξ_max)))
  have hr0 : 0 ≤ r := le_of_lt (Real.exp_pos _)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_lt_zero]; positivity)
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 3) * (1 / 4 : ℝ) ^ n) :=
    summable_pow_mul_geom (by norm_num) (by norm_num) 3
  have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2) * (1 / 4 : ℝ) ^ n) :=
    summable_pow_mul_geom (by norm_num) (by norm_num) 2
  have h3 : Summable (fun n : ℕ => ((n : ℝ) ^ 1) * (1 / 4 : ℝ) ^ n) :=
    summable_pow_mul_geom (by norm_num) (by norm_num) 1
  have h4 : Summable (fun n : ℕ => ((n : ℝ) ^ 0) * (1 / 4 : ℝ) ^ n) :=
    summable_pow_mul_geom (by norm_num) (by norm_num) 0
  have h5 : Summable (fun n : ℕ => ((n : ℝ) ^ 1) * r ^ n) :=
    summable_pow_mul_geom hr0 hr1 1
  have h6 : Summable (fun n : ℕ => ((n : ℝ) ^ 0) * r ^ n) :=
    summable_pow_mul_geom hr0 hr1 0
  have hcomb : Summable (fun n : ℕ =>
      (Real.pi * ξ_max / 36) * (2 * ((n : ℝ) ^ 3 * (1 / 4 : ℝ) ^ n) +
        7 * ((n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n) +
        8 * ((n : ℝ) ^ 1 * (1 / 4 : ℝ) ^ n) +
        3 * ((n : ℝ) ^ 0 * (1 / 4 : ℝ) ^ n)) +
      (8 * ξ_max ^ 2 * r) * (2 * ((n : ℝ) ^ 1 * r ^ n) + 3 * ((n : ℝ) ^ 0 * r ^ n))) := by
    refine Summable.add ?_ ?_
    · refine Summable.mul_left _ ?_
      exact (((h1.mul_left 2).add (h2.mul_left 7)).add (h3.mul_left 8)).add (h4.mul_left 3)
    · refine Summable.mul_left _ ?_
      exact (h5.mul_left 2).add (h6.mul_left 3)
  refine hcomb.congr fun n => ?_
  push_cast
  rw [pow_succ, pow_succ]
  ring

/-- Summability of the multipole series for any budget `0 < B ℓ p ≤ π` and `ξ > 0`. -/
lemma summable_psi_series_of_budget
    {B : ℕ → Polarization → ℝ}
    (hB_pos : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, 0 < B ℓ p)
    (hB_le : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, B ℓ p ≤ Real.pi)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (n + 1) ξ (B (n + 1) Polarization.TM) +
         channelOpt (n + 1) ξ (B (n + 1) Polarization.TE))) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_psi_majorant hξ)
  · have h1 := channelOpt_nonneg (ℓ := n + 1) hξ (le_of_lt (hB_pos (n + 1) (by omega) .TM))
    have h2 := channelOpt_nonneg (ℓ := n + 1) hξ (le_of_lt (hB_pos (n + 1) (by omega) .TE))
    positivity
  · have hb_tm := channelOpt_exp_bound (by omega : 1 ≤ n + 1) hξ (hB_pos (n + 1) (by omega) .TM)
    have hb_te := channelOpt_exp_bound (by omega : 1 ≤ n + 1) hξ (hB_pos (n + 1) (by omega) .TE)
    have htm_le : B (n + 1) Polarization.TM ≤ Real.pi := hB_le (n + 1) (by omega) .TM
    have hte_le : B (n + 1) Polarization.TE ≤ Real.pi := hB_le (n + 1) (by omega) .TE
    have htm' : channelOpt (n + 1) ξ (B (n + 1) Polarization.TM) ≤
        (2 * Real.pi * ξ) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) +
        4 * ξ ^ 2 * (Real.exp (-(1 / (12 * ξ)))) ^ (n + 1) := by
      have : (2 * B (n + 1) Polarization.TM * ξ) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) ≤
          (2 * Real.pi * ξ) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) := by gcongr
      linarith
    have hte' : channelOpt (n + 1) ξ (B (n + 1) Polarization.TE) ≤
        (2 * Real.pi * ξ) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) +
        4 * ξ ^ 2 * (Real.exp (-(1 / (12 * ξ)))) ^ (n + 1) := by
      have : (2 * B (n + 1) Polarization.TE * ξ) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) ≤
          (2 * Real.pi * ξ) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) := by gcongr
      linarith
    have hpos : 0 ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    nlinarith

lemma budgetGen_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : Polarization) : 0 < budgetGen ℓ p := by
  unfold budgetGen
  have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  exact div_pos Real.pi_pos this

lemma budgetGen_le_pi {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : Polarization) : budgetGen ℓ p ≤ Real.pi := by
  unfold budgetGen
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  exact div_le_self (le_of_lt Real.pi_pos) h1

lemma budgetNonMag_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : Polarization) : 0 < budgetNonMag ℓ p := by
  cases p <;> unfold budgetNonMag
  · have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    exact div_pos Real.pi_pos this
  · positivity

lemma budgetNonMag_le_pi {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : Polarization) : budgetNonMag ℓ p ≤ Real.pi := by
  cases p <;> unfold budgetNonMag
  · have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    exact div_le_self (le_of_lt Real.pi_pos) h1
  · have h1 : (1 : ℝ) ≤ 2 * (ℓ : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      linarith
    exact div_le_self (le_of_lt Real.pi_pos) h1

/-- Explicit exponential convergence of the `PsiGen` multipole series for every `ξ > 0`. -/
theorem thm3_part_ii_exp_conv :
    ∀ ξ : ℝ, 0 < ξ → ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
      ∀ n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TM) +
         channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TE)) ≤ C * q ^ n := by
  intro ξ hξ
  set r : ℝ := Real.exp (-(1 / (12 * ξ)))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_lt_zero]; positivity)
  set ρ : ℝ := max (1 / 4 : ℝ) r
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt (by norm_num) hr_lt1
  set q : ℝ := (1 + ρ) / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hρ_lt_q : ρ < q := by dsimp only [q]; linarith
  have hq_lt1 : q < 1 := by dsimp only [q]; linarith
  set s : ℝ := ρ / q
  have hs_pos : 0 < s := div_pos hρ_pos hq_pos
  have hs_lt1 : s < 1 := (div_lt_one hq_pos).mpr hρ_lt_q
  let f : ℕ → ℝ := fun m => (((m + 1 : ℕ) : ℝ) ^ 3) * s ^ m
  have hf_sum : Summable f := by
    have h3 := summable_pow_mul_geom (le_of_lt hs_pos) hs_lt1 3
    have h2 := summable_pow_mul_geom (le_of_lt hs_pos) hs_lt1 2
    have h1 := summable_pow_mul_geom (le_of_lt hs_pos) hs_lt1 1
    have h0 := summable_pow_mul_geom (le_of_lt hs_pos) hs_lt1 0
    refine (((h3.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0).congr fun m => ?_
    dsimp only [f]; push_cast; ring
  set K : ℝ := ∑' m : ℕ, f m
  have hK_pos : 0 < K := by
    have h0 : 0 < f 0 := by dsimp only [f]; norm_num
    exact lt_of_lt_of_le h0 (hf_sum.le_tsum 0 fun m _ => by dsimp only [f]; positivity)
  have hf_le_K : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 3) * ρ ^ n ≤ K * q ^ n := by
    intro n
    have hle : f n ≤ K := hf_sum.le_tsum n fun m _ => by dsimp only [f]; positivity
    dsimp only [f, s] at hle
    rw [div_pow] at hle
    have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hqn_pos)
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hqn_pos)] at this
    exact this
  set C : ℝ := (Real.pi * ξ / 3 + 24 * ξ ^ 2) * K
  have hC_pos : 0 < C := by have := Real.pi_pos; positivity
  refine ⟨C, q, hC_pos, hq_pos, hq_lt1, fun n => ?_⟩
  have hbound_p : ∀ p : Polarization,
      channelOpt (n + 1) ξ (budgetGen (n + 1) p) ≤
        ((Real.pi * ξ / 18) * (((n + 1 : ℕ) : ℝ) ^ 2) + 4 * ξ ^ 2) * ρ ^ n := by
    intro p
    have h1 := channelOpt_exp_bound (by omega : 1 ≤ n + 1) hξ (budgetGen_pos (ℓ := n + 1) (by omega) p)
    have hbp : budgetGen (n + 1) p ≤ Real.pi := budgetGen_le_pi (by omega) p
    have h4_le : (1 / 4 : ℝ) ^ (n + 1) ≤ ρ ^ n := by
      calc (1 / 4 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := pow_succ' _ _
        _ ≤ 1 * ρ ^ n := mul_le_mul (by norm_num)
            (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) n) (by positivity) zero_le_one
        _ = ρ ^ n := one_mul _
    have hr_le : r ^ (n + 1) ≤ ρ ^ n := by
      calc r ^ (n + 1) = r * r ^ n := pow_succ' _ _
        _ ≤ 1 * ρ ^ n := mul_le_mul (le_of_lt hr_lt1)
            (pow_le_pow_left₀ (le_of_lt hr_pos) (le_max_right _ _) n) (by positivity) zero_le_one
        _ = ρ ^ n := one_mul _
    have ha : (2 * budgetGen (n + 1) p * ξ) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) ≤
        (Real.pi * ξ / 18) * (((n + 1 : ℕ) : ℝ) ^ 2) * ρ ^ n := by
      have hcoef : (2 * budgetGen (n + 1) p * ξ) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) ≤
          (Real.pi * ξ / 18) * (((n + 1 : ℕ) : ℝ) ^ 2) := by
        have hpos_b : 0 < budgetGen (n + 1) p := budgetGen_pos (by omega) p
        have : 2 * budgetGen (n + 1) p * ξ ≤ 2 * Real.pi * ξ := by nlinarith
        have hsq : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ 2) := sq_nonneg _
        nlinarith
      exact mul_le_mul hcoef h4_le (by positivity) (by have := Real.pi_pos; positivity)
    have hb : 4 * ξ ^ 2 * r ^ (n + 1) ≤ 4 * ξ ^ 2 * ρ ^ n :=
      mul_le_mul_of_nonneg_left hr_le (by positivity)
    linarith
  have htm := hbound_p .TM
  have hte := hbound_p .TE
  have hdeg : (2 * ((n + 1 : ℕ) : ℝ) + 1) ≤ 3 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h1le : (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hdeg0 : 0 ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have hsum_le : channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TM) +
      channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TE) ≤
      ((Real.pi * ξ / 9) * (((n + 1 : ℕ) : ℝ) ^ 2) + 8 * ξ ^ 2) * ρ ^ n := by linarith
  calc (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TM) +
         channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TE))
      ≤ (3 * ((n + 1 : ℕ) : ℝ)) *
          (((Real.pi * ξ / 9) * (((n + 1 : ℕ) : ℝ) ^ 2) + 8 * ξ ^ 2) * ρ ^ n) := by
        have htm0 := channelOpt_nonneg (ℓ := n + 1) hξ (le_of_lt (budgetGen_pos (ℓ := n + 1) (by omega) .TM))
        have hte0 := channelOpt_nonneg (ℓ := n + 1) hξ (le_of_lt (budgetGen_pos (ℓ := n + 1) (by omega) .TE))
        exact mul_le_mul hdeg hsum_le (by linarith) (by positivity)
    _ ≤ (Real.pi * ξ / 3 + 24 * ξ ^ 2) * ((((n + 1 : ℕ) : ℝ) ^ 3) * ρ ^ n) := by
        have hρn : 0 ≤ ρ ^ n := pow_nonneg (le_of_lt hρ_pos) n
        have h8 : 24 * ξ ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ 24 * ξ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 3) := by
          have hn1 : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
          have hcube : ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ 3) := by
            calc ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
              _ ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1le hn1
              _ = (((n + 1 : ℕ) : ℝ) ^ 3) := by ring
          exact mul_le_mul_of_nonneg_left hcube (by positivity)
        have hcoeff : 3 * ((n + 1 : ℕ) : ℝ) *
            ((Real.pi * ξ / 9) * (((n + 1 : ℕ) : ℝ) ^ 2) + 8 * ξ ^ 2) ≤
            (Real.pi * ξ / 3 + 24 * ξ ^ 2) * (((n + 1 : ℕ) : ℝ) ^ 3) := by linarith
        calc (3 * ((n + 1 : ℕ) : ℝ)) *
              (((Real.pi * ξ / 9) * (((n + 1 : ℕ) : ℝ) ^ 2) + 8 * ξ ^ 2) * ρ ^ n)
            = (3 * ((n + 1 : ℕ) : ℝ) *
              ((Real.pi * ξ / 9) * (((n + 1 : ℕ) : ℝ) ^ 2) + 8 * ξ ^ 2)) * ρ ^ n := by ring
          _ ≤ ((Real.pi * ξ / 3 + 24 * ξ ^ 2) * (((n + 1 : ℕ) : ℝ) ^ 3)) * ρ ^ n :=
              mul_le_mul_of_nonneg_right hcoeff hρn
          _ = (Real.pi * ξ / 3 + 24 * ξ ^ 2) * ((((n + 1 : ℕ) : ℝ) ^ 3) * ρ ^ n) := by ring
    _ ≤ (Real.pi * ξ / 3 + 24 * ξ ^ 2) * (K * q ^ n) :=
        mul_le_mul_of_nonneg_left (hf_le_K n) (by have := Real.pi_pos; positivity)
    _ = C * q ^ n := by dsimp only [C]; ring

/-- Monotonicity and local Lipschitz continuity of `ξ ↦ channelOpt ℓ ξ B` on `(0, ∞)`. -/
lemma channelOpt_lipschitz_sq {ℓ : ℕ} {B ξ1 ξ2 : ℝ} (hB : 0 < B) (h1 : 0 < ξ1) (h2 : 0 < ξ2) :
    |channelOpt ℓ ξ2 B - channelOpt ℓ ξ1 B| ≤
      (∫ u in Ioi (0 : ℝ), planckWeight 1 u) * |ξ2 ^ 2 - ξ1 ^ 2| := by
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b →
      0 ≤ channelOpt ℓ b B - channelOpt ℓ a B ∧
      channelOpt ℓ b B - channelOpt ℓ a B ≤
        (∫ u in Ioi (0 : ℝ), planckWeight 1 u) * (b ^ 2 - a ^ 2) := by
    intro a b ha hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hw_le : ∀ x : ℝ, 0 < x → planckWeight a x ≤ planckWeight b x := by
      intro x hx
      unfold planckWeight
      have hxb : 0 < x / b := div_pos hx hb
      have hdiv : x / b ≤ x / a := div_le_div_of_nonneg_left (le_of_lt hx) ha hab
      have hexp : Real.exp (x / b) - 1 ≤ Real.exp (x / a) - 1 := by
        linarith [Real.exp_le_exp.mpr hdiv]
      have hposb : 0 < Real.exp (x / b) - 1 := by linarith [Real.one_lt_exp_iff.mpr hxb]
      exact div_le_div_of_nonneg_left (le_of_lt hx) hposb hexp
    have hlow : channelOpt ℓ a B ≤ channelOpt ℓ b B := by
      unfold channelOpt channelOptWeight
      refine csSup_le (channelOptWeight_nonempty (le_of_lt hB)) ?_
      rintro _ ⟨e, he, hinta, rfl⟩
      have hintb := integrableOn_weight_mul_feasible (fun _ hx => planckWeight_nonneg hb hx)
        (planckWeight_integrableOn hb) he
      calc (∫ x in Ioi (0 : ℝ), planckWeight a x * e x)
          ≤ ∫ x in Ioi (0 : ℝ), planckWeight b x * e x := by
            refine integral_mono_ae hinta hintb ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hxe
            exact mul_le_mul_of_nonneg_right (hw_le x hx) hxe.1
        _ ≤ channelOpt ℓ b B :=
            integral_le_channelOptWeight (fun _ hx => planckWeight_nonneg hb hx)
              (planckWeight_integrableOn hb) he
    have hup : channelOpt ℓ b B ≤
        channelOpt ℓ a B + (∫ u in Ioi (0 : ℝ), planckWeight 1 u) * (b ^ 2 - a ^ 2) := by
      unfold channelOpt channelOptWeight
      refine csSup_le (channelOptWeight_nonempty (le_of_lt hB)) ?_
      rintro _ ⟨e, he, hintb, rfl⟩
      have hinta := integrableOn_weight_mul_feasible (fun _ hx => planckWeight_nonneg ha hx)
        (planckWeight_integrableOn ha) he
      have hdiff_int : IntegrableOn (fun x : ℝ => (planckWeight b x - planckWeight a x) * e x)
          (Ioi (0 : ℝ)) := by
        have := hintb.sub hinta
        refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
        dsimp only [Pi.sub_apply]; ring
      have hdiff_w_int : IntegrableOn (fun x : ℝ => planckWeight b x - planckWeight a x)
          (Ioi (0 : ℝ)) := (planckWeight_integrableOn hb).sub (planckWeight_integrableOn ha)
      have hsplit : (∫ x in Ioi (0 : ℝ), planckWeight b x * e x) =
          (∫ x in Ioi (0 : ℝ), planckWeight a x * e x) +
          (∫ x in Ioi (0 : ℝ), (planckWeight b x - planckWeight a x) * e x) := by
        rw [← integral_add hinta hdiff_int]
        congr 1; ext x; ring
      have h1 : (∫ x in Ioi (0 : ℝ), planckWeight a x * e x) ≤ channelOpt ℓ a B :=
        integral_le_channelOptWeight (fun _ hx => planckWeight_nonneg ha hx)
          (planckWeight_integrableOn ha) he
      have h2 : (∫ x in Ioi (0 : ℝ), (planckWeight b x - planckWeight a x) * e x) ≤
          ∫ x in Ioi (0 : ℝ), (planckWeight b x - planckWeight a x) := by
        refine integral_mono_ae hdiff_int hdiff_w_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hxe
        have hd0 : 0 ≤ planckWeight b x - planckWeight a x := sub_nonneg.mpr (hw_le x hx)
        calc (planckWeight b x - planckWeight a x) * e x
            ≤ (planckWeight b x - planckWeight a x) * 1 :=
              mul_le_mul_of_nonneg_left hxe.2 hd0
          _ = planckWeight b x - planckWeight a x := mul_one _
      have h3 : (∫ x in Ioi (0 : ℝ), (planckWeight b x - planckWeight a x)) =
          (∫ u in Ioi (0 : ℝ), planckWeight 1 u) * (b ^ 2 - a ^ 2) := by
        rw [integral_sub (planckWeight_integrableOn hb) (planckWeight_integrableOn ha),
          integral_planckWeight_scaling hb, integral_planckWeight_scaling ha]
        ring
      unfold channelOpt channelOptWeight at h1
      linarith
    exact ⟨by linarith, by linarith⟩
  rcases le_total ξ1 ξ2 with h12 | h21
  · have ⟨h0, hle⟩ := hmono ξ1 ξ2 h1 h12
    have hsq : 0 ≤ ξ2 ^ 2 - ξ1 ^ 2 := by nlinarith
    rw [abs_of_nonneg h0, abs_of_nonneg hsq]
    exact hle
  · have ⟨h0, hle⟩ := hmono ξ2 ξ1 h2 h21
    have hsq : 0 ≤ ξ1 ^ 2 - ξ2 ^ 2 := by nlinarith
    rw [← abs_neg (channelOpt ℓ ξ2 B - channelOpt ℓ ξ1 B), neg_sub, abs_of_nonneg h0,
      ← abs_neg (ξ2 ^ 2 - ξ1 ^ 2), neg_sub, abs_of_nonneg hsq]
    exact hle

lemma continuousOn_channelOpt {ℓ : ℕ} {B : ℝ} (hB : 0 < B) :
    ContinuousOn (fun ξ : ℝ => channelOpt ℓ ξ B) (Ioi (0 : ℝ)) := by
  intro ξ0 hξ0
  have hξ0_pos : 0 < ξ0 := hξ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set C0 := ∫ u in Ioi (0 : ℝ), planckWeight 1 u
  have hC0_nonneg : 0 ≤ C0 :=
    setIntegral_nonneg measurableSet_Ioi fun _ hu => planckWeight_nonneg one_pos hu
  set M := (C0 + 1) * (3 * ξ0 + 1)
  have hM_pos : 0 < M := by positivity
  set δ := min (ξ0 / 2) (ε / M)
  refine ⟨δ, lt_min (half_pos hξ0_pos) (div_pos hε hM_pos), fun ξ hξ hdist => ?_⟩
  have hξ_pos : 0 < ξ := hξ
  rw [Real.dist_eq] at hdist ⊢
  have hξ_lt : ξ < 2 * ξ0 := by
    have : |ξ - ξ0| < ξ0 / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
    have := (abs_lt.mp this).2
    linarith
  have hlip := channelOpt_lipschitz_sq (ℓ := ℓ) hB hξ0_pos hξ_pos
  have hsq_abs : |ξ ^ 2 - ξ0 ^ 2| = |ξ + ξ0| * |ξ - ξ0| := by
    rw [← abs_mul]; congr 1; ring
  have hsum_le : |ξ + ξ0| ≤ 3 * ξ0 + 1 := by
    rw [abs_of_pos (by linarith : 0 < ξ + ξ0)]
    linarith
  have hdist_lt : |ξ - ξ0| < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
  calc |channelOpt ℓ ξ B - channelOpt ℓ ξ0 B|
      ≤ C0 * |ξ ^ 2 - ξ0 ^ 2| := hlip
    _ = C0 * (|ξ + ξ0| * |ξ - ξ0|) := by rw [hsq_abs]
    _ ≤ (C0 + 1) * ((3 * ξ0 + 1) * |ξ - ξ0|) := by
        have h1 : 0 ≤ |ξ - ξ0| := abs_nonneg _
        have h2 : 0 ≤ |ξ + ξ0| := abs_nonneg _
        have h3 : C0 ≤ C0 + 1 := by linarith
        gcongr
    _ = M * |ξ - ξ0| := by dsimp only [M]; ring
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist_lt hM_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hM_pos)

/-- Strict positivity of `channelOpt ℓ ξ B` for `ℓ ≥ 1`, `ξ > 0`, `B > 0`. -/
lemma channelOpt_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 < B) : 0 < channelOpt ℓ ξ B := by
  have hh_cont : ContinuousOn (hankelSq ℓ) (Icc (1 : ℝ) 2) :=
    (hankelSq_continuousOn ℓ).mono fun x hx => lt_of_lt_of_le one_pos hx.1
  have hh_int : IntegrableOn (hankelSq ℓ) (Icc (1 : ℝ) 2) := hh_cont.integrableOn_Icc
  set H := ∫ x in Icc (1 : ℝ) 2, hankelSq ℓ x
  have hH_pos : 0 < H := by
    have hle : ∀ x ∈ Icc (1 : ℝ) 2, hankelSq ℓ 2 ≤ hankelSq ℓ x := fun x hx => by
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · exact le_of_lt (hankelSq_strictAntiOn hℓ (lt_of_lt_of_le one_pos hx.1) (by norm_num) hlt)
      · exact le_rfl
    have h2pos : 0 < hankelSq ℓ 2 := hankelSq_pos_of_pos hℓ (by norm_num)
    calc (0 : ℝ) < hankelSq ℓ 2 * 1 := by linarith
      _ = ∫ _ in Icc (1 : ℝ) 2, hankelSq ℓ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
          ring
      _ ≤ H := setIntegral_mono_on integrableOn_const hh_int measurableSet_Icc hle
  set δ := min (1 / 2) (B / H)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hB hH_pos)
  have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  set c := δ * (2 - δ)
  have hc_pos : 0 < c := mul_pos hδ_pos (by linarith)
  have hc_le1 : c ≤ 1 := by dsimp only [c]; nlinarith
  let e : ℝ → ℝ := fun x => if x ∈ Icc (1 : ℝ) 2 then c else 0
  have he_meas : Measurable e :=
    Measurable.ite measurableSet_Icc measurable_const measurable_const
  have h1sqrt : ∀ x : ℝ, 1 - Real.sqrt (1 - e x) = if x ∈ Icc (1 : ℝ) 2 then δ else 0 := by
    intro x
    dsimp only [e]
    split_ifs with hx
    · have : 1 - c = (1 - δ) ^ 2 := by dsimp only [c]; ring
      rw [this, Real.sqrt_sq (by linarith)]
      ring
    · simp
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le one_pos hx.1
  have hms12 : MeasurableSet (Icc (1 : ℝ) 2) := measurableSet_Icc
  have hcon_eq : (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) =
      (Icc (1 : ℝ) 2).indicator (fun x : ℝ => δ * hankelSq ℓ x) := by
    ext x
    rw [h1sqrt x]
    by_cases hx : x ∈ Icc (1 : ℝ) 2
    · simp only [hx, ↓reduceIte, indicator_of_mem]; ring
    · simp only [hx, ↓reduceIte, indicator_of_notMem, not_false_eq_true, mul_zero]
  have he_feas : IsFeasibleSpectrum ℓ B e := by
    refine ⟨he_meas, Eventually.of_forall fun _ => ?_, ?_, ?_⟩
    · dsimp only [e]
      split_ifs
      · exact ⟨le_of_lt hc_pos, hc_le1⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · rw [hcon_eq, integrableOn_indicator_iff hms12.nullMeasurableSet, inter_eq_left.mpr hsub]
      exact hh_int.const_mul δ
    · rw [hcon_eq, setIntegral_indicator hms12, inter_eq_right.mpr hsub,
        integral_const_mul]
      calc δ * H ≤ (B / H) * H := mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hH_pos)
        _ = B := div_mul_cancel₀ B (ne_of_gt hH_pos)
  have hw_eq : (fun x : ℝ => planckWeight ξ x * e x) =
      (Icc (1 : ℝ) 2).indicator (fun x : ℝ => c * planckWeight ξ x) := by
    ext x
    dsimp only [e]
    by_cases hx : x ∈ Icc (1 : ℝ) 2
    · simp only [hx, ↓reduceIte, indicator_of_mem]; ring
    · simp only [hx, ↓reduceIte, indicator_of_notMem, not_false_eq_true, mul_zero]
  have hw_le_on : ∀ x ∈ Icc (1 : ℝ) 2,
      c * (1 / (Real.exp (2 / ξ) - 1)) ≤ c * planckWeight ξ x := by
    intro x hx
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hc_pos)
    unfold planckWeight
    have hexp_le : Real.exp (x / ξ) - 1 ≤ Real.exp (2 / ξ) - 1 := by
      linarith [Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx.2 (le_of_lt hξ))]
    have hpos1 : 0 < Real.exp (x / ξ) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr (div_pos (lt_of_lt_of_le one_pos hx.1) hξ)]
    have hpos2 : 0 < Real.exp (2 / ξ) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr (div_pos (by norm_num : (0 : ℝ) < 2) hξ)]
    calc 1 / (Real.exp (2 / ξ) - 1)
        ≤ x / (Real.exp (2 / ξ) - 1) := div_le_div_of_nonneg_right hx.1 (le_of_lt hpos2)
      _ ≤ x / (Real.exp (x / ξ) - 1) :=
          div_le_div_of_nonneg_left (le_trans zero_le_one hx.1) hpos1 hexp_le
  have hpos_val : 0 < ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x := by
    rw [hw_eq, setIntegral_indicator hms12, inter_eq_right.mpr hsub]
    have hpos2 : 0 < Real.exp (2 / ξ) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr (div_pos (by norm_num : (0 : ℝ) < 2) hξ)]
    calc (0 : ℝ) < c * (1 / (Real.exp (2 / ξ) - 1)) * 1 := by positivity
      _ = ∫ _ in Icc (1 : ℝ) 2, c * (1 / (Real.exp (2 / ξ) - 1)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
          ring
      _ ≤ ∫ x in Icc (1 : ℝ) 2, c * planckWeight ξ x :=
          setIntegral_mono_on integrableOn_const
            (((planckWeight_integrableOn hξ).mono_set hsub).const_mul c)
            measurableSet_Icc hw_le_on
  exact lt_of_lt_of_le hpos_val
    (integral_le_channelOptWeight (fun _ hx => planckWeight_nonneg hξ hx)
      (planckWeight_integrableOn hξ) he_feas)

/-- Continuity and positivity of `Psi` for any budget `0 < B ℓ p ≤ π`. -/
lemma continuousOn_and_pos_psi_of_budget
    {B : ℕ → Polarization → ℝ}
    (hB_pos : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, 0 < B ℓ p)
    (hB_le : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, B ℓ p ≤ Real.pi) :
    let PsiB : ℝ → ℝ := fun ξ =>
      (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
        ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOpt (n + 1) ξ (B (n + 1) Polarization.TM) +
           channelOpt (n + 1) ξ (B (n + 1) Polarization.TE))
    ContinuousOn PsiB (Ioi (0 : ℝ)) ∧ ∀ ξ : ℝ, 0 < ξ → 0 < PsiB ξ := by
  intro PsiB
  constructor
  · have hcont_sum : ContinuousOn (fun ξ : ℝ =>
        ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOpt (n + 1) ξ (B (n + 1) Polarization.TM) +
           channelOpt (n + 1) ξ (B (n + 1) Polarization.TE))) (Ioi (0 : ℝ)) := by
      intro ξ0 hξ0
      have hξ0_pos : 0 < ξ0 := hξ0
      set s := Icc (ξ0 / 2) (2 * ξ0)
      have hs_sub : s ⊆ Ioi (0 : ℝ) := fun ξ hξ => lt_of_lt_of_le (half_pos hξ0_pos) hξ.1
      set u : ℕ → ℝ := fun n =>
        (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 *
          ((2 * Real.pi * (2 * ξ0)) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) +
          4 * (2 * ξ0) ^ 2 * (Real.exp (-(1 / (12 * (2 * ξ0))))) ^ (n + 1)))
      have hu_sum : Summable u := summable_psi_majorant (by positivity : 0 < 2 * ξ0)
      have hcont_s : ContinuousOn (fun ξ : ℝ =>
          ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (channelOpt (n + 1) ξ (B (n + 1) Polarization.TM) +
             channelOpt (n + 1) ξ (B (n + 1) Polarization.TE))) s := by
        refine continuousOn_tsum (u := u) (fun n => ?_) hu_sum (fun n ξ hξ => ?_)
        · exact continuousOn_const.mul
            (((continuousOn_channelOpt (hB_pos (n + 1) (Nat.succ_pos n) .TM)).mono hs_sub).add
             ((continuousOn_channelOpt (hB_pos (n + 1) (Nat.succ_pos n) .TE)).mono hs_sub))
        · have hξpos : 0 < ξ := hs_sub hξ
          have hξle : ξ ≤ 2 * ξ0 := hξ.2
          have htm0 := channelOpt_nonneg (ℓ := n + 1) hξpos (le_of_lt (hB_pos (n + 1) (by omega) .TM))
          have hte0 := channelOpt_nonneg (ℓ := n + 1) hξpos (le_of_lt (hB_pos (n + 1) (by omega) .TE))
          rw [Real.norm_of_nonneg (by positivity)]
          have hexp_mono : Real.exp (-(1 / (12 * ξ))) ≤ Real.exp (-(1 / (12 * (2 * ξ0)))) := by
            refine Real.exp_le_exp.mpr ?_
            rw [neg_le_neg_iff]
            exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          have hbound_one : ∀ p : Polarization,
              channelOpt (n + 1) ξ (B (n + 1) p) ≤
                (2 * Real.pi * (2 * ξ0)) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) +
                4 * (2 * ξ0) ^ 2 * (Real.exp (-(1 / (12 * (2 * ξ0))))) ^ (n + 1) := by
            intro p
            have h1 := channelOpt_exp_bound (by omega : 1 ≤ n + 1) hξpos (hB_pos (n + 1) (by omega) p)
            have hbp : B (n + 1) p ≤ Real.pi := hB_le (n + 1) (by omega) p
            have ha : (2 * B (n + 1) p * ξ) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) ≤
                (2 * Real.pi * (2 * ξ0)) * (((n + 1 : ℕ) : ℝ) ^ 2 / 36) * (1 / 4 : ℝ) ^ (n + 1) := by
              have hbm : 2 * B (n + 1) p * ξ ≤ 2 * Real.pi * (2 * ξ0) := by
                have := hB_pos (n + 1) (by omega) p
                nlinarith
              gcongr
            have hb : 4 * ξ ^ 2 * (Real.exp (-(1 / (12 * ξ)))) ^ (n + 1) ≤
                4 * (2 * ξ0) ^ 2 * (Real.exp (-(1 / (12 * (2 * ξ0))))) ^ (n + 1) := by
              have hsq : ξ ^ 2 ≤ (2 * ξ0) ^ 2 := by nlinarith
              have hpow : (Real.exp (-(1 / (12 * ξ)))) ^ (n + 1) ≤
                  (Real.exp (-(1 / (12 * (2 * ξ0))))) ^ (n + 1) :=
                pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_mono (n + 1)
              have h0 : 0 ≤ (Real.exp (-(1 / (12 * ξ)))) ^ (n + 1) := by positivity
              nlinarith
            linarith
          have hpos_coeff : 0 ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
          have htm := hbound_one .TM
          have hte := hbound_one .TE
          dsimp only [u]
          nlinarith
      have hnhds : s ∈ 𝓝 ξ0 := Icc_mem_nhds (half_lt_self hξ0_pos) (by linarith)
      exact (hcont_s.continuousAt hnhds).continuousWithinAt
    have hcont_pre : ContinuousOn (fun ξ : ℝ => 15 / (2 * Real.pi ^ 4 * ξ ^ 4)) (Ioi (0 : ℝ)) := by
      refine ContinuousOn.div continuousOn_const
        (continuousOn_const.mul (continuousOn_pow 4)) fun ξ hξ => ?_
      have hξ_pos : 0 < ξ := hξ
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    exact hcont_pre.mul hcont_sum
  · intro ξ hξ
    have hsum := summable_psi_series_of_budget hB_pos hB_le hξ
    have h0pos : 0 < (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (0 + 1) ξ (B (0 + 1) Polarization.TM) +
         channelOpt (0 + 1) ξ (B (0 + 1) Polarization.TE)) := by
      have htm := channelOpt_pos le_rfl hξ (hB_pos 1 le_rfl .TM)
      have hte := channelOpt_pos le_rfl hξ (hB_pos 1 le_rfl .TE)
      positivity
    have hnonneg : ∀ n : ℕ, 0 ≤ (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (n + 1) ξ (B (n + 1) Polarization.TM) +
         channelOpt (n + 1) ξ (B (n + 1) Polarization.TE)) := by
      intro n
      have htm := channelOpt_nonneg (ℓ := n + 1) hξ (le_of_lt (hB_pos (n + 1) (Nat.succ_pos n) .TM))
      have hte := channelOpt_nonneg (ℓ := n + 1) hξ (le_of_lt (hB_pos (n + 1) (Nat.succ_pos n) .TE))
      positivity
    have htsum_pos : 0 < ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (n + 1) ξ (B (n + 1) Polarization.TM) +
         channelOpt (n + 1) ξ (B (n + 1) Polarization.TE)) :=
      lt_of_lt_of_le h0pos (hsum.le_tsum 0 fun n _ => hnonneg n)
    have hpre_pos : 0 < 15 / (2 * Real.pi ^ 4 * ξ ^ 4) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    exact mul_pos hpre_pos htsum_pos

/-- **Theorem 3 Part (ii) — Continuity and Positivity** on `(0, ∞)`. -/
theorem thm3_part_ii_cont_pos :
    ContinuousOn PsiGen (Ioi (0 : ℝ)) ∧ ContinuousOn PsiNonMag (Ioi (0 : ℝ)) ∧
      (∀ ξ : ℝ, 0 < ξ → 0 < PsiGen ξ ∧ 0 < PsiNonMag ξ) := by
  have hgen := continuousOn_and_pos_psi_of_budget
    (fun _ hℓ p => budgetGen_pos hℓ p) (fun _ hℓ p => budgetGen_le_pi hℓ p)
  have hnm := continuousOn_and_pos_psi_of_budget
    (fun _ hℓ p => budgetNonMag_pos hℓ p) (fun _ hℓ p => budgetNonMag_le_pi hℓ p)
  exact ⟨hgen.1, hnm.1, fun ξ hξ => ⟨hgen.2 ξ hξ, hnm.2 ξ hξ⟩⟩

/-! ### 3b. Universal FDT Power Ceiling (`thm3_part_i_fdt_gen` & `thm3_part_i_fdt_nonmag`) -/

/-- Equivalence decomposing `MultipoleChannel` by degree `n = ℓ - 1`, azimuthal index `|m| ≤ n+1`,
and polarization. -/
def multipoleChannelEquiv :
    MultipoleChannel ≃ Σ n : ℕ, {m : ℤ // m.natAbs ≤ n + 1} × Polarization where
  toFun α := ⟨α.ell - 1, ⟨α.m, by have := α.ell_pos; have := α.m_le; omega⟩, α.pol⟩
  invFun p := ⟨p.1 + 1, Nat.succ_pos p.1, p.2.1.1, p.2.1.2, p.2.2⟩
  left_inv α := by
    cases α with
    | mk ell ell_pos m m_le pol =>
      simp [Nat.sub_add_cancel ell_pos]
  right_inv p := by
    rcases p with ⟨n, ⟨m, hm⟩, pol⟩
    simp

instance instFintypePolarization : Fintype Polarization where
  elems := {Polarization.TM, Polarization.TE}
  complete p := by cases p <;> simp

instance instFintypeAzimuthal (k : ℕ) : Fintype {m : ℤ // m.natAbs ≤ k} :=
  Fintype.subtype (Finset.Icc (-(k : ℤ)) (k : ℤ)) fun m => by
    simp only [Finset.mem_Icc]
    omega

lemma card_azimuthal (k : ℕ) : Fintype.card {m : ℤ // m.natAbs ≤ k} = 2 * k + 1 := by
  have hcard : Fintype.card {m : ℤ // m.natAbs ≤ k} = (Finset.Icc (-(k : ℤ)) (k : ℤ)).card :=
    Fintype.card_of_subtype (Finset.Icc (-(k : ℤ)) (k : ℤ)) fun m => by
      simp only [Finset.mem_Icc]
      omega
  rw [hcard, Int.card_Icc]
  omega

instance instCountableMultipoleChannel : Countable MultipoleChannel :=
  multipoleChannelEquiv.countable_iff.mpr inferInstance

lemma summable_and_tsum_multipoleChannel {f : ℕ → Polarization → ℝ}
    (hf_nonneg : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, 0 ≤ f ℓ p)
    (hsum : Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * (f (n + 1) Polarization.TM + f (n + 1) Polarization.TE))) :
    Summable (fun α : MultipoleChannel => f α.ell α.pol) ∧
      (∑' α : MultipoleChannel, f α.ell α.pol) =
        ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (f (n + 1) Polarization.TM + f (n + 1) Polarization.TE) := by
  let g : (Σ n : ℕ, {m : ℤ // m.natAbs ≤ n + 1} × Polarization) → ℝ :=
    fun p => f (p.1 + 1) p.2.2
  have hfiber : ∀ n : ℕ,
      (∑' x : {m : ℤ // m.natAbs ≤ n + 1} × Polarization, g ⟨n, x⟩) =
        (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (f (n + 1) Polarization.TM + f (n + 1) Polarization.TE) := by
    intro n
    rw [tsum_fintype, Fintype.sum_prod_type]
    have hinner : ∀ m : {m : ℤ // m.natAbs ≤ n + 1},
        (∑ p : Polarization, g ⟨n, m, p⟩) =
          f (n + 1) Polarization.TM + f (n + 1) Polarization.TE := by
      intro m
      change ∑ p ∈ ({Polarization.TM, Polarization.TE} : Finset Polarization), f (n + 1) p = _
      rw [Finset.sum_pair (by decide)]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_azimuthal, nsmul_eq_mul]
    push_cast
    ring
  dsimp only [g] at hfiber
  have hg_sum : Summable g := by
    refine summable_sigma_of_nonneg
      (fun (p : Σ n : ℕ, {m : ℤ // m.natAbs ≤ n + 1} × Polarization) =>
        hf_nonneg (p.1 + 1) (Nat.succ_pos p.1) p.2.2) |>.mpr ?_
    refine ⟨fun n => hasSum_fintype _ |>.summable, ?_⟩
    simpa only [hfiber] using hsum
  have hg_tsum : (∑' p, g p) =
      ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (f (n + 1) Polarization.TM + f (n + 1) Polarization.TE) := by
    rw [hg_sum.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
    dsimp only [g]
    simp_rw [hfiber]
  have heq : (fun α : MultipoleChannel => f α.ell α.pol) = g ∘ multipoleChannelEquiv := by
    ext α
    change f α.ell α.pol = f (α.ell - 1 + 1) α.pol
    rw [Nat.sub_add_cancel α.ell_pos]
  rw [heq]
  exact ⟨multipoleChannelEquiv.summable_iff.mpr hg_sum,
    (multipoleChannelEquiv.tsum_eq g).trans hg_tsum⟩

/-- Core FDT ceiling for any budget `0 < B ℓ p ≤ π`. -/
lemma fdt_power_bound_of_budget
    {B : ℕ → Polarization → ℝ}
    (hB_pos : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, 0 < B ℓ p)
    (hB_le : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, B ℓ p ≤ Real.pi)
    {R hbar kB c T : ℝ} {e : MultipoleChannel → ℝ → ℝ}
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT : 0 < T)
    (he : ∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) :
    radiatedPower R hbar kB c T e ≤
      4 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 4 *
        ((15 / (2 * Real.pi ^ 4 * (thermalSize R kB T hbar c) ^ 4)) *
          ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (channelOpt (n + 1) (thermalSize R kB T hbar c) (B (n + 1) Polarization.TM) +
             channelOpt (n + 1) (thermalSize R kB T hbar c) (B (n + 1) Polarization.TE))) := by
  set ξ := thermalSize R kB T hbar c
  have hξ : 0 < ξ := by unfold ξ thermalSize; positivity
  set S : ℝ := ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
    (channelOpt (n + 1) ξ (B (n + 1) Polarization.TM) +
     channelOpt (n + 1) ξ (B (n + 1) Polarization.TE))
  have hpref : 4 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 4 *
      (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) = hbar * c ^ 2 / (2 * Real.pi * R ^ 2) := by
    unfold stefanBoltzmannConst
    dsimp only [ξ, thermalSize]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [ne_of_gt hR, ne_of_gt hhbar, ne_of_gt hkB, ne_of_gt hc, ne_of_gt hT, hpi]
    ring
  rw [← mul_assoc, hpref]
  have hcov : radiatedPower R hbar kB c T e =
      (hbar * c ^ 2 / (2 * Real.pi * R ^ 2)) *
        ∫ x in Ioi (0 : ℝ), planckWeight ξ x * (∑' α : MultipoleChannel, e α x) := by
    unfold radiatedPower
    have ha : 0 < c / R := div_pos hc hR
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun ω : ℝ => (1 / (2 * Real.pi)) * modalEnergy hbar kB T ω *
        (∑' α : MultipoleChannel, e α (ω * R / c))) (0 : ℝ) ha
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hmul := congrArg (fun t => (c / R) * t) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul] at hmul
    rw [← hmul, ← integral_const_mul, ← integral_const_mul]
    congr 1
    ext x
    have hnotT : ¬ T ≤ 0 := not_le.mpr hT
    unfold modalEnergy planckWeight
    simp only [hnotT, ↓reduceIte]
    have harg : (c / R) * x * R / c = x := by
      field_simp [ne_of_gt hR, ne_of_gt hc]
    have hexp_arg : hbar * ((c / R) * x) / (kB * T) = x / ξ := by
      dsimp only [ξ, thermalSize]
      field_simp [ne_of_gt hR, ne_of_gt hhbar, ne_of_gt hkB, ne_of_gt hc, ne_of_gt hT]
    rw [harg, hexp_arg]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [ne_of_gt hR, ne_of_gt hhbar, ne_of_gt hc, hpi]
  rw [hcov]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_n := summable_psi_series_of_budget hB_pos hB_le hξ
  have ⟨hsum_opt, htsum_opt⟩ := summable_and_tsum_multipoleChannel
    (f := fun ℓ p => channelOpt ℓ ξ (B ℓ p))
    (fun ℓ hℓ p => channelOpt_nonneg (ℓ := ℓ) hξ (le_of_lt (hB_pos ℓ hℓ p)))
    hsum_n
  have hS_nonneg : 0 ≤ S := by
    dsimp only [S]
    rw [← htsum_opt]
    exact tsum_nonneg fun α => channelOpt_nonneg (ℓ := α.ell) hξ (le_of_lt (hB_pos α.ell α.ell_pos α.pol))
  let F_en : MultipoleChannel → ℝ → ENNReal := fun α x =>
    ENNReal.ofReal (planckWeight ξ x * e α x)
  let G_en : ℝ → ENNReal := fun x => ∑' α : MultipoleChannel, F_en α x
  have hF_meas : ∀ α : MultipoleChannel, Measurable (F_en α) := fun α =>
    ((measurable_planckWeight ξ).mul (he α).1).ennreal_ofReal
  have hlint_eq : (∫⁻ x in Ioi (0 : ℝ), G_en x) =
      ∑' α : MultipoleChannel, ∫⁻ x in Ioi (0 : ℝ), F_en α x :=
    MeasureTheory.lintegral_tsum fun α => (hF_meas α).aemeasurable
  have hlint_le : (∫⁻ x in Ioi (0 : ℝ), G_en x) ≤ ENNReal.ofReal S := by
    rw [hlint_eq]
    have hterm_le : ∀ α : MultipoleChannel,
        (∫⁻ x in Ioi (0 : ℝ), F_en α x) ≤ ENNReal.ofReal (channelOpt α.ell ξ (B α.ell α.pol)) := by
      intro α
      have hint_α := integrableOn_weight_mul_feasible (fun _ hx => planckWeight_nonneg hξ hx)
        (planckWeight_integrableOn hξ) (he α)
      have hnn_α : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun x : ℝ => planckWeight ξ x * e α x) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, (he α).2.1] with x hx hxe
        exact mul_nonneg (planckWeight_nonneg hξ hx) hxe.1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_α hnn_α]
      exact ENNReal.ofReal_le_ofReal
        (integral_le_channelOptWeight (fun _ hx => planckWeight_nonneg hξ hx)
          (planckWeight_integrableOn hξ) (he α))
    have hnn_opt : ∀ α : MultipoleChannel, 0 ≤ channelOpt α.ell ξ (B α.ell α.pol) := fun α =>
      channelOpt_nonneg hξ (le_of_lt (hB_pos α.ell α.ell_pos α.pol))
    calc (∑' α : MultipoleChannel, ∫⁻ x in Ioi (0 : ℝ), F_en α x)
        ≤ ∑' α : MultipoleChannel, ENNReal.ofReal (channelOpt α.ell ξ (B α.ell α.pol)) :=
          tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' α : MultipoleChannel, channelOpt α.ell ξ (B α.ell α.pol)) :=
          (ENNReal.ofReal_tsum_of_nonneg hnn_opt hsum_opt).symm
      _ = ENNReal.ofReal S := by dsimp only [S]; rw [htsum_opt]
  have hG_meas : Measurable G_en := by
    have heq : G_en = fun x => ⨆ s : Finset MultipoleChannel, ∑ α ∈ s, F_en α x := by
      ext x; exact tsum_eq_iSup_sum
    rw [heq]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun α _ => hF_meas α
  have hlint_lt_top : (∫⁻ x in Ioi (0 : ℝ), G_en x) < ⊤ :=
    lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hG_ae_fin : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), G_en x < ⊤ :=
    ae_lt_top hG_meas (ne_of_lt hlint_lt_top)
  have h_all_ae : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ α : MultipoleChannel, 0 ≤ e α x ∧ e α x ≤ 1 :=
    ae_all_iff.mpr fun α => (he α).2.1
  have hae_eq : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      planckWeight ξ x * (∑' α : MultipoleChannel, e α x) = (G_en x).toReal := by
    filter_upwards [hG_ae_fin, ae_restrict_mem measurableSet_Ioi, h_all_ae] with x hxfin hx hxe
    have hsum_f : Summable (fun α : MultipoleChannel => planckWeight ξ x * e α x) := by
      have hne_top : (∑' α : MultipoleChannel, ENNReal.ofReal (planckWeight ξ x * e α x)) ≠ ⊤ :=
        ne_of_lt hxfin
      exact ENNReal.summable_toReal hne_top |>.congr fun α =>
        ENNReal.toReal_ofReal (mul_nonneg (planckWeight_nonneg hξ hx) (hxe α).1)
    rw [← tsum_mul_left]
    dsimp only [G_en, F_en]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun α => mul_nonneg (planckWeight_nonneg hξ hx) (hxe α).1) hsum_f]
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun α =>
      mul_nonneg (planckWeight_nonneg hξ hx) (hxe α).1)]
  rw [integral_congr_ae hae_eq]
  rw [integral_toReal hG_meas.aemeasurable hG_ae_fin]
  exact ENNReal.toReal_le_of_le_ofReal hS_nonneg hlint_le

/-- **Theorem 3 Part (i) — Universal FDT power ceiling (general passive class)**. -/
theorem thm3_part_i_fdt_gen :
    ∀ (R hbar kB c T : ℝ) (e : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (budgetGen α.ell α.pol) (e α)) →
      radiatedPower R hbar kB c T e ≤
        4 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 4 *
          PsiGen (thermalSize R kB T hbar c) := by
  intro R hbar kB c T e hR hhbar hkB hc hT he
  exact fdt_power_bound_of_budget
    (fun _ hℓ p => budgetGen_pos hℓ p) (fun _ hℓ p => budgetGen_le_pi hℓ p)
    hR hhbar hkB hc hT he

/-- **Theorem 3 Part (i) — Universal FDT power ceiling (non-magnetic class)**. -/
theorem thm3_part_i_fdt_nonmag :
    ∀ (R hbar kB c T : ℝ) (e : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T →
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (budgetNonMag α.ell α.pol) (e α)) →
      radiatedPower R hbar kB c T e ≤
        4 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 4 *
          PsiNonMag (thermalSize R kB T hbar c) := by
  intro R hbar kB c T e hR hhbar hkB hc hT he
  exact fdt_power_bound_of_budget
    (fun _ hℓ p => budgetNonMag_pos hℓ p) (fun _ hℓ p => budgetNonMag_le_pi hℓ p)
    hR hhbar hkB hc hT he

/-! ### 4. Exact `M_5` Characterization, Small-`ξ` `R^3 T^5` Law, Critical Radius, and Boundedness -/

/-- Exact characterization of `M_5`: unique positive root `u_5 = 5 (1 - e^{-u_5})` attaining `M_5`. -/
theorem thm3_part_iii_M5_char :
    (∃! u5 : ℝ, 0 < u5 ∧ u5 = 5 * (1 - Real.exp (-u5))) ∧
    (∀ u5 : ℝ, 0 < u5 → u5 = 5 * (1 - Real.exp (-u5)) →
      u5 ^ 5 / (Real.exp u5 - 1) = M5Const) := by
  let h : ℝ → ℝ := fun u => u - 5 * (1 - Real.exp (-u))
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (1 - 5 * Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have h2 : HasDerivAt (fun x : ℝ => 5 * (1 - Real.exp (-x))) (5 * Real.exp (-u)) u := by
      have := ((hasDerivAt_const u (1 : ℝ)).sub h1).const_mul 5
      convert this using 1; ring
    exact (hasDerivAt_id u).sub h2
  have hh_cont : Continuous h := by
    dsimp only [h]; fun_prop
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog5_lt5 : Real.log 5 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_le_exp (5 : ℝ)]
  have hh0 : h 0 = 0 := by dsimp only [h]; norm_num
  have hh_anti : StrictAntiOn h (Icc (0 : ℝ) (Real.log 5)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hh_cont.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hh_deriv u).deriv]
    have hexp_lt : Real.exp u < 5 := by
      have := Real.exp_lt_exp.mpr hu.2
      rwa [Real.exp_log (by norm_num)] at this
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have h1 : 1 < 5 * (Real.exp u)⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div hexp_pos]
      exact hexp_lt
    linarith
  have hh_mono : StrictMonoOn h (Ici (Real.log 5)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hh_cont.continuousOn fun u hu => ?_
    rw [interior_Ici] at hu
    rw [(hh_deriv u).deriv]
    have hexp_gt : 5 < Real.exp u := by
      have := Real.exp_lt_exp.mpr hu
      rwa [Real.exp_log (by norm_num)] at this
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have h1 : 5 * (Real.exp u)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hexp_pos]
      exact hexp_gt
    linarith
  have hh_log5_neg : h (Real.log 5) < 0 := by
    rw [← hh0]
    exact hh_anti ⟨le_rfl, le_of_lt hlog5_pos⟩ ⟨le_of_lt hlog5_pos, le_rfl⟩ hlog5_pos
  have hh_5_pos : 0 < h 5 := by
    dsimp only [h]
    have : 0 < Real.exp (-5 : ℝ) := Real.exp_pos _
    linarith
  have h0_mem : (0 : ℝ) ∈ Icc (h (Real.log 5)) (h 5) := ⟨le_of_lt hh_log5_neg, le_of_lt hh_5_pos⟩
  rcases intermediate_value_Icc (le_of_lt hlog5_lt5) hh_cont.continuousOn h0_mem with
    ⟨u5, hu5_mem, hu5_zero⟩
  have hu5_pos : 0 < u5 := lt_of_lt_of_le hlog5_pos hu5_mem.1
  have hu5_eq : u5 = 5 * (1 - Real.exp (-u5)) := sub_eq_zero.mp hu5_zero
  have huniq : ∃! u : ℝ, 0 < u ∧ u = 5 * (1 - Real.exp (-u)) := by
    refine ⟨u5, ⟨hu5_pos, hu5_eq⟩, ?_⟩
    rintro u ⟨hu_pos, hu_eq⟩
    have hhu : h u = 0 := sub_eq_zero.mpr hu_eq
    have hu_ge : Real.log 5 ≤ u := by
      by_contra hlt
      push Not at hlt
      have hneg : h u < 0 := by
        rw [← hh0]
        exact hh_anti ⟨le_rfl, le_of_lt hlog5_pos⟩ ⟨le_of_lt hu_pos, le_of_lt hlt⟩ hu_pos
      linarith
    exact hh_mono.injOn hu_ge hu5_mem.1 (by linarith)
  refine ⟨huniq, fun u hu_pos hu_eq => ?_⟩
  rcases exists_attains_M5 with ⟨u_opt, hu_opt_pos, hu_opt_eq⟩
  let f : ℝ → ℝ := fun x => x ^ 5 / (Real.exp x - 1)
  have hf_deriv : HasDerivAt f
      ((5 * u_opt ^ 4 * (Real.exp u_opt - 1) - u_opt ^ 5 * Real.exp u_opt) /
        (Real.exp u_opt - 1) ^ 2) u_opt := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * u_opt ^ 4) u_opt := by
      simpa using hasDerivAt_pow 5 u_opt
    have h2 : HasDerivAt (fun x : ℝ => Real.exp x - 1) (Real.exp u_opt) u_opt := by
      simpa using (Real.hasDerivAt_exp u_opt).sub_const 1
    have hden : Real.exp u_opt - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hu_opt_pos]
    exact h1.div h2 hden
  have hmax : IsLocalMax f u_opt := by
    refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu_opt_pos) fun x hx => ?_
    dsimp only [f]
    rw [hu_opt_eq]
    exact pow_five_div_exp_sub_one_le_M5 hx
  have hd0 : deriv f u_opt = 0 := hmax.deriv_eq_zero
  rw [hf_deriv.deriv] at hd0
  have hden_pos : 0 < (Real.exp u_opt - 1) ^ 2 := by
    have : 0 < Real.exp u_opt - 1 := by linarith [Real.one_lt_exp_iff.mpr hu_opt_pos]
    positivity
  have hnum0 : 5 * u_opt ^ 4 * (Real.exp u_opt - 1) - u_opt ^ 5 * Real.exp u_opt = 0 :=
    (div_eq_zero_iff.mp hd0).resolve_right (ne_of_gt hden_pos)
  have hu_opt_root : u_opt = 5 * (1 - Real.exp (-u_opt)) := by
    have hfac : u_opt ^ 4 * Real.exp u_opt * (5 * (1 - Real.exp (-u_opt)) - u_opt) = 0 := by
      have hexp_inv : Real.exp u_opt * Real.exp (-u_opt) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have : u_opt ^ 4 * Real.exp u_opt * (5 * (1 - Real.exp (-u_opt)) - u_opt) =
          5 * u_opt ^ 4 * (Real.exp u_opt - 1) - u_opt ^ 5 * Real.exp u_opt := by
        calc u_opt ^ 4 * Real.exp u_opt * (5 * (1 - Real.exp (-u_opt)) - u_opt)
            = 5 * u_opt ^ 4 * (Real.exp u_opt - Real.exp u_opt * Real.exp (-u_opt)) -
                u_opt ^ 5 * Real.exp u_opt := by ring
          _ = 5 * u_opt ^ 4 * (Real.exp u_opt - 1) - u_opt ^ 5 * Real.exp u_opt := by rw [hexp_inv]
      rw [this, hnum0]
    have hpre_ne : u_opt ^ 4 * Real.exp u_opt ≠ 0 := ne_of_gt (by positivity)
    have hzero := (mul_eq_zero.mp hfac).resolve_left hpre_ne
    linarith
  have hu_eq_opt : u = u_opt := huniq.unique ⟨hu_pos, hu_eq⟩ ⟨hu_opt_pos, hu_opt_root⟩
  rw [hu_eq_opt]
  exact hu_opt_eq

/-- Exact upper bound for `ℓ = 1`: `I_1(ξ; B) ≤ 2 B M_5 ξ^5` for ALL `ξ > 0`, `B > 0`. -/
lemma channelOpt_one_le {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 < B) :
    channelOpt 1 ξ B ≤ 2 * B * M5Const * ξ ^ 5 := by
  unfold channelOpt channelOptWeight
  refine csSup_le (channelOptWeight_nonempty (le_of_lt hB)) ?_
  rintro _ ⟨e, he, hint, rfl⟩
  have hconst : IntegrableOn (fun x : ℝ => (2 * M5Const * ξ ^ 5) *
      (hankelSq 1 x * (1 - Real.sqrt (1 - e x)))) (Ioi (0 : ℝ)) :=
    he.2.2.1.const_mul (2 * M5Const * ξ ^ 5)
  have hpt : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), planckWeight ξ x * e x ≤
      (2 * M5Const * ξ ^ 5) * (hankelSq 1 x * (1 - Real.sqrt (1 - e x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hxe
    have hlead := hankelSq_ge_leading 1 le_rfl x hx
    have h1df : Nat.doubleFactorial (2 * 1 - 1) = 1 := by norm_num
    rw [h1df] at hlead
    have hge4 : x ^ (-(4 : ℤ)) ≤ hankelSq 1 x := by
      simpa using hlead
    have hquot : planckWeight ξ x / hankelSq 1 x ≤ M5Const * ξ ^ 5 := by
      have hx4 : 0 < x ^ (-(4 : ℤ)) := zpow_pos hx _
      calc planckWeight ξ x / hankelSq 1 x
          ≤ planckWeight ξ x / x ^ (-(4 : ℤ)) :=
            div_le_div_of_nonneg_left (planckWeight_nonneg hξ hx) hx4 hge4
        _ = ξ ^ 5 * ((x / ξ) ^ 5 / (Real.exp (x / ξ) - 1)) := by
            unfold planckWeight
            rw [zpow_neg, zpow_ofNat, div_inv_eq_mul]
            have hξ_ne : ξ ≠ 0 := ne_of_gt hξ
            field_simp [hξ_ne]
        _ ≤ ξ ^ 5 * M5Const :=
            mul_le_mul_of_nonneg_left (pow_five_div_exp_sub_one_le_M5 (div_pos hx hξ)) (by positivity)
        _ = M5Const * ξ ^ 5 := mul_comm _ _
    have hh1 : 0 < hankelSq 1 x := hankelSq_pos_of_pos le_rfl hx
    have hw_le : planckWeight ξ x ≤ M5Const * ξ ^ 5 * hankelSq 1 x :=
      (div_le_iff₀ hh1).mp hquot
    have he_le := emissivity_le_two_mul_one_sub_sqrt hxe.1 hxe.2
    have hM5 : 0 < M5Const := M5Const_pos
    calc planckWeight ξ x * e x
        ≤ (M5Const * ξ ^ 5 * hankelSq 1 x) * (2 * (1 - Real.sqrt (1 - e x))) :=
          mul_le_mul hw_le he_le hxe.1 (by positivity)
      _ = (2 * M5Const * ξ ^ 5) * (hankelSq 1 x * (1 - Real.sqrt (1 - e x))) := by ring
  calc (∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x)
      ≤ ∫ x in Ioi (0 : ℝ), (2 * M5Const * ξ ^ 5) *
          (hankelSq 1 x * (1 - Real.sqrt (1 - e x))) :=
        integral_mono_ae hint hconst hpt
    _ = (2 * M5Const * ξ ^ 5) *
          ∫ x in Ioi (0 : ℝ), hankelSq 1 x * (1 - Real.sqrt (1 - e x)) :=
        integral_const_mul _ _
    _ ≤ (2 * M5Const * ξ ^ 5) * B :=
        mul_le_mul_of_nonneg_left he.2.2.2 (by have := M5Const_pos; positivity)
    _ = 2 * B * M5Const * ξ ^ 5 := by ring

lemma factorial_odd_le_sq_doubleFactorial_odd :
    ∀ ℓ : ℕ, 1 ≤ ℓ → Nat.factorial (2 * ℓ - 1) ≤ (Nat.doubleFactorial (2 * ℓ - 1)) ^ 2 := by
  intro ℓ hℓ
  induction ℓ with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hih := ih hk1
      have heq1 : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      rw [heq1, Nat.doubleFactorial_add_two, Nat.factorial_succ, Nat.factorial_succ]
      have hle : 2 * k - 1 + 1 ≤ 2 * k - 1 + 2 := by omega
      calc (2 * k - 1 + 2) * ((2 * k - 1 + 1) * Nat.factorial (2 * k - 1))
          ≤ (2 * k - 1 + 2) * ((2 * k - 1 + 2) * (Nat.doubleFactorial (2 * k - 1)) ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hle hih)
        _ = ((2 * k - 1 + 2) * Nat.doubleFactorial (2 * k - 1)) ^ 2 := by ring

lemma pow_div_exp_sub_one_le_factorial {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 < u) :
    u ^ m / (Real.exp u - 1) ≤ (Nat.factorial m : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hu) (m + 1)
  have h0mem : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  have hmmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have h0m : (0 : ℕ) ≠ m := by omega
  have hpair : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hge : (u ^ 0 / (Nat.factorial 0 : ℝ)) + (u ^ m / (Nat.factorial m : ℝ)) ≤
      ∑ k ∈ Finset.range (m + 1), u ^ k / (Nat.factorial k : ℝ) := by
    rw [← Finset.sum_pair (f := fun k : ℕ => u ^ k / (Nat.factorial k : ℝ)) h0m]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpair fun k _ _ => by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hge
  have hexp_ge : u ^ m / (Nat.factorial m : ℝ) ≤ Real.exp u - 1 := by linarith
  have hpos : 0 < Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.mpr hu]
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have h1 := (div_le_iff₀ hfac_pos).mp hexp_ge
  linarith

/-- Polynomial-in-`ℓ` upper bound for every multipole `ℓ ≥ 1`:
`I_ℓ(ξ; B) ≤ 2 B (2ℓ+3)(2ℓ+2)(2ℓ+1)(2ℓ) ξ^{2ℓ+3}`. -/
lemma channelOpt_higher_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 < B) :
    channelOpt ℓ ξ B ≤
      2 * B * ((2 * ℓ + 3 : ℝ) * (2 * ℓ + 2) * (2 * ℓ + 1) * (2 * ℓ)) * ξ ^ (2 * ℓ + 3) := by
  set P : ℝ := (2 * ℓ + 3 : ℝ) * (2 * ℓ + 2) * (2 * ℓ + 1) * (2 * ℓ)
  have hP_pos : 0 < P := by
    have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    dsimp only [P]; positivity
  have hratio : (Nat.factorial (2 * ℓ + 3) : ℝ) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) ≤ P := by
    have hfac_expand : Nat.factorial (2 * ℓ + 3) =
        (2 * ℓ + 3) * (2 * ℓ + 2) * (2 * ℓ + 1) * (2 * ℓ) * Nat.factorial (2 * ℓ - 1) := by
      set m := 2 * ℓ - 1
      have hm1 : 2 * ℓ = m + 1 := by omega
      have hm2 : 2 * ℓ + 1 = m + 2 := by omega
      have hm3 : 2 * ℓ + 2 = m + 3 := by omega
      have hm4 : 2 * ℓ + 3 = m + 4 := by omega
      rw [hm4, hm3, hm2, hm1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      ring
    have hdf_pos : (0 : ℝ) < ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) := by
      have := Nat.doubleFactorial_pos (2 * ℓ - 1)
      positivity
    rw [div_le_iff₀ hdf_pos]
    have hle_nat : (Nat.factorial (2 * ℓ - 1) : ℝ) ≤
        ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) := by
      exact_mod_cast factorial_odd_le_sq_doubleFactorial_odd ℓ hℓ
    have hcast : (Nat.factorial (2 * ℓ + 3) : ℝ) = P * (Nat.factorial (2 * ℓ - 1) : ℝ) := by
      rw [hfac_expand]
      dsimp only [P]
      push_cast
      ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hle_nat (le_of_lt hP_pos)
  unfold channelOpt channelOptWeight
  refine csSup_le (channelOptWeight_nonempty (le_of_lt hB)) ?_
  rintro _ ⟨e, he, hint, rfl⟩
  have hconst : IntegrableOn (fun x : ℝ => (2 * P * ξ ^ (2 * ℓ + 3)) *
      (hankelSq ℓ x * (1 - Real.sqrt (1 - e x)))) (Ioi (0 : ℝ)) :=
    he.2.2.1.const_mul (2 * P * ξ ^ (2 * ℓ + 3))
  have hpt : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), planckWeight ξ x * e x ≤
      (2 * P * ξ ^ (2 * ℓ + 3)) * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hxe
    have hlead := hankelSq_ge_leading ℓ hℓ x hx
    have hdf_pos : (0 : ℝ) < ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) := by
      have := Nat.doubleFactorial_pos (2 * ℓ - 1)
      positivity
    have hlead_pos : 0 < ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) :=
      mul_pos hdf_pos (zpow_pos hx _)
    have hquot : planckWeight ξ x / hankelSq ℓ x ≤ P * ξ ^ (2 * ℓ + 3) := by
      have hxpow : x * (x ^ (-(2 * (ℓ : ℤ) + 2)))⁻¹ = x ^ (2 * ℓ + 3) := by
        rw [← zpow_neg]
        have hexp : -(-(2 * (ℓ : ℤ) + 2)) = ((2 * ℓ + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [hexp, zpow_natCast, pow_succ']
        ring
      calc planckWeight ξ x / hankelSq ℓ x
          ≤ planckWeight ξ x / (((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) *
              x ^ (-(2 * (ℓ : ℤ) + 2))) :=
            div_le_div_of_nonneg_left (planckWeight_nonneg hξ hx) hlead_pos hlead
        _ = (ξ ^ (2 * ℓ + 3) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)) *
              ((x / ξ) ^ (2 * ℓ + 3) / (Real.exp (x / ξ) - 1)) := by
            unfold planckWeight
            have hξ_ne : ξ ≠ 0 := ne_of_gt hξ
            have hexp_ne : Real.exp (x / ξ) - 1 ≠ 0 := by
              linarith [Real.one_lt_exp_iff.mpr (div_pos hx hξ)]
            rw [div_pow, div_div, div_mul_div_comm]
            have hnum : x * (x ^ (-(2 * (ℓ : ℤ) + 2)))⁻¹ = x ^ (2 * ℓ + 3) := hxpow
            have hz_ne : x ^ (-(2 * (ℓ : ℤ) + 2)) ≠ 0 := ne_of_gt (zpow_pos hx _)
            have hdf_ne : ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) ≠ 0 := ne_of_gt hdf_pos
            field_simp [hξ_ne, hexp_ne, hz_ne, hdf_ne]
            have hmul_z : x ^ (2 * ℓ + 3) * x ^ (-(2 * (ℓ : ℤ) + 2)) = x := by
              rw [← hnum, mul_assoc, inv_mul_cancel₀ hz_ne, mul_one]
            calc x = x ^ (2 * ℓ + 3) * x ^ (-(2 * (ℓ : ℤ) + 2)) := hmul_z.symm
              _ = x ^ (-(2 * (ℓ : ℤ) + 2)) * x ^ (2 * ℓ + 3) := mul_comm _ _
        _ ≤ (ξ ^ (2 * ℓ + 3) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)) *
              (Nat.factorial (2 * ℓ + 3) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (pow_div_exp_sub_one_le_factorial (by omega) (div_pos hx hξ)) (by positivity)
        _ = ((Nat.factorial (2 * ℓ + 3) : ℝ) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)) *
              ξ ^ (2 * ℓ + 3) := by ring
        _ ≤ P * ξ ^ (2 * ℓ + 3) := mul_le_mul_of_nonneg_right hratio (by positivity)
    have hh : 0 < hankelSq ℓ x := hankelSq_pos_of_pos hℓ hx
    have hw_le : planckWeight ξ x ≤ P * ξ ^ (2 * ℓ + 3) * hankelSq ℓ x :=
      (div_le_iff₀ hh).mp hquot
    have he_le := emissivity_le_two_mul_one_sub_sqrt hxe.1 hxe.2
    calc planckWeight ξ x * e x
        ≤ (P * ξ ^ (2 * ℓ + 3) * hankelSq ℓ x) * (2 * (1 - Real.sqrt (1 - e x))) :=
          mul_le_mul hw_le he_le hxe.1 (by positivity)
      _ = (2 * P * ξ ^ (2 * ℓ + 3)) * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by ring
  calc (∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x)
      ≤ ∫ x in Ioi (0 : ℝ), (2 * P * ξ ^ (2 * ℓ + 3)) *
          (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) :=
        integral_mono_ae hint hconst hpt
    _ = (2 * P * ξ ^ (2 * ℓ + 3)) *
          ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) :=
        integral_const_mul _ _
    _ ≤ (2 * P * ξ ^ (2 * ℓ + 3)) * B :=
        mul_le_mul_of_nonneg_left he.2.2.2 (by positivity)
    _ = 2 * B * P * ξ ^ (2 * ℓ + 3) := by ring

/-- Uniform `O(ξ^7)` bound on all higher multipoles `ℓ ≥ 2` for `0 < ξ ≤ 1/2`. -/
lemma tail_sum_small_xi_bound
    {B : ℕ → Polarization → ℝ}
    (hB_pos : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, 0 < B ℓ p)
    (hB_le : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, B ℓ p ≤ Real.pi) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 / 2 →
      (∑' k : ℕ, (2 * ((k + 2 : ℕ) : ℝ) + 1) *
        (channelOpt (k + 2) ξ (B (k + 2) Polarization.TM) +
         channelOpt (k + 2) ξ (B (k + 2) Polarization.TE))) ≤ C_tail * ξ ^ 7 := by
  let a : ℕ → ℝ := fun k =>
    (2 * ((k + 2 : ℕ) : ℝ) + 1) *
      (4 * Real.pi * ((2 * ((k + 2 : ℕ) : ℝ) + 3) * (2 * ((k + 2 : ℕ) : ℝ) + 2) *
        (2 * ((k + 2 : ℕ) : ℝ) + 1) * (2 * ((k + 2 : ℕ) : ℝ)))) * (1 / 4 : ℝ) ^ k
  have ha_sum : Summable a := by
    have hpoly : ∀ k : ℕ, a k ≤ 1000000 * Real.pi * (((k : ℝ) ^ 5 + 1) * (1 / 4 : ℝ) ^ k) := by
      intro k
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (2 * ((k + 2 : ℕ) : ℝ) + 1) ≤ 5 * ((k : ℝ) + 1) := by push_cast; linarith
      have h2 : (2 * ((k + 2 : ℕ) : ℝ) + 3) ≤ 7 * ((k : ℝ) + 1) := by push_cast; linarith
      have h3 : (2 * ((k + 2 : ℕ) : ℝ) + 2) ≤ 6 * ((k : ℝ) + 1) := by push_cast; linarith
      have h4 : (2 * ((k + 2 : ℕ) : ℝ)) ≤ 4 * ((k : ℝ) + 1) := by push_cast; linarith
      have hpow5 : ((k : ℝ) + 1) ^ 5 ≤ 16 * ((k : ℝ) ^ 5 + 1) := by
        have : 0 ≤ ((k : ℝ) - 1) ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg ((k : ℝ) ^ 2 - 1), sq_nonneg ((k : ℝ) - 1)]
      have hpi : 0 < Real.pi := Real.pi_pos
      have h4k : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
      dsimp only [a]
      have hmul_le : (2 * ((k + 2 : ℕ) : ℝ) + 1) *
          ((2 * ((k + 2 : ℕ) : ℝ) + 3) * (2 * ((k + 2 : ℕ) : ℝ) + 2) *
           (2 * ((k + 2 : ℕ) : ℝ) + 1) * (2 * ((k + 2 : ℕ) : ℝ))) ≤
          (5 * ((k : ℝ) + 1)) * ((7 * ((k : ℝ) + 1)) * (6 * ((k : ℝ) + 1)) *
            (5 * ((k : ℝ) + 1)) * (4 * ((k : ℝ) + 1))) := by
        have ha1 : 0 ≤ (2 * ((k + 2 : ℕ) : ℝ) + 1) := by positivity
        have ha2 : 0 ≤ (2 * ((k + 2 : ℕ) : ℝ) + 3) := by positivity
        have ha3 : 0 ≤ (2 * ((k + 2 : ℕ) : ℝ) + 2) := by positivity
        have ha4 : 0 ≤ (2 * ((k + 2 : ℕ) : ℝ)) := by positivity
        gcongr
      have hcoef : (5 * ((k : ℝ) + 1)) * ((7 * ((k : ℝ) + 1)) * (6 * ((k : ℝ) + 1)) *
            (5 * ((k : ℝ) + 1)) * (4 * ((k : ℝ) + 1))) = 4200 * ((k : ℝ) + 1) ^ 5 := by ring
      rw [hcoef] at hmul_le
      have h4200 : 4 * (4200 * ((k : ℝ) + 1) ^ 5) ≤ 1000000 * ((k : ℝ) ^ 5 + 1) := by
        have hpos5 : 0 ≤ (k : ℝ) ^ 5 + 1 := by positivity
        linarith [hpow5]
      calc (2 * ((k + 2 : ℕ) : ℝ) + 1) *
            (4 * Real.pi * ((2 * ((k + 2 : ℕ) : ℝ) + 3) * (2 * ((k + 2 : ℕ) : ℝ) + 2) *
              (2 * ((k + 2 : ℕ) : ℝ) + 1) * (2 * ((k + 2 : ℕ) : ℝ)))) * (1 / 4 : ℝ) ^ k
          = (4 * ((2 * ((k + 2 : ℕ) : ℝ) + 1) * ((2 * ((k + 2 : ℕ) : ℝ) + 3) *
              (2 * ((k + 2 : ℕ) : ℝ) + 2) * (2 * ((k + 2 : ℕ) : ℝ) + 1) *
              (2 * ((k + 2 : ℕ) : ℝ))))) * (Real.pi * (1 / 4 : ℝ) ^ k) := by ring
        _ ≤ (4 * (4200 * ((k : ℝ) + 1) ^ 5)) * (Real.pi * (1 / 4 : ℝ) ^ k) := by gcongr
        _ ≤ (1000000 * ((k : ℝ) ^ 5 + 1)) * (Real.pi * (1 / 4 : ℝ) ^ k) := by gcongr
        _ = 1000000 * Real.pi * (((k : ℝ) ^ 5 + 1) * (1 / 4 : ℝ) ^ k) := by ring
    have hdom : Summable (fun k : ℕ => 1000000 * Real.pi * (((k : ℝ) ^ 5 + 1) * (1 / 4 : ℝ) ^ k)) := by
      have h5 := summable_pow_mul_geom (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 5
      have h0 := summable_pow_mul_geom (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 0
      refine ((h5.add h0).mul_left (1000000 * Real.pi)).congr fun k => ?_
      ring
    refine Summable.of_nonneg_of_le (fun k => by dsimp only [a]; positivity) hpoly hdom
  refine ⟨∑' k : ℕ, a k, tsum_nonneg fun k => by dsimp only [a]; positivity, fun ξ hξ hξhalf => ?_⟩
  have hsum_full := summable_psi_series_of_budget hB_pos hB_le hξ
  have hsum_tail : Summable (fun k : ℕ =>
      (2 * ((k + 2 : ℕ) : ℝ) + 1) *
        (channelOpt (k + 2) ξ (B (k + 2) Polarization.TM) +
         channelOpt (k + 2) ξ (B (k + 2) Polarization.TE))) :=
    (summable_nat_add_iff 1).mpr hsum_full
  rw [← tsum_mul_right]
  refine hsum_tail.tsum_le_tsum (fun k => ?_) (ha_sum.mul_right (ξ ^ 7))
  have htm := channelOpt_higher_le (by omega : 1 ≤ k + 2) hξ (hB_pos (k + 2) (by omega) .TM)
  have hte := channelOpt_higher_le (by omega : 1 ≤ k + 2) hξ (hB_pos (k + 2) (by omega) .TE)
  have hbm : B (k + 2) Polarization.TM ≤ Real.pi := hB_le (k + 2) (by omega) .TM
  have hbe : B (k + 2) Polarization.TE ≤ Real.pi := hB_le (k + 2) (by omega) .TE
  have hξpow : ξ ^ (2 * (k + 2) + 3) ≤ (1 / 4 : ℝ) ^ k * ξ ^ 7 := by
    have heq : 2 * (k + 2) + 3 = 2 * k + 7 := by omega
    rw [heq, pow_add, pow_mul]
    have hsq : ξ ^ 2 ≤ 1 / 4 := by nlinarith
    have hpow : (ξ ^ 2) ^ k ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ (sq_nonneg ξ) hsq k
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hP_pos : 0 ≤ (2 * ((k + 2 : ℕ) : ℝ) + 3) * (2 * ((k + 2 : ℕ) : ℝ) + 2) *
      (2 * ((k + 2 : ℕ) : ℝ) + 1) * (2 * ((k + 2 : ℕ) : ℝ)) := by positivity
  have htm' : channelOpt (k + 2) ξ (B (k + 2) Polarization.TM) ≤
      2 * Real.pi * ((2 * ((k + 2 : ℕ) : ℝ) + 3) * (2 * ((k + 2 : ℕ) : ℝ) + 2) *
        (2 * ((k + 2 : ℕ) : ℝ) + 1) * (2 * ((k + 2 : ℕ) : ℝ))) * ((1 / 4 : ℝ) ^ k * ξ ^ 7) := by
    calc channelOpt (k + 2) ξ (B (k + 2) Polarization.TM)
        ≤ 2 * B (k + 2) Polarization.TM *
            ((2 * (k + 2 : ℝ) + 3) * (2 * (k + 2 : ℝ) + 2) *
             (2 * (k + 2 : ℝ) + 1) * (2 * (k + 2 : ℝ))) * ξ ^ (2 * (k + 2) + 3) := by
          push_cast at htm ⊢; exact htm
      _ ≤ 2 * Real.pi *
            ((2 * ((k + 2 : ℕ) : ℝ) + 3) * (2 * ((k + 2 : ℕ) : ℝ) + 2) *
             (2 * ((k + 2 : ℕ) : ℝ) + 1) * (2 * ((k + 2 : ℕ) : ℝ))) * ((1 / 4 : ℝ) ^ k * ξ ^ 7) := by
          push_cast
          have h1 : 2 * B (k + 2) Polarization.TM ≤ 2 * Real.pi := by linarith
          have h2 : 0 ≤ 2 * B (k + 2) Polarization.TM := by
            linarith [hB_pos (k + 2) (by omega) .TM]
          gcongr
  have hte' : channelOpt (k + 2) ξ (B (k + 2) Polarization.TE) ≤
      2 * Real.pi * ((2 * ((k + 2 : ℕ) : ℝ) + 3) * (2 * ((k + 2 : ℕ) : ℝ) + 2) *
        (2 * ((k + 2 : ℕ) : ℝ) + 1) * (2 * ((k + 2 : ℕ) : ℝ))) * ((1 / 4 : ℝ) ^ k * ξ ^ 7) := by
    calc channelOpt (k + 2) ξ (B (k + 2) Polarization.TE)
        ≤ 2 * B (k + 2) Polarization.TE *
            ((2 * (k + 2 : ℝ) + 3) * (2 * (k + 2 : ℝ) + 2) *
             (2 * (k + 2 : ℝ) + 1) * (2 * (k + 2 : ℝ))) * ξ ^ (2 * (k + 2) + 3) := by
          push_cast at hte ⊢; exact hte
      _ ≤ 2 * Real.pi *
            ((2 * ((k + 2 : ℕ) : ℝ) + 3) * (2 * ((k + 2 : ℕ) : ℝ) + 2) *
             (2 * ((k + 2 : ℕ) : ℝ) + 1) * (2 * ((k + 2 : ℕ) : ℝ))) * ((1 / 4 : ℝ) ^ k * ξ ^ 7) := by
          push_cast
          have h1 : 2 * B (k + 2) Polarization.TE ≤ 2 * Real.pi := by linarith
          have h2 : 0 ≤ 2 * B (k + 2) Polarization.TE := by
            linarith [hB_pos (k + 2) (by omega) .TE]
          gcongr
  dsimp only [a]
  have h2k : 0 ≤ 2 * ((k + 2 : ℕ) : ℝ) + 1 := by positivity
  nlinarith

/-- Local quadratic lower bound on `u ↦ u^5 / (e^u - 1)` around its maximizer `u5 > 0`. -/
lemma f5_quad_lower_bound :
    ∃ u5 : ℝ, 0 < u5 ∧ ∃ K2 : ℝ, 0 ≤ K2 ∧
      ∀ u ∈ Icc (u5 / 2) (3 * u5 / 2),
        M5Const - K2 * (u - u5) ^ 2 ≤ u ^ 5 / (Real.exp u - 1) := by
  rcases exists_attains_M5 with ⟨u5, hu5, hM5_eq⟩
  let f : ℝ → ℝ := fun u => u ^ 5 / (Real.exp u - 1)
  let g : ℝ → ℝ := fun u => Real.exp u - 1
  have hg_pos : ∀ u : ℝ, 0 < u → 0 < g u := fun u hu => by
    dsimp only [g]; linarith [Real.one_lt_exp_iff.mpr hu]
  let f' : ℝ → ℝ := fun u => (5 * u ^ 4 * g u - u ^ 5 * Real.exp u) / (g u) ^ 2
  let f'' : ℝ → ℝ := fun u =>
    (((20 * u ^ 3 * g u + 5 * u ^ 4 * Real.exp u) - (5 * u ^ 4 * Real.exp u + u ^ 5 * Real.exp u)) *
      (g u) ^ 2 - (5 * u ^ 4 * g u - u ^ 5 * Real.exp u) * (2 * g u * Real.exp u)) / (g u) ^ 4
  have hf_deriv : ∀ u : ℝ, 0 < u → HasDerivAt f (f' u) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * u ^ 4) u := by
      simpa using hasDerivAt_pow 5 u
    have h2 : HasDerivAt g (Real.exp u) u := by
      simpa [g] using (Real.hasDerivAt_exp u).sub_const 1
    exact h1.div h2 (ne_of_gt (hg_pos u hu))
  have hf'_deriv : ∀ u : ℝ, 0 < u → HasDerivAt f' (f'' u) u := by
    intro u hu
    have hnum : HasDerivAt (fun x : ℝ => 5 * x ^ 4 * g x - x ^ 5 * Real.exp x)
        ((20 * u ^ 3 * g u + 5 * u ^ 4 * Real.exp u) -
         (5 * u ^ 4 * Real.exp u + u ^ 5 * Real.exp u)) u := by
      have ha : HasDerivAt (fun x : ℝ => 5 * x ^ 4) (20 * u ^ 3) u := by
        have := (hasDerivAt_pow 4 u).const_mul 5
        convert this using 1; ring
      have hb : HasDerivAt g (Real.exp u) u := by
        simpa [g] using (Real.hasDerivAt_exp u).sub_const 1
      have hc : HasDerivAt (fun x : ℝ => x ^ 5) (5 * u ^ 4) u := by
        simpa using hasDerivAt_pow 5 u
      exact (ha.mul hb).sub (hc.mul (Real.hasDerivAt_exp u))
    have hden : HasDerivAt (fun x : ℝ => (g x) ^ 2) (2 * g u * Real.exp u) u := by
      have hb : HasDerivAt g (Real.exp u) u := by
        simpa [g] using (Real.hasDerivAt_exp u).sub_const 1
      have hpow := hb.pow 2
      convert hpow using 1; ring
    have hdiv := hnum.div hden (ne_of_gt (sq_pos_of_pos (hg_pos u hu)))
    convert hdiv using 1
    dsimp only [f'']
    ring
  have hf'_zero : f' u5 = 0 := by
    have hmax : IsLocalMax f u5 := by
      refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu5) fun u hu => ?_
      dsimp only [f]
      rw [hM5_eq]
      exact pow_five_div_exp_sub_one_le_M5 hu
    have hd0 : deriv f u5 = 0 := hmax.deriv_eq_zero
    rw [(hf_deriv u5 hu5).deriv] at hd0
    exact hd0
  set I := Icc (u5 / 2) (3 * u5 / 2)
  have hI_sub : I ⊆ Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le (half_pos hu5) hu.1
  have hf''_cont : ContinuousOn f'' I := by
    have hg_cont : ContinuousOn g I := (Real.continuous_exp.continuousOn).sub continuousOn_const
    have hnum_cont : ContinuousOn (fun u =>
        (((20 * u ^ 3 * g u + 5 * u ^ 4 * Real.exp u) -
          (5 * u ^ 4 * Real.exp u + u ^ 5 * Real.exp u)) * (g u) ^ 2 -
         (5 * u ^ 4 * g u - u ^ 5 * Real.exp u) * (2 * g u * Real.exp u))) I := by
      fun_prop
    exact hnum_cont.div (hg_cont.pow 4) fun u hu => ne_of_gt (pow_pos (hg_pos u (hI_sub hu)) 4)
  rcases isCompact_Icc.exists_bound_of_continuousOn hf''_cont with ⟨K, hK⟩
  set K2 := max K 0
  have hK2_nonneg : 0 ≤ K2 := le_max_right K 0
  refine ⟨u5, hu5, K2, hK2_nonneg, fun u hu => ?_⟩
  have hu5_mem : u5 ∈ I := ⟨by linarith, by linarith⟩
  have hf'_bound : ∀ t ∈ I, ‖f' t‖ ≤ K2 * |t - u5| := by
    intro t ht
    have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f') (f' := f'') (s := I) (C := K2)
      (fun x hx => (hf'_deriv x (hI_sub hx)).hasDerivWithinAt)
      (fun x hx => le_trans (hK x hx) (le_max_left K 0))
      (convex_Icc _ _) hu5_mem ht
    rw [hf'_zero, sub_zero, Real.norm_eq_abs] at hbound
    exact hbound
  set J := uIcc u5 u
  have hJ_sub : J ⊆ I := uIcc_subset_Icc hu5_mem hu
  have hJ_convex : Convex ℝ J := convex_uIcc u5 u
  have hf_bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (s := J) (C := K2 * |u - u5|)
    (fun x hx => (hf_deriv x (hI_sub (hJ_sub hx))).hasDerivWithinAt)
    (fun x hx => by
      have hxI : x ∈ I := hJ_sub hx
      have hdist : |x - u5| ≤ |u - u5| := by
        dsimp only [J] at hx
        rcases le_total u5 u with hle | hle
        · rw [uIcc_of_le hle] at hx
          rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]
          linarith [hx.2]
        · rw [uIcc_of_ge hle] at hx
          rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]
          linarith [hx.1]
      exact le_trans (hf'_bound x hxI) (mul_le_mul_of_nonneg_left hdist hK2_nonneg))
    hJ_convex left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hf_bound
  have hsq_abs : |u - u5| * |u - u5| = (u - u5) ^ 2 := by
    rw [← abs_mul, ← sq, abs_sq]
  have hdiff : |f u - f u5| ≤ K2 * (u - u5) ^ 2 := by
    calc |f u - f u5| ≤ K2 * |u - u5| * |u - u5| := hf_bound
      _ = K2 * (|u - u5| * |u - u5|) := mul_assoc _ _ _
      _ = K2 * (u - u5) ^ 2 := by rw [hsq_abs]
  have hfu5 : f u5 = M5Const := hM5_eq
  rw [hfu5, abs_le] at hdiff
  linarith [hdiff.1]

/-- Small-`ξ` lower bound for `ℓ = 1`: `channelOpt 1 ξ B ≥ 2 B M_5 ξ^5 - C ξ^7`. -/
lemma channelOpt_one_ge_small_xi {B : ℝ} (hB : 0 < B) :
    ∃ ξ0 : ℝ, 0 < ξ0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < ξ0 →
        2 * B * M5Const * ξ ^ 5 - C * ξ ^ 7 ≤ channelOpt 1 ξ B := by
  rcases f5_quad_lower_bound with ⟨u5, hu5, K2, hK2, hf5⟩
  set C1 : ℝ := 2 / (3 * u5 / 2) ^ 4
  have hC1_pos : 0 < C1 := by positivity
  set C3 : ℝ := B / C1
  have hC3_pos : 0 < C3 := div_pos hB hC1_pos
  set A : ℝ := 4 * u5 ^ 2
  have hA_pos : 0 < A := by positivity
  set ξ0 : ℝ := min (u5 / 2) (min (1 / Real.sqrt (C3 + 1)) (1 / Real.sqrt (A + 1)))
  have hξ0_pos : 0 < ξ0 := by
    dsimp only [ξ0]
    refine lt_min (half_pos hu5) (lt_min ?_ ?_) <;> positivity
  set C2 : ℝ := K2 + A * M5Const
  have hC2_nonneg : 0 ≤ C2 := by have := M5Const_pos; positivity
  set C_low : ℝ := B * (2 * C2 + C3 * M5Const)
  have hC_low_nonneg : 0 ≤ C_low := by have := M5Const_pos; positivity
  refine ⟨ξ0, hξ0_pos, C_low, hC_low_nonneg, fun ξ hξ hξ_lt => ?_⟩
  have hξ_u5 : ξ < u5 / 2 := lt_of_lt_of_le hξ_lt (min_le_left _ _)
  have hξ_C3 : ξ ^ 2 < 1 / (C3 + 1) := by
    have hlt : ξ < 1 / Real.sqrt (C3 + 1) :=
      lt_of_lt_of_le hξ_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hsq := sq_lt_sq' (by linarith) hlt
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)] at hsq
    exact hsq
  have hξ_A : ξ ^ 2 < 1 / (A + 1) := by
    have hlt : ξ < 1 / Real.sqrt (A + 1) :=
      lt_of_lt_of_le hξ_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    have hsq := sq_lt_sq' (by linarith) hlt
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)] at hsq
    exact hsq
  set a := ξ * (u5 - ξ)
  set b := ξ * (u5 + ξ)
  have ha_pos : 0 < a := mul_pos hξ (by linarith)
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  set S_ξ := Icc a b
  have hS_sub : S_ξ ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha_pos hx.1
  have hh_int : IntegrableOn (hankelSq 1) S_ξ :=
    ((hankelSq_continuousOn 1).mono hS_sub).integrableOn_Icc
  set H := ∫ x in S_ξ, hankelSq 1 x
  have hH_ge : C1 * (ξ ^ 2)⁻¹ ≤ H := by
    have hpt_h : ∀ x ∈ S_ξ, ((3 * u5 / 2) * ξ) ^ (-(4 : ℤ)) ≤ hankelSq 1 x := by
      intro x hx
      have hxpos : 0 < x := hS_sub hx
      have hx_le : x ≤ (3 * u5 / 2) * ξ := by
        calc x ≤ b := hx.2
          _ = ξ * (u5 + ξ) := rfl
          _ ≤ ξ * (3 * u5 / 2) := by nlinarith
          _ = (3 * u5 / 2) * ξ := by ring
      have h1 := hankelSq_one_eq hxpos
      have hx2 : 0 ≤ x ^ (-(2 : ℤ)) := zpow_nonneg (le_of_lt hxpos) _
      have h4 : ((3 * u5 / 2) * ξ) ^ (-(4 : ℤ)) ≤ x ^ (-(4 : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
        exact inv_anti₀ (pow_pos hxpos 4) (pow_le_pow_left₀ (le_of_lt hxpos) hx_le 4)
      linarith
    have hlen : b - a = 2 * ξ ^ 2 := by dsimp only [a, b]; ring
    calc C1 * (ξ ^ 2)⁻¹
        = ((3 * u5 / 2) * ξ) ^ (-(4 : ℤ)) * (2 * ξ ^ 2) := by
            dsimp only [C1]
            rw [zpow_neg, zpow_ofNat, mul_pow]
            have hu5_ne : u5 ≠ 0 := ne_of_gt hu5
            have hξ_ne : ξ ≠ 0 := ne_of_gt hξ
            field_simp [hu5_ne, hξ_ne]
      _ = ∫ _ in S_ξ, ((3 * u5 / 2) * ξ) ^ (-(4 : ℤ)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab, hlen]
            ring
      _ ≤ H := setIntegral_mono_on integrableOn_const hh_int measurableSet_Icc hpt_h
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hH_ge
  set δ := B / H
  have hδ_pos : 0 < δ := div_pos hB hH_pos
  have hδ_le_C3 : δ ≤ C3 * ξ ^ 2 := by
    dsimp only [δ, C3]
    calc B / H ≤ B / (C1 * (ξ ^ 2)⁻¹) := div_le_div_of_nonneg_left (le_of_lt hB) (by positivity) hH_ge
      _ = (B / C1) * ξ ^ 2 := by
          have hC1_ne : C1 ≠ 0 := ne_of_gt hC1_pos
          have hξ_ne : ξ ≠ 0 := ne_of_gt hξ
          field_simp [hC1_ne, hξ_ne]
  have hδ_le1 : δ ≤ 1 := by
    have h1 : C3 * ξ ^ 2 ≤ C3 / (C3 + 1) := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hξ_C3) (le_of_lt hC3_pos)
      rwa [mul_one_div] at this
    have h2 : C3 / (C3 + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  set c := δ * (2 - δ)
  have hc_nonneg : 0 ≤ c := mul_nonneg (le_of_lt hδ_pos) (by linarith)
  have hc_le1 : c ≤ 1 := by dsimp only [c]; nlinarith
  let e : ℝ → ℝ := fun x => if x ∈ S_ξ then c else 0
  have he_meas : Measurable e :=
    Measurable.ite measurableSet_Icc measurable_const measurable_const
  have h1sqrt : ∀ x : ℝ, 1 - Real.sqrt (1 - e x) = if x ∈ S_ξ then δ else 0 := by
    intro x
    dsimp only [e]
    split_ifs with hx
    · have : 1 - c = (1 - δ) ^ 2 := by dsimp only [c]; ring
      rw [this, Real.sqrt_sq (by linarith)]
      ring
    · simp
  have hmsS : MeasurableSet S_ξ := measurableSet_Icc
  have hcon_eq : (fun x : ℝ => hankelSq 1 x * (1 - Real.sqrt (1 - e x))) =
      S_ξ.indicator (fun x : ℝ => δ * hankelSq 1 x) := by
    ext x
    rw [h1sqrt x]
    by_cases hx : x ∈ S_ξ
    · simp only [hx, ↓reduceIte, indicator_of_mem]; ring
    · simp only [hx, ↓reduceIte, indicator_of_notMem, not_false_eq_true, mul_zero]
  have he_feas : IsFeasibleSpectrum 1 B e := by
    refine ⟨he_meas, Eventually.of_forall fun _ => ?_, ?_, ?_⟩
    · dsimp only [e]
      split_ifs
      · exact ⟨hc_nonneg, hc_le1⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · rw [hcon_eq, integrableOn_indicator_iff hmsS.nullMeasurableSet, inter_eq_left.mpr hS_sub]
      exact hh_int.const_mul δ
    · rw [hcon_eq, setIntegral_indicator hmsS, inter_eq_right.mpr hS_sub,
        integral_const_mul]
      dsimp only [δ]
      rw [div_mul_cancel₀ B (ne_of_gt hH_pos)]
  have hw_eq : (fun x : ℝ => planckWeight ξ x * e x) =
      S_ξ.indicator (fun x : ℝ => c * planckWeight ξ x) := by
    ext x
    dsimp only [e]
    by_cases hx : x ∈ S_ξ
    · simp only [hx, ↓reduceIte, indicator_of_mem]; ring
    · simp only [hx, ↓reduceIte, indicator_of_notMem, not_false_eq_true, mul_zero]
  have hquot_ge : ∀ x ∈ S_ξ,
      ξ ^ 5 * (M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2) ≤ planckWeight ξ x / hankelSq 1 x := by
    intro x hx
    have hxpos : 0 < x := hS_sub hx
    set u := x / ξ
    have hu_mem : u ∈ Icc (u5 / 2) (3 * u5 / 2) := by
      have ha_le : ξ * (u5 - ξ) ≤ x := hx.1
      have hb_ge : x ≤ ξ * (u5 + ξ) := hx.2
      constructor
      · rw [le_div_iff₀ hξ]; nlinarith
      · rw [div_le_iff₀ hξ]; nlinarith
    have hu_diff : (u - u5) ^ 2 ≤ ξ ^ 2 := by
      have h1 : -ξ ≤ u - u5 := by
        have : u5 - ξ ≤ u := (le_div_iff₀ hξ).mpr (by linarith [hx.1])
        linarith
      have h2 : u - u5 ≤ ξ := by
        have : u ≤ u5 + ξ := (div_le_iff₀ hξ).mpr (by linarith [hx.2])
        linarith
      nlinarith
    have hf_ge : M5Const - K2 * ξ ^ 2 ≤ u ^ 5 / (Real.exp u - 1) := by
      have := hf5 u hu_mem
      nlinarith
    have hx_le2 : x ≤ 2 * u5 * ξ := by
      have : x ≤ ξ * (u5 + ξ) := hx.2
      nlinarith
    have hx2_le : 1 + x ^ 2 ≤ 1 + A * ξ ^ 2 := by
      dsimp only [A]
      nlinarith
    have hquot_eq : planckWeight ξ x / hankelSq 1 x =
        ξ ^ 5 * (u ^ 5 / (Real.exp u - 1)) / (1 + x ^ 2) := by
      rw [hankelSq_one_eq hxpos]
      unfold planckWeight
      dsimp only [u]
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      have hx_ne : x ≠ 0 := ne_of_gt hxpos
      have hξ_ne : ξ ≠ 0 := ne_of_gt hξ
      have hexp_ne : Real.exp (x / ξ) - 1 ≠ 0 := by
        linarith [Real.one_lt_exp_iff.mpr (div_pos hxpos hξ)]
      have h1x2 : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hx_ne, hξ_ne, hexp_ne, h1x2]
    rw [hquot_eq]
    have hnum_ge : ξ ^ 5 * (M5Const - K2 * ξ ^ 2) ≤ ξ ^ 5 * (u ^ 5 / (Real.exp u - 1)) :=
      mul_le_mul_of_nonneg_left hf_ge (by positivity)
    have hnum_pos : 0 ≤ ξ ^ 5 * (u ^ 5 / (Real.exp u - 1)) := by
      have : 0 < Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.mpr (div_pos hxpos hξ)]
      positivity
    calc ξ ^ 5 * (M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2)
        ≤ ξ ^ 5 * (u ^ 5 / (Real.exp u - 1)) / (1 + A * ξ ^ 2) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ ξ ^ 5 * (u ^ 5 / (Real.exp u - 1)) / (1 + x ^ 2) :=
          div_le_div_of_nonneg_left hnum_pos (by positivity) hx2_le
  have hfac_ge : (2 * M5Const - (2 * C2 + C3 * M5Const) * ξ ^ 2) * ξ ^ 5 ≤
      (2 - δ) * (ξ ^ 5 * (M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2)) := by
    have h1_inv : 1 - A * ξ ^ 2 ≤ 1 / (1 + A * ξ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (A * ξ ^ 2)]
    have hA_lt1 : 0 ≤ 1 - A * ξ ^ 2 := by
      have : A * ξ ^ 2 < A / (A + 1) := by
        have := mul_lt_mul_of_pos_left hξ_A hA_pos
        rwa [mul_one_div] at this
      have : A / (A + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hstep1 : M5Const - C2 * ξ ^ 2 ≤ (M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2) := by
      by_cases hMK : 0 ≤ M5Const - K2 * ξ ^ 2
      · calc M5Const - C2 * ξ ^ 2
            = M5Const - (K2 + A * M5Const) * ξ ^ 2 := rfl
          _ ≤ (M5Const - K2 * ξ ^ 2) * (1 - A * ξ ^ 2) := by
              nlinarith [mul_nonneg hK2 (sq_nonneg ξ), mul_nonneg (le_of_lt hA_pos) (sq_nonneg ξ)]
          _ ≤ (M5Const - K2 * ξ ^ 2) * (1 / (1 + A * ξ ^ 2)) :=
              mul_le_mul_of_nonneg_left h1_inv hMK
          _ = (M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2) := by ring
      · push Not at hMK
        have hneg : (M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2) ≥ M5Const - K2 * ξ ^ 2 := by
          rw [ge_iff_le, le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg (le_of_lt hA_pos) (sq_nonneg ξ)]
        have : 0 ≤ A * M5Const * ξ ^ 2 := by have := M5Const_pos; positivity
        dsimp only [C2]
        linarith
    have h2d_ge : 2 - C3 * ξ ^ 2 ≤ 2 - δ := by linarith
    have h2d_pos : 0 < 2 - δ := by linarith
    have hstep2 : 2 * M5Const - (2 * C2 + C3 * M5Const) * ξ ^ 2 ≤
        (2 - δ) * ((M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2)) := by
      by_cases hMC2 : 0 ≤ M5Const - C2 * ξ ^ 2
      · calc 2 * M5Const - (2 * C2 + C3 * M5Const) * ξ ^ 2
            ≤ (2 - C3 * ξ ^ 2) * (M5Const - C2 * ξ ^ 2) := by
              nlinarith [mul_nonneg (le_of_lt hC3_pos) hC2_nonneg, sq_nonneg (ξ ^ 2)]
          _ ≤ (2 - δ) * (M5Const - C2 * ξ ^ 2) :=
              mul_le_mul_of_nonneg_right h2d_ge hMC2
          _ ≤ (2 - δ) * ((M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2)) :=
              mul_le_mul_of_nonneg_left hstep1 (le_of_lt h2d_pos)
      · push Not at hMC2
        have hstep1' : M5Const - C2 * ξ ^ 2 ≤ (M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2) := hstep1
        have h1 : 2 * (M5Const - C2 * ξ ^ 2) ≤ (2 - δ) * (M5Const - C2 * ξ ^ 2) := by nlinarith
        have h2 : (2 - δ) * (M5Const - C2 * ξ ^ 2) ≤
            (2 - δ) * ((M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep1' (le_of_lt h2d_pos)
        have h3 : 0 ≤ C3 * M5Const * ξ ^ 2 := by have := M5Const_pos; positivity
        linarith
    calc (2 * M5Const - (2 * C2 + C3 * M5Const) * ξ ^ 2) * ξ ^ 5
        ≤ ((2 - δ) * ((M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2))) * ξ ^ 5 :=
          mul_le_mul_of_nonneg_right hstep2 (by positivity)
      _ = (2 - δ) * (ξ ^ 5 * (M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2)) := by ring
  have hint_ge : 2 * B * M5Const * ξ ^ 5 - C_low * ξ ^ 7 ≤
      ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x := by
    rw [hw_eq, setIntegral_indicator hmsS, inter_eq_right.mpr hS_sub]
    set L := (2 - δ) * (ξ ^ 5 * (M5Const - K2 * ξ ^ 2) / (1 + A * ξ ^ 2))
    have hpt_int : ∀ x ∈ S_ξ, (L * δ) * hankelSq 1 x ≤ c * planckWeight ξ x := by
      intro x hx
      have hh : 0 < hankelSq 1 x := hankelSq_pos_of_pos le_rfl (hS_sub hx)
      have hq := (le_div_iff₀ hh).mp (hquot_ge x hx)
      dsimp only [L, c]
      have h2d : 0 < 2 - δ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg (le_of_lt hδ_pos) (le_of_lt h2d))
      linarith
    calc 2 * B * M5Const * ξ ^ 5 - C_low * ξ ^ 7
        = B * ((2 * M5Const - (2 * C2 + C3 * M5Const) * ξ ^ 2) * ξ ^ 5) := by
            dsimp only [C_low]; ring
      _ ≤ B * L := mul_le_mul_of_nonneg_left hfac_ge (le_of_lt hB)
      _ = (L * δ) * H := by
            dsimp only [δ]
            have hH_ne : H ≠ 0 := ne_of_gt hH_pos
            field_simp [hH_ne]
      _ = ∫ x in S_ξ, (L * δ) * hankelSq 1 x := (integral_const_mul _ _).symm
      _ ≤ ∫ x in S_ξ, c * planckWeight ξ x :=
            setIntegral_mono_on (hh_int.const_mul (L * δ))
              (((planckWeight_integrableOn hξ).mono_set hS_sub).const_mul c)
              measurableSet_Icc hpt_int
  exact le_trans hint_ge
    (integral_le_channelOptWeight (fun _ hx => planckWeight_nonneg hξ hx)
      (planckWeight_integrableOn hξ) he_feas)

/-- Small-`ξ` asymptotic for any budget `0 < B ℓ p ≤ π`. -/
lemma psi_small_xi_isBigO
    {B : ℕ → Polarization → ℝ}
    (hB_pos : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, 0 < B ℓ p)
    (hB_le : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : Polarization, B ℓ p ≤ Real.pi) :
    let PsiB : ℝ → ℝ := fun ξ =>
      (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
        ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOpt (n + 1) ξ (B (n + 1) Polarization.TM) +
           channelOpt (n + 1) ξ (B (n + 1) Polarization.TE))
    let lead : ℝ :=
      (45 * (B 1 Polarization.TM + B 1 Polarization.TE) * M5Const) / Real.pi ^ 4
    (fun ξ : ℝ => PsiB ξ - lead * ξ) =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3) := by
  intro PsiB lead
  rcases tail_sum_small_xi_bound hB_pos hB_le with ⟨C_tail, hC_tail, htail⟩
  rcases channelOpt_one_ge_small_xi (hB_pos 1 le_rfl .TM) with ⟨ξ1, hξ1, C_tm, hC_tm, hlow_tm⟩
  rcases channelOpt_one_ge_small_xi (hB_pos 1 le_rfl .TE) with ⟨ξ2, hξ2, C_te, hC_te, hlow_te⟩
  set δ := min (1 / 2) (min ξ1 ξ2)
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hξ1 hξ2)
  set C_big : ℝ := (15 / (2 * Real.pi ^ 4)) * max C_tail (3 * (C_tm + C_te))
  have hC_big : 0 ≤ C_big := by have := Real.pi_pos; positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_big, ?_⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun ξ hdist hξ => ?_⟩
  have hξ_pos : 0 < ξ := hξ
  have hξ_lt : ξ < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ_pos] at hdist
    exact hdist
  have hξ_half : ξ ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hξ_lt (min_le_left _ _))
  have hξ_1 : ξ < ξ1 := lt_of_lt_of_le hξ_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hξ_2 : ξ < ξ2 := lt_of_lt_of_le hξ_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hsum := summable_psi_series_of_budget hB_pos hB_le hξ_pos
  have hsplit_sum : (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (n + 1) ξ (B (n + 1) Polarization.TM) +
         channelOpt (n + 1) ξ (B (n + 1) Polarization.TE))) =
      3 * (channelOpt 1 ξ (B 1 Polarization.TM) + channelOpt 1 ξ (B 1 Polarization.TE)) +
      ∑' k : ℕ, (2 * ((k + 2 : ℕ) : ℝ) + 1) *
        (channelOpt (k + 2) ξ (B (k + 2) Polarization.TM) +
         channelOpt (k + 2) ξ (B (k + 2) Polarization.TE)) := by
    rw [hsum.tsum_eq_zero_add]
    norm_num
    congr 1
    ext k
    ring_nf
  set Tail := ∑' k : ℕ, (2 * ((k + 2 : ℕ) : ℝ) + 1) *
      (channelOpt (k + 2) ξ (B (k + 2) Polarization.TM) +
       channelOpt (k + 2) ξ (B (k + 2) Polarization.TE))
  have hTail_nonneg : 0 ≤ Tail := tsum_nonneg fun k => by
    have htm := channelOpt_nonneg (ℓ := k + 2) hξ_pos (le_of_lt (hB_pos (k + 2) (by omega) .TM))
    have hte := channelOpt_nonneg (ℓ := k + 2) hξ_pos (le_of_lt (hB_pos (k + 2) (by omega) .TE))
    change 0 ≤ (2 * ((k + 2 : ℕ) : ℝ) + 1) *
      (channelOpt (k + 2) ξ (B (k + 2) Polarization.TM) +
       channelOpt (k + 2) ξ (B (k + 2) Polarization.TE))
    positivity
  have hTail_le : Tail ≤ C_tail * ξ ^ 7 := htail ξ hξ_pos hξ_half
  have hup_tm := channelOpt_one_le hξ_pos (hB_pos 1 le_rfl .TM)
  have hup_te := channelOpt_one_le hξ_pos (hB_pos 1 le_rfl .TE)
  have hdn_tm := hlow_tm ξ hξ_pos hξ_1
  have hdn_te := hlow_te ξ hξ_pos hξ_2
  have hlead_eq : (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
      (3 * (2 * B 1 Polarization.TM * M5Const * ξ ^ 5 +
            2 * B 1 Polarization.TE * M5Const * ξ ^ 5)) = lead * ξ := by
    dsimp only [lead]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hξ_ne : ξ ≠ 0 := ne_of_gt hξ_pos
    field_simp [hpi, hξ_ne]
    ring
  have hpre_pos : 0 < 15 / (2 * Real.pi ^ 4 * ξ ^ 4) := by
    have := Real.pi_pos; positivity
  have hpre_ξ7 : (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * ξ ^ 7 = (15 / (2 * Real.pi ^ 4)) * ξ ^ 3 := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hξ_ne : ξ ≠ 0 := ne_of_gt hξ_pos
    field_simp [hpi, hξ_ne]
  have hup_psi : PsiB ξ - lead * ξ ≤ C_big * ξ ^ 3 := by
    dsimp only [PsiB]
    rw [hsplit_sum]
    have h1 : 3 * (channelOpt 1 ξ (B 1 Polarization.TM) + channelOpt 1 ξ (B 1 Polarization.TE)) + Tail ≤
        3 * (2 * B 1 Polarization.TM * M5Const * ξ ^ 5 + 2 * B 1 Polarization.TE * M5Const * ξ ^ 5) +
          C_tail * ξ ^ 7 := by linarith
    have h2 : (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
        (3 * (channelOpt 1 ξ (B 1 Polarization.TM) + channelOpt 1 ξ (B 1 Polarization.TE)) + Tail) ≤
        lead * ξ + (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (C_tail * ξ ^ 7) := by
      calc (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
            (3 * (channelOpt 1 ξ (B 1 Polarization.TM) + channelOpt 1 ξ (B 1 Polarization.TE)) + Tail)
          ≤ (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
            (3 * (2 * B 1 Polarization.TM * M5Const * ξ ^ 5 +
              2 * B 1 Polarization.TE * M5Const * ξ ^ 5) + C_tail * ξ ^ 7) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hpre_pos)
        _ = (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
            (3 * (2 * B 1 Polarization.TM * M5Const * ξ ^ 5 +
              2 * B 1 Polarization.TE * M5Const * ξ ^ 5)) +
            (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (C_tail * ξ ^ 7) := mul_add _ _ _
        _ = lead * ξ + (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (C_tail * ξ ^ 7) := by rw [hlead_eq]
    have h3 : (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (C_tail * ξ ^ 7) ≤ C_big * ξ ^ 3 := by
      calc (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (C_tail * ξ ^ 7)
          = C_tail * ((15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * ξ ^ 7) := by ring
        _ = ((15 / (2 * Real.pi ^ 4)) * C_tail) * ξ ^ 3 := by rw [hpre_ξ7]; ring
        _ ≤ C_big * ξ ^ 3 := by
            dsimp only [C_big]
            have hmax : C_tail ≤ max C_tail (3 * (C_tm + C_te)) := le_max_left _ _
            have hpi : 0 < Real.pi := Real.pi_pos
            gcongr
    linarith
  have hdn_psi : -(C_big * ξ ^ 3) ≤ PsiB ξ - lead * ξ := by
    dsimp only [PsiB]
    rw [hsplit_sum]
    have h1 : 3 * (2 * B 1 Polarization.TM * M5Const * ξ ^ 5 +
          2 * B 1 Polarization.TE * M5Const * ξ ^ 5) - 3 * (C_tm + C_te) * ξ ^ 7 ≤
        3 * (channelOpt 1 ξ (B 1 Polarization.TM) + channelOpt 1 ξ (B 1 Polarization.TE)) + Tail := by
      linarith
    have h2 : lead * ξ - (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (3 * (C_tm + C_te) * ξ ^ 7) ≤
        (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
          (3 * (channelOpt 1 ξ (B 1 Polarization.TM) + channelOpt 1 ξ (B 1 Polarization.TE)) + Tail) := by
      calc lead * ξ - (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (3 * (C_tm + C_te) * ξ ^ 7)
          = (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
            (3 * (2 * B 1 Polarization.TM * M5Const * ξ ^ 5 +
              2 * B 1 Polarization.TE * M5Const * ξ ^ 5) - 3 * (C_tm + C_te) * ξ ^ 7) := by
              rw [mul_sub, hlead_eq]
        _ ≤ (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
            (3 * (channelOpt 1 ξ (B 1 Polarization.TM) + channelOpt 1 ξ (B 1 Polarization.TE)) + Tail) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hpre_pos)
    have h3 : (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (3 * (C_tm + C_te) * ξ ^ 7) ≤ C_big * ξ ^ 3 := by
      calc (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (3 * (C_tm + C_te) * ξ ^ 7)
          = (3 * (C_tm + C_te)) * ((15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * ξ ^ 7) := by ring
        _ = ((15 / (2 * Real.pi ^ 4)) * (3 * (C_tm + C_te))) * ξ ^ 3 := by rw [hpre_ξ7]; ring
        _ ≤ C_big * ξ ^ 3 := by
            dsimp only [C_big]
            have hmax : 3 * (C_tm + C_te) ≤ max C_tail (3 * (C_tm + C_te)) := le_max_right _ _
            have hpi : 0 < Real.pi := Real.pi_pos
            gcongr
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hξ_pos 3)]
  exact abs_le.mpr ⟨hdn_psi, hup_psi⟩

lemma tendsto_zero_of_sub_linear_isBigO {f : ℝ → ℝ} {c : ℝ}
    (hO : (fun ξ : ℝ => f ξ - c * ξ) =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3)) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hpow : Tendsto (fun ξ : ℝ => ξ ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have := ((continuous_pow 3).continuousAt (x := (0 : ℝ))).tendsto
    rw [zero_pow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto (fun ξ : ℝ => f ξ - c * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    hO.trans_tendsto hpow
  have hlin : Tendsto (fun ξ : ℝ => c * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have := (tendsto_const_nhds (x := c)).mul (continuous_id.continuousAt (x := (0 : ℝ))).tendsto
    simp only [id_eq, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hadd := hdiff.add hlin
  rw [add_zero] at hadd
  exact hadd.congr fun ξ => by ring

lemma exists_crit_radius_of_tendsto_zero {f : ℝ → ℝ}
    (ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    ∃ ξc : ℝ, 0 < ξc ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξc → f ξ < 1 := by
  have hev := ht.eventually (gt_mem_nhds (zero_lt_one' ℝ))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδ_prop⟩
  refine ⟨δ, hδ, fun ξ hξ hlt => hδ_prop ?_ hξ⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hξ]
  exact hlt

/-- **Theorem 3 Part (iii) — Exact subwavelength `R^3 T^5` asymptotics & universal critical radii**. -/
theorem thm3_part_iii_small_xi :
    ((fun ξ : ℝ => PsiGen ξ - (90 * M5Const / Real.pi ^ 3) * ξ)
        =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3)) ∧
    ((fun ξ : ℝ => PsiNonMag ξ - (60 * M5Const / Real.pi ^ 3) * ξ)
        =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3)) ∧
    (∃ ξc : ℝ, 0 < ξc ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξc → PsiGen ξ < 1) ∧
    (∃ ξc : ℝ, 0 < ξc ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξc → PsiNonMag ξ < 1) := by
  have hgen_raw := psi_small_xi_isBigO
    (fun _ hℓ p => budgetGen_pos hℓ p) (fun _ hℓ p => budgetGen_le_pi hℓ p)
  have hgen_const :
      (45 * (budgetGen 1 Polarization.TM + budgetGen 1 Polarization.TE) * M5Const) / Real.pi ^ 4 =
        90 * M5Const / Real.pi ^ 3 := by
    unfold budgetGen
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    ring
  have hgen : (fun ξ : ℝ => PsiGen ξ - (90 * M5Const / Real.pi ^ 3) * ξ)
      =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3) := by
    rw [← hgen_const]
    exact hgen_raw
  have hnm_raw := psi_small_xi_isBigO
    (fun _ hℓ p => budgetNonMag_pos hℓ p) (fun _ hℓ p => budgetNonMag_le_pi hℓ p)
  have hnm_const :
      (45 * (budgetNonMag 1 Polarization.TM + budgetNonMag 1 Polarization.TE) * M5Const) / Real.pi ^ 4 =
        60 * M5Const / Real.pi ^ 3 := by
    unfold budgetNonMag
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    ring
  have hnm : (fun ξ : ℝ => PsiNonMag ξ - (60 * M5Const / Real.pi ^ 3) * ξ)
      =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3) := by
    rw [← hnm_const]
    exact hnm_raw
  exact ⟨hgen, hnm,
    exists_crit_radius_of_tendsto_zero (tendsto_zero_of_sub_linear_isBigO hgen),
    exists_crit_radius_of_tendsto_zero (tendsto_zero_of_sub_linear_isBigO hnm)⟩

/-- Helper: a continuous function on `(0, ∞)` with finite limits at `0⁺` and `∞` is bounded above. -/
lemma bddAbove_Ioi_of_continuousOn_tendsto {f : ℝ → ℝ} {L0 L1 : ℝ}
    (hf_cont : ContinuousOn f (Ioi (0 : ℝ)))
    (h0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L0))
    (h1 : Tendsto f atTop (𝓝 L1)) :
    BddAbove (f '' Ioi (0 : ℝ)) := by
  have hsmall := h0.eventually (gt_mem_nhds (lt_add_one L0))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsmall
  rcases hsmall with ⟨δ, hδ, hδ_prop⟩
  have hbig := h1.eventually (gt_mem_nhds (lt_add_one L1))
  rw [Filter.eventually_atTop] at hbig
  rcases hbig with ⟨B0, hB0⟩
  set a := δ / 2
  set b := max (a + 1) B0
  have ha : 0 < a := half_pos hδ
  have hab : a ≤ b := le_trans (by linarith) (le_max_left _ _)
  have hcomp : IsCompact (Icc a b) := isCompact_Icc
  have hcont_ab : ContinuousOn f (Icc a b) :=
    hf_cont.mono fun x hx => lt_of_lt_of_le ha hx.1
  rcases hcomp.exists_isMaxOn ⟨a, le_rfl, hab⟩ hcont_ab with ⟨x_max, _, hx_max⟩
  refine ⟨max (max (L0 + 1) (L1 + 1)) (f x_max), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxa : x < a
  · have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx]
      exact lt_trans hxa (half_lt_self hδ)
    exact le_trans (le_of_lt (hδ_prop hdist hx)) (le_trans (le_max_left _ _) (le_max_left _ _))
  · push Not at hxa
    by_cases hxb : b < x
    · have hxB : B0 ≤ x := le_trans (le_max_right _ _) (le_of_lt hxb)
      exact le_trans (le_of_lt (hB0 x hxB)) (le_trans (le_max_right _ _) (le_max_left _ _))
    · push Not at hxb
      exact le_trans (hx_max ⟨hxa, hxb⟩) (le_max_right _ _)

/-- **Theorem 3 Part (ii) — Global Boundedness** given the macroscopic limits `Ψ(ξ) → 1`. -/
theorem thm3_part_ii_bddAbove
    (hgen_top : Tendsto PsiGen atTop (𝓝 (1 : ℝ)))
    (hnm_top : Tendsto PsiNonMag atTop (𝓝 (1 : ℝ))) :
    BddAbove (PsiGen '' Ioi (0 : ℝ)) ∧ BddAbove (PsiNonMag '' Ioi (0 : ℝ)) := by
  have ⟨hcont_gen, hcont_nm, _⟩ := thm3_part_ii_cont_pos
  have ⟨hO_gen, hO_nm, _, _⟩ := thm3_part_iii_small_xi
  exact ⟨bddAbove_Ioi_of_continuousOn_tendsto hcont_gen
      (tendsto_zero_of_sub_linear_isBigO hO_gen) hgen_top,
    bddAbove_Ioi_of_continuousOn_tendsto hcont_nm
      (tendsto_zero_of_sub_linear_isBigO hO_nm) hnm_top⟩

/-! ### 5. Headline Unconditional Theorem 3 (`theorem_3_unconditional_proof`) -/

/-- **Theorem 3 (`thm:psi`, Parts (i)–(iii) — Unconditional).**
Matches `theorem_3_unconditional` in `Statements.lean` verbatim with zero external hypotheses. -/
theorem theorem_3_unconditional_proof :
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
    ((∀ ξ : ℝ, 0 < ξ → ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
        ∀ n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TM) +
           channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TE)) ≤ C * q ^ n) ∧
      ContinuousOn PsiGen (Ioi (0 : ℝ)) ∧ ContinuousOn PsiNonMag (Ioi (0 : ℝ)) ∧
      (∀ ξ : ℝ, 0 < ξ → 0 < PsiGen ξ ∧ 0 < PsiNonMag ξ)) ∧
    ((∃! u5 : ℝ, 0 < u5 ∧ u5 = 5 * (1 - Real.exp (-u5))) ∧
      (∀ u5 : ℝ, 0 < u5 → u5 = 5 * (1 - Real.exp (-u5)) →
        u5 ^ 5 / (Real.exp u5 - 1) = M5Const) ∧
      ((fun ξ : ℝ => PsiGen ξ - (90 * M5Const / Real.pi ^ 3) * ξ)
        =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3)) ∧
      ((fun ξ : ℝ => PsiNonMag ξ - (60 * M5Const / Real.pi ^ 3) * ξ)
        =O[𝓝[>] (0 : ℝ)] (fun ξ : ℝ => ξ ^ 3)) ∧
      (∃ ξc : ℝ, 0 < ξc ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξc → PsiGen ξ < 1) ∧
      (∃ ξc : ℝ, 0 < ξc ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξc → PsiNonMag ξ < 1)) := by
  have ⟨hcont_gen, hcont_nm, hpos⟩ := thm3_part_ii_cont_pos
  have ⟨hM5_uniq, hM5_val⟩ := thm3_part_iii_M5_char
  have ⟨hO_gen, hO_nm, hcrit_gen, hcrit_nm⟩ := thm3_part_iii_small_xi
  exact ⟨thm3_part_i_opt, thm3_part_i_fdt_gen, thm3_part_i_fdt_nonmag,
    ⟨thm3_part_ii_exp_conv, hcont_gen, hcont_nm, hpos⟩,
    ⟨hM5_uniq, hM5_val, hO_gen, hO_nm, hcrit_gen, hcrit_nm⟩⟩

end FiniteStefanBoltzmann
