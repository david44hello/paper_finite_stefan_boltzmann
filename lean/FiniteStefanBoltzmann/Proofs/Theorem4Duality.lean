-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FiniteStefanBoltzmann.Defs
public import FiniteStefanBoltzmann.Proofs.Lemma1Hankel
public import FiniteStefanBoltzmann.Proofs.PlanckIntegrals
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Theorem 4 Parts (ii) and (iii): Strong Convex Duality, Dual Attainment, KKT Profile,
Vanishing, Shape-Dependent `T^5` Ceiling, and All-Scale Asymptotics

Complete proofs of Parts `(ii-a)`, `(ii-b)`, and `(iii)` of `theorem_4_purcell_unified_law`:
* `thm4_part_ii_strong_duality_and_attainment`: strong duality `PsiUnifPrimal = PsiUnifDual`,
  dual attainment at `muP ≥ 0`, per-channel multipliers `lam ℓ p ≥ 0`, feasibility, continuity,
  compact support, complementary slackness, and primal attainment by `optEmissivityUnif`
  (unconditional, pure Mathlib + `Lemma1Hankel` + `PlanckIntegrals`).
* `thm4_part_ii_power_ceiling`: unified physical power ceiling
  `radiatedPower ≤ 4π R^2 σ T^4 PsiUnifDual` (unconditional).
* `thm4_part_ii_zero_pi`: vanishing `e_α = 0` a.e. and `radiatedPower = 0` at `Π = 0`
  (unconditional).
* `thm4_part_iii_shape_t5`: universal shape-dependent `T^5` ceiling (unconditional).
* `thm4_part_iii_small_xi_and_large_xi`: small-`ξ` slopes `60 M_5/π^3` & `30 M_5/π^3`,
  `PsiUnifDual ≤ Psi`, and `PsiUnifDual → 1` as `ξ → ∞` (using `Thm4Inputs`).
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology
open Filter MeasureTheory Set

/-! ### 0. Minimal Input Structure (Watson + Theorem 3 Macroscopic Limits) -/

/-- Minimal external inputs needed only for the large-`ξ` recovery in `thm4_part_iii_small_xi_and_large_xi`. -/
structure Thm4Inputs : Prop where
  watson : ∀ ℓ : ℕ, ∀ x : ℝ, 1 ≤ ℓ → (ℓ : ℝ) + 1 / 2 < x →
    hankelSq ℓ x < (x * Real.sqrt (x ^ 2 - ((ℓ : ℝ) + 1 / 2) ^ 2))⁻¹
  psiGen_tendsto_one : Tendsto PsiGen atTop (𝓝 1)
  psiNonMag_tendsto_one : Tendsto PsiNonMag atTop (𝓝 1)

/-! ### 1. Basic Algebraic, Hankel, Planck, and Combinatorial Helpers -/

local instance instFintypePolarizationThm4 : Fintype Polarization where
  elems := {.TM, .TE}
  complete p := by cases p <;> simp

lemma hankelSq_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) : 0 < hankelSq ℓ x :=
  (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx

private lemma hankelSq_ge_inv_sq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) :
    x ^ (-(2 : ℤ)) ≤ hankelSq ℓ x := by
  have h1 := (lemma_1_hankel_properties_proof ℓ hℓ).2.1 x hx
  rw [zpow_neg, inv_le_iff_one_le_mul₀' (by positivity)]
  simpa [zpow_natCast] using h1

private lemma hankelSq_strictAntiOn {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : StrictAntiOn (hankelSq ℓ) (Ioi (0 : ℝ)) :=
  (lemma_1_hankel_properties_proof ℓ hℓ).2.2.2.1

private lemma hankelSq_one_eq {x : ℝ} (hx : 0 < x) :
    hankelSq 1 x = x ^ (-(4 : ℤ)) + x ^ (-(2 : ℤ)) := by
  rw [hankelSq_eq_sum 1 hx, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : rayleighCoeff 1 0 = 1 := rayleighCoeff_zero 1
  have h1 : rayleighCoeff 1 1 = 1 := by unfold rayleighCoeff; norm_num
  rw [h0, h1]
  norm_num
  ring

private lemma measurable_hankelSq (ℓ : ℕ) : Measurable (hankelSq ℓ) := by
  unfold hankelSq sphericalHankel1 reverseBesselPoly
  have hof : Measurable (fun x : ℝ => (x : ℂ)) := Complex.continuous_ofReal.measurable
  have hpoly : Measurable (fun x : ℝ =>
      ∑ k ∈ Finset.range (ℓ + 1),
        ((Nat.factorial (ℓ + k) : ℂ) /
          ((2 : ℂ) ^ k * (Nat.factorial k : ℂ) * (Nat.factorial (ℓ - k) : ℂ))) *
          (Complex.I / (x : ℂ)) ^ k) :=
    Finset.measurable_sum _ fun k _ =>
      measurable_const.mul ((measurable_const.div hof).pow_const k)
  have hsp : Measurable (fun x : ℝ =>
      (-Complex.I) ^ (ℓ + 1) * Complex.exp (Complex.I * (x : ℂ)) *
        (∑ k ∈ Finset.range (ℓ + 1),
          ((Nat.factorial (ℓ + k) : ℂ) /
            ((2 : ℂ) ^ k * (Nat.factorial k : ℂ) * (Nat.factorial (ℓ - k) : ℂ))) *
            (Complex.I / (x : ℂ)) ^ k) / (x : ℂ)) :=
    ((measurable_const.mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul hof))).mul hpoly).div hof
  exact hsp.norm.pow_const 2

private lemma measurable_planckWeight (ξ : ℝ) : Measurable (planckWeight ξ) := by
  unfold planckWeight
  exact measurable_id.div
    ((Real.continuous_exp.measurable.comp (measurable_id.div_const ξ)).sub measurable_const)

lemma budget_pos (B : ℕ → Polarization → ℝ) (hB : B = budgetGen ∨ B = budgetNonMag)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : Polarization) : 0 < B ℓ p := by
  rcases hB with rfl | rfl
  · unfold budgetGen
    exact div_pos Real.pi_pos (Nat.cast_pos.mpr hℓ)
  · cases p
    · simp only [budgetNonMag]
      exact div_pos Real.pi_pos (Nat.cast_pos.mpr hℓ)
    · simp only [budgetNonMag]
      exact div_pos Real.pi_pos (by positivity)

lemma budget_le_pi (B : ℕ → Polarization → ℝ) (hB : B = budgetGen ∨ B = budgetNonMag)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : Polarization) : B ℓ p ≤ Real.pi := by
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rcases hB with rfl | rfl
  · unfold budgetGen
    exact div_le_self Real.pi_pos.le hℓ1
  · cases p
    · simp only [budgetNonMag]
      exact div_le_self Real.pi_pos.le hℓ1
    · simp only [budgetNonMag]
      exact div_le_self Real.pi_pos.le (by linarith)

lemma pi_div_two_ell_add_one_le_budget (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : Polarization) :
    Real.pi / (2 * (ℓ : ℝ) + 1) ≤ B ℓ p := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  rcases hB with rfl | rfl
  · unfold budgetGen
    exact div_le_div_of_nonneg_left Real.pi_pos.le hℓpos (by linarith)
  · cases p
    · simp only [budgetNonMag]
      exact div_le_div_of_nonneg_left Real.pi_pos.le hℓpos (by linarith)
    · simp only [budgetNonMag]
      exact le_rfl

lemma one_sub_sqrt_nonneg {e : ℝ} (he0 : 0 ≤ e) : 0 ≤ 1 - Real.sqrt (1 - e) := by
  have h1 : Real.sqrt (1 - e) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  linarith

lemma one_sub_sqrt_le_one {e : ℝ} : 1 - Real.sqrt (1 - e) ≤ 1 := by
  linarith [Real.sqrt_nonneg (1 - e)]

lemma le_two_mul_one_sub_sqrt {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    e ≤ 2 * (1 - Real.sqrt (1 - e)) := by
  set r := Real.sqrt (1 - e)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hr2 : r ^ 2 = 1 - e := Real.sq_sqrt (by linarith)
  nlinarith

private lemma planckWeight_nonneg {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    0 ≤ planckWeight ξ x :=
  (planckWeight_pos hξ hx).le

private lemma planckWeight_le_exp {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    planckWeight ξ x ≤ 2 * ξ * Real.exp (-x / (2 * ξ)) := by
  have h := planckWeight_le_two_mul_exp hξ hx
  have harg : -x / (2 * ξ) = -(x / (2 * ξ)) := by ring
  simpa [harg] using h

lemma planckWeight_mul_x4_le_M5 {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    planckWeight ξ x * x ^ 4 ≤ ξ ^ 5 * M5Const := by
  have hu : 0 < x / ξ := div_pos hx hξ
  have hM5 := pow_five_div_exp_sub_one_le_M5 hu
  have hEq : planckWeight ξ x * x ^ 4 = ξ ^ 5 * ((x / ξ) ^ 5 / (Real.exp (x / ξ) - 1)) := by
    unfold planckWeight
    field_simp
  rw [hEq]
  exact mul_le_mul_of_nonneg_left hM5 (by positivity)

lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi b) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) b

lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x in Ioi b, Real.exp (-a * x)) = Real.exp (-a * b) / a := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) b
  simpa [neg_mul, div_neg, neg_div, neg_neg] using h

lemma integrableOn_planckWeight_mul {ξ : ℝ} (hξ : 0 < ξ) {e : ℝ → ℝ}
    (he_meas : Measurable e)
    (he_bd : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ e x ∧ e x ≤ 1) :
    IntegrableOn (fun x : ℝ => planckWeight ξ x * e x) (Ioi (0 : ℝ)) := by
  refine (planckWeight_integrableOn hξ).mono' ?_ ?_
  · exact ((planckWeight_continuousOn hξ).aestronglyMeasurable measurableSet_Ioi).mul
      he_meas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, he_bd] with x hx hbd
    have hw := planckWeight_nonneg hξ hx
    rw [Real.norm_of_nonneg (mul_nonneg hw hbd.1)]
    exact mul_le_of_le_one_right hw hbd.2

lemma integrableOn_x_mul_planckWeight {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (fun x : ℝ => x * planckWeight ξ x) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ => 8 * ξ ^ 2 * Real.exp (-(1 / (4 * ξ)) * x)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_Ioi (by positivity) 0).const_mul (8 * ξ ^ 2)
  refine hdom.mono'
    ((continuousOn_id.aestronglyMeasurable measurableSet_Ioi).mul
      ((planckWeight_continuousOn hξ).aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rw [Real.norm_of_nonneg (mul_nonneg hx0.le (planckWeight_nonneg hξ hx0))]
  have h1 : x / (4 * ξ) ≤ Real.exp (x / (4 * ξ)) := by
    linarith [Real.add_one_le_exp (x / (4 * ξ))]
  have h2 : x ≤ 4 * ξ * Real.exp (x / (4 * ξ)) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * ξ)
    have hmul : 4 * ξ * (x / (4 * ξ)) = x := by field_simp
    linarith
  have h3 := planckWeight_le_exp hξ hx0
  have hexp : Real.exp (x / (4 * ξ)) * Real.exp (-x / (2 * ξ)) = Real.exp (-(1 / (4 * ξ)) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc x * planckWeight ξ x
      ≤ (4 * ξ * Real.exp (x / (4 * ξ))) * (2 * ξ * Real.exp (-x / (2 * ξ))) :=
        mul_le_mul h2 h3 (planckWeight_nonneg hξ hx0) (by positivity)
    _ = 8 * ξ ^ 2 * (Real.exp (x / (4 * ξ)) * Real.exp (-x / (2 * ξ))) := by ring
    _ = 8 * ξ ^ 2 * Real.exp (-(1 / (4 * ξ)) * x) := by rw [hexp]

lemma doubleFactorial_ge_factorial : ∀ ℓ : ℕ, 1 ≤ ℓ →
    Nat.factorial ℓ ≤ Nat.doubleFactorial (2 * ℓ - 1)
  | 0, h => absurd h (by omega)
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := doubleFactorial_ge_factorial (n + 1) (by omega)
    have h1 : 2 * (n + 2) - 1 = (2 * (n + 1) - 1) + 2 := by omega
    rw [h1, Nat.doubleFactorial_add_two, Nat.factorial_succ]
    have h2 : n + 2 ≤ 2 * (n + 1) - 1 + 2 := by omega
    exact Nat.mul_le_mul h2 ih

lemma pow_div_exp_le_factorial (ℓ : ℕ) :
    ((ℓ : ℝ) ^ ℓ) / Real.exp (ℓ : ℝ) ≤ (Nat.factorial ℓ : ℝ) := by
  have h1 : (ℓ : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) ≤ Real.exp (ℓ : ℝ) :=
    Real.pow_div_factorial_le_exp (ℓ : ℝ) (Nat.cast_nonneg ℓ) ℓ
  have hfac : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
  have hexp : 0 < Real.exp (ℓ : ℝ) := Real.exp_pos _
  rw [div_le_iff₀ hexp]
  rw [div_le_iff₀ hfac] at h1
  linarith

lemma integral_inv_x4_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => (1 : ℝ) / x ^ 4) (Ioi a) ∧
    (∫ x in Ioi a, (1 : ℝ) / x ^ 4) = 1 / (3 * a ^ 3) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-(4 : ℝ))) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have heq : EqOn (fun x : ℝ => (1 : ℝ) / x ^ 4) (fun x : ℝ => x ^ (-(4 : ℝ))) (Ioi a) := by
    intro x hx
    have hx0 : 0 < x := lt_trans ha hx
    dsimp only
    rw [one_div, Real.rpow_neg hx0.le, ← Real.rpow_natCast]
    norm_num
  have hint : IntegrableOn (fun x : ℝ => (1 : ℝ) / x ^ 4) (Ioi a) :=
    h1.congr_fun heq.symm measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt (by norm_num) ha]
  have hpow : a ^ (-(4 : ℝ) + 1) = (a ^ 3)⁻¹ := by
    have : -(4 : ℝ) + 1 = -((3 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_neg ha.le, Real.rpow_natCast]
  rw [hpow]
  field_simp
  ring

lemma integrableOn_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma setIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    (∫ x in t, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in t, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### 2. `MultipoleChannel` Enumeration and `tsum` Decomposition -/

/-- Equivalence between `MultipoleChannel` and `Σ n, Fin (2 * (n + 1) + 1) × Polarization`. -/
def channelEquiv : MultipoleChannel ≃ Σ n : ℕ, Fin (2 * (n + 1) + 1) × Polarization where
  toFun α :=
    ⟨α.ell - 1,
      ⟨(α.m + (α.ell : ℤ)).toNat, by
        have h1 : 1 ≤ α.ell := α.ell_pos
        have hm := α.m_le
        omega⟩,
      α.pol⟩
  invFun s :=
    { ell := s.1 + 1
      ell_pos := Nat.succ_pos s.1
      m := (s.2.1.val : ℤ) - ((s.1 + 1 : ℕ) : ℤ)
      m_le := by
        have hlt := s.2.1.isLt
        omega
      pol := s.2.2 }
  left_inv α := by
    cases α with
    | mk ell ell_pos m m_le pol =>
      have hnn : 0 ≤ m + (ell : ℤ) := by omega
      simp [Nat.sub_add_cancel ell_pos, Int.toNat_of_nonneg hnn]
  right_inv s := by
    rcases s with ⟨n, ⟨⟨i, hi⟩, p⟩⟩
    ext
    · simp
    · apply heq_of_eq
      ext
      · dsimp only
        omega
      · rfl

local instance instCountableMultipoleChannelThm4 : Countable MultipoleChannel :=
  channelEquiv.countable_iff.mpr inferInstance

/-- Construct a `MultipoleChannel` from degree index `n` (`ℓ = n + 1`), magnetic index `i`,
and polarization `p`. -/
def mkChannel (n : ℕ) (i : Fin (2 * (n + 1) + 1)) (p : Polarization) : MultipoleChannel :=
  channelEquiv.symm ⟨n, i, p⟩

@[simp] lemma mkChannel_ell (n : ℕ) (i : Fin (2 * (n + 1) + 1)) (p : Polarization) :
    (mkChannel n i p).ell = n + 1 := rfl

@[simp] lemma mkChannel_pol (n : ℕ) (i : Fin (2 * (n + 1) + 1)) (p : Polarization) :
    (mkChannel n i p).pol = p := rfl

lemma sum_polarization (f : Polarization → ℝ) :
    (∑ p : Polarization, f p) = f .TM + f .TE := by
  have : (Finset.univ : Finset Polarization) = {.TM, .TE} := by
    ext p; cases p <;> simp
  rw [this, Finset.sum_pair (by decide)]

lemma tsum_multipole_eq_tsum_deg {f : MultipoleChannel → ℝ} (hf : Summable f) :
    Summable (fun n : ℕ =>
      ∑ i : Fin (2 * (n + 1) + 1), (f (mkChannel n i .TM) + f (mkChannel n i .TE))) ∧
    (∑' α : MultipoleChannel, f α) =
      ∑' n : ℕ, ∑ i : Fin (2 * (n + 1) + 1), (f (mkChannel n i .TM) + f (mkChannel n i .TE)) := by
  have hcomp : Summable (fun s : Σ n : ℕ, Fin (2 * (n + 1) + 1) × Polarization =>
      f (channelEquiv.symm s)) :=
    (channelEquiv.symm.summable_iff).mpr hf
  have hrow : ∀ n : ℕ,
      (∑' x : Fin (2 * (n + 1) + 1) × Polarization, f (channelEquiv.symm ⟨n, x⟩)) =
        ∑ i : Fin (2 * (n + 1) + 1), (f (mkChannel n i .TM) + f (mkChannel n i .TE)) := by
    intro n
    rw [tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sum_polarization (fun p => f (mkChannel n i p))
  have hsum_sig := hcomp.sigma
  have htsum_sig := hcomp.tsum_sigma' (fun _ => Summable.of_finite)
  constructor
  · simpa only [hrow] using hsum_sig
  · rw [← channelEquiv.symm.tsum_eq, htsum_sig]
    congr 1
    ext n
    exact hrow n

lemma summable_multipole_of_nonneg_of_deg {f : MultipoleChannel → ℝ}
    (hf0 : ∀ α : MultipoleChannel, 0 ≤ f α)
    (hdeg : Summable (fun n : ℕ =>
      ∑ i : Fin (2 * (n + 1) + 1), (f (mkChannel n i .TM) + f (mkChannel n i .TE)))) :
    Summable f := by
  rw [← channelEquiv.symm.summable_iff]
  refine (summable_sigma_of_nonneg fun s => hf0 (channelEquiv.symm s)).mpr
    ⟨fun _ => Summable.of_finite, ?_⟩
  convert hdeg using 1
  ext n
  rw [tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_polarization (fun p => f (mkChannel n i p))

lemma summable_multipole_of_deg_pol {g : ℕ → Polarization → ℝ}
    (hg0 : ∀ ℓ p, 1 ≤ ℓ → 0 ≤ g ℓ p)
    (hsum : Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * (g (n + 1) .TM + g (n + 1) .TE))) :
    Summable (fun α : MultipoleChannel => g α.ell α.pol) ∧
    (∑' α : MultipoleChannel, g α.ell α.pol) =
      ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) * (g (n + 1) .TM + g (n + 1) .TE) := by
  have hrow : ∀ n : ℕ,
      (∑ i : Fin (2 * (n + 1) + 1), (g (mkChannel n i .TM).ell (mkChannel n i .TM).pol +
        g (mkChannel n i .TE).ell (mkChannel n i .TE).pol)) =
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * (g (n + 1) .TM + g (n + 1) .TE) := by
    intro n
    simp only [mkChannel_ell, mkChannel_pol, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have hf : Summable (fun α : MultipoleChannel => g α.ell α.pol) := by
    refine summable_multipole_of_nonneg_of_deg (fun α => hg0 α.ell α.pol α.ell_pos) ?_
    simpa only [hrow] using hsum
  refine ⟨hf, ?_⟩
  rw [(tsum_multipole_eq_tsum_deg hf).2]
  congr 1
  ext n
  exact hrow n

lemma summable_multipole_of_nonneg_le {f : MultipoleChannel → ℝ} {g : ℕ → Polarization → ℝ}
    (hf0 : ∀ α : MultipoleChannel, 0 ≤ f α)
    (hfg : ∀ α : MultipoleChannel, f α ≤ g α.ell α.pol)
    (hsum : Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * (g (n + 1) .TM + g (n + 1) .TE))) :
    Summable f ∧
    (∑' α : MultipoleChannel, f α) ≤
      ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) * (g (n + 1) .TM + g (n + 1) .TE) := by
  have hg0 : ∀ ℓ p, 1 ≤ ℓ → 0 ≤ g ℓ p := by
    intro ℓ p hℓ
    let α : MultipoleChannel := ⟨ℓ, hℓ, 0, by simp, p⟩
    exact (hf0 α).trans (hfg α)
  have ⟨hg_sum, hg_eq⟩ := summable_multipole_of_deg_pol hg0 hsum
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf0 hfg hg_sum
  refine ⟨hf_sum, ?_⟩
  rw [← hg_eq]
  exact hf_sum.tsum_le_tsum hfg hg_sum

/-- The finite set of all multipole channels with degree `1 ≤ α.ell ≤ K`. -/
def channelsUpTo (K : ℕ) : Finset MultipoleChannel :=
  (Finset.range K).biUnion fun n =>
    (Finset.univ : Finset (Fin (2 * (n + 1) + 1) × Polarization)).image
      (fun ip => mkChannel n ip.1 ip.2)

lemma mem_channelsUpTo {K : ℕ} {α : MultipoleChannel} :
    α ∈ channelsUpTo K ↔ α.ell ≤ K := by
  simp only [channelsUpTo, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨n, hn, i, p, rfl⟩
    simp only [mkChannel_ell]
    omega
  · intro hle
    rcases h : channelEquiv α with ⟨n, ⟨i, p⟩⟩
    have hn : n = α.ell - 1 := by
      have := congrArg Sigma.fst h
      simpa [channelEquiv] using this.symm
    refine ⟨n, by have := α.ell_pos; omega, i, p, ?_⟩
    unfold mkChannel
    rw [← h, channelEquiv.symm_apply_apply]

lemma sum_channelsUpTo (K : ℕ) (f : MultipoleChannel → ℝ) :
    (∑ α ∈ channelsUpTo K, f α) =
      ∑ n ∈ Finset.range K,
        ∑ i : Fin (2 * (n + 1) + 1), (f (mkChannel n i .TM) + f (mkChannel n i .TE)) := by
  unfold channelsUpTo
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_image]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact sum_polarization (fun p => f (mkChannel n i p))
    · intro a _ b _ hab
      have := channelEquiv.symm.injective hab
      simpa using this
  · intro n₁ _ n₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h1 with ⟨i₁, p₁, rfl⟩
    rcases h2 with ⟨i₂, p₂, hEq⟩
    have hell : (mkChannel n₂ i₂ p₂).ell = (mkChannel n₁ i₁ p₁).ell :=
      congrArg MultipoleChannel.ell hEq
    simp only [mkChannel_ell] at hell
    exact hne (by omega)

lemma sum_channelsUpTo_deg_pol (K : ℕ) (g : ℕ → Polarization → ℝ) :
    (∑ α ∈ channelsUpTo K, g α.ell α.pol) =
      ∑ n ∈ Finset.range K, (2 * ((n + 1 : ℕ) : ℝ) + 1) * (g (n + 1) .TM + g (n + 1) .TE) := by
  rw [sum_channelsUpTo]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [mkChannel_ell, mkChannel_pol, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-! ### 3. Exponential Decay, Summability, and Uniform Purcell Majorant -/

lemma isFeasibleSpectrum_zero {ℓ : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    IsFeasibleSpectrum ℓ B (fun _ => 0) := by
  refine ⟨measurable_const, Eventually.of_forall fun _ => ⟨le_rfl, zero_le_one⟩, by simp, ?_⟩
  simpa using hB

lemma channelOpt_integral_le_exp_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ξ B : ℝ} (hξ : 0 < ξ) {e : ℝ → ℝ} (he : IsFeasibleSpectrum ℓ B e) :
    (∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x) ≤
      2 * ξ * B * ((ℓ : ℝ) / 3) ^ 2 * (Real.exp 1 / 3) ^ (2 * ℓ) +
        4 * ξ ^ 2 * Real.exp (-(ℓ : ℝ) / (6 * ξ)) := by
  set x0 : ℝ := (ℓ : ℝ) / 3
  have hx0 : 0 < x0 := by positivity
  have hint : IntegrableOn (fun x : ℝ => planckWeight ξ x * e x) (Ioi (0 : ℝ)) :=
    integrableOn_planckWeight_mul hξ he.1 he.2.1
  have hsplit : Ioi (0 : ℝ) = Ioc 0 x0 ∪ Ioi x0 := (Ioc_union_Ioi_eq_Ioi hx0.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) x0) (Ioi x0) := Ioc_disjoint_Ioi_same
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx0.le))]
  apply add_le_add
  · have hfac_ge : (Nat.factorial ℓ : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by
      exact_mod_cast doubleFactorial_ge_factorial ℓ hℓ
    have hdf_pos : (0 : ℝ) < (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.factorial_pos ℓ)) hfac_ge
    set C : ℝ := 2 * ξ * x0 ^ (2 * ℓ + 2) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)
    have hC0 : 0 ≤ C := by positivity
    have hlow : (∫ x in Ioc 0 x0, planckWeight ξ x * e x) ≤
        ∫ x in Ioc 0 x0, C * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
      refine integral_mono_ae (hint.mono_set Ioc_subset_Ioi_self)
        ((he.2.2.1.mono_set Ioc_subset_Ioi_self).const_mul C) ?_
      have hbd_ioc : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc 0 x0)), 0 ≤ e x ∧ e x ≤ 1 :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self he.2.1
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hbd_ioc] with x hx hbd
      have hx0' : 0 < x := hx.1
      have hxx0 : x ≤ x0 := hx.2
      have hw : planckWeight ξ x ≤ ξ := planckWeight_le_xi hξ hx0'
      have hlead := hankelSq_ge_leading ℓ hℓ x hx0'
      have hpow_ge : x0 ^ (-(2 * (ℓ : ℤ) + 2)) ≤ x ^ (-(2 * (ℓ : ℤ) + 2)) := by
        rw [zpow_neg, zpow_neg]
        refine inv_anti₀ (by positivity) ?_
        have : (2 * (ℓ : ℤ) + 2) = ((2 * ℓ + 2 : ℕ) : ℤ) := by push_cast; rfl
        rw [this, zpow_natCast, zpow_natCast]
        exact pow_le_pow_left₀ hx0'.le hxx0 _
      have hh_ge : ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) / x0 ^ (2 * ℓ + 2) ≤ hankelSq ℓ x := by
        calc ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) / x0 ^ (2 * ℓ + 2)
            = ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x0 ^ (-(2 * (ℓ : ℤ) + 2)) := by
              have hinv : (x0 ^ (2 * ℓ + 2))⁻¹ = x0 ^ (-(2 * (ℓ : ℤ) + 2)) := by
                have hexp : (2 * (ℓ : ℤ) + 2) = ((2 * ℓ + 2 : ℕ) : ℤ) := by push_cast; rfl
                rw [zpow_neg, hexp, zpow_natCast]
              rw [div_eq_mul_inv, hinv]
          _ ≤ ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) :=
              mul_le_mul_of_nonneg_left hpow_ge (sq_nonneg _)
          _ ≤ hankelSq ℓ x := hlead
      have h2ξ : 2 * ξ ≤ C * hankelSq ℓ x := by
        have hCeq : C * (((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) / x0 ^ (2 * ℓ + 2)) = 2 * ξ := by
          dsimp only [C]; field_simp
        rw [← hCeq]
        exact mul_le_mul_of_nonneg_left hh_ge hC0
      calc planckWeight ξ x * e x
          ≤ ξ * (2 * (1 - Real.sqrt (1 - e x))) :=
            mul_le_mul hw (le_two_mul_one_sub_sqrt hbd.1 hbd.2) hbd.1 hξ.le
        _ = (2 * ξ) * (1 - Real.sqrt (1 - e x)) := by ring
        _ ≤ (C * hankelSq ℓ x) * (1 - Real.sqrt (1 - e x)) :=
            mul_le_mul_of_nonneg_right h2ξ (one_sub_sqrt_nonneg hbd.1)
        _ = C * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by ring
    have hnn_h : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hbd
      exact mul_nonneg (hankelSq_pos hℓ hx).le (one_sub_sqrt_nonneg hbd.1)
    have hmon : (∫ x in Ioc 0 x0, hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) ≤ B := by
      calc (∫ x in Ioc 0 x0, hankelSq ℓ x * (1 - Real.sqrt (1 - e x)))
          ≤ ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) :=
            setIntegral_mono_set he.2.2.1 hnn_h (Eventually.of_forall Ioc_subset_Ioi_self)
        _ ≤ B := he.2.2.2
    have hCB : C * B ≤ 2 * ξ * B * ((ℓ : ℝ) / 3) ^ 2 * (Real.exp 1 / 3) ^ (2 * ℓ) := by
      have hB0 : 0 ≤ B := le_trans (integral_nonneg_of_ae hnn_h) he.2.2.2
      have hratio : x0 ^ (2 * ℓ + 2) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) ≤
          ((ℓ : ℝ) / 3) ^ 2 * (Real.exp 1 / 3) ^ (2 * ℓ) := by
        have hlow_sq : (((ℓ : ℝ) ^ ℓ) / Real.exp (ℓ : ℝ)) ^ 2 ≤
            (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            ((pow_div_exp_le_factorial ℓ).trans hfac_ge) 2
        have hpos_sq : 0 < (((ℓ : ℝ) ^ ℓ) / Real.exp (ℓ : ℝ)) ^ 2 := by positivity
        calc x0 ^ (2 * ℓ + 2) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)
            ≤ x0 ^ (2 * ℓ + 2) / ((((ℓ : ℝ) ^ ℓ) / Real.exp (ℓ : ℝ)) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) hpos_sq hlow_sq
          _ = ((ℓ : ℝ) / 3) ^ 2 * (Real.exp 1 / 3) ^ (2 * ℓ) := by
              have hexp_pow : Real.exp (ℓ : ℝ) = (Real.exp 1) ^ ℓ := by
                rw [← Real.exp_natCast_mul, mul_one]
              dsimp only [x0]
              rw [hexp_pow, pow_add, div_pow, div_pow, div_pow, div_pow, ← pow_mul]
              have hℓne : (ℓ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hℓ).ne'
              have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
              field_simp
              ring
      calc C * B = 2 * ξ * B * (x0 ^ (2 * ℓ + 2) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)) := by
            dsimp only [C]; ring
        _ ≤ 2 * ξ * B * (((ℓ : ℝ) / 3) ^ 2 * (Real.exp 1 / 3) ^ (2 * ℓ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 2 * ξ * B * ((ℓ : ℝ) / 3) ^ 2 * (Real.exp 1 / 3) ^ (2 * ℓ) := by ring
    calc (∫ x in Ioc 0 x0, planckWeight ξ x * e x)
        ≤ C * (∫ x in Ioc 0 x0, hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
          simpa [integral_const_mul] using hlow
      _ ≤ C * B := mul_le_mul_of_nonneg_left hmon hC0
      _ ≤ 2 * ξ * B * ((ℓ : ℝ) / 3) ^ 2 * (Real.exp 1 / 3) ^ (2 * ℓ) := hCB
  · have hdom : IntegrableOn (fun x : ℝ => 2 * ξ * Real.exp (-(1 / (2 * ξ)) * x)) (Ioi x0) :=
      (integrableOn_exp_neg_mul_Ioi (by positivity) x0).const_mul (2 * ξ)
    have hhigh : (∫ x in Ioi x0, planckWeight ξ x * e x) ≤
        ∫ x in Ioi x0, 2 * ξ * Real.exp (-(1 / (2 * ξ)) * x) := by
      refine integral_mono_ae (hint.mono_set (Ioi_subset_Ioi hx0.le)) hdom ?_
      have hbd_ioi : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi x0)), 0 ≤ e x ∧ e x ≤ 1 :=
        ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx0.le) he.2.1
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hbd_ioi] with x hx hbd
      have hx' : 0 < x := lt_trans hx0 hx
      have h1 : planckWeight ξ x * e x ≤ planckWeight ξ x :=
        mul_le_of_le_one_right (planckWeight_nonneg hξ hx') hbd.2
      have h2 := planckWeight_le_exp hξ hx'
      have hEq : -(1 / (2 * ξ)) * x = -x / (2 * ξ) := by ring
      rw [hEq]
      exact h1.trans h2
    calc (∫ x in Ioi x0, planckWeight ξ x * e x)
        ≤ ∫ x in Ioi x0, 2 * ξ * Real.exp (-(1 / (2 * ξ)) * x) := hhigh
      _ = 2 * ξ * (Real.exp (-(1 / (2 * ξ)) * x0) / (1 / (2 * ξ))) := by
          rw [integral_const_mul, integral_exp_neg_mul_Ioi (by positivity) x0]
      _ = 4 * ξ ^ 2 * Real.exp (-(ℓ : ℝ) / (6 * ξ)) := by
          have harg : -(1 / (2 * ξ)) * x0 = -(ℓ : ℝ) / (6 * ξ) := by
            dsimp only [x0]; ring
          rw [harg]
          field_simp
          ring

lemma channelOpt_bddAbove {ℓ : ℕ} {ξ B : ℝ} (hξ : 0 < ξ) :
    BddAbove {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
      IntegrableOn (fun x : ℝ => planckWeight ξ x * e x) (Ioi (0 : ℝ)) ∧
      val = ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x} := by
  refine ⟨∫ x in Ioi (0 : ℝ), planckWeight ξ x, ?_⟩
  rintro val ⟨e, he, hint, rfl⟩
  refine integral_mono_ae hint (planckWeight_integrableOn hξ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hbd
  exact mul_le_of_le_one_right (planckWeight_nonneg hξ hx) hbd.2

private lemma channelOpt_nonneg {ℓ : ℕ} {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 ≤ B) :
    0 ≤ channelOpt ℓ ξ B := by
  unfold channelOpt channelOptWeight
  exact le_csSup (channelOpt_bddAbove hξ) ⟨fun _ => 0, isFeasibleSpectrum_zero hB, by simp, by simp⟩

lemma channelOpt_le_exp_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 ≤ B) :
    channelOpt ℓ ξ B ≤
      2 * ξ * B * ((ℓ : ℝ) / 3) ^ 2 * (Real.exp 1 / 3) ^ (2 * ℓ) +
        4 * ξ ^ 2 * Real.exp (-(ℓ : ℝ) / (6 * ξ)) := by
  unfold channelOpt channelOptWeight
  refine csSup_le ⟨0, fun _ => 0, isFeasibleSpectrum_zero hB, by simp, by simp⟩ ?_
  rintro val ⟨e, he, _, rfl⟩
  exact channelOpt_integral_le_exp_bound hℓ hξ he

lemma summable_poly_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) ^ k) * r ^ n) := by
  simpa using summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hr0])

lemma summable_channelOpt (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) {ξ : ℝ} (hξ : 0 < ξ) :
    Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (n + 1) ξ (B (n + 1) .TM) + channelOpt (n + 1) ξ (B (n + 1) .TE))) := by
  set r1 : ℝ := (Real.exp 1 / 3) ^ 2
  set r2 : ℝ := Real.exp (-(1 / (6 * ξ)))
  have hr1_0 : 0 ≤ r1 := by positivity
  have hr1_lt : r1 < 1 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hq : Real.exp 1 / 3 < 1 := (div_lt_one (by norm_num)).mpr he3
    have hq0 : 0 < Real.exp 1 / 3 := div_pos (Real.exp_pos 1) (by norm_num)
    dsimp only [r1]
    nlinarith
  have hr2_0 : 0 ≤ r2 := (Real.exp_pos _).le
  have hr2_lt : r2 < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hsum_dom : Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * 2 *
        (2 * ξ * Real.pi * (((n + 1 : ℕ) : ℝ) / 3) ^ 2 * r1 ^ (n + 1) +
          4 * ξ ^ 2 * r2 ^ (n + 1))) := by
    have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3 * r1 ^ (n + 1)) :=
      (summable_poly_mul_geom hr1_0 hr1_lt 3).comp_injective Nat.succ_injective
    have h2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r1 ^ (n + 1)) :=
      (summable_poly_mul_geom hr1_0 hr1_lt 2).comp_injective Nat.succ_injective
    have h3 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r2 ^ (n + 1)) := by
      have h := (summable_poly_mul_geom hr2_0 hr2_lt 1).comp_injective Nat.succ_injective
      simpa [Function.comp_def] using h
    have h4 : Summable (fun n : ℕ => r2 ^ (n + 1)) :=
      (summable_geometric_of_lt_one hr2_0 hr2_lt).comp_injective Nat.succ_injective
    have hcomb := (((h1.mul_left (8 * ξ * Real.pi / 9)).add
      (h2.mul_left (4 * ξ * Real.pi / 9))).add
      (h3.mul_left (16 * ξ ^ 2))).add (h4.mul_left (8 * ξ ^ 2))
    convert hcomb using 1
    ext n
    ring
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum_dom
  · exact mul_nonneg (by positivity)
      (add_nonneg (channelOpt_nonneg hξ (budget_pos B hB (n + 1) (Nat.succ_pos n) .TM).le)
        (channelOpt_nonneg hξ (budget_pos B hB (n + 1) (Nat.succ_pos n) .TE).le))
  · have hbound : ∀ p : Polarization,
        channelOpt (n + 1) ξ (B (n + 1) p) ≤
          2 * ξ * Real.pi * (((n + 1 : ℕ) : ℝ) / 3) ^ 2 * r1 ^ (n + 1) +
            4 * ξ ^ 2 * r2 ^ (n + 1) := by
      intro p
      have hb := channelOpt_le_exp_bound (Nat.succ_pos n) hξ
        (budget_pos B hB (n + 1) (Nat.succ_pos n) p).le
      have hBpi := budget_le_pi B hB (n + 1) (Nat.succ_pos n) p
      have hr1_eq : (Real.exp 1 / 3) ^ (2 * (n + 1)) = r1 ^ (n + 1) := by
        dsimp only [r1]; rw [pow_mul]
      have hr2_eq : Real.exp (-((n + 1 : ℕ) : ℝ) / (6 * ξ)) = r2 ^ (n + 1) := by
        dsimp only [r2]; rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [hr1_eq, hr2_eq] at hb
      refine hb.trans ?_
      refine add_le_add ?_ le_rfl
      have hfac : 0 ≤ (((n + 1 : ℕ) : ℝ) / 3) ^ 2 * r1 ^ (n + 1) := by positivity
      calc 2 * ξ * B (n + 1) p * (((n + 1 : ℕ) : ℝ) / 3) ^ 2 * r1 ^ (n + 1)
          = (2 * ξ * B (n + 1) p) * ((((n + 1 : ℕ) : ℝ) / 3) ^ 2 * r1 ^ (n + 1)) := by ring
        _ ≤ (2 * ξ * Real.pi) * ((((n + 1 : ℕ) : ℝ) / 3) ^ 2 * r1 ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBpi (by positivity)) hfac
        _ = 2 * ξ * Real.pi * (((n + 1 : ℕ) : ℝ) / 3) ^ 2 * r1 ^ (n + 1) := by ring
    have hsum2 := add_le_add (hbound .TM) (hbound .TE)
    have hpos : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    calc (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOpt (n + 1) ξ (B (n + 1) .TM) + channelOpt (n + 1) ξ (B (n + 1) .TE))
        ≤ (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          ((2 * ξ * Real.pi * (((n + 1 : ℕ) : ℝ) / 3) ^ 2 * r1 ^ (n + 1) +
            4 * ξ ^ 2 * r2 ^ (n + 1)) +
           (2 * ξ * Real.pi * (((n + 1 : ℕ) : ℝ) / 3) ^ 2 * r1 ^ (n + 1) +
            4 * ξ ^ 2 * r2 ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hsum2 hpos
      _ = (2 * ((n + 1 : ℕ) : ℝ) + 1) * 2 *
          (2 * ξ * Real.pi * (((n + 1 : ℕ) : ℝ) / 3) ^ 2 * r1 ^ (n + 1) +
            4 * ξ ^ 2 * r2 ^ (n + 1)) := by ring

lemma integrableOn_purcell_of_feasible {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {B : ℝ} {e : ℝ → ℝ} (he : IsFeasibleSpectrum ℓ B e) :
    IntegrableOn (fun x : ℝ => (1 - Real.sqrt (1 - e x)) / x ^ 4) (Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (1 - Real.sqrt (1 - e x)) / x ^ 4)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (measurable_const.sub (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub he.1))).div (measurable_id.pow_const 4)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · refine (he.2.2.1.mono_set Ioc_subset_Ioi_self).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    have hbd_ioc : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc 0 1)), 0 ≤ e x ∧ e x ≤ 1 :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self he.2.1
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hbd_ioc] with x hx hbd
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hu0 : 0 ≤ 1 - Real.sqrt (1 - e x) := one_sub_sqrt_nonneg hbd.1
    rw [Real.norm_of_nonneg (div_nonneg hu0 (by positivity)), div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hu0
    have hdf1 : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
      have : 1 ≤ Nat.doubleFactorial (2 * ℓ - 1) :=
        le_trans (Nat.factorial_pos ℓ) (doubleFactorial_ge_factorial ℓ hℓ)
      have h1 : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by exact_mod_cast this
      nlinarith
    have hpow : (x ^ 4)⁻¹ ≤ x ^ (-(2 * (ℓ : ℤ) + 2)) := by
      rw [zpow_neg]
      refine inv_anti₀ (by positivity) ?_
      have hexp : 4 ≤ 2 * ℓ + 2 := by omega
      have : (2 * (ℓ : ℤ) + 2) = ((2 * ℓ + 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [this, zpow_natCast]
      exact pow_le_pow_of_le_one hx0.le hx1 hexp
    calc (x ^ 4)⁻¹
        = 1 * (x ^ 4)⁻¹ := (one_mul _).symm
      _ ≤ ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) :=
          mul_le_mul hdf1 hpow (by positivity) (by positivity)
      _ ≤ hankelSq ℓ x := hankelSq_ge_leading ℓ hℓ x hx0
  · have hdom : IntegrableOn (fun x : ℝ => x ^ (-(4 : ℝ))) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hdom.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    have hbd_ioi := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi zero_le_one) he.2.1
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hbd_ioi] with x hx hbd
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hu0 : 0 ≤ 1 - Real.sqrt (1 - e x) := one_sub_sqrt_nonneg hbd.1
    have hu1 : 1 - Real.sqrt (1 - e x) ≤ 1 := one_sub_sqrt_le_one
    rw [Real.norm_of_nonneg (div_nonneg hu0 (by positivity))]
    calc (1 - Real.sqrt (1 - e x)) / x ^ 4
        ≤ 1 / x ^ 4 := div_le_div_of_nonneg_right hu1 (by positivity)
      _ = x ^ (-(4 : ℝ)) := by
          rw [one_div, Real.rpow_neg hx0.le, ← Real.rpow_natCast]
          norm_num

/-- Uniform summable majorant for the Purcell integral of ANY feasible spectrum of degree `ℓ`:
`∫_0^∞ (1 - √(1 - e)) / x^4 dx ≤ B * 9 * (e/3)^{2ℓ} + 9 / ℓ^3`. -/
lemma purcell_integral_le_of_feasible {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {B : ℝ} {e : ℝ → ℝ} (he : IsFeasibleSpectrum ℓ B e) :
    (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e x)) / x ^ 4) ≤
      B * (9 * (Real.exp 1 / 3) ^ (2 * ℓ)) + 9 / (ℓ : ℝ) ^ 3 := by
  set x0 : ℝ := (ℓ : ℝ) / 3
  have hx0 : 0 < x0 := by positivity
  have hint := integrableOn_purcell_of_feasible hℓ he
  have hsplit : Ioi (0 : ℝ) = Ioc 0 x0 ∪ Ioi x0 := (Ioc_union_Ioi_eq_Ioi hx0.le).symm
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx0.le))]
  apply add_le_add
  · -- Low-frequency part `Ioc 0 x0`: `x^{-4} ≤ (x0^{2ℓ-2} / ((2ℓ-1)!!)^2) * hankelSq ℓ x`
    have hfac_ge : (Nat.factorial ℓ : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by
      exact_mod_cast doubleFactorial_ge_factorial ℓ hℓ
    have hdf_pos : (0 : ℝ) < (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.factorial_pos ℓ)) hfac_ge
    set C : ℝ := x0 ^ (2 * ℓ - 2) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)
    have hC0 : 0 ≤ C := by positivity
    have hlow : (∫ x in Ioc 0 x0, (1 - Real.sqrt (1 - e x)) / x ^ 4) ≤
        ∫ x in Ioc 0 x0, C * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
      refine integral_mono_ae (hint.mono_set Ioc_subset_Ioi_self)
        ((he.2.2.1.mono_set Ioc_subset_Ioi_self).const_mul C) ?_
      have hbd_ioc : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc 0 x0)), 0 ≤ e x ∧ e x ≤ 1 :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self he.2.1
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hbd_ioc] with x hx hbd
      have hx0' : 0 < x := hx.1
      have hxx0 : x ≤ x0 := hx.2
      have hu0 : 0 ≤ 1 - Real.sqrt (1 - e x) := one_sub_sqrt_nonneg hbd.1
      have hpow : x ^ (2 * ℓ - 2) ≤ x0 ^ (2 * ℓ - 2) := pow_le_pow_left₀ hx0'.le hxx0 _
      have hexp_eq : x ^ (-(4 : ℤ)) = x ^ (2 * ℓ - 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) := by
        have h1 : (2 * ℓ - 2 : ℕ) + 4 = 2 * ℓ + 2 := by omega
        have h2 : (-(4 : ℤ)) = ((2 * ℓ - 2 : ℕ) : ℤ) + (-(2 * (ℓ : ℤ) + 2)) := by omega
        rw [h2, zpow_add₀ hx0'.ne', zpow_natCast]
      have hinv4_le : (x ^ 4)⁻¹ ≤ C * hankelSq ℓ x := by
        have hlead := hankelSq_ge_leading ℓ hℓ x hx0'
        have h1 : (x ^ 4)⁻¹ = x ^ (-(4 : ℤ)) := by rw [zpow_neg]; norm_cast
        rw [h1, hexp_eq]
        calc x ^ (2 * ℓ - 2) * x ^ (-(2 * (ℓ : ℤ) + 2))
            ≤ x0 ^ (2 * ℓ - 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) :=
              mul_le_mul_of_nonneg_right hpow (zpow_nonneg hx0'.le _)
          _ = C * (((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2))) := by
              dsimp only [C]; field_simp
          _ ≤ C * hankelSq ℓ x := mul_le_mul_of_nonneg_left hlead hC0
      calc (1 - Real.sqrt (1 - e x)) / x ^ 4
          = (x ^ 4)⁻¹ * (1 - Real.sqrt (1 - e x)) := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ (C * hankelSq ℓ x) * (1 - Real.sqrt (1 - e x)) :=
            mul_le_mul_of_nonneg_right hinv4_le hu0
        _ = C * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by ring
    have hnn_h : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hbd
      exact mul_nonneg (hankelSq_pos hℓ hx).le (one_sub_sqrt_nonneg hbd.1)
    have hmon : (∫ x in Ioc 0 x0, hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) ≤ B :=
      (setIntegral_mono_set he.2.2.1 hnn_h (Eventually.of_forall Ioc_subset_Ioi_self)).trans he.2.2.2
    have hB0 : 0 ≤ B := le_trans (integral_nonneg_of_ae hnn_h) he.2.2.2
    have hC_le : C ≤ 9 * (Real.exp 1 / 3) ^ (2 * ℓ) := by
      have hlow_sq : (((ℓ : ℝ) ^ ℓ) / Real.exp (ℓ : ℝ)) ^ 2 ≤
          (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ((pow_div_exp_le_factorial ℓ).trans hfac_ge) 2
      have hpos_sq : 0 < (((ℓ : ℝ) ^ ℓ) / Real.exp (ℓ : ℝ)) ^ 2 := by positivity
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      have h3div : (3 / (ℓ : ℝ)) ^ 2 ≤ 9 := by
        have h1 : 3 / (ℓ : ℝ) ≤ 3 := div_le_self (by norm_num) hℓ1
        have h0 : 0 ≤ 3 / (ℓ : ℝ) := by positivity
        nlinarith
      calc C ≤ x0 ^ (2 * ℓ - 2) / ((((ℓ : ℝ) ^ ℓ) / Real.exp (ℓ : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hpos_sq hlow_sq
        _ = (3 / (ℓ : ℝ)) ^ 2 * (Real.exp 1 / 3) ^ (2 * ℓ) := by
            have hexp_pow : Real.exp (ℓ : ℝ) = (Real.exp 1) ^ ℓ := by
              rw [← Real.exp_natCast_mul, mul_one]
            have hpow_split : x0 ^ (2 * ℓ - 2) * x0 ^ 2 = x0 ^ (2 * ℓ) := by
              rw [← pow_add]; congr 1; omega
            have hx0_ne : x0 ≠ 0 := hx0.ne'
            have hℓne : (ℓ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hℓ).ne'
            have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
            have hx0_pow : x0 ^ (2 * ℓ - 2) = x0 ^ (2 * ℓ) / x0 ^ 2 := by
              rw [eq_div_iff (pow_ne_zero 2 hx0_ne)]; exact hpow_split
            rw [hx0_pow, hexp_pow]
            dsimp only [x0]
            rw [div_pow, div_pow, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm ℓ 2]
            field_simp
        _ ≤ 9 * (Real.exp 1 / 3) ^ (2 * ℓ) :=
            mul_le_mul_of_nonneg_right h3div (by positivity)
    calc (∫ x in Ioc 0 x0, (1 - Real.sqrt (1 - e x)) / x ^ 4)
        ≤ C * (∫ x in Ioc 0 x0, hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
          simpa [integral_const_mul] using hlow
      _ ≤ C * B := mul_le_mul_of_nonneg_left hmon hC0
      _ = B * C := mul_comm C B
      _ ≤ B * (9 * (Real.exp 1 / 3) ^ (2 * ℓ)) := mul_le_mul_of_nonneg_left hC_le hB0
  · -- High-frequency part `Ioi x0`: `≤ ∫_{x0}^∞ x^{-4} = 9 / ℓ^3`
    have htail := integral_inv_x4_Ioi hx0
    have hle : (∫ x in Ioi x0, (1 - Real.sqrt (1 - e x)) / x ^ 4) ≤
        ∫ x in Ioi x0, (1 : ℝ) / x ^ 4 := by
      refine integral_mono_ae (hint.mono_set (Ioi_subset_Ioi hx0.le)) htail.1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := lt_trans hx0 hx
      exact div_le_div_of_nonneg_right one_sub_sqrt_le_one (by positivity)
    refine hle.trans_eq ?_
    rw [htail.2]
    dsimp only [x0]
    field_simp
    ring

/-- Uniform summable majorant `M_P(α) = π * 9 * (e/3)^{2 α.ell} + 9 / α.ell^3` over `MultipoleChannel`. -/
noncomputable def purcellMajorant (α : MultipoleChannel) : ℝ :=
  Real.pi * (9 * (Real.exp 1 / 3) ^ (2 * α.ell)) + 9 / (α.ell : ℝ) ^ 3

lemma summable_purcellMajorant : Summable purcellMajorant := by
  set r1 : ℝ := (Real.exp 1 / 3) ^ 2
  have hr1_0 : 0 ≤ r1 := by positivity
  have hr1_lt : r1 < 1 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hq : Real.exp 1 / 3 < 1 := (div_lt_one (by norm_num)).mpr he3
    have hq0 : 0 < Real.exp 1 / 3 := div_pos (Real.exp_pos 1) (by norm_num)
    dsimp only [r1]; nlinarith
  have hsum_deg : Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        ((Real.pi * (9 * (Real.exp 1 / 3) ^ (2 * (n + 1))) + 9 / ((n + 1 : ℕ) : ℝ) ^ 3) +
         (Real.pi * (9 * (Real.exp 1 / 3) ^ (2 * (n + 1))) + 9 / ((n + 1 : ℕ) : ℝ) ^ 3))) := by
    have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r1 ^ (n + 1)) := by
      have h := (summable_poly_mul_geom hr1_0 hr1_lt 1).comp_injective Nat.succ_injective
      simpa [Function.comp_def] using h
    have h2 : Summable (fun n : ℕ => r1 ^ (n + 1)) :=
      (summable_geometric_of_lt_one hr1_0 hr1_lt).comp_injective Nat.succ_injective
    have h3 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      refine (summable_realZeta 2 (by norm_num)).congr fun n => ?_
      rw [Real.rpow_neg (by positivity), one_div]; norm_cast
    have h4 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) := by
      refine (summable_realZeta 3 (by norm_num)).congr fun n => ?_
      rw [Real.rpow_neg (by positivity), one_div]; norm_cast
    have hcomb := (((h1.mul_left (36 * Real.pi)).add (h2.mul_left (18 * Real.pi))).add
      (h3.mul_left 36)).add (h4.mul_left 18)
    convert hcomb using 1
    ext n
    have hr_eq : (Real.exp 1 / 3) ^ (2 * (n + 1)) = r1 ^ (n + 1) := by dsimp only [r1]; rw [pow_mul]
    rw [hr_eq]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  exact (summable_multipole_of_deg_pol
    (g := fun ℓ _ => Real.pi * (9 * (Real.exp 1 / 3) ^ (2 * ℓ)) + 9 / (ℓ : ℝ) ^ 3)
    (fun _ _ _ => by positivity) hsum_deg).1

lemma channelOptPenalized_bddAbove {ℓ : ℕ} {ξ muP B : ℝ} (hξ : 0 < ξ) (hmu : 0 ≤ muP) :
    BddAbove {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
      IntegrableOn (fun x : ℝ => planckWeight ξ x * e x -
        muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x))) (Ioi (0 : ℝ)) ∧
      val = ∫ x in Ioi (0 : ℝ), (planckWeight ξ x * e x -
        muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x)))} := by
  refine ⟨∫ x in Ioi (0 : ℝ), planckWeight ξ x, ?_⟩
  rintro val ⟨e, he, hint, rfl⟩
  refine integral_mono_ae hint (planckWeight_integrableOn hξ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hbd
  have hpen : 0 ≤ muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x)) :=
    mul_nonneg (mul_nonneg hmu (zpow_nonneg hx.le _)) (one_sub_sqrt_nonneg hbd.1)
  have hw : planckWeight ξ x * e x ≤ planckWeight ξ x :=
    mul_le_of_le_one_right (planckWeight_nonneg hξ hx) hbd.2
  linarith

lemma channelOptPenalized_nonneg {ℓ : ℕ} {ξ muP B : ℝ} (hξ : 0 < ξ) (hmu : 0 ≤ muP)
    (hB : 0 ≤ B) : 0 ≤ channelOptPenalized ℓ ξ muP B := by
  unfold channelOptPenalized channelOptPenalizedWeight
  exact le_csSup (channelOptPenalized_bddAbove hξ hmu)
    ⟨fun _ => 0, isFeasibleSpectrum_zero hB, by simp, by simp⟩

lemma channelOptPenalized_le_channelOpt {ℓ : ℕ} {ξ muP B : ℝ} (hξ : 0 < ξ) (hmu : 0 ≤ muP)
    (hB : 0 ≤ B) : channelOptPenalized ℓ ξ muP B ≤ channelOpt ℓ ξ B := by
  unfold channelOptPenalized channelOptPenalizedWeight
  refine csSup_le ⟨0, fun _ => 0, isFeasibleSpectrum_zero hB, by simp, by simp⟩ ?_
  rintro val ⟨e, he, hint, rfl⟩
  have hint_w : IntegrableOn (fun x : ℝ => planckWeight ξ x * e x) (Ioi (0 : ℝ)) :=
    integrableOn_planckWeight_mul hξ he.1 he.2.1
  have hle : (∫ x in Ioi (0 : ℝ), (planckWeight ξ x * e x -
      muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x)))) ≤
      ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x := by
    refine integral_mono_ae hint hint_w ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hbd
    have hpen : 0 ≤ muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x)) :=
      mul_nonneg (mul_nonneg hmu (zpow_nonneg hx.le _)) (one_sub_sqrt_nonneg hbd.1)
    linarith
  refine hle.trans ?_
  unfold channelOpt channelOptWeight
  exact le_csSup (channelOpt_bddAbove hξ) ⟨e, he, hint_w, rfl⟩

lemma channelOptPenalized_zero_eq (ℓ : ℕ) (ξ B : ℝ) :
    channelOptPenalized ℓ ξ 0 B = channelOpt ℓ ξ B := by
  unfold channelOptPenalized channelOptPenalizedWeight channelOpt channelOptWeight
  simp only [zero_mul, sub_zero]

lemma summable_channelOptPenalized (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) {ξ muP : ℝ} (hξ : 0 < ξ) (hmu : 0 ≤ muP) :
    Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOptPenalized (n + 1) ξ muP (B (n + 1) .TM) +
         channelOptPenalized (n + 1) ξ muP (B (n + 1) .TE))) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_channelOpt B hB hξ)
  · exact mul_nonneg (by positivity)
      (add_nonneg
        (channelOptPenalized_nonneg hξ hmu (budget_pos B hB (n + 1) (Nat.succ_pos n) .TM).le)
        (channelOptPenalized_nonneg hξ hmu (budget_pos B hB (n + 1) (Nat.succ_pos n) .TE).le))
  · exact mul_le_mul_of_nonneg_left
      (add_le_add
        (channelOptPenalized_le_channelOpt hξ hmu (budget_pos B hB (n + 1) (Nat.succ_pos n) .TM).le)
        (channelOptPenalized_le_channelOpt hξ hmu (budget_pos B hB (n + 1) (Nat.succ_pos n) .TE).le))
      (by positivity)

/-! ### 4. Strong Convex Duality (`unifPrimalRaw = unifDualRaw` and Dual Minimizer `muP ≥ 0`) -/

lemma unifPrimalSet_nonempty (B : ℕ → Polarization → ℝ) (hB : B = budgetGen ∨ B = budgetNonMag)
    {ξ Pi_val : ℝ} (hPi : 0 ≤ Pi_val) :
    (0 : ℝ) ∈ {val : ℝ | ∃ e : MultipoleChannel → ℝ → ℝ,
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) ∧
      HasPurcellBudget (Pi_val / 2) e ∧
      (∀ α : MultipoleChannel, IntegrableOn (fun x : ℝ => planckWeight ξ x * e α x) (Ioi (0 : ℝ))) ∧
      Summable (fun α : MultipoleChannel => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) ∧
      val = ∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x} := by
  refine ⟨fun _ _ => 0,
    fun α => isFeasibleSpectrum_zero (budget_pos B hB α.ell α.ell_pos α.pol).le,
    ⟨fun _ => ⟨measurable_const, Eventually.of_forall fun _ => ⟨le_rfl, zero_le_one⟩⟩,
      fun _ => by simp, by simp, by simpa using div_nonneg hPi zero_le_two⟩,
    fun _ => by simp, by simp, by simp⟩

lemma unifPrimalSet_bddAbove (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) {ξ Pi_val : ℝ} (hξ : 0 < ξ) :
    BddAbove {val : ℝ | ∃ e : MultipoleChannel → ℝ → ℝ,
      (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) ∧
      HasPurcellBudget (Pi_val / 2) e ∧
      (∀ α : MultipoleChannel, IntegrableOn (fun x : ℝ => planckWeight ξ x * e α x) (Ioi (0 : ℝ))) ∧
      Summable (fun α : MultipoleChannel => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) ∧
      val = ∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x} := by
  refine ⟨∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (channelOpt (n + 1) ξ (B (n + 1) .TM) + channelOpt (n + 1) ξ (B (n + 1) .TE)), ?_⟩
  rintro val ⟨e, he_feas, _, he_int, _, rfl⟩
  refine (summable_multipole_of_nonneg_le
    (f := fun α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x)
    (g := fun ℓ pol => channelOpt ℓ ξ (B ℓ pol))
    (fun α => integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, (he_feas α).2.1] with x hx hbd
      exact mul_nonneg (planckWeight_nonneg hξ hx) hbd.1))
    (fun α => by
      unfold channelOpt channelOptWeight
      exact le_csSup (channelOpt_bddAbove hξ) ⟨e α, he_feas α, he_int α, rfl⟩)
    (summable_channelOpt B hB hξ)).2

lemma unifPrimalRaw_mono (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) {ξ Pi₁ Pi₂ : ℝ} (hξ : 0 < ξ)
    (hPi₁ : 0 ≤ Pi₁) (hle : Pi₁ ≤ Pi₂) :
    unifPrimalRaw (planckWeight ξ) B Pi₁ ≤ unifPrimalRaw (planckWeight ξ) B Pi₂ := by
  unfold unifPrimalRaw
  refine csSup_le_csSup (unifPrimalSet_bddAbove B hB hξ)
    ⟨0, unifPrimalSet_nonempty B hB hPi₁⟩ ?_
  rintro val ⟨e, h1, hP, h3, h4, h5⟩
  exact ⟨e, h1, ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.trans (div_le_div_of_nonneg_right hle zero_le_two)⟩,
    h3, h4, h5⟩

lemma unifPrimalRaw_concave (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) {ξ Pi₁ Pi₂ t : ℝ} (hξ : 0 < ξ)
    (hPi₁ : 0 ≤ Pi₁) (hPi₂ : 0 ≤ Pi₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * unifPrimalRaw (planckWeight ξ) B Pi₁ + (1 - t) * unifPrimalRaw (planckWeight ξ) B Pi₂ ≤
      unifPrimalRaw (planckWeight ξ) B (t * Pi₁ + (1 - t) * Pi₂) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simp
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  set M : ℝ := unifPrimalRaw (planckWeight ξ) B (t * Pi₁ + (1 - t) * Pi₂)
  have hcomb_ge : ∀ v₁ v₂ : ℝ,
      (∃ e₁ : MultipoleChannel → ℝ → ℝ,
        (∀ α, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e₁ α)) ∧
        HasPurcellBudget (Pi₁ / 2) e₁ ∧
        (∀ α, IntegrableOn (fun x => planckWeight ξ x * e₁ α x) (Ioi (0 : ℝ))) ∧
        Summable (fun α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e₁ α x) ∧
        v₁ = ∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e₁ α x) →
      (∃ e₂ : MultipoleChannel → ℝ → ℝ,
        (∀ α, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e₂ α)) ∧
        HasPurcellBudget (Pi₂ / 2) e₂ ∧
        (∀ α, IntegrableOn (fun x => planckWeight ξ x * e₂ α x) (Ioi (0 : ℝ))) ∧
        Summable (fun α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e₂ α x) ∧
        v₂ = ∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e₂ α x) →
      t * v₁ + (1 - t) * v₂ ≤ M := by
    rintro v₁ v₂ ⟨e₁, hf₁, hP₁, hwint₁, hwsum₁, rfl⟩ ⟨e₂, hf₂, hP₂, hwint₂, hwsum₂, rfl⟩
    let u₁ : MultipoleChannel → ℝ → ℝ := fun α x => 1 - Real.sqrt (1 - e₁ α x)
    let u₂ : MultipoleChannel → ℝ → ℝ := fun α x => 1 - Real.sqrt (1 - e₂ α x)
    let u : MultipoleChannel → ℝ → ℝ := fun α x => t * u₁ α x + (1 - t) * u₂ α x
    let e : MultipoleChannel → ℝ → ℝ := fun α x => 2 * u α x - (u α x) ^ 2
    have hu_bd : ∀ α, ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ u α x ∧ u α x ≤ 1 := by
      intro α
      filter_upwards [(hf₁ α).2.1, (hf₂ α).2.1] with x h1 h2
      have h10 : 0 ≤ u₁ α x := one_sub_sqrt_nonneg h1.1
      have h11 : u₁ α x ≤ 1 := one_sub_sqrt_le_one
      have h20 : 0 ≤ u₂ α x := one_sub_sqrt_nonneg h2.1
      have h21 : u₂ α x ≤ 1 := one_sub_sqrt_le_one
      exact ⟨by nlinarith, by nlinarith⟩
    have hsqrt_e : ∀ α, ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        1 - Real.sqrt (1 - e α x) = u α x := by
      intro α
      filter_upwards [hu_bd α] with x hx
      have h1 : 1 - e α x = (1 - u α x) ^ 2 := by dsimp only [e]; ring
      rw [h1, Real.sqrt_sq (sub_nonneg.mpr hx.2)]
      ring
    have he_feas : ∀ α, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α) := by
      intro α
      have hmeas_u1 : Measurable (u₁ α) :=
        measurable_const.sub (Real.continuous_sqrt.measurable.comp (measurable_const.sub (hf₁ α).1))
      have hmeas_u2 : Measurable (u₂ α) :=
        measurable_const.sub (Real.continuous_sqrt.measurable.comp (measurable_const.sub (hf₂ α).1))
      have hmeas_u : Measurable (u α) :=
        (measurable_const.mul hmeas_u1).add (measurable_const.mul hmeas_u2)
      refine ⟨(measurable_const.mul hmeas_u).sub (hmeas_u.pow_const 2), ?_, ?_, ?_⟩
      · filter_upwards [hu_bd α] with x hx
        dsimp only [e]
        exact ⟨by nlinarith, by nlinarith⟩
      · have hlin : IntegrableOn (fun x =>
            t * (hankelSq α.ell x * u₁ α x) + (1 - t) * (hankelSq α.ell x * u₂ α x))
            (Ioi (0 : ℝ)) :=
          ((hf₁ α).2.2.1.const_mul t).add ((hf₂ α).2.2.1.const_mul (1 - t))
        refine hlin.congr ?_
        filter_upwards [hsqrt_e α] with x hx
        rw [hx]; dsimp only [u]; ring
      · have heq : (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * (1 - Real.sqrt (1 - e α x))) =
            t * (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * u₁ α x) +
            (1 - t) * (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * u₂ α x) := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add ((hf₁ α).2.2.1.const_mul t) ((hf₂ α).2.2.1.const_mul (1 - t))]
          refine integral_congr_ae ?_
          filter_upwards [hsqrt_e α] with x hx
          rw [hx]; dsimp only [u]; ring
        rw [heq]
        have hB1 := (hf₁ α).2.2.2
        have hB2 := (hf₂ α).2.2.2
        nlinarith
    have hpint : ∀ α, IntegrableOn (fun x => (1 - Real.sqrt (1 - e α x)) / x ^ 4) (Ioi (0 : ℝ)) :=
      fun α => integrableOn_purcell_of_feasible α.ell_pos (he_feas α)
    have hp_eq : ∀ α, (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) =
        t * (∫ x in Ioi (0 : ℝ), u₁ α x / x ^ 4) +
        (1 - t) * (∫ x in Ioi (0 : ℝ), u₂ α x / x ^ 4) := by
      intro α
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hP₁.2.1 α).const_mul t) ((hP₂.2.1 α).const_mul (1 - t))]
      refine integral_congr_ae ?_
      filter_upwards [hsqrt_e α] with x hx
      rw [hx]; dsimp only [u]; ring
    have hpsum : Summable (fun α => ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) := by
      simp only [hp_eq]
      exact (hP₁.2.2.1.mul_left t).add (hP₂.2.2.1.mul_left (1 - t))
    have hple : (∑' α, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) ≤
        (t * Pi₁ + (1 - t) * Pi₂) / 2 := by
      simp only [hp_eq]
      rw [(hP₁.2.2.1.mul_left t).tsum_add (hP₂.2.2.1.mul_left (1 - t)), tsum_mul_left, tsum_mul_left]
      have h1 := mul_le_mul_of_nonneg_left hP₁.2.2.2 ht0
      have h2 := mul_le_mul_of_nonneg_left hP₂.2.2.2 (sub_nonneg.mpr ht1)
      linarith
    have hP : HasPurcellBudget ((t * Pi₁ + (1 - t) * Pi₂) / 2) e :=
      ⟨fun α => ⟨(he_feas α).1, (he_feas α).2.1⟩, hpint, hpsum, hple⟩
    have hwint : ∀ α, IntegrableOn (fun x => planckWeight ξ x * e α x) (Ioi (0 : ℝ)) :=
      fun α => integrableOn_planckWeight_mul hξ (he_feas α).1 (he_feas α).2.1
    have hwsum : Summable (fun α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) := by
      refine (summable_multipole_of_nonneg_le
        (f := fun α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x)
        (g := fun ℓ pol => channelOpt ℓ ξ (B ℓ pol))
        (fun α => integral_nonneg_of_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi, (he_feas α).2.1] with x hx hbd
          exact mul_nonneg (planckWeight_nonneg hξ hx) hbd.1))
        (fun α => by
          unfold channelOpt channelOptWeight
          exact le_csSup (channelOpt_bddAbove hξ) ⟨e α, he_feas α, hwint α, rfl⟩)
        (summable_channelOpt B hB hξ)).1
    have hmem : (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) ≤ M :=
      le_csSup (unifPrimalSet_bddAbove B hB hξ) ⟨e, he_feas, hP, hwint, hwsum, rfl⟩
    have hle_sum : t * (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e₁ α x) +
        (1 - t) * (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e₂ α x) ≤
        ∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x := by
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hwsum₁.mul_left t).tsum_add (hwsum₂.mul_left (1 - t))]
      refine ((hwsum₁.mul_left t).add (hwsum₂.mul_left (1 - t))).tsum_le_tsum (fun α => ?_) hwsum
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hwint₁ α).const_mul t) ((hwint₂ α).const_mul (1 - t))]
      refine integral_mono_ae (((hwint₁ α).const_mul t).add ((hwint₂ α).const_mul (1 - t))) (hwint α) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, (hf₁ α).2.1, (hf₂ α).2.1] with x hx h1 h2
      have he1_eq : e₁ α x = 2 * u₁ α x - (u₁ α x) ^ 2 := by
        dsimp only [u₁]; have := Real.sq_sqrt (sub_nonneg.mpr h1.2); nlinarith
      have he2_eq : e₂ α x = 2 * u₂ α x - (u₂ α x) ^ 2 := by
        dsimp only [u₂]; have := Real.sq_sqrt (sub_nonneg.mpr h2.2); nlinarith
      have hconc : t * e₁ α x + (1 - t) * e₂ α x ≤ e α x := by
        rw [he1_eq, he2_eq]; dsimp only [e, u]
        have hdiff : 2 * (t * u₁ α x + (1 - t) * u₂ α x) - (t * u₁ α x + (1 - t) * u₂ α x) ^ 2 -
            (t * (2 * u₁ α x - u₁ α x ^ 2) + (1 - t) * (2 * u₂ α x - u₂ α x ^ 2)) =
            t * (1 - t) * (u₁ α x - u₂ α x) ^ 2 := by ring
        have hnn : 0 ≤ t * (1 - t) * (u₁ α x - u₂ α x) ^ 2 := by positivity
        linarith
      have hw := planckWeight_nonneg hξ hx
      calc t * (planckWeight ξ x * e₁ α x) + (1 - t) * (planckWeight ξ x * e₂ α x)
          = planckWeight ξ x * (t * e₁ α x + (1 - t) * e₂ α x) := by ring
        _ ≤ planckWeight ξ x * e α x := mul_le_mul_of_nonneg_left hconc hw
    exact hle_sum.trans hmem
  have hstep1 : ∀ v₂,
      v₂ ∈ {val : ℝ | ∃ e₂ : MultipoleChannel → ℝ → ℝ,
        (∀ α, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e₂ α)) ∧
        HasPurcellBudget (Pi₂ / 2) e₂ ∧
        (∀ α, IntegrableOn (fun x => planckWeight ξ x * e₂ α x) (Ioi (0 : ℝ))) ∧
        Summable (fun α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e₂ α x) ∧
        val = ∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e₂ α x} →
      t * unifPrimalRaw (planckWeight ξ) B Pi₁ + (1 - t) * v₂ ≤ M := by
    intro v₂ hv₂
    have hle1 : unifPrimalRaw (planckWeight ξ) B Pi₁ ≤ (M - (1 - t) * v₂) / t := by
      refine csSup_le ⟨0, unifPrimalSet_nonempty B hB hPi₁⟩ fun v₁ hv₁ => ?_
      rw [le_div_iff₀ ht_pos]
      linarith [hcomb_ge v₁ v₂ hv₁ hv₂]
    rw [le_div_iff₀ ht_pos] at hle1
    linarith
  set P₁ : ℝ := unifPrimalRaw (planckWeight ξ) B Pi₁
  have hle2 : unifPrimalRaw (planckWeight ξ) B Pi₂ ≤ (M - t * P₁) / (1 - t) := by
    refine csSup_le ⟨0, unifPrimalSet_nonempty B hB hPi₂⟩ fun v₂ hv₂ => ?_
    rw [le_div_iff₀ h1mt_pos]
    linarith [hstep1 v₂ hv₂]
  rw [le_div_iff₀ h1mt_pos] at hle2
  linarith

/-- Elementary 1D supergradient existence for a concave nondecreasing function on `[0, ∞)` at `p₀ > 0`. -/
lemma exists_supergradient_of_concave_mono {φ : ℝ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hmono : ∀ p₁ p₂ : ℝ, 0 ≤ p₁ → p₁ ≤ p₂ → φ p₁ ≤ φ p₂)
    (hconc : ∀ p₁ p₂ t : ℝ, 0 ≤ p₁ → 0 ≤ p₂ → 0 ≤ t → t ≤ 1 →
      t * φ p₁ + (1 - t) * φ p₂ ≤ φ (t * p₁ + (1 - t) * p₂)) :
    ∃ muP : ℝ, 0 ≤ muP ∧ ∀ p : ℝ, 0 ≤ p → φ p ≤ φ p₀ + muP * (p - p₀) := by
  have hsec : ∀ q p : ℝ, 0 ≤ q → q < p₀ → p₀ < p →
      (φ p - φ p₀) / (p - p₀) ≤ (φ p₀ - φ q) / (p₀ - q) := by
    intro q p hq hqp₀ hp₀p
    set t : ℝ := (p - p₀) / (p - q)
    have hpq : 0 < p - q := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpq.le
    have ht1 : t ≤ 1 := (div_le_one hpq).mpr (by linarith)
    have hcomb : t * q + (1 - t) * p = p₀ := by dsimp only [t]; field_simp; ring
    have hc := hconc q p t hq (by linarith) ht0 ht1
    rw [hcomb] at hc
    have h1mt : 1 - t = (p₀ - q) / (p - q) := by dsimp only [t]; field_simp; ring
    rw [h1mt] at hc
    have hmul : (p - p₀) * φ q + (p₀ - q) * φ p ≤ (p - q) * φ p₀ := by
      have := mul_le_mul_of_nonneg_left hc hpq.le
      have hl : (p - q) * (t * φ q + (p₀ - q) / (p - q) * φ p) =
          (p - p₀) * φ q + (p₀ - q) * φ p := by dsimp only [t]; field_simp
      linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  set R : Set ℝ := {s : ℝ | ∃ p : ℝ, p₀ < p ∧ s = (φ p - φ p₀) / (p - p₀)}
  have hR_ne : R.Nonempty := ⟨(φ (p₀ + 1) - φ p₀) / (p₀ + 1 - p₀), p₀ + 1, by linarith, rfl⟩
  have hR_bdd : BddAbove R := by
    refine ⟨(φ p₀ - φ 0) / p₀, ?_⟩
    rintro s ⟨p, hp, rfl⟩
    simpa [sub_zero] using hsec 0 p le_rfl hp₀ hp
  set muP : ℝ := sSup R
  refine ⟨muP, ?_, ?_⟩
  · have hmem : (φ (p₀ + 1) - φ p₀) / (p₀ + 1 - p₀) ∈ R := ⟨p₀ + 1, by linarith, rfl⟩
    have hnn : 0 ≤ (φ (p₀ + 1) - φ p₀) / (p₀ + 1 - p₀) :=
      div_nonneg (sub_nonneg.mpr (hmono p₀ (p₀ + 1) hp₀.le (by linarith))) (by linarith)
    exact hnn.trans (le_csSup hR_bdd hmem)
  · intro p hp
    rcases lt_trichotomy p p₀ with hlt | rfl | hgt
    · have hmu_le : muP ≤ (φ p₀ - φ p) / (p₀ - p) := by
        refine csSup_le hR_ne ?_
        rintro s ⟨p', hp', rfl⟩
        exact hsec p p' hp hlt hp'
      rw [le_div_iff₀ (by linarith)] at hmu_le
      linarith
    · simp
    · have hle_mu : (φ p - φ p₀) / (p - p₀) ≤ muP := le_csSup hR_bdd ⟨p, hgt, rfl⟩
      rw [div_le_iff₀ (by linarith)] at hle_mu
      linarith

lemma unifDualSet_nonempty (B : ℕ → Polarization → ℝ) (ξ Pi_val : ℝ) :
    Set.Nonempty {val : ℝ | ∃ muP : ℝ, 0 ≤ muP ∧ val = unifDualObj (planckWeight ξ) B Pi_val muP} :=
  ⟨_, 0, le_rfl, rfl⟩

lemma unifDualSet_bddBelow (B : ℕ → Polarization → ℝ) (hB : B = budgetGen ∨ B = budgetNonMag)
    {ξ Pi_val : ℝ} (hξ : 0 < ξ) (hPi : 0 ≤ Pi_val) :
    BddBelow {val : ℝ | ∃ muP : ℝ, 0 ≤ muP ∧ val = unifDualObj (planckWeight ξ) B Pi_val muP} := by
  refine ⟨0, ?_⟩
  rintro val ⟨muP, hmu, rfl⟩
  unfold unifDualObj
  refine add_nonneg (by positivity) (tsum_nonneg fun n => ?_)
  exact mul_nonneg (by positivity)
    (add_nonneg
      (channelOptPenalized_nonneg hξ hmu (budget_pos B hB (n + 1) (Nat.succ_pos n) .TM).le)
      (channelOptPenalized_nonneg hξ hmu (budget_pos B hB (n + 1) (Nat.succ_pos n) .TE).le))

lemma unifPrimalRaw_le_unifDualObj (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) {ξ Pi_val muP : ℝ}
    (hξ : 0 < ξ) (hPi : 0 ≤ Pi_val) (hmu : 0 ≤ muP) :
    unifPrimalRaw (planckWeight ξ) B Pi_val ≤ unifDualObj (planckWeight ξ) B Pi_val muP := by
  unfold unifPrimalRaw unifDualObj
  refine csSup_le ⟨0, unifPrimalSet_nonempty B hB hPi⟩ ?_
  rintro pval ⟨e, he_feas, hP, hwint, hwsum, rfl⟩
  have hch : ∀ α : MultipoleChannel,
      (∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) ≤
        muP * (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) +
          channelOptPenalized α.ell ξ muP (B α.ell α.pol) := by
    intro α
    have hpen_eq : ∀ x : ℝ, 0 < x →
        muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e α x)) =
          muP * ((1 - Real.sqrt (1 - e α x)) / x ^ 4) := by
      intro x hx; rw [zpow_neg]; field_simp
    have hpen_int : IntegrableOn (fun x : ℝ =>
        muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e α x))) (Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun ((hP.2.1 α).const_mul muP)
        (fun x hx => (hpen_eq x hx).symm) measurableSet_Ioi
    have hdiff_int : IntegrableOn (fun x : ℝ =>
        planckWeight ξ x * e α x - muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e α x)))
        (Ioi (0 : ℝ)) := (hwint α).sub hpen_int
    have hle_pen : (∫ x in Ioi (0 : ℝ), (planckWeight ξ x * e α x -
          muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e α x)))) ≤
        channelOptPenalized α.ell ξ muP (B α.ell α.pol) := by
      unfold channelOptPenalized channelOptPenalizedWeight
      exact le_csSup (channelOptPenalized_bddAbove hξ hmu) ⟨e α, he_feas α, hdiff_int, rfl⟩
    rw [integral_sub (hwint α) hpen_int] at hle_pen
    have hint_eq : (∫ x in Ioi (0 : ℝ), muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e α x))) =
        muP * (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi hpen_eq
    rw [hint_eq] at hle_pen
    linarith
  have ⟨hpen_sum, hpen_eq_sum⟩ := summable_multipole_of_deg_pol
    (g := fun ℓ pol => channelOptPenalized ℓ ξ muP (B ℓ pol))
    (fun ℓ pol hℓ => channelOptPenalized_nonneg hξ hmu (budget_pos B hB ℓ hℓ pol).le)
    (summable_channelOptPenalized B hB hξ hmu)
  have htsum_le := hwsum.tsum_le_tsum hch ((hP.2.2.1.mul_left muP).add hpen_sum)
  rw [(hP.2.2.1.mul_left muP).tsum_add hpen_sum, tsum_mul_left, hpen_eq_sum] at htsum_le
  refine htsum_le.trans ?_
  have hmul : muP * (∑' α, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) ≤
      muP * Pi_val / 2 := by
    have := mul_le_mul_of_nonneg_left hP.2.2.2 hmu
    linarith
  exact add_le_add hmul le_rfl

lemma unifPrimalRaw_le_unifDualRaw (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) {ξ Pi_val : ℝ} (hξ : 0 < ξ) (hPi : 0 ≤ Pi_val) :
    unifPrimalRaw (planckWeight ξ) B Pi_val ≤ unifDualRaw (planckWeight ξ) B Pi_val := by
  unfold unifDualRaw
  refine le_csInf (unifDualSet_nonempty B ξ Pi_val) ?_
  rintro val ⟨muP, hmu, rfl⟩
  exact unifPrimalRaw_le_unifDualObj B hB hξ hPi hmu

lemma exists_dual_minimizer_and_strong_duality (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) {ξ Pi_val : ℝ} (hξ : 0 < ξ) (hPi : 0 < Pi_val) :
    unifPrimalRaw (planckWeight ξ) B Pi_val = unifDualRaw (planckWeight ξ) B Pi_val ∧
    ∃ muP : ℝ, 0 ≤ muP ∧
      unifDualRaw (planckWeight ξ) B Pi_val = unifDualObj (planckWeight ξ) B Pi_val muP := by
  set φ : ℝ → ℝ := fun p => unifPrimalRaw (planckWeight ξ) B (2 * p)
  set p₀ : ℝ := Pi_val / 2
  have hp₀ : 0 < p₀ := by positivity
  have hφ_p0 : φ p₀ = unifPrimalRaw (planckWeight ξ) B Pi_val := by
    dsimp only [φ, p₀]; ring_nf
  obtain ⟨muP, hmu, hsup⟩ := exists_supergradient_of_concave_mono (φ := φ) hp₀
    (fun p₁ p₂ hp₁ hle => unifPrimalRaw_mono B hB hξ (by linarith) (by linarith))
    (fun p₁ p₂ t hp₁ hp₂ ht0 ht1 => by
      have h := unifPrimalRaw_concave B hB hξ (by linarith : 0 ≤ 2 * p₁)
        (by linarith : 0 ≤ 2 * p₂) ht0 ht1
      dsimp only [φ]
      have harg : t * (2 * p₁) + (1 - t) * (2 * p₂) = 2 * (t * p₁ + (1 - t) * p₂) := by ring
      rwa [harg] at h)
  have hseries_le : (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (channelOptPenalized (n + 1) ξ muP (B (n + 1) .TM) +
       channelOptPenalized (n + 1) ξ muP (B (n + 1) .TE))) ≤
      φ p₀ - muP * p₀ := by
    have hsum_pen := summable_channelOptPenalized B hB hξ hmu
    refine le_of_tendsto hsum_pen.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
    by_contra hlt
    push Not at hlt
    set SN : Finset MultipoleChannel := channelsUpTo N
    have hcard_pos : 0 < (SN.card : ℝ) := by
      by_cases hN : N = 0
      · subst hN
        simp only [Finset.range_zero, Finset.sum_empty] at hlt
        have h0 : 0 ≤ φ p₀ - muP * p₀ := by
          have h0' := hsup 0 le_rfl
          have hp0 : 0 ≤ φ 0 := by
            dsimp only [φ]; rw [mul_zero]
            exact le_csSup (unifPrimalSet_bddAbove B hB hξ) (unifPrimalSet_nonempty B hB le_rfl)
          linarith
        linarith
      · have hne : SN.Nonempty := by
          refine ⟨mkChannel 0 ⟨0, by omega⟩ .TM, ?_⟩
          rw [mem_channelsUpTo]; simp only [mkChannel_ell]; omega
        exact Nat.cast_pos.mpr hne.card_pos
    have hsum_SN : (∑ α ∈ SN, channelOptPenalized α.ell ξ muP (B α.ell α.pol)) =
        ∑ n ∈ Finset.range N, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOptPenalized (n + 1) ξ muP (B (n + 1) .TM) +
           channelOptPenalized (n + 1) ξ muP (B (n + 1) .TE)) :=
      sum_channelsUpTo_deg_pol N (fun ℓ pol => channelOptPenalized ℓ ξ muP (B ℓ pol))
    set δ : ℝ := ((∑ α ∈ SN, channelOptPenalized α.ell ξ muP (B α.ell α.pol)) -
        (φ p₀ - muP * p₀)) / (SN.card : ℝ)
    have hδ : 0 < δ := div_pos (by linarith [hsum_SN]) hcard_pos
    have hex : ∀ α : MultipoleChannel, ∃ eα : ℝ → ℝ,
        IsFeasibleSpectrum α.ell (B α.ell α.pol) eα ∧
        IntegrableOn (fun x : ℝ => planckWeight ξ x * eα x -
          muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eα x))) (Ioi (0 : ℝ)) ∧
        channelOptPenalized α.ell ξ muP (B α.ell α.pol) - δ <
          ∫ x in Ioi (0 : ℝ), (planckWeight ξ x * eα x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eα x))) := by
      intro α
      have hne : Set.Nonempty {val : ℝ | ∃ e : ℝ → ℝ,
          IsFeasibleSpectrum α.ell (B α.ell α.pol) e ∧
          IntegrableOn (fun x : ℝ => planckWeight ξ x * e x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x))) (Ioi (0 : ℝ)) ∧
          val = ∫ x in Ioi (0 : ℝ), (planckWeight ξ x * e x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x)))} :=
        ⟨0, fun _ => 0, isFeasibleSpectrum_zero (budget_pos B hB α.ell α.ell_pos α.pol).le,
          by simp, by simp⟩
      obtain ⟨val, ⟨eα, he1, he2, rfl⟩, hlt'⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hδ)
      exact ⟨eα, he1, he2, hlt'⟩
    choose eRaw heRaw_feas heRaw_int heRaw_lt using hex
    let E : MultipoleChannel → ℝ → ℝ := fun α => if α ∈ SN then eRaw α else fun _ => 0
    have hE_feas : ∀ α, IsFeasibleSpectrum α.ell (B α.ell α.pol) (E α) := by
      intro α; dsimp only [E]; split_ifs with h
      · exact heRaw_feas α
      · exact isFeasibleSpectrum_zero (budget_pos B hB α.ell α.ell_pos α.pol).le
    have hE_pint : ∀ α, IntegrableOn (fun x => (1 - Real.sqrt (1 - E α x)) / x ^ 4) (Ioi (0 : ℝ)) :=
      fun α => integrableOn_purcell_of_feasible α.ell_pos (hE_feas α)
    have hE_wint : ∀ α, IntegrableOn (fun x => planckWeight ξ x * E α x) (Ioi (0 : ℝ)) :=
      fun α => integrableOn_planckWeight_mul hξ (hE_feas α).1 (hE_feas α).2.1
    have hE_psupp : ∀ α, α ∉ SN →
        (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) = 0 := by
      intro α hα; simp [E, hα]
    have hE_wsupp : ∀ α, α ∉ SN →
        (∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) = 0 := by
      intro α hα; simp [E, hα]
    have hE_psum : Summable (fun α => ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) :=
      summable_of_ne_finset_zero hE_psupp
    have hE_wsum : Summable (fun α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) :=
      summable_of_ne_finset_zero hE_wsupp
    set p : ℝ := ∑' α, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4
    have hp_nn : 0 ≤ p := tsum_nonneg fun α =>
      integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, (hE_feas α).2.1] with x hx hbd
        exact div_nonneg (one_sub_sqrt_nonneg hbd.1) (by positivity))
    have hE_val_le : (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) ≤ φ p := by
      dsimp only [φ]
      unfold unifPrimalRaw
      refine le_csSup (unifPrimalSet_bddAbove B hB hξ)
        ⟨E, hE_feas, ⟨fun α => ⟨(hE_feas α).1, (hE_feas α).2.1⟩, hE_pint, hE_psum,
          by rw [mul_div_cancel_left₀ _ two_ne_zero]⟩, hE_wint, hE_wsum, rfl⟩
    have htsum_w : (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) =
        ∑ α ∈ SN, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * eRaw α x := by
      rw [tsum_eq_sum hE_wsupp]
      exact Finset.sum_congr rfl fun α hα => by simp [E, hα]
    have htsum_p : p = ∑ α ∈ SN, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - eRaw α x)) / x ^ 4 := by
      dsimp only [p]
      rw [tsum_eq_sum hE_psupp]
      exact Finset.sum_congr rfl fun α hα => by simp [E, hα]
    have hsum_strict :
        (∑ α ∈ SN, (channelOptPenalized α.ell ξ muP (B α.ell α.pol) - δ)) <
        (∑ α ∈ SN, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * eRaw α x) -
          muP * (∑ α ∈ SN, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - eRaw α x)) / x ^ 4) := by
      have h1 : (∑ α ∈ SN, (channelOptPenalized α.ell ξ muP (B α.ell α.pol) - δ)) <
          ∑ α ∈ SN, ∫ x in Ioi (0 : ℝ), (planckWeight ξ x * eRaw α x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eRaw α x))) := by
        have hne : SN.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
        exact Finset.sum_lt_sum_of_nonempty hne fun α _ => heRaw_lt α
      refine h1.trans_eq ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hw_i := integrableOn_planckWeight_mul hξ (heRaw_feas α).1 (heRaw_feas α).2.1
      have hp_i := integrableOn_purcell_of_feasible α.ell_pos (heRaw_feas α)
      have hpen_eq : ∀ x : ℝ, 0 < x →
          muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eRaw α x)) =
            muP * ((1 - Real.sqrt (1 - eRaw α x)) / x ^ 4) := by
        intro x hx; rw [zpow_neg]; field_simp
      have hpen_i : IntegrableOn (fun x : ℝ =>
          muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eRaw α x))) (Ioi (0 : ℝ)) :=
        IntegrableOn.congr_fun (hp_i.const_mul muP)
          (fun x hx => (hpen_eq x hx).symm) measurableSet_Ioi
      rw [integral_sub hw_i hpen_i, ← integral_const_mul]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi hpen_eq
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← htsum_w, ← htsum_p] at hsum_strict
    have hcard_mul : (SN.card : ℝ) * δ =
        (∑ α ∈ SN, channelOptPenalized α.ell ξ muP (B α.ell α.pol)) - (φ p₀ - muP * p₀) := by
      dsimp only [δ]; exact mul_div_cancel₀ _ hcard_pos.ne'
    have hsup_p := hsup p hp_nn
    linarith
  have hobj_le : unifDualObj (planckWeight ξ) B Pi_val muP ≤ unifPrimalRaw (planckWeight ξ) B Pi_val := by
    unfold unifDualObj
    unfold channelOptPenalized at hseries_le
    have hmul_p0 : muP * Pi_val / 2 = muP * p₀ := by dsimp only [p₀]; ring
    linarith [hφ_p0]
  have hweak := unifPrimalRaw_le_unifDualRaw B hB hξ hPi.le
  have hdual_le : unifDualRaw (planckWeight ξ) B Pi_val ≤ unifDualObj (planckWeight ξ) B Pi_val muP :=
    csInf_le (unifDualSet_bddBelow B hB hξ hPi.le) ⟨muP, hmu, rfl⟩
  exact ⟨le_antisymm hweak (hdual_le.trans hobj_le), muP, hmu,
    le_antisymm hdual_le (hobj_le.trans hweak)⟩

/-! ### 5. KKT Optimal Profile `optEmissivityUnif`, Multiplier Continuity, and Complementary Slackness -/

/-- Auxiliary ratio `q_{ℓ,ξ,λ,μ}(x) = (λ |h_ℓ(x)|^2 + μ x^{-4}) / (2 w_ξ(x))`. -/
noncomputable def unifRatio (ℓ : ℕ) (ξ lam muP x : ℝ) : ℝ :=
  (lam * hankelSq ℓ x + muP * x ^ (-(4 : ℤ))) / (2 * planckWeight ξ x)

lemma optEmissivityUnif_eq_on_Ioi {ℓ : ℕ} {ξ lam muP x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    optEmissivityUnif ℓ (planckWeight ξ) lam muP x =
      max 0 (1 - (unifRatio ℓ ξ lam muP x) ^ 2) := by
  unfold optEmissivityUnif unifRatio
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (planckWeight_pos hξ hx)))]

lemma one_sub_sqrt_optEmissivityUnif {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ξ lam muP x : ℝ}
    (hξ : 0 < ξ) (hlam : 0 ≤ lam) (hmu : 0 ≤ muP) (hx : 0 < x) :
    1 - Real.sqrt (1 - optEmissivityUnif ℓ (planckWeight ξ) lam muP x) =
      max 0 (1 - unifRatio ℓ ξ lam muP x) := by
  rw [optEmissivityUnif_eq_on_Ioi hξ hx]
  set q := unifRatio ℓ ξ lam muP x
  have hq0 : 0 ≤ q := div_nonneg
    (add_nonneg (mul_nonneg hlam (hankelSq_pos hℓ hx).le) (mul_nonneg hmu (zpow_nonneg hx.le _)))
    (by linarith [planckWeight_pos hξ hx])
  by_cases hq1 : q ≤ 1
  · have hsq : 0 ≤ 1 - q ^ 2 := by nlinarith
    rw [max_eq_right hsq, max_eq_right (sub_nonneg.mpr hq1)]
    have : 1 - (1 - q ^ 2) = q ^ 2 := by ring
    rw [this, Real.sqrt_sq hq0]
  · push Not at hq1
    have hsq : 1 - q ^ 2 ≤ 0 := by nlinarith
    rw [max_eq_left hsq, max_eq_left (by linarith)]
    simp

lemma optEmissivityUnif_bounds {ℓ : ℕ} {ξ lam muP x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    0 ≤ optEmissivityUnif ℓ (planckWeight ξ) lam muP x ∧
    optEmissivityUnif ℓ (planckWeight ξ) lam muP x ≤ 1 := by
  rw [optEmissivityUnif_eq_on_Ioi hξ hx]
  exact ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [sq_nonneg (unifRatio ℓ ξ lam muP x)])⟩

lemma measurable_optEmissivityUnif (ℓ : ℕ) (ξ lam muP : ℝ) :
    Measurable (optEmissivityUnif ℓ (planckWeight ξ) lam muP) := by
  unfold optEmissivityUnif
  refine Measurable.ite (measurableSet_le (measurable_planckWeight ξ) measurable_const)
    measurable_const ?_
  refine measurable_const.max (measurable_const.sub ?_)
  have hzpow : Measurable (fun x : ℝ => x ^ (-(4 : ℤ))) := by
    have heq : (fun x : ℝ => x ^ (-(4 : ℤ))) = fun x => (x ^ 4)⁻¹ := by
      ext x; rw [zpow_neg]; rfl
    rw [heq]
    exact (measurable_id.pow_const 4).inv
  exact (((measurable_const.mul (measurable_hankelSq ℓ)).add
    (measurable_const.mul hzpow)).div
    (measurable_const.mul (measurable_planckWeight ξ))).pow_const 2

lemma continuousOn_unifRatio (ℓ : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (lam muP : ℝ) :
    ContinuousOn (unifRatio ℓ ξ lam muP) (Ioi (0 : ℝ)) := by
  unfold unifRatio
  refine ((continuousOn_const.mul (hankelSq_continuousOn ℓ)).add
    (continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id _ fun x hx => Or.inl hx.ne'))).div
    (continuousOn_const.mul (planckWeight_continuousOn hξ)) fun x hx =>
      (mul_pos two_pos (planckWeight_pos hξ hx)).ne'

lemma continuousOn_optEmissivityUnif (ℓ : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (lam muP : ℝ) :
    ContinuousOn (optEmissivityUnif ℓ (planckWeight ξ) lam muP) (Ioi (0 : ℝ)) := by
  have hcongr : EqOn (optEmissivityUnif ℓ (planckWeight ξ) lam muP)
      (fun x => max 0 (1 - (unifRatio ℓ ξ lam muP x) ^ 2)) (Ioi (0 : ℝ)) :=
    fun x hx => optEmissivityUnif_eq_on_Ioi hξ hx
  refine (continuousOn_const.sup (continuousOn_const.sub
    ((continuousOn_unifRatio ℓ hξ lam muP).pow 2))).congr hcongr

/-- Explicit left compact-support cutoff `a(ξ, c)` depending only on `ξ > 0` and `c = λ + μ > 0`. -/
noncomputable def supportLeft (ξ c : ℝ) : ℝ :=
  min (1 / 2) (((c / (2 * ξ)) ^ ((1 : ℝ) / 4)) / 2)

/-- Explicit right compact-support cutoff `b(ξ, c)` depending only on `ξ > 0` and `c = λ + μ > 0`. -/
noncomputable def supportRight (ξ c : ℝ) : ℝ :=
  max (supportLeft ξ c + 1) (max 1 (15360 * ξ ^ 6 / c + 1))

lemma supportLeft_pos {ξ c : ℝ} (hξ : 0 < ξ) (hc : 0 < c) : 0 < supportLeft ξ c := by
  unfold supportLeft
  exact lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos (by positivity) _) two_pos)

lemma supportLeft_lt_supportRight {ξ c : ℝ} : supportLeft ξ c < supportRight ξ c := by
  unfold supportRight
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

lemma unifRatio_ge_one_outside_support {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ξ c lam muP x : ℝ}
    (hξ : 0 < ξ) (hc : 0 < c) (hlam : 0 ≤ lam) (_hmu : 0 ≤ muP) (hsum : c ≤ lam + muP)
    (hx : 0 < x) (hout : x < supportLeft ξ c ∨ supportRight ξ c < x) :
    1 ≤ unifRatio ℓ ξ lam muP x := by
  unfold unifRatio
  rw [one_le_div (mul_pos two_pos (planckWeight_pos hξ hx))]
  rcases hout with hlt | hgt
  · -- Left tail: `0 < x < supportLeft ξ c ≤ 1/2`
    have hx1 : x ≤ 1 := le_trans hlt.le (le_trans (min_le_left _ _) (by norm_num))
    have hx_lt_r : x < (c / (2 * ξ)) ^ ((1 : ℝ) / 4) := by
      have h1 : supportLeft ξ c ≤ ((c / (2 * ξ)) ^ ((1 : ℝ) / 4)) / 2 := min_le_right _ _
      have hpos : 0 < (c / (2 * ξ)) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
      linarith
    have hx4_lt : x ^ 4 < c / (2 * ξ) := by
      have h1 : x ^ (4 : ℝ) < ((c / (2 * ξ)) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) :=
        Real.rpow_lt_rpow hx.le hx_lt_r (by norm_num)
      rw [← Real.rpow_mul (by positivity)] at h1
      have h4 : ((1 : ℝ) / 4) * 4 = 1 := by norm_num
      rw [h4, Real.rpow_one] at h1
      have hcast : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by norm_cast
      rwa [hcast] at h1
    have hh_ge : x ^ (-(4 : ℤ)) ≤ hankelSq ℓ x := by
      have hdf1 : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
        have : 1 ≤ Nat.doubleFactorial (2 * ℓ - 1) :=
          le_trans (Nat.factorial_pos ℓ) (doubleFactorial_ge_factorial ℓ hℓ)
        have h1 : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by exact_mod_cast this
        nlinarith
      have hpow : x ^ (-(4 : ℤ)) ≤ x ^ (-(2 * (ℓ : ℤ) + 2)) := by
        rw [zpow_neg, zpow_neg]
        refine inv_anti₀ (by positivity) ?_
        have hexp : 4 ≤ 2 * ℓ + 2 := by omega
        have : (2 * (ℓ : ℤ) + 2) = ((2 * ℓ + 2 : ℕ) : ℤ) := by push_cast; rfl
        rw [this, zpow_natCast]
        exact pow_le_pow_of_le_one hx.le hx1 hexp
      calc x ^ (-(4 : ℤ)) = 1 * x ^ (-(4 : ℤ)) := (one_mul _).symm
        _ ≤ ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) :=
            mul_le_mul hdf1 hpow (zpow_nonneg hx.le _) (by positivity)
        _ ≤ hankelSq ℓ x := hankelSq_ge_leading ℓ hℓ x hx
    have hcx4 : 2 * ξ ≤ c * x ^ (-(4 : ℤ)) := by
      rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * ξ)).mp hx4_lt
      norm_cast
      linarith [mul_comm (x ^ 4) (2 * ξ)]
    calc 2 * planckWeight ξ x ≤ 2 * ξ := by linarith [planckWeight_le_xi hξ hx]
      _ ≤ c * x ^ (-(4 : ℤ)) := hcx4
      _ ≤ (lam + muP) * x ^ (-(4 : ℤ)) := mul_le_mul_of_nonneg_right hsum (zpow_nonneg hx.le _)
      _ = lam * x ^ (-(4 : ℤ)) + muP * x ^ (-(4 : ℤ)) := by ring
      _ ≤ lam * hankelSq ℓ x + muP * x ^ (-(4 : ℤ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hh_ge hlam) le_rfl
  · -- Right tail: `x > supportRight ξ c ≥ max 1 (15360 * ξ^6 / c + 1)`
    have hx1 : 1 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt
    have hx_big : 15360 * ξ ^ 6 / c < x := by
      have h1 : 15360 * ξ ^ 6 / c + 1 ≤ supportRight ξ c :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hh_ge : x ^ (-(4 : ℤ)) ≤ hankelSq ℓ x := by
      have hpow : x ^ (-(4 : ℤ)) ≤ x ^ (-(2 : ℤ)) := by
        rw [zpow_neg, zpow_neg]
        refine inv_anti₀ (by positivity) ?_
        calc x ^ 2 ≤ x ^ 2 * x ^ 2 := le_mul_of_one_le_right (sq_nonneg x) (by nlinarith)
          _ = x ^ 4 := by ring
      exact hpow.trans (hankelSq_ge_inv_sq hℓ hx)
    have hexp5 : (x / (2 * ξ)) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (x / (2 * ξ)) :=
      Real.pow_div_factorial_le_exp (x / (2 * ξ)) (by positivity) 5
    have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
    rw [hfac5] at hexp5
    have hexp_neg : Real.exp (-x / (2 * ξ)) ≤ 3840 * ξ ^ 5 / x ^ 5 := by
      have h1 : Real.exp (-x / (2 * ξ)) = (Real.exp (x / (2 * ξ)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h1]
      have hpos_l : 0 < (x / (2 * ξ)) ^ 5 / 120 := by positivity
      calc (Real.exp (x / (2 * ξ)))⁻¹
          ≤ ((x / (2 * ξ)) ^ 5 / 120)⁻¹ := inv_anti₀ hpos_l hexp5
        _ = 3840 * ξ ^ 5 / x ^ 5 := by field_simp; ring
    have h2w : 2 * planckWeight ξ x ≤ c * x ^ (-(4 : ℤ)) := by
      have h1 : 2 * planckWeight ξ x ≤ 4 * ξ * Real.exp (-x / (2 * ξ)) := by
        linarith [planckWeight_le_exp hξ hx]
      have h2 : 4 * ξ * Real.exp (-x / (2 * ξ)) ≤ 15360 * ξ ^ 6 / x ^ 5 := by
        calc 4 * ξ * Real.exp (-x / (2 * ξ))
            ≤ 4 * ξ * (3840 * ξ ^ 5 / x ^ 5) := mul_le_mul_of_nonneg_left hexp_neg (by positivity)
          _ = 15360 * ξ ^ 6 / x ^ 5 := by ring
      have h3 : 15360 * ξ ^ 6 / x ^ 5 ≤ c * x ^ (-(4 : ℤ)) := by
        rw [zpow_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := (div_lt_iff₀ hc).mp hx_big
        have hx4_pos : (0 : ℝ) < x ^ 4 := by positivity
        have hstep := mul_le_mul_of_nonneg_right hmul.le hx4_pos.le
        have heq : x * c * x ^ 4 = c * x ^ 5 := by ring
        norm_cast
        linarith
      exact (h1.trans h2).trans h3
    calc 2 * planckWeight ξ x ≤ c * x ^ (-(4 : ℤ)) := h2w
      _ ≤ (lam + muP) * x ^ (-(4 : ℤ)) := mul_le_mul_of_nonneg_right hsum (zpow_nonneg hx.le _)
      _ = lam * x ^ (-(4 : ℤ)) + muP * x ^ (-(4 : ℤ)) := by ring
      _ ≤ lam * hankelSq ℓ x + muP * x ^ (-(4 : ℤ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hh_ge hlam) le_rfl

lemma optEmissivityUnif_zero_outside {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ξ c lam muP x : ℝ}
    (hξ : 0 < ξ) (hc : 0 < c) (hlam : 0 ≤ lam) (hmu : 0 ≤ muP) (hsum : c ≤ lam + muP)
    (hx : 0 < x) (hout : x < supportLeft ξ c ∨ supportRight ξ c < x) :
    optEmissivityUnif ℓ (planckWeight ξ) lam muP x = 0 := by
  rw [optEmissivityUnif_eq_on_Ioi hξ hx]
  have hq := unifRatio_ge_one_outside_support hℓ hξ hc hlam hmu hsum hx hout
  exact max_eq_left (by nlinarith)

lemma one_sub_sqrt_optEmissivityUnif_zero_outside {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ξ c lam muP x : ℝ}
    (hξ : 0 < ξ) (hc : 0 < c) (hlam : 0 ≤ lam) (hmu : 0 ≤ muP) (hsum : c ≤ lam + muP)
    (hx : 0 < x) (hout : x < supportLeft ξ c ∨ supportRight ξ c < x) :
    max 0 (1 - unifRatio ℓ ξ lam muP x) = 0 := by
  have hq := unifRatio_ge_one_outside_support hℓ hξ hc hlam hmu hsum hx hout
  exact max_eq_left (by linarith)

/-- Per-channel Herglotz--Chu constraint integral `G_ℓ(ξ, μ, λ)` of `optEmissivityUnif`. -/
noncomputable def constraintInt (ℓ : ℕ) (ξ muP lam : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * max 0 (1 - unifRatio ℓ ξ lam muP x)

lemma integrableOn_constraintIntegrand {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ξ muP lam : ℝ}
    (hξ : 0 < ξ) (hlam : 0 ≤ lam) (hmu : 0 ≤ muP) (hsum : 0 < lam + muP) :
    IntegrableOn (fun x : ℝ => hankelSq ℓ x * max 0 (1 - unifRatio ℓ ξ lam muP x)) (Ioi (0 : ℝ)) := by
  set c := lam + muP
  set a := supportLeft ξ c
  set b := supportRight ξ c
  have ha : 0 < a := supportLeft_pos hξ hsum
  have hIcc_sub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
  have hcont : ContinuousOn (fun x : ℝ => hankelSq ℓ x * max 0 (1 - unifRatio ℓ ξ lam muP x)) (Icc a b) :=
    ((hankelSq_continuousOn ℓ).mono hIcc_sub).mul
      (continuousOn_const.sup (continuousOn_const.sub ((continuousOn_unifRatio ℓ hξ lam muP).mono hIcc_sub)))
  have hdom : IntegrableOn
      ((Icc a b).indicator (fun x : ℝ => hankelSq ℓ x * max 0 (1 - unifRatio ℓ ξ lam muP x)))
      (Ioi (0 : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet]
    exact hcont.integrableOn_Icc.mono_set Set.inter_subset_left
  refine IntegrableOn.congr_fun hdom (fun x hx => ?_) measurableSet_Ioi
  by_cases hmem : x ∈ Icc a b
  · simp [Set.indicator, hmem]
  · simp only [Set.indicator, ite_eq_right_iff.mpr (fun h => absurd h hmem)]
    have hout : x < a ∨ b < x := by
      simp only [mem_Icc, not_and_or, not_le] at hmem
      exact hmem
    rw [one_sub_sqrt_optEmissivityUnif_zero_outside hℓ hξ hsum hlam hmu le_rfl hx hout, mul_zero]

lemma constraintInt_jointly_continuous {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ξ muP₀ lam₀ : ℝ}
    (hξ : 0 < ξ) (_hmu₀ : 0 ≤ muP₀) (_hlam₀ : 0 ≤ lam₀) (hsum₀ : 0 < lam₀ + muP₀) :
    ContinuousWithinAt (fun p : ℝ × ℝ => constraintInt ℓ ξ p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} (muP₀, lam₀) := by
  set c := (lam₀ + muP₀) / 2
  have hc : 0 < c := by positivity
  set a := supportLeft ξ c
  set b := supportRight ξ c
  have ha : 0 < a := supportLeft_pos hξ hc
  have hIcc_sub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
  let bound : ℝ → ℝ := (Icc a b).indicator (hankelSq ℓ)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet]
    exact ((hankelSq_continuousOn ℓ).mono hIcc_sub).integrableOn_Icc.mono_set Set.inter_subset_left
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun p => ?_
    exact ((hankelSq_continuousOn ℓ).mul
      (continuousOn_const.sup (continuousOn_const.sub (continuousOn_unifRatio ℓ hξ p.2 p.1)))).aestronglyMeasurable
      measurableSet_Ioi
  · have hnhds : {p : ℝ × ℝ | c ≤ p.2 + p.1} ∈ 𝓝 (muP₀, lam₀) := by
      have hcont : Continuous (fun p : ℝ × ℝ => p.2 + p.1) := continuous_snd.add continuous_fst
      exact hcont.continuousAt.preimage_mem_nhds (Ici_mem_nhds (by dsimp only [c]; linarith))
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with p hpc hp_nn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hnn : 0 ≤ hankelSq ℓ x * max 0 (1 - unifRatio ℓ ξ p.2 p.1 x) :=
      mul_nonneg (hankelSq_pos hℓ hx).le (le_max_left _ _)
    rw [Real.norm_of_nonneg hnn]
    by_cases hmem : x ∈ Icc a b
    · simp only [bound, Set.indicator_of_mem hmem]
      have hq0 : 0 ≤ unifRatio ℓ ξ p.2 p.1 x := div_nonneg
        (add_nonneg (mul_nonneg hp_nn.2 (hankelSq_pos hℓ hx).le) (mul_nonneg hp_nn.1 (zpow_nonneg hx.le _)))
        (by linarith [planckWeight_pos hξ hx])
      exact mul_le_of_le_one_right (hankelSq_pos hℓ hx).le (max_le zero_le_one (by linarith))
    · simp only [bound, Set.indicator_of_notMem hmem]
      have hout : x < a ∨ b < x := by simp only [mem_Icc, not_and_or, not_le] at hmem; exact hmem
      rw [one_sub_sqrt_optEmissivityUnif_zero_outside hℓ hξ hc hp_nn.2 hp_nn.1 hpc hx hout, mul_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hq_cont : Continuous (fun p : ℝ × ℝ => unifRatio ℓ ξ p.2 p.1 x) := by
      unfold unifRatio
      exact ((continuous_snd.mul continuous_const).add (continuous_fst.mul continuous_const)).div_const _
    exact ((continuous_const.mul (continuous_const.max (continuous_const.sub hq_cont))).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds

lemma constraintInt_antitone_lam {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ξ muP lam₁ lam₂ : ℝ}
    (hξ : 0 < ξ) (hmu : 0 ≤ muP) (hlam₁ : 0 ≤ lam₁) (hle : lam₁ ≤ lam₂) (hsum₁ : 0 < lam₁ + muP) :
    constraintInt ℓ ξ muP lam₂ ≤ constraintInt ℓ ξ muP lam₁ := by
  refine setIntegral_mono_on
    (integrableOn_constraintIntegrand hℓ hξ (hlam₁.trans hle) hmu (by linarith))
    (integrableOn_constraintIntegrand hℓ hξ hlam₁ hmu hsum₁) measurableSet_Ioi fun x hx => ?_
  refine mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_left ?_ 1)) (hankelSq_pos hℓ hx).le
  unfold unifRatio
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hle (hankelSq_pos hℓ hx).le) le_rfl)
    (by linarith [planckWeight_pos hξ hx])

lemma constraintInt_strictAnti_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ξ muP lam₁ lam₂ : ℝ}
    (hξ : 0 < ξ) (hmu : 0 ≤ muP) (hlam₁ : 0 ≤ lam₁) (hlt : lam₁ < lam₂) (hsum₁ : 0 < lam₁ + muP)
    (hpos : 0 < constraintInt ℓ ξ muP lam₁) :
    constraintInt ℓ ξ muP lam₂ < constraintInt ℓ ξ muP lam₁ := by
  set h₁ : ℝ → ℝ := fun x => hankelSq ℓ x * max 0 (1 - unifRatio ℓ ξ lam₁ muP x)
  set h₂ : ℝ → ℝ := fun x => hankelSq ℓ x * max 0 (1 - unifRatio ℓ ξ lam₂ muP x)
  have hint₁ := integrableOn_constraintIntegrand hℓ hξ hlam₁ hmu hsum₁
  have hint₂ := integrableOn_constraintIntegrand hℓ hξ (hlam₁.trans hlt.le) hmu (by linarith)
  have hle_pt : ∀ x ∈ Ioi (0 : ℝ), h₂ x ≤ h₁ x := by
    intro x hx
    refine mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_left ?_ 1)) (hankelSq_pos hℓ hx).le
    unfold unifRatio
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hlt.le (hankelSq_pos hℓ hx).le) le_rfl)
      (by linarith [planckWeight_pos hξ hx])
  -- There exists `x₀ > 0` with `0 < h₁ x₀`
  have hex : ∃ x₀ : ℝ, 0 < x₀ ∧ 0 < h₁ x₀ := by
    by_contra hnone
    push Not at hnone
    have hle0 : constraintInt ℓ ξ muP lam₁ ≤ 0 := by
      calc constraintInt ℓ ξ muP lam₁
          ≤ ∫ _x in Ioi (0 : ℝ), (0 : ℝ) :=
            setIntegral_mono_on hint₁ integrableOn_zero measurableSet_Ioi hnone
        _ = 0 := by simp
    linarith
  obtain ⟨x₀, hx₀, hh₁_pos⟩ := hex
  have hq₁_lt1 : unifRatio ℓ ξ lam₁ muP x₀ < 1 := by
    have hm : 0 < max 0 (1 - unifRatio ℓ ξ lam₁ muP x₀) :=
      pos_of_mul_pos_right hh₁_pos (hankelSq_pos hℓ hx₀).le
    by_contra hge
    push Not at hge
    rw [max_eq_left (by linarith)] at hm
    exact lt_irrefl 0 hm
  have hq_lt : unifRatio ℓ ξ lam₁ muP x₀ < unifRatio ℓ ξ lam₂ muP x₀ := by
    unfold unifRatio
    exact div_lt_div_of_pos_right
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hlt (hankelSq_pos hℓ hx₀)) le_rfl)
      (mul_pos two_pos (planckWeight_pos hξ hx₀))
  have hdiff_pos : 0 < h₁ x₀ - h₂ x₀ := by
    have hm_lt : max 0 (1 - unifRatio ℓ ξ lam₂ muP x₀) < max 0 (1 - unifRatio ℓ ξ lam₁ muP x₀) := by
      rw [max_eq_right (by linarith : 0 ≤ 1 - unifRatio ℓ ξ lam₁ muP x₀)]
      exact max_lt (by linarith) (by linarith)
    have hlt_h : h₂ x₀ < h₁ x₀ := mul_lt_mul_of_pos_left hm_lt (hankelSq_pos hℓ hx₀)
    linarith
  have hcont_diff : ContinuousAt (fun x => h₁ x - h₂ x) x₀ := by
    have h1c : ContinuousOn h₁ (Ioi (0 : ℝ)) :=
      (hankelSq_continuousOn ℓ).mul
        (continuousOn_const.sup (continuousOn_const.sub (continuousOn_unifRatio ℓ hξ lam₁ muP)))
    have h2c : ContinuousOn h₂ (Ioi (0 : ℝ)) :=
      (hankelSq_continuousOn ℓ).mul
        (continuousOn_const.sup (continuousOn_const.sub (continuousOn_unifRatio ℓ hξ lam₂ muP)))
    exact (h1c.sub h2c).continuousAt (isOpen_Ioi.mem_nhds hx₀)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont_diff ((h₁ x₀ - h₂ x₀) / 2) (by positivity)
  set δ : ℝ := min (x₀ / 2) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hIcc_sub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioi (0 : ℝ) := by
    intro x hx
    have h1 : δ ≤ x₀ / 2 := min_le_left _ _
    change 0 < x
    linarith [hx.1]
  have hlow_int : ((h₁ x₀ - h₂ x₀) / 2) * (2 * δ) ≤
      ∫ x in Ioi (0 : ℝ), (h₁ x - h₂ x) := by
    have h1 : ((h₁ x₀ - h₂ x₀) / 2) * (2 * δ) =
        ∫ _x in Icc (x₀ - δ) (x₀ + δ), (h₁ x₀ - h₂ x₀) / 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [h1]
    calc (∫ _x in Icc (x₀ - δ) (x₀ + δ), (h₁ x₀ - h₂ x₀) / 2)
        ≤ ∫ x in Icc (x₀ - δ) (x₀ + δ), (h₁ x - h₂ x) := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            ((hint₁.sub hint₂).mono_set hIcc_sub) measurableSet_Icc fun x hx => ?_
          have hdist : dist x x₀ < δ₀ := by
            rw [Real.dist_eq, abs_lt]
            have h2 : δ ≤ δ₀ / 2 := min_le_right _ _
            constructor <;> linarith [hx.1, hx.2]
          have hb := hball hdist
          rw [Real.dist_eq, abs_lt] at hb
          linarith [hb.1]
      _ ≤ ∫ x in Ioi (0 : ℝ), (h₁ x - h₂ x) := by
          refine setIntegral_mono_set (hint₁.sub hint₂) ?_ (Eventually.of_forall hIcc_sub)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact sub_nonneg.mpr (hle_pt x hx)
  rw [integral_sub hint₁ hint₂] at hlow_int
  have hpos_l : 0 < ((h₁ x₀ - h₂ x₀) / 2) * (2 * δ) := by positivity
  change ∫ x in Ioi (0 : ℝ), h₂ x < ∫ x in Ioi (0 : ℝ), h₁ x
  linarith

lemma constraintInt_eq_zero_large_lam {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ξ muP : ℝ}
    (hξ : 0 < ξ) (hmu : 0 ≤ muP) :
    constraintInt ℓ ξ muP (max (2 * ξ) (32 * ξ ^ 3) + 1) = 0 := by
  set lam : ℝ := max (2 * ξ) (32 * ξ ^ 3) + 1
  have hlam_pos : 0 < lam := by positivity
  unfold constraintInt
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have hx0 : 0 < x := hx
  have hq : 1 ≤ unifRatio ℓ ξ lam muP x := by
    unfold unifRatio
    rw [one_le_div (mul_pos two_pos (planckWeight_pos hξ hx0))]
    have h2w_le : 2 * planckWeight ξ x ≤ lam * hankelSq ℓ x := by
      by_cases hx1 : x ≤ 1
      · have hh : 1 ≤ hankelSq ℓ x := by
          have h1 := hankelSq_ge_inv_sq hℓ hx0
          have h2 : (1 : ℝ) ≤ x ^ (-(2 : ℤ)) := by
            rw [zpow_neg, one_le_inv₀ (by positivity)]
            norm_cast
            nlinarith
          exact h2.trans h1
        have hlam1 : 2 * ξ ≤ lam := by linarith [le_max_left (2 * ξ) (32 * ξ ^ 3)]
        calc 2 * planckWeight ξ x ≤ 2 * ξ := by linarith [planckWeight_le_xi hξ hx0]
          _ ≤ lam * 1 := by linarith
          _ ≤ lam * hankelSq ℓ x := mul_le_mul_of_nonneg_left hh hlam_pos.le
      · push Not at hx1
        have hexp2 : (x / (2 * ξ)) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (x / (2 * ξ)) :=
          Real.pow_div_factorial_le_exp (x / (2 * ξ)) (by positivity) 2
        have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
        rw [hfac2] at hexp2
        have hexp_neg : Real.exp (-x / (2 * ξ)) ≤ 8 * ξ ^ 2 / x ^ 2 := by
          have h1 : Real.exp (-x / (2 * ξ)) = (Real.exp (x / (2 * ξ)))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [h1]
          calc (Real.exp (x / (2 * ξ)))⁻¹
              ≤ ((x / (2 * ξ)) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hexp2
            _ = 8 * ξ ^ 2 / x ^ 2 := by field_simp; ring
        have hlam2 : 32 * ξ ^ 3 ≤ lam := by linarith [le_max_right (2 * ξ) (32 * ξ ^ 3)]
        have hh := hankelSq_ge_inv_sq hℓ hx0
        calc 2 * planckWeight ξ x ≤ 4 * ξ * Real.exp (-x / (2 * ξ)) := by
              linarith [planckWeight_le_exp hξ hx0]
          _ ≤ 4 * ξ * (8 * ξ ^ 2 / x ^ 2) := mul_le_mul_of_nonneg_left hexp_neg (by positivity)
          _ = (32 * ξ ^ 3) * x ^ (-(2 : ℤ)) := by rw [zpow_neg]; field_simp; norm_num
          _ ≤ lam * hankelSq ℓ x := mul_le_mul hlam2 hh (zpow_nonneg hx0.le _) hlam_pos.le
    linarith [mul_nonneg hmu (zpow_nonneg hx0.le (-(4 : ℤ)))]
  rw [max_eq_left (by linarith), mul_zero]

lemma exists_small_lam_constraintInt_gt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ξ B : ℝ}
    (hξ : 0 < ξ) (hB : 0 < B) :
    ∃ lam₁ : ℝ, 0 < lam₁ ∧ B < constraintInt ℓ ξ 0 lam₁ := by
  set ε : ℝ := 1 / (2 * B + 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]; rw [div_lt_one (by linarith)]; linarith
  set lam₁ : ℝ := planckWeight ξ 1 / (2 * hankelSq ℓ ε)
  have hlam₁_pos : 0 < lam₁ :=
    div_pos (planckWeight_pos hξ zero_lt_one) (mul_pos two_pos (hankelSq_pos hℓ hε_pos))
  refine ⟨lam₁, hlam₁_pos, ?_⟩
  have hIcc_sub : Icc ε 1 ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hε_pos hx.1
  have hint_c := integrableOn_constraintIntegrand hℓ hξ hlam₁_pos.le le_rfl (by linarith)
  have hint_inv2 : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) * x ^ (-(2 : ℤ))) (Icc ε 1) := by
    have hcont : ContinuousOn (fun x : ℝ => (1 / 2 : ℝ) * x ^ (-(2 : ℤ))) (Icc ε 1) :=
      continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id _ fun x hx => Or.inl (hIcc_sub hx).ne')
    exact hcont.integrableOn_Icc
  have hlow : (∫ x in Icc ε 1, (1 / 2 : ℝ) * x ^ (-(2 : ℤ))) ≤ constraintInt ℓ ξ 0 lam₁ := by
    calc (∫ x in Icc ε 1, (1 / 2 : ℝ) * x ^ (-(2 : ℤ)))
        ≤ ∫ x in Icc ε 1, hankelSq ℓ x * max 0 (1 - unifRatio ℓ ξ lam₁ 0 x) := by
          refine setIntegral_mono_on hint_inv2 (hint_c.mono_set hIcc_sub) measurableSet_Icc fun x hx => ?_
          have hx0 : 0 < x := hIcc_sub hx
          have hh_le : hankelSq ℓ x ≤ hankelSq ℓ ε :=
            (hankelSq_strictAntiOn hℓ).antitoneOn hε_pos hx0 hx.1
          have hw_ge : planckWeight ξ 1 ≤ planckWeight ξ x :=
            (planckWeight_strictAntiOn hξ).antitoneOn hx0 zero_lt_one hx.2
          have hq_le : unifRatio ℓ ξ lam₁ 0 x ≤ 1 / 2 := by
            unfold unifRatio
            rw [zero_mul, add_zero, div_le_iff₀ (mul_pos two_pos (planckWeight_pos hξ hx0))]
            have h1 : lam₁ * hankelSq ℓ x ≤ lam₁ * hankelSq ℓ ε :=
              mul_le_mul_of_nonneg_left hh_le hlam₁_pos.le
            have h2 : lam₁ * hankelSq ℓ ε = planckWeight ξ 1 / 2 := by
              dsimp only [lam₁]
              have hne : hankelSq ℓ ε ≠ 0 := (hankelSq_pos hℓ hε_pos).ne'
              field_simp
            have hw1_pos := planckWeight_pos hξ zero_lt_one
            linarith
          have hm_ge : (1 / 2 : ℝ) ≤ max 0 (1 - unifRatio ℓ ξ lam₁ 0 x) :=
            le_trans (by linarith) (le_max_right 0 _)
          calc (1 / 2 : ℝ) * x ^ (-(2 : ℤ))
              ≤ (1 / 2 : ℝ) * hankelSq ℓ x := mul_le_mul_of_nonneg_left (hankelSq_ge_inv_sq hℓ hx0) (by norm_num)
            _ = hankelSq ℓ x * (1 / 2 : ℝ) := mul_comm _ _
            _ ≤ hankelSq ℓ x * max 0 (1 - unifRatio ℓ ξ lam₁ 0 x) :=
                mul_le_mul_of_nonneg_left hm_ge (hankelSq_pos hℓ hx0).le
      _ ≤ constraintInt ℓ ξ 0 lam₁ := by
          refine setIntegral_mono_set hint_c ?_ (Eventually.of_forall hIcc_sub)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg (hankelSq_pos hℓ hx).le (le_max_left _ _)
  have heval : (∫ x in Icc ε 1, (1 / 2 : ℝ) * x ^ (-(2 : ℤ))) = B + 1 / 2 := by
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε_lt1.le]
    have h0 : (0 : ℝ) ∉ uIcc ε 1 := by
      rw [uIcc_of_le hε_lt1.le]; intro hmem; linarith [hmem.1]
    rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
    dsimp only [ε]
    norm_num
    ring
  linarith

/-- Existence of the unique KKT per-channel multiplier `lam ≥ 0` for any `(ℓ, B, ξ, muP)` with `ℓ ≥ 1`, `B > 0`, `ξ > 0`, `muP ≥ 0`. -/
lemma exists_kkt_lam {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {B ξ muP : ℝ}
    (hB : 0 < B) (hξ : 0 < ξ) (hmu : 0 ≤ muP) :
    ∃ lam : ℝ, 0 ≤ lam ∧ 0 < lam + muP ∧
      constraintInt ℓ ξ muP lam ≤ B ∧
      lam * (B - constraintInt ℓ ξ muP lam) = 0 := by
  set lamMax : ℝ := max (2 * ξ) (32 * ξ ^ 3) + 1
  have hlamMax_pos : 0 < lamMax := by positivity
  have hzero : constraintInt ℓ ξ muP lamMax = 0 := constraintInt_eq_zero_large_lam hℓ hξ hmu
  by_cases hslack : 0 < muP ∧ constraintInt ℓ ξ muP 0 ≤ B
  · exact ⟨0, le_rfl, by linarith [hslack.1], hslack.2, by simp⟩
  · -- Binding case: find `lam > 0` with `constraintInt ℓ ξ muP lam = B`
    have hex_gt : ∃ lam₁ : ℝ, 0 ≤ lam₁ ∧ 0 < lam₁ + muP ∧ B < constraintInt ℓ ξ muP lam₁ := by
      rcases eq_or_lt_of_le hmu with rfl | hmu_pos
      · obtain ⟨lam₁, hlam₁, hgt⟩ := exists_small_lam_constraintInt_gt hℓ hξ hB
        exact ⟨lam₁, hlam₁.le, by linarith, hgt⟩
      · have hgt : B < constraintInt ℓ ξ muP 0 := by
          by_contra hle; push Not at hle; exact hslack ⟨hmu_pos, hle⟩
        exact ⟨0, le_rfl, by linarith, hgt⟩
    obtain ⟨lam₁, hlam₁_nn, hlam₁_sum, hgt₁⟩ := hex_gt
    have hlam₁_lt : lam₁ < lamMax := by
      by_contra hge; push Not at hge
      have hle := constraintInt_antitone_lam hℓ hξ hmu hlamMax_pos.le hge (by linarith)
      linarith
    have hcont : ContinuousOn (fun lam => constraintInt ℓ ξ muP lam) (Icc lam₁ lamMax) := by
      intro lam hlam
      have h1 := constraintInt_jointly_continuous hℓ hξ hmu (hlam₁_nn.trans hlam.1)
        (by linarith [hlam.1])
      have hcomp : ContinuousWithinAt (fun t : ℝ => (muP, t)) (Icc lam₁ lamMax) lam :=
        continuousWithinAt_const.prodMk continuousWithinAt_id
      have hmap : MapsTo (fun t : ℝ => (muP, t)) (Icc lam₁ lamMax) {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
        fun t ht => ⟨hmu, hlam₁_nn.trans ht.1⟩
      exact h1.comp hcomp hmap
    have hmem : B ∈ Icc (constraintInt ℓ ξ muP lamMax) (constraintInt ℓ ξ muP lam₁) :=
      ⟨by linarith, hgt₁.le⟩
    obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hlam₁_lt.le hcont hmem
    have hlam_pos : 0 < lam := by
      by_contra hle0; push Not at hle0
      have hlam0 : lam = 0 := le_antisymm hle0 (hlam₁_nn.trans hlam_mem.1)
      subst hlam0
      have hlam1_0 : lam₁ = 0 := le_antisymm hlam_mem.1 hlam₁_nn
      subst hlam1_0
      linarith
    dsimp only at hlam_eq
    exact ⟨lam, hlam_pos.le, by linarith, hlam_eq.le, by rw [hlam_eq, sub_self, mul_zero]⟩

/-- Canonical choice of KKT per-channel multiplier `lamStar ℓ B ξ muP`. -/
noncomputable def lamStar (ℓ : ℕ) (B ξ muP : ℝ) : ℝ :=
  if h : 1 ≤ ℓ ∧ 0 < B ∧ 0 < ξ ∧ 0 ≤ muP then
    Classical.choose (exists_kkt_lam h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

lemma lamStar_spec {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {B ξ muP : ℝ}
    (hB : 0 < B) (hξ : 0 < ξ) (hmu : 0 ≤ muP) :
    0 ≤ lamStar ℓ B ξ muP ∧
    0 < lamStar ℓ B ξ muP + muP ∧
    constraintInt ℓ ξ muP (lamStar ℓ B ξ muP) ≤ B ∧
    lamStar ℓ B ξ muP * (B - constraintInt ℓ ξ muP (lamStar ℓ B ξ muP)) = 0 := by
  have h : 1 ≤ ℓ ∧ 0 < B ∧ 0 < ξ ∧ 0 ≤ muP := ⟨hℓ, hB, hξ, hmu⟩
  simp only [lamStar, h, and_self, dite_true]
  exact Classical.choose_spec (exists_kkt_lam hℓ hB hξ hmu)

/-- Continuity of `μ ↦ lamStar ℓ B ξ μ` on `[0, ∞)`! -/
lemma lamStar_continuousWithinAt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {B ξ muP : ℝ}
    (hB : 0 < B) (hξ : 0 < ξ) (hmu : 0 ≤ muP) :
    ContinuousWithinAt (fun μ => lamStar ℓ B ξ μ) (Ici (0 : ℝ)) muP := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set lam₀ := lamStar ℓ B ξ muP
  have ⟨hlam₀_nn, hlam₀_sum, hG₀_le, hcomp₀⟩ := lamStar_spec hℓ hB hξ hmu
  -- Upper bound: `lamStar μ < lam₀ + ε`
  have hupper : ∀ᶠ μ in 𝓝[Ici (0 : ℝ)] muP, lamStar ℓ B ξ μ < lam₀ + ε := by
    set lamP := lam₀ + ε
    have hlamP_pos : 0 < lamP := by linarith
    have hG_lt : constraintInt ℓ ξ muP lamP < B := by
      have hG0_nn : 0 ≤ constraintInt ℓ ξ muP lam₀ :=
        setIntegral_nonneg measurableSet_Ioi fun x hx =>
          mul_nonneg (hankelSq_pos hℓ hx).le (le_max_left _ _)
      rcases eq_or_lt_of_le hG0_nn with hG0_zero | hG0_pos
      · have hle := constraintInt_antitone_lam hℓ hξ hmu hlam₀_nn (by linarith : lam₀ ≤ lamP) hlam₀_sum
        linarith
      · exact (constraintInt_strictAnti_of_pos hℓ hξ hmu hlam₀_nn (by linarith) hlam₀_sum hG0_pos).trans_le hG₀_le
    have hcont : ContinuousWithinAt (fun μ => constraintInt ℓ ξ μ lamP) (Ici (0 : ℝ)) muP := by
      have hj := constraintInt_jointly_continuous hℓ hξ hmu hlamP_pos.le (by linarith)
      have hpair : ContinuousWithinAt (fun μ : ℝ => (μ, lamP)) (Ici (0 : ℝ)) muP :=
        continuousWithinAt_id.prodMk continuousWithinAt_const
      exact ContinuousWithinAt.comp (f := fun μ : ℝ => (μ, lamP))
        (g := fun p : ℝ × ℝ => constraintInt ℓ ξ p.1 p.2) hj hpair (fun μ hμ => ⟨hμ, hlamP_pos.le⟩)
    have hev : ∀ᶠ μ in 𝓝[Ici (0 : ℝ)] muP, constraintInt ℓ ξ μ lamP < B :=
      hcont.eventually (Iio_mem_nhds hG_lt)
    filter_upwards [hev, self_mem_nhdsWithin] with μ hlt hμ
    have hμ0 : 0 ≤ μ := hμ
    have ⟨hlam_nn, _, _, hcomp⟩ := lamStar_spec hℓ hB hξ hμ0
    by_contra hge; push Not at hge
    have hlam_pos : 0 < lamStar ℓ B ξ μ := lt_of_lt_of_le hlamP_pos hge
    have hG_eq : constraintInt ℓ ξ μ (lamStar ℓ B ξ μ) = B := by
      have := (mul_eq_zero.mp hcomp).resolve_left hlam_pos.ne'
      linarith
    have hle := constraintInt_antitone_lam hℓ hξ hμ0 hlamP_pos.le hge (by linarith)
    linarith
  -- Lower bound: `lam₀ - ε < lamStar μ`
  have hlower : ∀ᶠ μ in 𝓝[Ici (0 : ℝ)] muP, lam₀ - ε < lamStar ℓ B ξ μ := by
    rcases eq_or_lt_of_le hlam₀_nn with hlam₀_zero | hlam₀_pos
    · filter_upwards [self_mem_nhdsWithin] with μ hμ
      have ⟨hlam_nn, _, _, _⟩ := lamStar_spec hℓ hB hξ hμ
      linarith
    · have hG₀_eq : constraintInt ℓ ξ muP lam₀ = B := by
        have := (mul_eq_zero.mp hcomp₀).resolve_left hlam₀_pos.ne'
        linarith
      set lamM := max (lam₀ / 2) (lam₀ - ε)
      have hlamM_pos : 0 < lamM := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have hlamM_lt : lamM < lam₀ := max_lt (by linarith) (by linarith)
      have hG_gt : B < constraintInt ℓ ξ muP lamM := by
        have hposM : 0 < constraintInt ℓ ξ muP lamM := by
          have hle := constraintInt_antitone_lam hℓ hξ hmu hlamM_pos.le hlamM_lt.le (by linarith)
          linarith
        have hstrict := constraintInt_strictAnti_of_pos hℓ hξ hmu hlamM_pos.le hlamM_lt (by linarith) hposM
        linarith
      have hcont : ContinuousWithinAt (fun μ => constraintInt ℓ ξ μ lamM) (Ici (0 : ℝ)) muP := by
        have hj := constraintInt_jointly_continuous hℓ hξ hmu hlamM_pos.le (by linarith)
        have hpair : ContinuousWithinAt (fun μ : ℝ => (μ, lamM)) (Ici (0 : ℝ)) muP :=
          continuousWithinAt_id.prodMk continuousWithinAt_const
        exact ContinuousWithinAt.comp (f := fun μ : ℝ => (μ, lamM))
          (g := fun p : ℝ × ℝ => constraintInt ℓ ξ p.1 p.2) hj hpair (fun μ hμ => ⟨hμ, hlamM_pos.le⟩)
      have hev : ∀ᶠ μ in 𝓝[Ici (0 : ℝ)] muP, B < constraintInt ℓ ξ μ lamM :=
        hcont.eventually (Ioi_mem_nhds hG_gt)
      filter_upwards [hev, self_mem_nhdsWithin] with μ hgt hμ
      have hμ0 : 0 ≤ μ := hμ
      have ⟨hlam_nn, hlam_sum, hG_le, _⟩ := lamStar_spec hℓ hB hξ hμ0
      have hlt_lam : lamM < lamStar ℓ B ξ μ := by
        by_contra hle; push Not at hle
        have := constraintInt_antitone_lam hℓ hξ hμ0 hlam_nn hle hlam_sum
        linarith
      have h1 : lam₀ - ε ≤ lamM := le_max_right _ _
      linarith
  filter_upwards [hupper, hlower] with μ hu hl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Pointwise quadratic optimality: `optEmissivityUnif` attains `channelOptPenalized ℓ ξ muP B`! -/
lemma optEmissivityUnif_attains_penalized {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {B ξ muP : ℝ}
    (hB : 0 < B) (hξ : 0 < ξ) (hmu : 0 ≤ muP) :
    let lam := lamStar ℓ B ξ muP
    let eStar := optEmissivityUnif ℓ (planckWeight ξ) lam muP
    IsFeasibleSpectrum ℓ B eStar ∧
    IntegrableOn (fun x : ℝ => planckWeight ξ x * eStar x -
      muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eStar x))) (Ioi (0 : ℝ)) ∧
    channelOptPenalized ℓ ξ muP B =
      (∫ x in Ioi (0 : ℝ), planckWeight ξ x * eStar x) -
      muP * (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - eStar x)) / x ^ 4) := by
  set lam := lamStar ℓ B ξ muP
  set eStar := optEmissivityUnif ℓ (planckWeight ξ) lam muP
  have ⟨hlam_nn, hlam_sum, hG_le, hcomp⟩ := lamStar_spec hℓ hB hξ hmu
  have hu_eq : ∀ x : ℝ, 0 < x →
      1 - Real.sqrt (1 - eStar x) = max 0 (1 - unifRatio ℓ ξ lam muP x) :=
    fun x hx => one_sub_sqrt_optEmissivityUnif hℓ hξ hlam_nn hmu hx
  have hh_int : IntegrableOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - eStar x))) (Ioi (0 : ℝ)) :=
    (integrableOn_constraintIntegrand hℓ hξ hlam_nn hmu hlam_sum).congr_fun
      (fun x hx => by rw [hu_eq x hx]) measurableSet_Ioi
  have hh_eq : (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eStar x))) =
      constraintInt ℓ ξ muP lam :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [hu_eq x hx]
  have hfeas : IsFeasibleSpectrum ℓ B eStar :=
    ⟨measurable_optEmissivityUnif ℓ ξ lam muP,
      by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact optEmissivityUnif_bounds hξ hx,
      hh_int, by rwa [hh_eq]⟩
  have hw_int : IntegrableOn (fun x : ℝ => planckWeight ξ x * eStar x) (Ioi (0 : ℝ)) :=
    integrableOn_planckWeight_mul hξ hfeas.1 hfeas.2.1
  have hp_int : IntegrableOn (fun x : ℝ => (1 - Real.sqrt (1 - eStar x)) / x ^ 4) (Ioi (0 : ℝ)) :=
    integrableOn_purcell_of_feasible hℓ hfeas
  have hpen_eq : ∀ x : ℝ, 0 < x →
      muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eStar x)) =
        muP * ((1 - Real.sqrt (1 - eStar x)) / x ^ 4) := by
    intro x hx; rw [zpow_neg]; field_simp
  have hpen_int : IntegrableOn (fun x : ℝ =>
      muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eStar x))) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (hp_int.const_mul muP)
      (fun x hx => (hpen_eq x hx).symm) measurableSet_Ioi
  have hdiff_int : IntegrableOn (fun x : ℝ =>
      planckWeight ξ x * eStar x - muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eStar x))) (Ioi (0 : ℝ)) :=
    hw_int.sub hpen_int
  have hdiff_eval : (∫ x in Ioi (0 : ℝ), (planckWeight ξ x * eStar x -
        muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eStar x)))) =
      (∫ x in Ioi (0 : ℝ), planckWeight ξ x * eStar x) -
      muP * (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - eStar x)) / x ^ 4) := by
    rw [integral_sub hw_int hpen_int, ← integral_const_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi hpen_eq
  refine ⟨hfeas, hdiff_int, le_antisymm ?_ ?_⟩
  · -- `channelOptPenalized ≤ val(eStar)` by pointwise Lagrangian maximization
    unfold channelOptPenalized channelOptPenalizedWeight
    refine csSup_le ⟨0, fun _ => 0, isFeasibleSpectrum_zero hB.le, by simp, by simp⟩ ?_
    rintro val ⟨e, he, hint_e, rfl⟩
    have hw_e := integrableOn_planckWeight_mul hξ he.1 he.2.1
    have hp_e := integrableOn_purcell_of_feasible hℓ he
    have hpen_e_eq : ∀ x : ℝ, 0 < x →
        muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x)) =
          muP * ((1 - Real.sqrt (1 - e x)) / x ^ 4) := by
      intro x hx; rw [zpow_neg]; field_simp
    have hpen_e : IntegrableOn (fun x : ℝ =>
        muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x))) (Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun (hp_e.const_mul muP)
        (fun x hx => (hpen_e_eq x hx).symm) measurableSet_Ioi
    have hL_e : IntegrableOn (fun x : ℝ =>
        (planckWeight ξ x * e x - muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x))) -
          lam * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x)))) (Ioi (0 : ℝ)) :=
      hint_e.sub (he.2.2.1.const_mul lam)
    have hL_star : IntegrableOn (fun x : ℝ =>
        (planckWeight ξ x * eStar x - muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eStar x))) -
          lam * (hankelSq ℓ x * (1 - Real.sqrt (1 - eStar x)))) (Ioi (0 : ℝ)) :=
      hdiff_int.sub (hh_int.const_mul lam)
    have hpt_le : (fun x : ℝ =>
        (planckWeight ξ x * e x - muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x))) -
          lam * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x)))) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun x : ℝ =>
          (planckWeight ξ x * eStar x - muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eStar x))) -
            lam * (hankelSq ℓ x * (1 - Real.sqrt (1 - eStar x)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx hbd
      set w := planckWeight ξ x
      have hw_pos : 0 < w := planckWeight_pos hξ hx
      set q := unifRatio ℓ ξ lam muP x
      set u := 1 - Real.sqrt (1 - e x)
      set uStar := max 0 (1 - q)
      have hu0 : 0 ≤ u := one_sub_sqrt_nonneg hbd.1
      have he_eq : e x = 2 * u - u ^ 2 := by
        dsimp only [u]; have := Real.sq_sqrt (sub_nonneg.mpr hbd.2); nlinarith
      have hq_mul : lam * hankelSq ℓ x + muP * x ^ (-(4 : ℤ)) = 2 * w * q := by
        have hw_ne : planckWeight ξ x ≠ 0 := hw_pos.ne'
        dsimp only [q, unifRatio, w]
        field_simp [hw_ne]
      have hLHS : (w * e x - muP * x ^ (-(4 : ℤ)) * u) - lam * (hankelSq ℓ x * u) =
          w * (2 * u - u ^ 2 - 2 * q * u) := by
        rw [he_eq]
        have : muP * x ^ (-(4 : ℤ)) * u + lam * (hankelSq ℓ x * u) =
            (lam * hankelSq ℓ x + muP * x ^ (-(4 : ℤ))) * u := by ring
        rw [sub_sub, this, hq_mul]; ring
      have huStar_eq : 1 - Real.sqrt (1 - eStar x) = uStar := hu_eq x hx
      have heStar_eq : eStar x = 2 * uStar - uStar ^ 2 := by
        have hbdS := optEmissivityUnif_bounds (ℓ := ℓ) (lam := lam) (muP := muP) hξ hx
        have := Real.sq_sqrt (sub_nonneg.mpr hbdS.2)
        have h1 : Real.sqrt (1 - eStar x) = 1 - uStar := by linarith
        nlinarith
      have hRHS : (w * eStar x - muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eStar x))) -
          lam * (hankelSq ℓ x * (1 - Real.sqrt (1 - eStar x))) =
          w * (2 * uStar - uStar ^ 2 - 2 * q * uStar) := by
        rw [huStar_eq, heStar_eq]
        have : muP * x ^ (-(4 : ℤ)) * uStar + lam * (hankelSq ℓ x * uStar) =
            (lam * hankelSq ℓ x + muP * x ^ (-(4 : ℤ))) * uStar := by ring
        rw [sub_sub, this, hq_mul]; ring
      rw [hLHS, hRHS]
      refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
      by_cases hq1 : q ≤ 1
      · have : uStar = 1 - q := max_eq_right (by linarith)
        rw [this]
        nlinarith [sq_nonneg (u - (1 - q))]
      · push Not at hq1
        have : uStar = 0 := max_eq_left (by linarith)
        rw [this]
        nlinarith [sq_nonneg u]
    have hint_le := integral_mono_ae hL_e hL_star hpt_le
    rw [integral_sub hint_e (he.2.2.1.const_mul lam), integral_const_mul,
        integral_sub hdiff_int (hh_int.const_mul lam), integral_const_mul, hh_eq, hdiff_eval] at hint_le
    have hlam_e : 0 ≤ lam * (B - ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) :=
      mul_nonneg hlam_nn (sub_nonneg.mpr he.2.2.2)
    linarith
  · -- `val(eStar) ≤ channelOptPenalized`
    rw [← hdiff_eval]
    unfold channelOptPenalized channelOptPenalizedWeight
    exact le_csSup (channelOptPenalized_bddAbove hξ hmu) ⟨eStar, hfeas, hdiff_int, rfl⟩

/-- Continuity of the per-channel optimal Purcell integral `μ ↦ p_α(μ)` on `[0, ∞)`. -/
lemma purcellInt_opt_continuousWithinAt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {B ξ muP : ℝ}
    (hB : 0 < B) (hξ : 0 < ξ) (hmu : 0 ≤ muP) :
    ContinuousWithinAt
      (fun μ : ℝ => ∫ x in Ioi (0 : ℝ),
        (1 - Real.sqrt (1 - optEmissivityUnif ℓ (planckWeight ξ) (lamStar ℓ B ξ μ) μ x)) / x ^ 4)
      (Ici (0 : ℝ)) muP := by
  have hlam_cont := lamStar_continuousWithinAt hℓ hB hξ hmu
  have ⟨hlam₀_nn, hlam₀_sum, _, _⟩ := lamStar_spec hℓ hB hξ hmu
  set c := (lamStar ℓ B ξ muP + muP) / 2
  have hc : 0 < c := by positivity
  set a := supportLeft ξ c
  set b := supportRight ξ c
  have ha : 0 < a := supportLeft_pos hξ hc
  have hIcc_sub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
  let bound : ℝ → ℝ := (Icc a b).indicator (fun x => (1 : ℝ) / x ^ 4)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet]
    have hcont : ContinuousOn (fun x : ℝ => (1 : ℝ) / x ^ 4) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 4) fun x hx => (pow_pos (hIcc_sub hx) 4).ne'
    exact hcont.integrableOn_Icc.mono_set Set.inter_subset_left
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun μ => ?_
    exact (Measurable.div
      (measurable_const.sub (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub (measurable_optEmissivityUnif ℓ ξ (lamStar ℓ B ξ μ) μ))))
      (measurable_id.pow_const 4)).aestronglyMeasurable
  · have hsum_cont : ContinuousWithinAt (fun μ => lamStar ℓ B ξ μ + μ) (Ici (0 : ℝ)) muP :=
      hlam_cont.add continuousWithinAt_id
    have hev_sum : ∀ᶠ μ in 𝓝[Ici (0 : ℝ)] muP, c ≤ lamStar ℓ B ξ μ + μ :=
      hsum_cont.eventually (Ici_mem_nhds (by dsimp only [c]; linarith))
    filter_upwards [hev_sum, self_mem_nhdsWithin] with μ hsum_ge hμ
    have ⟨hlam_nn, _, _, _⟩ := lamStar_spec hℓ hB hξ hμ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [one_sub_sqrt_optEmissivityUnif hℓ hξ hlam_nn hμ hx]
    have hnn : 0 ≤ max 0 (1 - unifRatio ℓ ξ (lamStar ℓ B ξ μ) μ x) / x ^ 4 :=
      div_nonneg (le_max_left _ _) (by positivity)
    rw [Real.norm_of_nonneg hnn]
    by_cases hmem : x ∈ Icc a b
    · simp only [bound, Set.indicator_of_mem hmem]
      have hq0 : 0 ≤ unifRatio ℓ ξ (lamStar ℓ B ξ μ) μ x := div_nonneg
        (add_nonneg (mul_nonneg hlam_nn (hankelSq_pos hℓ hx).le) (mul_nonneg hμ (zpow_nonneg hx.le _)))
        (by linarith [planckWeight_pos hξ hx])
      exact div_le_div_of_nonneg_right (max_le zero_le_one (by linarith)) (by positivity)
    · simp only [bound, Set.indicator_of_notMem hmem]
      have hout : x < a ∨ b < x := by simp only [mem_Icc, not_and_or, not_le] at hmem; exact hmem
      rw [one_sub_sqrt_optEmissivityUnif_zero_outside hℓ hξ hc hlam_nn hμ hsum_ge hx hout, zero_div]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hcongr : ∀ᶠ μ in 𝓝[Ici (0 : ℝ)] muP,
        (1 - Real.sqrt (1 - optEmissivityUnif ℓ (planckWeight ξ) (lamStar ℓ B ξ μ) μ x)) / x ^ 4 =
          max 0 (1 - unifRatio ℓ ξ (lamStar ℓ B ξ μ) μ x) / x ^ 4 := by
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      have ⟨hlam_nn, _, _, _⟩ := lamStar_spec hℓ hB hξ hμ
      rw [one_sub_sqrt_optEmissivityUnif hℓ hξ hlam_nn hμ hx]
    rw [one_sub_sqrt_optEmissivityUnif hℓ hξ hlam₀_nn hmu hx]
    refine Filter.Tendsto.congr' (hcongr.mono fun _ h => h.symm) ?_
    have hq_cont : ContinuousWithinAt (fun μ => unifRatio ℓ ξ (lamStar ℓ B ξ μ) μ x) (Ici (0 : ℝ)) muP := by
      unfold unifRatio
      exact ((hlam_cont.mul continuousWithinAt_const).add
        (continuousWithinAt_id.mul continuousWithinAt_const)).div_const _
    exact (continuousWithinAt_const.max (continuousWithinAt_const.sub hq_cont)).div_const _

/-- Elementary Tannery / dominated convergence theorem for nonnegative real `tsum`s. -/
lemma tendsto_tsum_of_dominated_nonneg {ι α : Type*} [DecidableEq ι]
    {l : Filter α} {F : α → ι → ℝ} {f bound : ι → ℝ}
    (hbound_sum : Summable bound)
    (hlim : ∀ i, Tendsto (fun a => F a i) l (𝓝 (f i)))
    (hF_nn : ∀ᶠ a in l, ∀ i, 0 ≤ F a i)
    (hF_le : ∀ᶠ a in l, ∀ i, F a i ≤ bound i)
    (hf_nn : ∀ i, 0 ≤ f i) (hf_le : ∀ i, f i ≤ bound i) :
    Tendsto (fun a => ∑' i : ι, F a i) l (𝓝 (∑' i : ι, f i)) := by
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn hf_le hbound_sum
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hbound_sum.hasSum (ε / 4) (by positivity)
  have htail_bound : (∑' i : ι, bound i) - ∑ i ∈ s, bound i < ε / 4 := by
    have h1 := hs s le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  have hfin_lim : Tendsto (fun a => ∑ i ∈ s, F a i) l (𝓝 (∑ i ∈ s, f i)) := by
    clear hs htail_bound
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert x t hxt ih =>
      simp only [Finset.sum_insert hxt]
      exact (hlim x).add ih
  have hfin_ev : ∀ᶠ a in l, dist (∑ i ∈ s, F a i) (∑ i ∈ s, f i) < ε / 2 :=
    (Metric.tendsto_nhds.mp hfin_lim) (ε / 2) (by positivity)
  filter_upwards [hF_nn, hF_le, hfin_ev] with a hnn hle hfin
  have hFa_sum : Summable (F a) := Summable.of_nonneg_of_le hnn hle hbound_sum
  have htail_Fa : 0 ≤ (∑' i, F a i) - ∑ i ∈ s, F a i ∧
      (∑' i, F a i) - ∑ i ∈ s, F a i ≤ (∑' i, bound i) - ∑ i ∈ s, bound i := by
    have h1 : (∑ i ∈ s, F a i) + ∑' i : {i // i ∉ s}, F a i = ∑' i, F a i :=
      hFa_sum.sum_add_tsum_compl (s := s)
    have h2 : (∑ i ∈ s, bound i) + ∑' i : {i // i ∉ s}, bound i = ∑' i, bound i :=
      hbound_sum.sum_add_tsum_compl (s := s)
    have hsub1 : (∑' i, F a i) - ∑ i ∈ s, F a i = ∑' i : {i // i ∉ s}, F a i := by linarith
    have hsub2 : (∑' i, bound i) - ∑ i ∈ s, bound i = ∑' i : {i // i ∉ s}, bound i := by linarith
    rw [hsub1, hsub2]
    refine ⟨tsum_nonneg fun i => hnn i.1, ?_⟩
    exact (hFa_sum.subtype _).tsum_le_tsum (fun i => hle i.1) (hbound_sum.subtype _)
  have htail_f : 0 ≤ (∑' i, f i) - ∑ i ∈ s, f i ∧
      (∑' i, f i) - ∑ i ∈ s, f i ≤ (∑' i, bound i) - ∑ i ∈ s, bound i := by
    have h1 : (∑ i ∈ s, f i) + ∑' i : {i // i ∉ s}, f i = ∑' i, f i :=
      hf_sum.sum_add_tsum_compl (s := s)
    have h2 : (∑ i ∈ s, bound i) + ∑' i : {i // i ∉ s}, bound i = ∑' i, bound i :=
      hbound_sum.sum_add_tsum_compl (s := s)
    have hsub1 : (∑' i, f i) - ∑ i ∈ s, f i = ∑' i : {i // i ∉ s}, f i := by linarith
    have hsub2 : (∑' i, bound i) - ∑ i ∈ s, bound i = ∑' i : {i // i ∉ s}, bound i := by linarith
    rw [hsub1, hsub2]
    refine ⟨tsum_nonneg fun i => hf_nn i.1, ?_⟩
    exact (hf_sum.subtype _).tsum_le_tsum (fun i => hf_le i.1) (hbound_sum.subtype _)
  rw [Real.dist_eq, abs_lt] at hfin ⊢
  constructor <;> linarith [htail_Fa.1, htail_Fa.2, htail_f.1, htail_f.2, htail_bound]

/-- **Theorem 4(ii-a), Part 1**: Strong convex duality, dual attainment at `muP ≥ 0`,
per-channel multipliers `lam ℓ p ≥ 0`, feasibility, continuity, compact support,
complementary slackness, and primal attainment by `optEmissivityUnif` (unconditional!). -/
theorem thm4_part_ii_strong_duality_and_attainment :
    ∀ (B : ℕ → Polarization → ℝ), (B = budgetGen ∨ B = budgetNonMag) →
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
              optEmissivityUnif α.ell (planckWeight ξ) (lam α.ell α.pol) muP x := by
  intro B hB ξ Pi_val hξ hPi
  obtain ⟨hraw_eq, muP, hmu, hdual_att⟩ :=
    exists_dual_minimizer_and_strong_duality B hB hξ hPi
  refine ⟨by unfold PsiUnifPrimal PsiUnifDual; rw [hraw_eq], ?_⟩
  let lam : ℕ → Polarization → ℝ := fun ℓ p => lamStar ℓ (B ℓ p) ξ muP
  have hlam_nn_all : ∀ ℓ p, 0 ≤ lam ℓ p := by
    intro ℓ p
    dsimp only [lam]
    by_cases hℓ : 1 ≤ ℓ
    · exact (lamStar_spec hℓ (budget_pos B hB ℓ hℓ p) hξ hmu).1
    · unfold lamStar
      rw [dite_eq_right_iff.mpr (fun h => absurd h.1 hℓ)]
  -- Family parameterized by `μ ≥ 0`
  let eOf : ℝ → MultipoleChannel → ℝ → ℝ :=
    fun μ α => optEmissivityUnif α.ell (planckWeight ξ) (lamStar α.ell (B α.ell α.pol) ξ μ) μ
  let pCh : ℝ → MultipoleChannel → ℝ :=
    fun μ α => ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - eOf μ α x)) / x ^ 4
  let wCh : ℝ → MultipoleChannel → ℝ :=
    fun μ α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * eOf μ α x
  let POf : ℝ → ℝ := fun μ => ∑' α : MultipoleChannel, pCh μ α
  let WOf : ℝ → ℝ := fun μ => ∑' α : MultipoleChannel, wCh μ α
  let g : ℝ → ℝ := fun μ =>
    ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (channelOptPenalized (n + 1) ξ μ (B (n + 1) .TM) +
       channelOptPenalized (n + 1) ξ μ (B (n + 1) .TE))
  have heOf_feas : ∀ μ : ℝ, 0 ≤ μ → ∀ α : MultipoleChannel,
      IsFeasibleSpectrum α.ell (B α.ell α.pol) (eOf μ α) := fun μ hμ α =>
    (optEmissivityUnif_attains_penalized α.ell_pos (budget_pos B hB α.ell α.ell_pos α.pol) hξ hμ).1
  have hpCh_nn : ∀ μ : ℝ, 0 ≤ μ → ∀ α : MultipoleChannel, 0 ≤ pCh μ α := fun μ hμ α =>
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, (heOf_feas μ hμ α).2.1] with x hx hbd
      exact div_nonneg (one_sub_sqrt_nonneg hbd.1) (by positivity))
  have hpCh_le : ∀ μ : ℝ, 0 ≤ μ → ∀ α : MultipoleChannel, pCh μ α ≤ purcellMajorant α := by
    intro μ hμ α
    have h1 := purcell_integral_le_of_feasible α.ell_pos (heOf_feas μ hμ α)
    have hBpi := budget_le_pi B hB α.ell α.ell_pos α.pol
    refine h1.trans ?_
    unfold purcellMajorant
    exact add_le_add (mul_le_mul_of_nonneg_right hBpi (by positivity)) le_rfl
  have hpCh_sum : ∀ μ : ℝ, 0 ≤ μ → Summable (pCh μ) := fun μ hμ =>
    Summable.of_nonneg_of_le (hpCh_nn μ hμ) (hpCh_le μ hμ) summable_purcellMajorant
  have hwCh_sum : ∀ μ : ℝ, 0 ≤ μ → Summable (wCh μ) := by
    intro μ hμ
    refine (summable_multipole_of_nonneg_le
      (f := wCh μ) (g := fun ℓ pol => channelOpt ℓ ξ (B ℓ pol))
      (fun α => integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, (heOf_feas μ hμ α).2.1] with x hx hbd
        exact mul_nonneg (planckWeight_nonneg hξ hx) hbd.1))
      (fun α => by
        unfold channelOpt channelOptWeight
        exact le_csSup (channelOpt_bddAbove hξ)
          ⟨eOf μ α, heOf_feas μ hμ α,
            integrableOn_planckWeight_mul hξ (heOf_feas μ hμ α).1 (heOf_feas μ hμ α).2.1, rfl⟩)
      (summable_channelOpt B hB hξ)).1
  have hg_eq : ∀ μ : ℝ, 0 ≤ μ → g μ = WOf μ - μ * POf μ := by
    intro μ hμ
    have ⟨hpen_sum, hpen_eq⟩ := summable_multipole_of_deg_pol
      (g := fun ℓ pol => channelOptPenalized ℓ ξ μ (B ℓ pol))
      (fun ℓ pol hℓ => channelOptPenalized_nonneg hξ hμ (budget_pos B hB ℓ hℓ pol).le)
      (summable_channelOptPenalized B hB hξ hμ)
    have hch_eq : (fun α : MultipoleChannel => channelOptPenalized α.ell ξ μ (B α.ell α.pol)) =
        fun α => wCh μ α - μ * pCh μ α := by
      ext α
      exact (optEmissivityUnif_attains_penalized α.ell_pos
        (budget_pos B hB α.ell α.ell_pos α.pol) hξ hμ).2.2
    dsimp only [g, WOf, POf]
    rw [← hpen_eq, hch_eq, (hwCh_sum μ hμ).tsum_sub ((hpCh_sum μ hμ).mul_left μ), tsum_mul_left]
  have hg_ge : ∀ μ₁ μ₂ : ℝ, 0 ≤ μ₁ → 0 ≤ μ₂ → WOf μ₂ - μ₁ * POf μ₂ ≤ g μ₁ := by
    intro μ₁ μ₂ hμ₁ hμ₂
    have ⟨hpen_sum, hpen_eq⟩ := summable_multipole_of_deg_pol
      (g := fun ℓ pol => channelOptPenalized ℓ ξ μ₁ (B ℓ pol))
      (fun ℓ pol hℓ => channelOptPenalized_nonneg hξ hμ₁ (budget_pos B hB ℓ hℓ pol).le)
      (summable_channelOptPenalized B hB hξ hμ₁)
    dsimp only [g, WOf, POf]
    rw [← hpen_eq, ← tsum_mul_left, ← (hwCh_sum μ₂ hμ₂).tsum_sub ((hpCh_sum μ₂ hμ₂).mul_left μ₁)]
    refine ((hwCh_sum μ₂ hμ₂).sub ((hpCh_sum μ₂ hμ₂).mul_left μ₁)).tsum_le_tsum (fun α => ?_) hpen_sum
    have hfeas := heOf_feas μ₂ hμ₂ α
    have hw_i := integrableOn_planckWeight_mul hξ hfeas.1 hfeas.2.1
    have hp_i := integrableOn_purcell_of_feasible α.ell_pos hfeas
    have hpen_eq' : ∀ x : ℝ, 0 < x →
        μ₁ * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eOf μ₂ α x)) =
          μ₁ * ((1 - Real.sqrt (1 - eOf μ₂ α x)) / x ^ 4) := by
      intro x hx; rw [zpow_neg]; field_simp
    have hpen_i : IntegrableOn (fun x : ℝ =>
        μ₁ * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eOf μ₂ α x))) (Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun (hp_i.const_mul μ₁)
        (fun x hx => (hpen_eq' x hx).symm) measurableSet_Ioi
    have hval_eq : (∫ x in Ioi (0 : ℝ), (planckWeight ξ x * eOf μ₂ α x -
          μ₁ * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - eOf μ₂ α x)))) =
        wCh μ₂ α - μ₁ * pCh μ₂ α := by
      rw [integral_sub hw_i hpen_i, ← integral_const_mul]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi hpen_eq'
    rw [← hval_eq]
    unfold channelOptPenalized channelOptPenalizedWeight
    exact le_csSup (channelOptPenalized_bddAbove hξ hμ₁) ⟨eOf μ₂ α, hfeas, hw_i.sub hpen_i, rfl⟩
  -- Continuity of `POf` at `muP` within `[0, ∞)` via dominated convergence for `tsum`
  have hPOf_cont : ContinuousWithinAt POf (Ici (0 : ℝ)) muP := by
    refine tendsto_tsum_of_dominated_nonneg summable_purcellMajorant (fun α => ?_) ?_ ?_
      (hpCh_nn muP hmu) (hpCh_le muP hmu)
    · exact (purcellInt_opt_continuousWithinAt α.ell_pos
        (budget_pos B hB α.ell α.ell_pos α.pol) hξ hmu).tendsto
    · filter_upwards [self_mem_nhdsWithin] with μ hμ α
      exact hpCh_nn μ hμ α
    · filter_upwards [self_mem_nhdsWithin] with μ hμ α
      exact hpCh_le μ hμ α
  -- Minimality of `unifDualObj` at `muP`: `muP * (Pi_val/2) + g muP ≤ μ * (Pi_val/2) + g μ`
  have hmin : ∀ μ : ℝ, 0 ≤ μ → muP * Pi_val / 2 + g muP ≤ μ * Pi_val / 2 + g μ := by
    intro μ hμ
    have h1 : unifDualRaw (planckWeight ξ) B Pi_val ≤ unifDualObj (planckWeight ξ) B Pi_val μ :=
      csInf_le (unifDualSet_bddBelow B hB hξ hPi.le) ⟨μ, hμ, rfl⟩
    rw [hdual_att] at h1
    exact h1
  -- Right limit `μ ↓ muP`: `POf muP ≤ Pi_val / 2`
  have hP_le : POf muP ≤ Pi_val / 2 := by
    have hgt : ∀ μ : ℝ, muP < μ → POf μ ≤ Pi_val / 2 := by
      intro μ hlt
      have hμ : 0 ≤ μ := le_trans hmu hlt.le
      have h1 := hmin μ hμ
      have h2 := hg_ge muP μ hmu hμ
      have h3 := hg_eq μ hμ
      have hdiff : (μ - muP) * POf μ ≤ (μ - muP) * (Pi_val / 2) := by linarith
      exact le_of_mul_le_mul_left hdiff (sub_pos.mpr hlt)
    have ht : Tendsto POf (𝓝[>] muP) (𝓝 (POf muP)) :=
      hPOf_cont.tendsto.mono_left (nhdsWithin_mono muP fun μ hμ => le_trans hmu hμ.le)
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    exact hgt μ hμ
  -- Complementary slackness: `muP * (Pi_val / 2 - POf muP) = 0`
  have hmu_comp : muP * (Pi_val / 2 - POf muP) = 0 := by
    rcases eq_or_lt_of_le hmu with rfl | hmu_pos
    · simp
    · have hge : ∀ μ : ℝ, 0 ≤ μ → μ < muP → Pi_val / 2 ≤ POf μ := by
        intro μ hμ hlt
        have h1 := hmin μ hμ
        have h2 := hg_ge muP μ hmu hμ
        have h3 := hg_eq μ hμ
        have hdiff : (muP - μ) * (Pi_val / 2) ≤ (muP - μ) * POf μ := by linarith
        exact le_of_mul_le_mul_left hdiff (sub_pos.mpr hlt)
      have hnhds : Ico 0 muP ∈ 𝓝[<] muP :=
        Ico_mem_nhdsLT hmu_pos
      have ht : Tendsto POf (𝓝[<] muP) (𝓝 (POf muP)) := by
        have hsub : 𝓝[<] muP ≤ 𝓝[Ici (0 : ℝ)] muP :=
          le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Filter.mem_of_superset hnhds fun μ hμ => hμ.1))
        exact hPOf_cont.tendsto.mono_left hsub
      have hP_ge : Pi_val / 2 ≤ POf muP := by
        refine ge_of_tendsto ht ?_
        filter_upwards [hnhds] with μ hμ
        exact hge μ hμ.1 hμ.2
      have hP_eq : POf muP = Pi_val / 2 := le_antisymm hP_le hP_ge
      rw [hP_eq, sub_self, mul_zero]
  -- Assemble all conjuncts!
  refine ⟨muP, lam, hmu, hlam_nn_all, hdual_att, ?_, ?_, hmu_comp, ?_⟩
  · intro α
    have hBα := budget_pos B hB α.ell α.ell_pos α.pol
    have ⟨hlam_nn, hlam_sum, _, hcomp_α⟩ := lamStar_spec α.ell_pos hBα hξ hmu
    have hfeas_α := heOf_feas muP hmu α
    refine ⟨hfeas_α, continuousOn_optEmissivityUnif α.ell hξ (lam α.ell α.pol) muP, ?_, ?_⟩
    · refine ⟨supportLeft ξ (lam α.ell α.pol + muP), supportRight ξ (lam α.ell α.pol + muP),
        supportLeft_pos hξ hlam_sum, supportLeft_lt_supportRight, fun x hx hout => ?_⟩
      exact optEmissivityUnif_zero_outside α.ell_pos hξ hlam_sum hlam_nn hmu le_rfl hx hout
    · have hh_eq : (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
          (1 - Real.sqrt (1 - optEmissivityUnif α.ell (planckWeight ξ) (lam α.ell α.pol) muP x))) =
          constraintInt α.ell ξ muP (lam α.ell α.pol) :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          rw [one_sub_sqrt_optEmissivityUnif α.ell_pos hξ hlam_nn hmu hx]
      rw [hh_eq]
      exact hcomp_α
  · exact ⟨fun α => ⟨(heOf_feas muP hmu α).1, (heOf_feas muP hmu α).2.1⟩,
      fun α => integrableOn_purcell_of_feasible α.ell_pos (heOf_feas muP hmu α),
      hpCh_sum muP hmu, hP_le⟩
  · have h1 := hg_eq muP hmu
    have h2 : unifDualObj (planckWeight ξ) B Pi_val muP = muP * Pi_val / 2 + g muP := rfl
    rw [hraw_eq, hdual_att, h2, h1]
    dsimp only [WOf, POf, wCh, pCh, eOf, lam] at hmu_comp ⊢
    linarith

/-- Alias matching v1 name: strong convex duality `PsiUnifPrimal B ξ Pi_val = PsiUnifDual B ξ Pi_val`. -/
theorem thm4_part_ii_strong_duality :
    ∀ (B : ℕ → Polarization → ℝ), (B = budgetGen ∨ B = budgetNonMag) →
      ∀ (ξ Pi_val : ℝ), 0 < ξ → 0 < Pi_val →
        PsiUnifPrimal B ξ Pi_val = PsiUnifDual B ξ Pi_val :=
  fun B hB ξ Pi_val hξ hPi =>
    (thm4_part_ii_strong_duality_and_attainment B hB ξ Pi_val hξ hPi).1

/-! ### 6. Physical Power Change-of-Variables, Tonelli Bound, Ceiling, Vanishing, and `T^5` Law -/

lemma radiatedPower_eq_planck {R hbar kB c T : ℝ}
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT : 0 < T)
    (e : MultipoleChannel → ℝ → ℝ) :
    radiatedPower R hbar kB c T e =
      (hbar * c ^ 2 / (2 * Real.pi * R ^ 2)) *
        ∫ x in Ioi (0 : ℝ), planckWeight (thermalSize R kB T hbar c) x *
          (∑' α : MultipoleChannel, e α x) := by
  set ξ : ℝ := thermalSize R kB T hbar c
  have hξ : 0 < ξ := by unfold ξ thermalSize; positivity
  set g : ℝ → ℝ := fun x =>
    (1 / (2 * Real.pi)) * modalEnergy hbar kB T ((c / R) * x) *
      (∑' α : MultipoleChannel, e α x)
  have h1 : radiatedPower R hbar kB c T e = ∫ ω in Ioi (0 : ℝ), g ((R / c) * ω) := by
    unfold radiatedPower
    refine setIntegral_congr_fun measurableSet_Ioi fun ω _ => ?_
    dsimp only [g]
    have hω1 : (c / R) * ((R / c) * ω) = ω := by field_simp
    have hω2 : (R / c) * ω = ω * R / c := by ring
    rw [hω1, hω2]
  rw [h1, integral_comp_mul_left_Ioi g 0 (div_pos hR hc)]
  simp only [mul_zero, smul_eq_mul, inv_div]
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  dsimp only [g]
  unfold modalEnergy planckWeight
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hT))]
  have harg : hbar * (c / R * x) / (kB * T) = x / ξ := by
    unfold ξ thermalSize; field_simp
  rw [harg]
  field_simp

lemma tsum_nonneg_eq_toReal_ennreal {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑' i : ι, f i) = (∑' i : ι, ENNReal.ofReal (f i)).toReal := by
  by_cases hsum : Summable f
  · rw [← ENNReal.ofReal_tsum_of_nonneg hf hsum, ENNReal.toReal_ofReal (tsum_nonneg hf)]
  · rw [tsum_eq_zero_of_not_summable hsum]
    have htop : (∑' i : ι, ENNReal.ofReal (f i)) = ⊤ := by
      by_contra hne
      have : Summable (fun i => (ENNReal.ofReal (f i)).toReal) := ENNReal.summable_toReal hne
      have heq : (fun i => (ENNReal.ofReal (f i)).toReal) = f := by
        ext i; exact ENNReal.toReal_ofReal (hf i)
      rw [heq] at this
      exact hsum this
    rw [htop, ENNReal.toReal_top]

/-- Tonelli bound swapping `∫` and `∑'_α` for a measurable family `e` with `0 ≤ e α ≤ 1` a.e. -/
lemma integral_planckWeight_tsum_le {ξ : ℝ} (hξ : 0 < ξ) (e : MultipoleChannel → ℝ → ℝ)
    (he_meas : ∀ α : MultipoleChannel, Measurable (e α) ∧
      ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ e α x ∧ e α x ≤ 1)
    (hw_sum : Summable (fun α : MultipoleChannel =>
      ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x)) :
    (∫ x in Ioi (0 : ℝ), planckWeight ξ x * (∑' α : MultipoleChannel, e α x)) ≤
      ∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x := by
  have hall_bd : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ α : MultipoleChannel, 0 ≤ e α x ∧ e α x ≤ 1 :=
    ae_all_iff.mpr fun α => (he_meas α).2
  have hch_int : ∀ α : MultipoleChannel,
      IntegrableOn (fun x : ℝ => planckWeight ξ x * e α x) (Ioi (0 : ℝ)) :=
    fun α => integrableOn_planckWeight_mul hξ (he_meas α).1 (he_meas α).2
  have hmeas_sum : AEStronglyMeasurable
      (fun x : ℝ => planckWeight ξ x * (∑' α : MultipoleChannel, e α x))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hmeas_tsum : AEStronglyMeasurable (fun x : ℝ => ∑' α : MultipoleChannel, e α x)
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hm_enn : Measurable (fun x : ℝ => ∑' α : MultipoleChannel, ENNReal.ofReal (e α x)) := by
        have heq : (fun x : ℝ => ∑' α : MultipoleChannel, ENNReal.ofReal (e α x)) =
            fun x => ⨆ s : Finset MultipoleChannel, ∑ α ∈ s, ENNReal.ofReal (e α x) := by
          ext x; exact tsum_eq_iSup_sum
        rw [heq]
        refine Measurable.iSup fun s => ?_
        exact Finset.measurable_sum s fun α _ => ENNReal.measurable_ofReal.comp (he_meas α).1
      refine hm_enn.ennreal_toReal.aestronglyMeasurable.congr ?_
      filter_upwards [hall_bd] with x hbd
      exact (tsum_nonneg_eq_toReal_ennreal fun α => (hbd α).1).symm
    exact ((planckWeight_continuousOn hξ).aestronglyMeasurable measurableSet_Ioi).mul hmeas_tsum
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ => planckWeight ξ x * (∑' α : MultipoleChannel, e α x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hall_bd] with x hx hbd
    exact mul_nonneg (planckWeight_nonneg hξ hx) (tsum_nonneg fun α => (hbd α).1)
  have hlint_le : (∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (planckWeight ξ x * (∑' α : MultipoleChannel, e α x))) ≤
      ENNReal.ofReal (∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) := by
    have hpt_enn : (fun x : ℝ => ENNReal.ofReal (planckWeight ξ x * (∑' α : MultipoleChannel, e α x)))
        ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun x : ℝ => ∑' α : MultipoleChannel, ENNReal.ofReal (planckWeight ξ x * e α x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hall_bd] with x hx hbd
      by_cases hs : Summable (fun α : MultipoleChannel => e α x)
      · rw [← tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
          (fun α => mul_nonneg (planckWeight_nonneg hξ hx) (hbd α).1)
          (hs.mul_left _)]
      · rw [tsum_eq_zero_of_not_summable hs, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
    calc (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (planckWeight ξ x * (∑' α, e α x)))
        ≤ ∫⁻ x in Ioi (0 : ℝ), ∑' α, ENNReal.ofReal (planckWeight ξ x * e α x) :=
          lintegral_mono_ae hpt_enn
      _ = ∑' α, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (planckWeight ξ x * e α x) :=
          lintegral_tsum fun α =>
            ENNReal.measurable_ofReal.comp_aemeasurable (hch_int α).aestronglyMeasurable.aemeasurable
      _ = ∑' α, ENNReal.ofReal (∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) := by
          congr 1; ext α
          refine (ofReal_integral_eq_lintegral_ofReal (hch_int α) ?_).symm
          filter_upwards [ae_restrict_mem measurableSet_Ioi, (he_meas α).2] with x hx hbd
          exact mul_nonneg (planckWeight_nonneg hξ hx) hbd.1
      _ = ENNReal.ofReal (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun α => integral_nonneg_of_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi, (he_meas α).2] with x hx hbd
            exact mul_nonneg (planckWeight_nonneg hξ hx) hbd.1)) hw_sum).symm
  rw [integral_eq_lintegral_of_nonneg_ae hnn_ae hmeas_sum]
  have hnn_sum : 0 ≤ ∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x :=
    tsum_nonneg fun α => integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, (he_meas α).2] with x hx hbd
      exact mul_nonneg (planckWeight_nonneg hξ hx) hbd.1)
  calc (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (planckWeight ξ x * (∑' α, e α x))).toReal
      ≤ (ENNReal.ofReal (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = ∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x := ENNReal.toReal_ofReal hnn_sum

/-- **Theorem 4(ii-a), Part 2**: Unified physical power ceiling
`radiatedPower ≤ 4π R^2 σ T^4 PsiUnifDual B (thermalSize R kB T hbar c) Pi_val` (unconditional!). -/
theorem thm4_part_ii_power_ceiling :
    ∀ (B : ℕ → Polarization → ℝ), (B = budgetGen ∨ B = budgetNonMag) →
      ∀ (R hbar kB c T Pi_val : ℝ) (e : MultipoleChannel → ℝ → ℝ),
        0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T → 0 < Pi_val →
        (∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) →
        HasPurcellBudget (Pi_val / 2) e →
        radiatedPower R hbar kB c T e ≤
          4 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 4 *
            PsiUnifDual B (thermalSize R kB T hbar c) Pi_val := by
  intro B hB R hbar kB c T Pi_val e hR hhbar hkB hc hT hPi he_feas hP
  set ξ : ℝ := thermalSize R kB T hbar c
  have hξ : 0 < ξ := by unfold ξ thermalSize; positivity
  rw [radiatedPower_eq_planck hR hhbar hkB hc hT e]
  have hw_int : ∀ α : MultipoleChannel,
      IntegrableOn (fun x : ℝ => planckWeight ξ x * e α x) (Ioi (0 : ℝ)) :=
    fun α => integrableOn_planckWeight_mul hξ (he_feas α).1 (he_feas α).2.1
  have hw_sum : Summable (fun α : MultipoleChannel =>
      ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) := by
    refine (summable_multipole_of_nonneg_le
      (f := fun α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x)
      (g := fun ℓ pol => channelOpt ℓ ξ (B ℓ pol))
      (fun α => integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, (he_feas α).2.1] with x hx hbd
        exact mul_nonneg (planckWeight_nonneg hξ hx) hbd.1))
      (fun α => by
        unfold channelOpt channelOptWeight
        exact le_csSup (channelOpt_bddAbove hξ) ⟨e α, he_feas α, hw_int α, rfl⟩)
      (summable_channelOpt B hB hξ)).1
  have hton := integral_planckWeight_tsum_le hξ e hP.1 hw_sum
  have hprimal : (∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) ≤
      unifPrimalRaw (planckWeight ξ) B Pi_val := by
    unfold unifPrimalRaw
    exact le_csSup (unifPrimalSet_bddAbove B hB hξ) ⟨e, he_feas, hP, hw_int, hw_sum, rfl⟩
  have hdual := unifPrimalRaw_le_unifDualRaw B hB hξ hPi.le
  have hpref : 4 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 4 *
      (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) = hbar * c ^ 2 / (2 * Real.pi * R ^ 2) := by
    unfold stefanBoltzmannConst ξ thermalSize
    field_simp
    ring
  unfold PsiUnifDual
  calc (hbar * c ^ 2 / (2 * Real.pi * R ^ 2)) *
        (∫ x in Ioi (0 : ℝ), planckWeight ξ x * (∑' α, e α x))
      ≤ (hbar * c ^ 2 / (2 * Real.pi * R ^ 2)) * unifDualRaw (planckWeight ξ) B Pi_val :=
        mul_le_mul_of_nonneg_left ((hton.trans hprimal).trans hdual) (by positivity)
    _ = 4 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 4 *
        ((15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * unifDualRaw (planckWeight ξ) B Pi_val) := by
        rw [← mul_assoc, hpref]

/-- **Theorem 4(ii-b)**: Vanishing at `Π = 0` (`e_α = 0` a.e. and `radiatedPower = 0`, unconditional!). -/
theorem thm4_part_ii_zero_pi :
    ∀ (R hbar kB c T : ℝ) (e : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T →
      HasPurcellBudget 0 e →
      (∀ α : MultipoleChannel, ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), e α x = 0) ∧
      radiatedPower R hbar kB c T e = 0 := by
  intro R hbar kB c T e hR _hhbar _hkB hc _hT hP
  have hterm_nn : ∀ α : MultipoleChannel,
      0 ≤ ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4 := fun α =>
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, (hP.1 α).2] with x hx hbd
      exact div_nonneg (one_sub_sqrt_nonneg hbd.1) (by positivity))
  have hterm_zero : ∀ α : MultipoleChannel,
      (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) = 0 := by
    intro α
    have hle : (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) ≤
        ∑' β : MultipoleChannel, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e β x)) / x ^ 4 :=
      hP.2.2.1.le_tsum α fun β _ => hterm_nn β
    linarith [hterm_nn α, hP.2.2.2]
  have hae_zero : ∀ α : MultipoleChannel,
      ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), e α x = 0 := by
    intro α
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun x : ℝ => (1 - Real.sqrt (1 - e α x)) / x ^ 4 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, (hP.1 α).2] with x hx hbd
      exact div_nonneg (one_sub_sqrt_nonneg hbd.1) (by positivity)
    have hq_ae : (fun x : ℝ => (1 - Real.sqrt (1 - e α x)) / x ^ 4) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn_ae (hP.2.1 α)).mp (hterm_zero α)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, (hP.1 α).2, hq_ae] with x hx hbd hq
    simp only [Pi.zero_apply] at hq
    have hx4 : (x ^ 4 : ℝ) ≠ 0 := (pow_pos hx 4).ne'
    have h1 : 1 - Real.sqrt (1 - e α x) = 0 := (div_eq_zero_iff.mp hq).resolve_right hx4
    have h2 : Real.sqrt (1 - e α x) = 1 := by linarith
    have h3 : 1 - e α x = 1 := by
      have := congrArg (fun y => y ^ 2) h2
      simpa [Real.sq_sqrt (sub_nonneg.mpr hbd.2)] using this
    linarith
  refine ⟨hae_zero, ?_⟩
  have hall : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ α : MultipoleChannel, e α x = 0 :=
    ae_all_iff.mpr hae_zero
  have hae_ω : ∀ᵐ ω : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ α : MultipoleChannel, e α (ω * R / c) = 0 := by
    have ha : (0 : ℝ) < R / c := div_pos hR hc
    have hnull : volume {x : ℝ | 0 < x ∧ ¬ ∀ α, e α x = 0} = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioi] at hall
      simpa [ae_iff, not_imp] using hall
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
    have hsub : {ω : ℝ | ¬ (ω ∈ Ioi (0 : ℝ) → ∀ α, e α (ω * R / c) = 0)} =
        (fun ω : ℝ => (R / c) * ω) ⁻¹' {x : ℝ | 0 < x ∧ ¬ ∀ α, e α x = 0} := by
      ext ω
      simp only [mem_Ioi, not_imp, mem_preimage, mem_ofPred_eq]
      have hmul_pos : 0 < (R / c) * ω ↔ 0 < ω := mul_pos_iff_of_pos_left ha
      have heq : (R / c) * ω = ω * R / c := by ring
      rw [hmul_pos, heq]
    rw [hsub]
    have hmeas_mul := Measure.addHaar_preimage_smul volume ha.ne' {x : ℝ | 0 < x ∧ ¬ ∀ α, e α x = 0}
    change volume ((fun ω : ℝ => (R / c) • ω) ⁻¹' {x : ℝ | 0 < x ∧ ¬ ∀ α, e α x = 0}) = 0
    rw [hmeas_mul, hnull, mul_zero]
  unfold radiatedPower
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_ω] with ω hω
  simp [hω]

/-- **Theorem 4(iii), Part 1**: Universal shape-dependent `T^5` broadband ceiling (unconditional!). -/
theorem thm4_part_iii_shape_t5 :
    ∀ (R hbar kB c T trAlphaSum : ℝ) (e : MultipoleChannel → ℝ → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T → 0 ≤ trAlphaSum →
      HasPurcellBudget (trAlphaSum / (6 * R ^ 3)) e →
      radiatedPower R hbar kB c T e ≤
        (M5Const / (6 * Real.pi)) * trAlphaSum * (kB * T) ^ 5 / (hbar ^ 4 * c ^ 3) := by
  intro R hbar kB c T trAlphaSum e hR hhbar hkB hc hT htr hP
  set ξ : ℝ := thermalSize R kB T hbar c
  have hξ : 0 < ξ := by unfold ξ thermalSize; positivity
  rw [radiatedPower_eq_planck hR hhbar hkB hc hT e]
  have hch_int : ∀ α : MultipoleChannel,
      IntegrableOn (fun x : ℝ => planckWeight ξ x * e α x) (Ioi (0 : ℝ)) :=
    fun α => integrableOn_planckWeight_mul hξ (hP.1 α).1 (hP.1 α).2
  have hch_le : ∀ α : MultipoleChannel,
      (∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) ≤
        2 * ξ ^ 5 * M5Const * (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) := by
    intro α
    rw [← integral_const_mul]
    refine integral_mono_ae (hch_int α) ((hP.2.1 α).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, (hP.1 α).2] with x hx hbd
    have hx0 : 0 < x := hx
    have hM5 := planckWeight_mul_x4_le_M5 hξ hx0
    have hx4 : (0 : ℝ) < x ^ 4 := by positivity
    calc planckWeight ξ x * e α x
        ≤ planckWeight ξ x * (2 * (1 - Real.sqrt (1 - e α x))) :=
          mul_le_mul_of_nonneg_left (le_two_mul_one_sub_sqrt hbd.1 hbd.2) (planckWeight_nonneg hξ hx0)
      _ = 2 * (planckWeight ξ x * x ^ 4) * ((1 - Real.sqrt (1 - e α x)) / x ^ 4) := by field_simp
      _ ≤ 2 * (ξ ^ 5 * M5Const) * ((1 - Real.sqrt (1 - e α x)) / x ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM5 zero_le_two)
            (div_nonneg (one_sub_sqrt_nonneg hbd.1) hx4.le)
      _ = 2 * ξ ^ 5 * M5Const * ((1 - Real.sqrt (1 - e α x)) / x ^ 4) := by ring
  have hw_sum : Summable (fun α : MultipoleChannel =>
      ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) :=
    Summable.of_nonneg_of_le (fun α => integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, (hP.1 α).2] with x hx hbd
      exact mul_nonneg (planckWeight_nonneg hξ hx) hbd.1)) hch_le (hP.2.2.1.mul_left _)
  have hint_le_tsum := integral_planckWeight_tsum_le hξ e hP.1 hw_sum
  have htsum_le : (∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) ≤
      2 * ξ ^ 5 * M5Const * (trAlphaSum / (6 * R ^ 3)) := by
    calc (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x)
        ≤ ∑' α, (2 * ξ ^ 5 * M5Const * ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) :=
          hw_sum.tsum_le_tsum hch_le (hP.2.2.1.mul_left _)
      _ = 2 * ξ ^ 5 * M5Const * (∑' α, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) :=
          tsum_mul_left
      _ ≤ 2 * ξ ^ 5 * M5Const * (trAlphaSum / (6 * R ^ 3)) :=
          mul_le_mul_of_nonneg_left hP.2.2.2 (mul_nonneg (by positivity) M5Const_pos.le)
  calc (hbar * c ^ 2 / (2 * Real.pi * R ^ 2)) *
        (∫ x in Ioi (0 : ℝ), planckWeight ξ x * (∑' α, e α x))
      ≤ (hbar * c ^ 2 / (2 * Real.pi * R ^ 2)) *
        (2 * ξ ^ 5 * M5Const * (trAlphaSum / (6 * R ^ 3))) :=
        mul_le_mul_of_nonneg_left (hint_le_tsum.trans htsum_le) (by positivity)
    _ = (M5Const / (6 * Real.pi)) * trAlphaSum * (kB * T) ^ 5 / (hbar ^ 4 * c ^ 3) := by
        unfold ξ thermalSize; field_simp

/-! ### 7. Theorem 4(iii), Part 2: `PsiUnifDual ≤ Psi`, Small-`ξ` Slopes, and Large-`ξ` Limit -/

lemma psiUnifDual_le_psiGen {ξ Pi_val : ℝ} (hξ : 0 < ξ) (hPi : 0 < Pi_val) :
    PsiUnifDual budgetGen ξ Pi_val ≤ PsiGen ξ := by
  unfold PsiUnifDual PsiGen
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold unifDualRaw
  refine csInf_le (unifDualSet_bddBelow budgetGen (Or.inl rfl) hξ hPi.le) ?_
  refine ⟨0, le_rfl, ?_⟩
  unfold unifDualObj
  simp only [zero_mul, zero_div, zero_add]
  congr 1; ext n
  simp only [channelOptPenalizedWeight, channelOpt, channelOptWeight, zero_mul, sub_zero]

lemma psiUnifDual_le_psiNonMag {ξ Pi_val : ℝ} (hξ : 0 < ξ) (hPi : 0 < Pi_val) :
    PsiUnifDual budgetNonMag ξ Pi_val ≤ PsiNonMag ξ := by
  unfold PsiUnifDual PsiNonMag
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold unifDualRaw
  refine csInf_le (unifDualSet_bddBelow budgetNonMag (Or.inr rfl) hξ hPi.le) ?_
  refine ⟨0, le_rfl, ?_⟩
  unfold unifDualObj
  simp only [zero_mul, zero_div, zero_add]
  congr 1; ext n
  simp only [channelOptPenalizedWeight, channelOpt, channelOptWeight, zero_mul, sub_zero]

lemma psiUnifPrimal_div_xi_le (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) {ξ Pi_val : ℝ} (hξ : 0 < ξ) (hPi : 0 < Pi_val) :
    PsiUnifPrimal B ξ Pi_val / ξ ≤ 15 * Pi_val * M5Const / (2 * Real.pi ^ 4) := by
  unfold PsiUnifPrimal
  have hval_le : unifPrimalRaw (planckWeight ξ) B Pi_val ≤ Pi_val * ξ ^ 5 * M5Const := by
    unfold unifPrimalRaw
    refine csSup_le ⟨0, unifPrimalSet_nonempty B hB hPi.le⟩ ?_
    rintro val ⟨e, he_feas, hP, hwint, hwsum, rfl⟩
    have hch : ∀ α : MultipoleChannel,
        (∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x) ≤
          2 * ξ ^ 5 * M5Const * (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) := by
      intro α
      rw [← integral_const_mul]
      refine integral_mono_ae (hwint α) ((hP.2.1 α).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, (he_feas α).2.1] with x hx hbd
      have hx0 : 0 < x := hx
      have hM5 := planckWeight_mul_x4_le_M5 hξ hx0
      have hx4 : (0 : ℝ) < x ^ 4 := by positivity
      calc planckWeight ξ x * e α x
          ≤ planckWeight ξ x * (2 * (1 - Real.sqrt (1 - e α x))) :=
            mul_le_mul_of_nonneg_left (le_two_mul_one_sub_sqrt hbd.1 hbd.2) (planckWeight_nonneg hξ hx0)
        _ = 2 * (planckWeight ξ x * x ^ 4) * ((1 - Real.sqrt (1 - e α x)) / x ^ 4) := by field_simp
        _ ≤ 2 * (ξ ^ 5 * M5Const) * ((1 - Real.sqrt (1 - e α x)) / x ^ 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM5 zero_le_two)
              (div_nonneg (one_sub_sqrt_nonneg hbd.1) hx4.le)
        _ = 2 * ξ ^ 5 * M5Const * ((1 - Real.sqrt (1 - e α x)) / x ^ 4) := by ring
    calc (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e α x)
        ≤ ∑' α, (2 * ξ ^ 5 * M5Const * ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) :=
          hwsum.tsum_le_tsum hch (hP.2.2.1.mul_left _)
      _ = 2 * ξ ^ 5 * M5Const * (∑' α, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) :=
          tsum_mul_left
      _ ≤ 2 * ξ ^ 5 * M5Const * (Pi_val / 2) :=
          mul_le_mul_of_nonneg_left hP.2.2.2 (mul_nonneg (by positivity) M5Const_pos.le)
      _ = Pi_val * ξ ^ 5 * M5Const := by ring
  calc (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * unifPrimalRaw (planckWeight ξ) B Pi_val / ξ
      ≤ (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (Pi_val * ξ ^ 5 * M5Const) / ξ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hval_le (by positivity)) hξ.le
    _ = 15 * Pi_val * M5Const / (2 * Real.pi ^ 4) := by field_simp

lemma integral_inv_x4_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in Icc a b, (1 : ℝ) / x ^ 4) = (a ^ (-(3 : ℤ)) - b ^ (-(3 : ℤ))) / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hcongr : ∀ x ∈ uIcc a b, (1 : ℝ) / x ^ 4 = x ^ (-(4 : ℤ)) := fun x _ => by
    simp [zpow_neg, one_div]
  rw [intervalIntegral.integral_congr hcongr]
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab.le]; intro hmem; linarith [hmem.1]
  rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num
  ring

lemma psiUnifDual_small_xi_tendsto (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) (Pi_val : ℝ) (hPi : 0 < Pi_val)
    (D : Finset MultipoleChannel) (hD_ne : D.Nonempty)
    (hD_ell : ∀ α ∈ D, α.ell = 1) (hD_B : ∀ α ∈ D, B 1 α.pol = Real.pi)
    (hD_share : (Pi_val / 2) / (D.card : ℝ) < Real.pi) :
    Tendsto (fun ξ : ℝ => PsiUnifDual B ξ Pi_val / ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (15 * Pi_val * M5Const / (2 * Real.pi ^ 4))) := by
  set L : ℝ := 15 * Pi_val * M5Const / (2 * Real.pi ^ 4)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u5, hu5_pos, hu5_eq⟩ := exists_attains_M5
  set f : ℝ → ℝ := fun t => t ^ 5 / (Real.exp t - 1)
  have hf_cont : ContinuousAt f u5 := by
    refine (continuous_pow 5).continuousAt.div
      ((Real.continuous_exp.continuousAt.sub continuousAt_const)) ?_
    exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu5_pos)).ne'
  set η : ℝ := min (M5Const / 2) (ε * Real.pi ^ 4 / (30 * Pi_val))
  have hη : 0 < η := lt_min (by linarith [M5Const_pos]) (by positivity)
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.continuousAt_iff.mp hf_cont η hη
  set δ : ℝ := min (u5 / 2) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  set ua : ℝ := u5 - δ
  set ub : ℝ := u5 + δ
  have hua : 0 < ua := by have : δ ≤ u5 / 2 := min_le_left _ _; linarith
  have huab : ua < ub := by linarith
  have hf_ge : ∀ t ∈ Icc ua ub, M5Const - η ≤ f t := by
    intro t ht
    have hdist : dist t u5 < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : δ ≤ δ₀ / 2 := min_le_right _ _
      constructor <;> linarith [ht.1, ht.2]
    have hd := hδ₀_prop hdist
    have hf_u5 : f u5 = M5Const := hu5_eq
    rw [Real.dist_eq, hf_u5, abs_lt] at hd
    linarith [hd.1]
  set J0 : ℝ := (ua ^ (-(3 : ℤ)) - ub ^ (-(3 : ℤ))) / 3
  have hJ0 : 0 < J0 := by
    have hlt : ub ^ (-(3 : ℤ)) < ua ^ (-(3 : ℤ)) := by
      rw [zpow_neg, zpow_neg]
      exact inv_strictAnti₀ (by positivity) (pow_lt_pow_left₀ huab hua.le (by norm_num))
    dsimp only [J0]; linarith
  set pShare : ℝ := (Pi_val / 2) / (D.card : ℝ)
  have hD_card_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD_ne.card_pos
  have hpShare : 0 < pShare := div_pos (by positivity) hD_card_pos
  have hgap : 0 < Real.pi / pShare - 1 := by
    rw [sub_pos, one_lt_div hpShare]; exact hD_share
  set uMax : ℝ := min (1 / 2) (ε * Real.pi ^ 4 / (15 * Pi_val * M5Const))
  have huMax : 0 < uMax := lt_min (by norm_num) (by have := M5Const_pos; positivity)
  set ξ1 : ℝ := Real.sqrt (Real.pi / pShare - 1) / ub
  set ξ2 : ℝ := (uMax * J0 / pShare) ^ ((1 : ℝ) / 3)
  set ξ0 : ℝ := min ξ1 ξ2
  have hξ1 : 0 < ξ1 := div_pos (Real.sqrt_pos.mpr hgap) (by linarith)
  have hξ2 : 0 < ξ2 := Real.rpow_pos_of_pos (by positivity) _
  have hξ0 : 0 < ξ0 := lt_min hξ1 hξ2
  filter_upwards [Ioo_mem_nhdsGT hξ0] with ξ hξ_mem
  have hξ : 0 < ξ := hξ_mem.1
  have hξ_lt : ξ < ξ0 := hξ_mem.2
  rw [← thm4_part_ii_strong_duality B hB ξ Pi_val hξ hPi]
  have hupper := psiUnifPrimal_div_xi_le B hB hξ hPi
  set a : ℝ := ξ * ua
  set b : ℝ := ξ * ub
  have ha : 0 < a := mul_pos hξ hua
  have hab : a < b := mul_lt_mul_of_pos_left huab hξ
  have hIcc_sub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
  have hJ_eq : (∫ x in Icc a b, (1 : ℝ) / x ^ 4) = ξ ^ (-(3 : ℤ)) * J0 := by
    rw [integral_inv_x4_Icc ha hab]; dsimp only [a, b, J0]; rw [mul_zpow, mul_zpow]; ring
  set u : ℝ := pShare / (ξ ^ (-(3 : ℤ)) * J0)
  have hu_eq : u = (pShare / J0) * ξ ^ 3 := by dsimp only [u]; rw [zpow_neg]; field_simp
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have hu_lt_uMax : u < uMax := by
    have hξ_lt2 : ξ < ξ2 := lt_of_lt_of_le hξ_lt (min_le_right _ _)
    have hpow : ξ ^ 3 < uMax * J0 / pShare := by
      have h1 : ξ ^ (3 : ℝ) < ξ2 ^ (3 : ℝ) := Real.rpow_lt_rpow hξ.le hξ_lt2 (by norm_num)
      have h2 : ξ2 ^ (3 : ℝ) = uMax * J0 / pShare := by
        dsimp only [ξ2]; rw [← Real.rpow_mul (by positivity)]; norm_num
      have h3 : ξ ^ (3 : ℝ) = ξ ^ (3 : ℕ) := by norm_cast
      rw [h3, h2] at h1; exact h1
    rw [hu_eq]
    calc (pShare / J0) * ξ ^ 3 < (pShare / J0) * (uMax * J0 / pShare) :=
          mul_lt_mul_of_pos_left hpow (by positivity)
      _ = uMax := by field_simp
  have hu_lt1 : u < 1 := lt_of_lt_of_le hu_lt_uMax (le_trans (min_le_left _ _) (by norm_num))
  set e0 : ℝ := 2 * u - u ^ 2
  have he0_pos : 0 < e0 := by dsimp only [e0]; nlinarith
  have he0_le1 : e0 ≤ 1 := by dsimp only [e0]; nlinarith
  have h1sub_sqrt_e0 : 1 - Real.sqrt (1 - e0) = u := by
    have h1 : 1 - e0 = (1 - u) ^ 2 := by dsimp only [e0]; ring
    rw [h1, Real.sqrt_sq (by linarith)]; ring
  let eTest : ℝ → ℝ := fun x => if x ∈ Icc a b then e0 else 0
  have heTest_meas : Measurable eTest := measurable_const.ite measurableSet_Icc measurable_const
  have heTest_bd : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ eTest x ∧ eTest x ≤ 1 :=
    Eventually.of_forall fun x => by dsimp only [eTest]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have h1sub_eTest : ∀ x : ℝ, 1 - Real.sqrt (1 - eTest x) = if x ∈ Icc a b then u else 0 := by
    intro x; dsimp only [eTest]; split_ifs
    · exact h1sub_sqrt_e0
    · simp
  have hpurcell_int_eTest : IntegrableOn (fun x : ℝ => (1 - Real.sqrt (1 - eTest x)) / x ^ 4) (Ioi (0 : ℝ)) := by
    have heq : (fun x : ℝ => (1 - Real.sqrt (1 - eTest x)) / x ^ 4) =
        (Icc a b).indicator (fun x => u / x ^ 4) := by
      ext x; rw [h1sub_eTest x]; by_cases hx : x ∈ Icc a b <;> simp [Set.indicator, hx]
    rw [heq, integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet]
    have hcont : ContinuousOn (fun x : ℝ => u / x ^ 4) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 4) fun x hx => (pow_pos (hIcc_sub hx) 4).ne'
    exact hcont.integrableOn_Icc.mono_set Set.inter_subset_left
  have hpurcell_val_eTest :
      (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - eTest x)) / x ^ 4) = pShare := by
    have heq : (fun x : ℝ => (1 - Real.sqrt (1 - eTest x)) / x ^ 4) =
        (Icc a b).indicator (fun x => u * (1 / x ^ 4)) := by
      ext x; rw [h1sub_eTest x]; by_cases hx : x ∈ Icc a b <;> simp [Set.indicator, hx, div_eq_mul_inv]
    rw [heq, setIntegral_indicator measurableSet_Icc]
    have hinter : Ioi (0 : ℝ) ∩ Icc a b = Icc a b := inter_eq_right.mpr hIcc_sub
    rw [hinter, integral_const_mul, hJ_eq]
    dsimp only [u]
    exact div_mul_cancel₀ _ (mul_pos (zpow_pos hξ _) hJ0).ne'
  have heTest_feas : IsFeasibleSpectrum 1 Real.pi eTest := by
    have hint_h : IntegrableOn (fun x : ℝ => hankelSq 1 x * (1 - Real.sqrt (1 - eTest x))) (Ioi (0 : ℝ)) := by
      have hcont : ContinuousOn (fun x : ℝ => hankelSq 1 x * u) (Icc a b) :=
        ((hankelSq_continuousOn 1).mono hIcc_sub).mul continuousOn_const
      have heq : (fun x : ℝ => hankelSq 1 x * (1 - Real.sqrt (1 - eTest x))) =
          (Icc a b).indicator (fun x => hankelSq 1 x * u) := by
        ext x; rw [h1sub_eTest x]; by_cases hx : x ∈ Icc a b <;> simp [Set.indicator, hx]
      rw [heq, integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet]
      exact hcont.integrableOn_Icc.mono_set Set.inter_subset_left
    refine ⟨heTest_meas, heTest_bd, hint_h, ?_⟩
    have hbound_b2 : 1 + b ^ 2 ≤ Real.pi / pShare := by
      have hξ_lt1 : ξ < ξ1 := lt_of_lt_of_le hξ_lt (min_le_left _ _)
      have hb_lt : b < Real.sqrt (Real.pi / pShare - 1) := by
        dsimp only [b, ξ1] at hξ_lt1 ⊢
        have := (lt_div_iff₀ (by linarith : 0 < ub)).mp hξ_lt1
        linarith
      have hsq : b ^ 2 ≤ Real.pi / pShare - 1 := by
        have := pow_le_pow_left₀ (by positivity) hb_lt.le 2
        rwa [Real.sq_sqrt hgap.le] at this
      linarith
    have hle_b2 : (∫ x in Ioi (0 : ℝ), hankelSq 1 x * (1 - Real.sqrt (1 - eTest x))) ≤
        (1 + b ^ 2) * (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - eTest x)) / x ^ 4) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_h (hpurcell_int_eTest.const_mul _) measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx
      rw [h1sub_eTest x]
      split_ifs with hmem
      · have hxb : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hmem.2 2
        have h1 : x ^ (-(4 : ℤ)) + x ^ (-(2 : ℤ)) = (1 + x ^ 2) / x ^ 4 := by
          rw [zpow_neg, zpow_neg]; field_simp
        rw [hankelSq_one_eq hx0, h1]
        have h2 : (1 + x ^ 2) * (u / x ^ 4) ≤ (1 + b ^ 2) * (u / x ^ 4) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith [show (1 + x ^ 2) / x ^ 4 * u = (1 + x ^ 2) * (u / x ^ 4) by ring]
      · simp
    rw [hpurcell_val_eTest] at hle_b2
    calc (∫ x in Ioi (0 : ℝ), hankelSq 1 x * (1 - Real.sqrt (1 - eTest x)))
        ≤ (1 + b ^ 2) * pShare := hle_b2
      _ ≤ (Real.pi / pShare) * pShare := mul_le_mul_of_nonneg_right hbound_b2 hpShare.le
      _ = Real.pi := div_mul_cancel₀ _ hpShare.ne'
  let E : MultipoleChannel → ℝ → ℝ := fun α => if α ∈ D then eTest else fun _ => 0
  have hE_feas : ∀ α, IsFeasibleSpectrum α.ell (B α.ell α.pol) (E α) := by
    intro α; dsimp only [E]; split_ifs with hα
    · rw [hD_ell α hα, hD_B α hα]; exact heTest_feas
    · exact isFeasibleSpectrum_zero (budget_pos B hB α.ell α.ell_pos α.pol).le
  have hE_pint : ∀ α, IntegrableOn (fun x => (1 - Real.sqrt (1 - E α x)) / x ^ 4) (Ioi (0 : ℝ)) := by
    intro α; dsimp only [E]; split_ifs
    · exact hpurcell_int_eTest
    · simp
  have hE_wint : ∀ α, IntegrableOn (fun x => planckWeight ξ x * E α x) (Ioi (0 : ℝ)) :=
    fun α => integrableOn_planckWeight_mul hξ (hE_feas α).1 (hE_feas α).2.1
  have hE_psupp : ∀ α, α ∉ D →
      (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) = 0 := fun α hα => by simp [E, hα]
  have hE_wsupp : ∀ α, α ∉ D →
      (∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) = 0 := fun α hα => by simp [E, hα]
  have hE_psum : Summable (fun α => ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) :=
    summable_of_ne_finset_zero hE_psupp
  have hE_wsum : Summable (fun α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) :=
    summable_of_ne_finset_zero hE_wsupp
  have hE_ple : (∑' α, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) ≤ Pi_val / 2 := by
    rw [tsum_eq_sum hE_psupp]
    have hsum : (∑ α ∈ D, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) =
        ∑ _α ∈ D, pShare := Finset.sum_congr rfl fun α hα => by simp [E, hα, hpurcell_val_eTest]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    dsimp only [pShare]
    rw [mul_div_cancel₀ _ hD_card_pos.ne']
  have hw_eTest_ge : ξ ^ 5 * (M5Const - η) * (2 - u) * pShare ≤
      ∫ x in Ioi (0 : ℝ), planckWeight ξ x * eTest x := by
    have heq : (fun x : ℝ => planckWeight ξ x * eTest x) =
        (Icc a b).indicator (fun x => planckWeight ξ x * e0) := by
      ext x; dsimp only [eTest]; by_cases hx : x ∈ Icc a b <;> simp [Set.indicator, hx]
    rw [heq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hIcc_sub]
    have hint_lhs : IntegrableOn (fun x : ℝ => ξ ^ 5 * (M5Const - η) * e0 * (1 / x ^ 4)) (Icc a b) := by
      have hcont : ContinuousOn (fun x : ℝ => (1 : ℝ) / x ^ 4) (Icc a b) :=
        continuousOn_const.div (continuousOn_id.pow 4) fun x hx => (pow_pos (hIcc_sub hx) 4).ne'
      exact hcont.integrableOn_Icc.const_mul _
    have hint_rhs : IntegrableOn (fun x : ℝ => planckWeight ξ x * e0) (Icc a b) :=
      (((planckWeight_continuousOn hξ).mono hIcc_sub).mul continuousOn_const).integrableOn_Icc
    have hmono : (∫ x in Icc a b, ξ ^ 5 * (M5Const - η) * e0 * (1 / x ^ 4)) ≤
        ∫ x in Icc a b, planckWeight ξ x * e0 := by
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc fun x hx => ?_
      have hx0 : 0 < x := hIcc_sub hx
      have ht_mem : x / ξ ∈ Icc ua ub := by
        constructor
        · rw [le_div_iff₀ hξ]; linarith [hx.1]
        · rw [div_le_iff₀ hξ]; linarith [hx.2]
      have hft := hf_ge (x / ξ) ht_mem
      have hw_eq : planckWeight ξ x = ξ ^ 5 * f (x / ξ) * (1 / x ^ 4) := by
        unfold planckWeight f; field_simp
      rw [hw_eq]
      have h1 : ξ ^ 5 * (M5Const - η) * (1 / x ^ 4) ≤ ξ ^ 5 * f (x / ξ) * (1 / x ^ 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hft (by positivity)) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 he0_pos.le
      linarith
    calc ξ ^ 5 * (M5Const - η) * (2 - u) * pShare
        = ξ ^ 5 * (M5Const - η) * e0 * (ξ ^ (-(3 : ℤ)) * J0) := by
          dsimp only [e0, u]
          have hJ_ne : ξ ^ (-(3 : ℤ)) * J0 ≠ 0 := (mul_pos (zpow_pos hξ _) hJ0).ne'
          field_simp [hJ_ne]
      _ = ∫ x in Icc a b, ξ ^ 5 * (M5Const - η) * e0 * (1 / x ^ 4) := by
          rw [integral_const_mul, hJ_eq]
      _ ≤ ∫ x in Icc a b, planckWeight ξ x * e0 := hmono
  have hprimal_ge : (15 * Pi_val / (4 * Real.pi ^ 4)) * (M5Const - η) * (2 - u) ≤
      PsiUnifPrimal B ξ Pi_val / ξ := by
    have hval_ge : ξ ^ 5 * (M5Const - η) * (2 - u) * (Pi_val / 2) ≤
        unifPrimalRaw (planckWeight ξ) B Pi_val := by
      have hE_mem : (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) ≤
          unifPrimalRaw (planckWeight ξ) B Pi_val :=
        le_csSup (unifPrimalSet_bddAbove B hB hξ)
          ⟨E, hE_feas, ⟨fun α => ⟨(hE_feas α).1, (hE_feas α).2.1⟩, hE_pint, hE_psum, hE_ple⟩,
            hE_wint, hE_wsum, rfl⟩
      refine le_trans ?_ hE_mem
      rw [tsum_eq_sum hE_wsupp]
      have hsum_ge : (∑ _α ∈ D, ξ ^ 5 * (M5Const - η) * (2 - u) * pShare) ≤
          ∑ α ∈ D, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x :=
        Finset.sum_le_sum fun α hα => by simp [E, hα, hw_eTest_ge]
      refine le_trans ?_ hsum_ge
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp only [pShare]
      have : (D.card : ℝ) * (ξ ^ 5 * (M5Const - η) * (2 - u) * (Pi_val / 2 / (D.card : ℝ))) =
          ξ ^ 5 * (M5Const - η) * (2 - u) * (Pi_val / 2) := by field_simp
      linarith
    unfold PsiUnifPrimal
    calc (15 * Pi_val / (4 * Real.pi ^ 4)) * (M5Const - η) * (2 - u)
        = (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * (ξ ^ 5 * (M5Const - η) * (2 - u) * (Pi_val / 2)) / ξ := by
          field_simp; ring
      _ ≤ (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * unifPrimalRaw (planckWeight ξ) B Pi_val / ξ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hval_ge (by positivity)) hξ.le
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hη_le : η ≤ ε * Real.pi ^ 4 / (30 * Pi_val) := min_le_right _ _
    have hu_le : u < ε * Real.pi ^ 4 / (15 * Pi_val * M5Const) :=
      lt_of_lt_of_le hu_lt_uMax (min_le_right _ _)
    have h1 : 15 * Pi_val * η / (2 * Real.pi ^ 4) ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_left hη_le (by positivity : (0 : ℝ) ≤ 15 * Pi_val / (2 * Real.pi ^ 4))
      have hsimp : 15 * Pi_val / (2 * Real.pi ^ 4) * (ε * Real.pi ^ 4 / (30 * Pi_val)) = ε / 4 := by
        field_simp; ring
      linarith [show 15 * Pi_val * η / (2 * Real.pi ^ 4) = 15 * Pi_val / (2 * Real.pi ^ 4) * η by ring]
    have h2 : 15 * Pi_val * M5Const * u / (4 * Real.pi ^ 4) < ε / 4 := by
      have := mul_lt_mul_of_pos_left hu_le
        (by have := M5Const_pos; positivity : (0 : ℝ) < 15 * Pi_val * M5Const / (4 * Real.pi ^ 4))
      have hsimp : 15 * Pi_val * M5Const / (4 * Real.pi ^ 4) * (ε * Real.pi ^ 4 / (15 * Pi_val * M5Const)) = ε / 4 := by
        have := M5Const_pos.ne'; field_simp
      linarith [show 15 * Pi_val * M5Const * u / (4 * Real.pi ^ 4) = 15 * Pi_val * M5Const / (4 * Real.pi ^ 4) * u by ring]
    have hdiff : L - (15 * Pi_val / (4 * Real.pi ^ 4)) * (M5Const - η) * (2 - u) =
        15 * Pi_val * η / (2 * Real.pi ^ 4) +
        15 * Pi_val * M5Const * u / (4 * Real.pi ^ 4) -
        15 * Pi_val * η * u / (4 * Real.pi ^ 4) := by dsimp only [L]; ring
    have h3 : 0 ≤ 15 * Pi_val * η * u / (4 * Real.pi ^ 4) := by positivity
    linarith
  · linarith

/-- Watson's inequality gives `∫_{a}^∞ |h_ℓ(x)|^2 dx ≤ π / (2ℓ + 1)` for every `a > ℓ + 1/2`. -/
lemma watson_integral_le (hIn : Thm4Inputs) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {a : ℝ}
    (ha : (ℓ : ℝ) + 1 / 2 < a) :
    IntegrableOn (hankelSq ℓ) (Ioi a) ∧
    (∫ x in Ioi a, hankelSq ℓ x) ≤ Real.pi / (2 * (ℓ : ℝ) + 1) := by
  set ν : ℝ := (ℓ : ℝ) + 1 / 2
  have hν : 0 < ν := by positivity
  have ha0 : 0 < a := lt_trans hν ha
  set F : ℝ → ℝ := fun x => -(ν⁻¹) * Real.arcsin (ν / x)
  set f : ℝ → ℝ := fun x => (x * Real.sqrt (x ^ 2 - ν ^ 2))⁻¹
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt F (f x) x := by
    intro x hx
    have hxν : ν < x := lt_trans ha hx
    have hx0 : 0 < x := lt_trans hν hxν
    have hdiv : HasDerivAt (fun t : ℝ => ν / t) (-ν / x ^ 2) x := by
      have hinv := (hasDerivAt_inv hx0.ne').const_mul ν
      convert hinv using 1
      · ext t; exact div_eq_mul_inv ν t
      · ring
    have hlt1 : ν / x < 1 := (div_lt_one hx0).mpr hxν
    have hgt_neg1 : -1 < ν / x := by linarith [div_pos hν hx0]
    have harcsin := Real.hasDerivAt_arcsin hgt_neg1.ne' hlt1.ne
    have hcomp := (harcsin.comp x hdiv).const_mul (-(ν⁻¹))
    have hderiv_eq : -(ν⁻¹) * (1 / Real.sqrt (1 - (ν / x) ^ 2) * (-ν / x ^ 2)) = f x := by
      have hsq_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
      have hsqrt_eq : Real.sqrt (1 - (ν / x) ^ 2) = Real.sqrt (x ^ 2 - ν ^ 2) / x := by
        have h1 : 1 - (ν / x) ^ 2 = (x ^ 2 - ν ^ 2) / x ^ 2 := by field_simp
        rw [h1, Real.sqrt_div hsq_pos.le, Real.sqrt_sq hx0.le]
      rw [hsqrt_eq]
      have hsr : Real.sqrt (x ^ 2 - ν ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
      dsimp only [f]; field_simp
    rw [← hderiv_eq]; exact hcomp
  have hcont_a : ContinuousWithinAt F (Ici a) a := by
    have hdiv_c : ContinuousAt (fun t : ℝ => ν / t) a :=
      continuousAt_const.div continuousAt_id ha0.ne'
    exact ((Real.continuous_arcsin.continuousAt.comp hdiv_c).const_mul (-(ν⁻¹))).continuousWithinAt
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => ν / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun x : ℝ => Real.arcsin (ν / x)) atTop (𝓝 (Real.arcsin 0)) :=
      Real.continuous_arcsin.continuousAt.tendsto.comp h1
    rw [Real.arcsin_zero] at h2
    simpa [F] using h2.const_mul (-(ν⁻¹))
  have hf_nn : ∀ x ∈ Ioi a, 0 ≤ f x := fun x hx => by
    have hx0 : 0 < x := lt_trans ha0 hx; dsimp only [f]; positivity
  have hf_int : IntegrableOn f (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg hcont_a hderiv hf_nn htend
  have hf_eq : (∫ x in Ioi a, f x) = 0 - F a :=
    integral_Ioi_of_hasDerivAt_of_nonneg hcont_a hderiv hf_nn htend
  have hh_int : IntegrableOn (hankelSq ℓ) (Ioi a) := by
    refine hf_int.mono'
      (((hankelSq_continuousOn ℓ).mono (Ioi_subset_Ioi ha0.le)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxν : ν < x := lt_trans ha hx
    have hx0 : 0 < x := lt_trans hν hxν
    rw [Real.norm_of_nonneg (hankelSq_pos hℓ hx0).le]
    exact (hIn.watson ℓ x hℓ hxν).le
  refine ⟨hh_int, ?_⟩
  have hle : (∫ x in Ioi a, hankelSq ℓ x) ≤ ∫ x in Ioi a, f x :=
    setIntegral_mono_on hh_int hf_int measurableSet_Ioi fun x hx =>
      (hIn.watson ℓ x hℓ (lt_trans ha hx)).le
  rw [hf_eq] at hle
  refine hle.trans ?_
  dsimp only [F]
  have h1 : 0 - -(ν⁻¹) * Real.arcsin (ν / a) = ν⁻¹ * Real.arcsin (ν / a) := by ring
  rw [h1]
  calc ν⁻¹ * Real.arcsin (ν / a)
      ≤ ν⁻¹ * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) (by positivity)
    _ = Real.pi / (2 * (ℓ : ℝ) + 1) := by dsimp only [ν]; field_simp

lemma sum_two_mul_deg (L : ℕ) :
    (∑ n ∈ Finset.range L, (2 * ((n + 1 : ℕ) : ℝ) + 1) * 2) =
      2 * (L : ℝ) * ((L : ℝ) + 2) := by
  induction L with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma psiUnifPrimal_large_xi_tendsto (hIn : Thm4Inputs) (B : ℕ → Polarization → ℝ)
    (hB : B = budgetGen ∨ B = budgetNonMag) {Pi_val : ℝ} (hPi : 0 < Pi_val)
    (PsiUpper : ℝ → ℝ) (hUpper_tendsto : Tendsto PsiUpper atTop (𝓝 1))
    (hUpper_ge : ∀ ξ : ℝ, 0 < ξ → PsiUnifDual B ξ Pi_val ≤ PsiUpper ξ) :
    Tendsto (fun ξ : ℝ => PsiUnifDual B ξ Pi_val) atTop (𝓝 1) := by
  set L : ℝ → ℝ := fun ξ =>
    1 - (15 / Real.pi ^ 4) * ((Real.sqrt ξ + 3) / ξ) ^ 3
      - (15 / Real.pi ^ 4) * (256 * Real.exp (-(ξ ^ 2 - 1) / (4 * ξ)))
      - (15 / Real.pi ^ 4) * (128 / ξ)
  have hL_tendsto : Tendsto L atTop (𝓝 1) := by
    have ht1 : Tendsto (fun ξ : ℝ => (Real.sqrt ξ + 3) / ξ) atTop (𝓝 0) := by
      have hsq : Tendsto (fun ξ : ℝ => (Real.sqrt ξ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      have h3 : Tendsto (fun ξ : ℝ => 3 / ξ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hadd := hsq.add h3
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
      have hsq_pos : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ
      rw [add_div]
      congr 1
      have : Real.sqrt ξ / ξ = (Real.sqrt ξ)⁻¹ := by
        calc Real.sqrt ξ / ξ
            = Real.sqrt ξ / (Real.sqrt ξ * Real.sqrt ξ) := by rw [Real.mul_self_sqrt hξ.le]
          _ = (Real.sqrt ξ)⁻¹ := by field_simp
      exact this.symm
    have ht2 : Tendsto (fun ξ : ℝ => Real.exp (-(ξ ^ 2 - 1) / (4 * ξ))) atTop (𝓝 0) := by
      have harg : Tendsto (fun ξ : ℝ => -(ξ ^ 2 - 1) / (4 * ξ)) atTop atBot := by
        have hlin : Tendsto (fun ξ : ℝ => -(ξ / 4) + (4 * ξ)⁻¹) atTop atBot := by
          have h1 : Tendsto (fun ξ : ℝ => -(ξ / 4)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num))
          have h2 : Tendsto (fun ξ : ℝ => (4 * ξ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
          exact h1.atBot_add h2
        refine hlin.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
        field_simp; ring
      exact Real.tendsto_exp_atBot.comp harg
    have ht3 : Tendsto (fun ξ : ℝ => (128 : ℝ) / ξ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcomb := (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((ht1.pow 3).const_mul (15 / Real.pi ^ 4))).sub
      ((ht2.const_mul 256).const_mul (15 / Real.pi ^ 4))).sub
      (ht3.const_mul (15 / Real.pi ^ 4))
    simpa [L] using hcomb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tendsto hUpper_tendsto ?_ ?_
  · set ξ_min : ℝ := max 16 ((8 / Pi_val) ^ 2)
    filter_upwards [eventually_ge_atTop ξ_min] with ξ hξ_ge
    have hξ16 : 16 ≤ ξ := le_trans (le_max_left _ _) hξ_ge
    have hξ : 0 < ξ := by linarith
    rw [← thm4_part_ii_strong_duality B hB ξ Pi_val hξ hPi]
    set M : ℝ := Real.sqrt ξ
    have hM4 : 4 ≤ M := by
      have : Real.sqrt 16 ≤ Real.sqrt ξ := Real.sqrt_le_sqrt hξ16
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hM0 : 0 < M := by linarith
    have hM_pi : 4 / M ≤ Pi_val / 2 := by
      have hsq : (8 / Pi_val) ^ 2 ≤ ξ := le_trans (le_max_right _ _) hξ_ge
      have hle : 8 / Pi_val ≤ M := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      rw [div_le_iff₀ hM0]
      have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ Pi_val / 2)
      have hsimp : Pi_val / 2 * (8 / Pi_val) = 4 := by field_simp; ring
      linarith
    set K : ℕ := Nat.floor (ξ ^ 2)
    have hK_ge : ξ ^ 2 - 1 < (K : ℝ) := Nat.sub_one_lt_floor (ξ ^ 2)
    have hM3_lt_K : M + 3 < (K : ℝ) := by
      have hM_le_ξ : M ≤ ξ := by
        have := Real.sqrt_le_sqrt (by nlinarith : ξ ≤ ξ ^ 2)
        rwa [Real.sqrt_sq hξ.le] at this
      nlinarith
    let aCut : ℕ → ℝ := fun ℓ => max ((ℓ : ℝ) + 1) M
    let E : MultipoleChannel → ℝ → ℝ := fun α x =>
      if α ∈ channelsUpTo K ∧ aCut α.ell < x then 1 else 0
    have haCut_gt : ∀ ℓ : ℕ, (ℓ : ℝ) + 1 / 2 < aCut ℓ := fun ℓ =>
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have haCut_pos : ∀ ℓ : ℕ, 0 < aCut ℓ := fun ℓ => lt_of_lt_of_le hM0 (le_max_right _ _)
    have hE_meas : ∀ α, Measurable (E α) := by
      intro α; by_cases hα : α ∈ channelsUpTo K
      · have : E α = fun x => if aCut α.ell < x then (1 : ℝ) else 0 := by ext x; simp [E, hα]
        rw [this]; exact measurable_const.ite measurableSet_Ioi measurable_const
      · have : E α = fun _ => 0 := by ext x; simp [E, hα]
        rw [this]; exact measurable_const
    have hE_feas : ∀ α, IsFeasibleSpectrum α.ell (B α.ell α.pol) (E α) := by
      intro α; by_cases hα : α ∈ channelsUpTo K
      · have hwat := watson_integral_le hIn α.ell_pos (haCut_gt α.ell)
        have hEq : (fun x : ℝ => hankelSq α.ell x * (1 - Real.sqrt (1 - E α x))) =
            (Ioi (aCut α.ell)).indicator (hankelSq α.ell) := by
          ext x; dsimp only [E]; by_cases hx : aCut α.ell < x <;> simp [hα, hx, Set.indicator]
        refine ⟨hE_meas α, Eventually.of_forall fun x => by dsimp only [E]; split_ifs <;> norm_num, ?_, ?_⟩
        · rw [hEq, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet]
          exact hwat.1.mono_set Set.inter_subset_left
        · rw [hEq, setIntegral_indicator measurableSet_Ioi]
          have hinter : Ioi (0 : ℝ) ∩ Ioi (aCut α.ell) = Ioi (aCut α.ell) :=
            inter_eq_right.mpr (Ioi_subset_Ioi (haCut_pos α.ell).le)
          rw [hinter]
          exact hwat.2.trans (pi_div_two_ell_add_one_le_budget B hB α.ell α.ell_pos α.pol)
      · have : E α = fun _ => 0 := by ext x; simp [E, hα]
        rw [this]
        exact isFeasibleSpectrum_zero (budget_pos B hB α.ell α.ell_pos α.pol).le
    have hE_pint : ∀ α, IntegrableOn (fun x => (1 - Real.sqrt (1 - E α x)) / x ^ 4) (Ioi (0 : ℝ)) :=
      fun α => integrableOn_purcell_of_feasible α.ell_pos (hE_feas α)
    have hE_wint : ∀ α, IntegrableOn (fun x => planckWeight ξ x * E α x) (Ioi (0 : ℝ)) :=
      fun α => integrableOn_planckWeight_mul hξ (hE_feas α).1 (hE_feas α).2.1
    have hE_psupp : ∀ α, α ∉ channelsUpTo K →
        (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) = 0 := fun α hα => by simp [E, hα]
    have hE_wsupp : ∀ α, α ∉ channelsUpTo K →
        (∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) = 0 := fun α hα => by simp [E, hα]
    have hE_psum : Summable (fun α => ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) :=
      summable_of_ne_finset_zero hE_psupp
    have hE_wsum : Summable (fun α => ∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) :=
      summable_of_ne_finset_zero hE_wsupp
    have hE_pval : ∀ α ∈ channelsUpTo K,
        (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) = 1 / (3 * (aCut α.ell) ^ 3) := by
      intro α hα
      have hEq : (fun x : ℝ => (1 - Real.sqrt (1 - E α x)) / x ^ 4) =
          (Ioi (aCut α.ell)).indicator (fun x => (1 : ℝ) / x ^ 4) := by
        ext x; dsimp only [E]; by_cases hx : aCut α.ell < x <;> simp [hα, hx, Set.indicator]
      rw [hEq, setIntegral_indicator measurableSet_Ioi]
      have hinter : Ioi (0 : ℝ) ∩ Ioi (aCut α.ell) = Ioi (aCut α.ell) :=
        inter_eq_right.mpr (Ioi_subset_Ioi (haCut_pos α.ell).le)
      rw [hinter]
      exact (integral_inv_x4_Ioi (haCut_pos α.ell)).2
    have hE_ple : (∑' α, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) ≤ Pi_val / 2 := by
      rw [tsum_eq_sum hE_psupp]
      have hsum_eq : (∑ α ∈ channelsUpTo K, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) =
          ∑ n ∈ Finset.range K, (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (n + 1)) ^ 3)) := by
        have h1 : (∑ α ∈ channelsUpTo K, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - E α x)) / x ^ 4) =
            ∑ α ∈ channelsUpTo K, 1 / (3 * (aCut α.ell) ^ 3) := Finset.sum_congr rfl hE_pval
        rw [h1, sum_channelsUpTo_deg_pol K (fun ℓ _ => 1 / (3 * (aCut ℓ) ^ 3))]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hsum_eq]
      set m0 : ℕ := Nat.floor M
      have hm0_le : (m0 : ℝ) ≤ M := Nat.floor_le hM0.le
      have hm0_gt : M < (m0 : ℝ) + 1 := Nat.lt_floor_add_one M
      set m : ℕ := min m0 K
      have hm_le_K : m ≤ K := min_le_right _ _
      have hm_le_m0 : m ≤ m0 := min_le_left _ _
      rw [← Finset.sum_range_add_sum_Ico _ hm_le_K]
      have hpart1 : (∑ n ∈ Finset.range m,
          (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (n + 1)) ^ 3))) ≤ 2 / M := by
        have hterm : ∀ n ∈ Finset.range m,
            (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (n + 1)) ^ 3)) ≤ 2 / M ^ 2 := by
          intro n hn
          rw [Finset.mem_range] at hn
          have hnM : ((n + 1 : ℕ) : ℝ) ≤ M := by
            have : (n + 1 : ℕ) ≤ m0 := by omega
            exact le_trans (by exact_mod_cast this) hm0_le
          have hnum : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≤ 3 * M := by linarith
          have hden : M ^ 3 ≤ (aCut (n + 1)) ^ 3 := pow_le_pow_left₀ hM0.le (le_max_right _ _) 3
          calc (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (n + 1)) ^ 3))
              ≤ (3 * M) * (2 / (3 * M ^ 3)) :=
                mul_le_mul hnum
                  (div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith))
                  (by positivity) (by positivity)
            _ = 2 / M ^ 2 := by field_simp
        calc (∑ n ∈ Finset.range m,
              (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (n + 1)) ^ 3)))
            ≤ ∑ _n ∈ Finset.range m, (2 / M ^ 2) := Finset.sum_le_sum hterm
          _ = (m : ℝ) * (2 / M ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ M * (2 / M ^ 2) := mul_le_mul_of_nonneg_right
              (le_trans (by exact_mod_cast hm_le_m0) hm0_le) (by positivity)
          _ = 2 / M := by field_simp
      have hpart2 : (∑ n ∈ Finset.Ico m K,
          (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (n + 1)) ^ 3))) ≤ 2 / M := by
        have hterm : ∀ n ∈ Finset.Ico m K,
            (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (n + 1)) ^ 3)) ≤
              2 * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
          intro n _
          have ha_ge : ((n + 2 : ℕ) : ℝ) ≤ aCut (n + 1) := by
            dsimp only [aCut]
            have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [hcast]; exact le_max_left _ _
          have hden : ((n + 2 : ℕ) : ℝ) ^ 3 ≤ (aCut (n + 1)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) ha_ge 3
          have h1 : (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (n + 1)) ^ 3)) ≤
              (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * ((n + 2 : ℕ) : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)) (by positivity)
          refine h1.trans ?_
          have h2 : 2 * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) =
              2 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by field_simp; push_cast; ring
          rw [h2]
          have h3 : (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * ((n + 2 : ℕ) : ℝ) ^ 3)) =
              (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)) / (3 * ((n + 2 : ℕ) : ℝ) ^ 3) := by ring
          rw [h3, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          have hdiff : 2 * (3 * ((n : ℝ) + 2) ^ 3) -
              2 * (2 * ((n : ℝ) + 1) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
              2 * (n : ℝ) ^ 3 + 18 * (n : ℝ) ^ 2 + 46 * (n : ℝ) + 36 := by ring
          have hnn : 0 ≤ 2 * (n : ℝ) ^ 3 + 18 * (n : ℝ) ^ 2 + 46 * (n : ℝ) + 36 := by positivity
          linarith
        have htele : (∑ n ∈ Finset.Ico m K,
            (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) =
            1 / ((m + 1 : ℕ) : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
          have h := Finset.sum_Ico_sub (f := fun k : ℕ => -(1 / ((k + 1 : ℕ) : ℝ))) hm_le_K
          have hl : (∑ k ∈ Finset.Ico m K, (-(1 / ((k + 1 + 1 : ℕ) : ℝ)) - -(1 / ((k + 1 : ℕ) : ℝ)))) =
              ∑ n ∈ Finset.Ico m K, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun n _ => by ring
          rw [hl] at h; linarith
        calc (∑ n ∈ Finset.Ico m K,
              (2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (n + 1)) ^ 3)))
            ≤ ∑ n ∈ Finset.Ico m K, 2 * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = 2 * (1 / ((m + 1 : ℕ) : ℝ) - 1 / ((K + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum, htele]
          _ ≤ 2 * (1 / ((m + 1 : ℕ) : ℝ)) := by
              have : (0 : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) := by positivity
              linarith
          _ ≤ 2 / M := by
              by_cases hcmp : m0 ≤ K
              · dsimp only [m]; rw [min_eq_left hcmp]
                have hgt : M ≤ ((m0 + 1 : ℕ) : ℝ) := by push_cast; linarith
                calc 2 * (1 / ((m0 + 1 : ℕ) : ℝ)) = 2 / ((m0 + 1 : ℕ) : ℝ) := by ring
                  _ ≤ 2 / M := div_le_div_of_nonneg_left zero_le_two hM0 hgt
              · dsimp only [m]; rw [min_eq_right (le_of_not_ge hcmp)]
                have hK_gt : M < ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
                calc 2 * (1 / ((K + 1 : ℕ) : ℝ)) = 2 / ((K + 1 : ℕ) : ℝ) := by ring
                  _ ≤ 2 / M := div_le_div_of_nonneg_left zero_le_two hM0 hK_gt.le
      calc (∑ k ∈ Finset.range m,
              (2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (k + 1)) ^ 3))) +
            (∑ k ∈ Finset.Ico m K,
              (2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 / (3 * (aCut (k + 1)) ^ 3)))
          ≤ 2 / M + 2 / M := add_le_add hpart1 hpart2
        _ = 4 / M := by ring
        _ ≤ Pi_val / 2 := hM_pi
    have hE_obj_le : (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) ≤
        unifPrimalRaw (planckWeight ξ) B Pi_val :=
      le_csSup (unifPrimalSet_bddAbove B hB hξ)
        ⟨E, hE_feas, ⟨fun α => ⟨(hE_feas α).1, (hE_feas α).2.1⟩, hE_pint, hE_psum, hE_ple⟩,
          hE_wint, hE_wsum, rfl⟩
    have hsum_int_eq : (∑' α, ∫ x in Ioi (0 : ℝ), planckWeight ξ x * E α x) =
        ∫ x in Ioi (0 : ℝ), (∑ α ∈ channelsUpTo K, planckWeight ξ x * E α x) := by
      rw [tsum_eq_sum hE_wsupp, setIntegral_finset_sum _ fun α _ => hE_wint α]
    have hpt_lower : ∀ x ∈ Ioc (M + 3) (K : ℝ),
        2 * (x ^ 2 - 4 * x) * planckWeight ξ x ≤
          ∑ α ∈ channelsUpTo K, planckWeight ξ x * E α x := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      set Lx : ℕ := Nat.floor x - 2
      have hx5 : 5 < x := by linarith [hx.1]
      have hfl5 : 5 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
      have hLx_le_K : Lx ≤ K := by have : Nat.floor x ≤ K := Nat.floor_le_of_le hx.2; omega
      have hLx_ge : x - 3 ≤ (Lx : ℝ) := by
        have hfl := Nat.lt_floor_add_one x
        have hcast : (Lx : ℝ) = (Nat.floor x : ℝ) - 2 := by
          dsimp only [Lx]; rw [Nat.cast_sub (by omega)]; norm_num
        linarith
      have hactive : ∀ α ∈ channelsUpTo Lx, E α x = 1 := by
        intro α hα
        rw [mem_channelsUpTo] at hα
        have hαK : α ∈ channelsUpTo K := mem_channelsUpTo.mpr (hα.trans hLx_le_K)
        have ha_lt : aCut α.ell < x := by
          dsimp only [aCut]; rw [max_lt_iff]
          refine ⟨?_, by linarith [hx.1]⟩
          have h1 : (α.ell : ℝ) ≤ (Lx : ℝ) := by exact_mod_cast hα
          have h2 : (Lx : ℝ) ≤ x - 2 := by
            have hfl_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0.le
            have hcast : (Lx : ℝ) = (Nat.floor x : ℝ) - 2 := by
              dsimp only [Lx]; rw [Nat.cast_sub (by omega)]; norm_num
            linarith
          linarith
        simp [E, hαK, ha_lt]
      have hsub : channelsUpTo Lx ⊆ channelsUpTo K := fun α hα =>
        mem_channelsUpTo.mpr ((mem_channelsUpTo.mp hα).trans hLx_le_K)
      have hsum_ge : (∑ α ∈ channelsUpTo Lx, planckWeight ξ x * E α x) ≤
          ∑ α ∈ channelsUpTo K, planckWeight ξ x * E α x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun α _ _ =>
          mul_nonneg (planckWeight_nonneg hξ hx0) (by dsimp only [E]; split_ifs <;> norm_num)
      have hsum_Lx : (∑ α ∈ channelsUpTo Lx, planckWeight ξ x * E α x) =
          (2 * (Lx : ℝ) * ((Lx : ℝ) + 2)) * planckWeight ξ x := by
        have h1 : (∑ α ∈ channelsUpTo Lx, planckWeight ξ x * E α x) =
            ∑ α ∈ channelsUpTo Lx, planckWeight ξ x :=
          Finset.sum_congr rfl fun α hα => by rw [hactive α hα, mul_one]
        rw [h1, sum_channelsUpTo_deg_pol Lx (fun _ _ => planckWeight ξ x)]
        have h2 : (∑ n ∈ Finset.range Lx,
            (2 * ((n + 1 : ℕ) : ℝ) + 1) * (planckWeight ξ x + planckWeight ξ x)) =
            (∑ n ∈ Finset.range Lx, (2 * ((n + 1 : ℕ) : ℝ) + 1) * 2) * planckWeight ξ x := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ => by ring
        rw [h2, sum_two_mul_deg]
      have hquad : 2 * (x ^ 2 - 4 * x) ≤ 2 * (Lx : ℝ) * ((Lx : ℝ) + 2) := by
        have hLx_nn : 0 ≤ (Lx : ℝ) := Nat.cast_nonneg Lx; nlinarith
      calc 2 * (x ^ 2 - 4 * x) * planckWeight ξ x
          ≤ (2 * (Lx : ℝ) * ((Lx : ℝ) + 2)) * planckWeight ξ x :=
            mul_le_mul_of_nonneg_right hquad (planckWeight_nonneg hξ hx0)
        _ = ∑ α ∈ channelsUpTo Lx, planckWeight ξ x * E α x := hsum_Lx.symm
        _ ≤ ∑ α ∈ channelsUpTo K, planckWeight ξ x * E α x := hsum_ge
    have hint_sum : IntegrableOn (fun x => ∑ α ∈ channelsUpTo K, planckWeight ξ x * E α x) (Ioi (0 : ℝ)) :=
      integrableOn_finset_sum _ fun α _ => hE_wint α
    have hint_sq := integrableOn_planckWeight_mul_sq ξ hξ
    have hint_x := integrableOn_x_mul_planckWeight hξ
    have hIoc_sub : Ioc (M + 3) (K : ℝ) ⊆ Ioi (0 : ℝ) := fun x hx =>
      lt_trans (by linarith : (0 : ℝ) < M + 3) hx.1
    have hint_low : IntegrableOn (fun x => 2 * (x ^ 2 - 4 * x) * planckWeight ξ x) (Ioc (M + 3) (K : ℝ)) := by
      have h1 : IntegrableOn (fun x => 2 * (x ^ 2 * planckWeight ξ x) - 8 * (x * planckWeight ξ x))
          (Ioc (M + 3) (K : ℝ)) :=
        IntegrableOn.mono_set ((hint_sq.const_mul 2).sub (hint_x.const_mul 8)) hIoc_sub
      exact h1.congr_fun (fun x _ => by ring) measurableSet_Ioc
    have hobj_ge1 : (∫ x in Ioc (M + 3) (K : ℝ), 2 * (x ^ 2 - 4 * x) * planckWeight ξ x) ≤
        ∫ x in Ioi (0 : ℝ), (∑ α ∈ channelsUpTo K, planckWeight ξ x * E α x) := by
      calc (∫ x in Ioc (M + 3) (K : ℝ), 2 * (x ^ 2 - 4 * x) * planckWeight ξ x)
          ≤ ∫ x in Ioc (M + 3) (K : ℝ), (∑ α ∈ channelsUpTo K, planckWeight ξ x * E α x) :=
            setIntegral_mono_on hint_low (hint_sum.mono_set hIoc_sub) measurableSet_Ioc hpt_lower
        _ ≤ ∫ x in Ioi (0 : ℝ), (∑ α ∈ channelsUpTo K, planckWeight ξ x * E α x) := by
            refine setIntegral_mono_set hint_sum ?_ (Eventually.of_forall hIoc_sub)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact Finset.sum_nonneg fun α _ =>
              mul_nonneg (planckWeight_nonneg hξ hx) (by dsimp only [E]; split_ifs <;> norm_num)
    have hsq_split : (∫ x in Ioi (0 : ℝ), x ^ 2 * planckWeight ξ x) =
        (∫ x in Ioc 0 (M + 3), x ^ 2 * planckWeight ξ x) +
        (∫ x in Ioc (M + 3) (K : ℝ), x ^ 2 * planckWeight ξ x) +
        (∫ x in Ioi (K : ℝ), x ^ 2 * planckWeight ξ x) := by
      have h1 : Ioi (0 : ℝ) = Ioc 0 (M + 3) ∪ Ioi (M + 3) :=
        (Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ M + 3)).symm
      have h2 : Ioi (M + 3) = Ioc (M + 3) (K : ℝ) ∪ Ioi (K : ℝ) :=
        (Ioc_union_Ioi_eq_Ioi hM3_lt_K.le).symm
      rw [h1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_sq.mono_set Ioc_subset_Ioi_self)
        (hint_sq.mono_set (Ioi_subset_Ioi (by linarith)))]
      rw [h2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_sq.mono_set hIoc_sub)
        (hint_sq.mono_set (Ioi_subset_Ioi (by linarith)))]
      ring
    have herr1 : (∫ x in Ioc 0 (M + 3), x ^ 2 * planckWeight ξ x) ≤ (M + 3) ^ 3 * ξ := by
      have hdom : IntegrableOn (fun _ : ℝ => (M + 3) ^ 2 * ξ) (Ioc 0 (M + 3)) :=
        integrableOn_const (by simp)
      calc (∫ x in Ioc 0 (M + 3), x ^ 2 * planckWeight ξ x)
          ≤ ∫ _x in Ioc 0 (M + 3), (M + 3) ^ 2 * ξ :=
            setIntegral_mono_on (hint_sq.mono_set Ioc_subset_Ioi_self) hdom measurableSet_Ioc
              fun x hx => mul_le_mul (pow_le_pow_left₀ hx.1.le hx.2 2) (planckWeight_le_xi hξ hx.1)
                (planckWeight_nonneg hξ hx.1) (by positivity)
        _ = (M + 3) ^ 3 * ξ := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
    have herr2 : (∫ x in Ioi (K : ℝ), x ^ 2 * planckWeight ξ x) ≤
        256 * ξ ^ 4 * Real.exp (-(ξ ^ 2 - 1) / (4 * ξ)) := by
      have hdom : IntegrableOn (fun x : ℝ => 64 * ξ ^ 3 * Real.exp (-(1 / (4 * ξ)) * x)) (Ioi (K : ℝ)) :=
        (integrableOn_exp_neg_mul_Ioi (by positivity) (K : ℝ)).const_mul (64 * ξ ^ 3)
      have hle : (∫ x in Ioi (K : ℝ), x ^ 2 * planckWeight ξ x) ≤
          ∫ x in Ioi (K : ℝ), 64 * ξ ^ 3 * Real.exp (-(1 / (4 * ξ)) * x) := by
        refine setIntegral_mono_on (hint_sq.mono_set (Ioi_subset_Ioi (by linarith))) hdom measurableSet_Ioi
          fun x hx => ?_
        have hx0 : 0 < x := lt_trans (by linarith) hx
        have h1 : (x / (4 * ξ)) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (x / (4 * ξ)) :=
          Real.pow_div_factorial_le_exp (x / (4 * ξ)) (by positivity) 2
        have h2 : x ^ 2 ≤ 32 * ξ ^ 2 * Real.exp (x / (4 * ξ)) := by
          have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
          rw [hfac] at h1
          have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 32 * ξ ^ 2)
          have hmul : 32 * ξ ^ 2 * ((x / (4 * ξ)) ^ 2 / 2) = x ^ 2 := by field_simp; ring
          linarith
        have h3 := planckWeight_le_exp hξ hx0
        have hexp : Real.exp (x / (4 * ξ)) * Real.exp (-x / (2 * ξ)) =
            Real.exp (-(1 / (4 * ξ)) * x) := by rw [← Real.exp_add]; congr 1; ring
        calc x ^ 2 * planckWeight ξ x
            ≤ (32 * ξ ^ 2 * Real.exp (x / (4 * ξ))) * (2 * ξ * Real.exp (-x / (2 * ξ))) :=
              mul_le_mul h2 h3 (planckWeight_nonneg hξ hx0) (by positivity)
          _ = 64 * ξ ^ 3 * (Real.exp (x / (4 * ξ)) * Real.exp (-x / (2 * ξ))) := by ring
          _ = 64 * ξ ^ 3 * Real.exp (-(1 / (4 * ξ)) * x) := by rw [hexp]
      refine hle.trans ?_
      rw [integral_const_mul, integral_exp_neg_mul_Ioi (by positivity) (K : ℝ)]
      have harg_le : -(1 / (4 * ξ)) * (K : ℝ) ≤ -(ξ ^ 2 - 1) / (4 * ξ) := by
        have := mul_le_mul_of_nonpos_left hK_ge.le
          (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (4 * ξ)))
        linarith [show -(1 / (4 * ξ)) * (ξ ^ 2 - 1) = -(ξ ^ 2 - 1) / (4 * ξ) by ring]
      have hexp_le : Real.exp (-(1 / (4 * ξ)) * (K : ℝ)) ≤ Real.exp (-(ξ ^ 2 - 1) / (4 * ξ)) :=
        Real.exp_le_exp.mpr harg_le
      have hsimp : 64 * ξ ^ 3 * (Real.exp (-(ξ ^ 2 - 1) / (4 * ξ)) / (1 / (4 * ξ))) =
          256 * ξ ^ 4 * Real.exp (-(ξ ^ 2 - 1) / (4 * ξ)) := by field_simp; ring
      rw [← hsimp]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hexp_le (by positivity)) (by positivity)
    have herr3 : (∫ x in Ioc (M + 3) (K : ℝ), x * planckWeight ξ x) ≤ 32 * ξ ^ 3 := by
      have hdom : IntegrableOn (fun x : ℝ => 8 * ξ ^ 2 * Real.exp (-(1 / (4 * ξ)) * x)) (Ioi (0 : ℝ)) :=
        (integrableOn_exp_neg_mul_Ioi (by positivity) 0).const_mul (8 * ξ ^ 2)
      calc (∫ x in Ioc (M + 3) (K : ℝ), x * planckWeight ξ x)
          ≤ ∫ x in Ioi (0 : ℝ), x * planckWeight ξ x := by
            refine setIntegral_mono_set hint_x ?_ (Eventually.of_forall hIoc_sub)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact mul_nonneg hx.le (planckWeight_nonneg hξ hx)
        _ ≤ ∫ x in Ioi (0 : ℝ), 8 * ξ ^ 2 * Real.exp (-(1 / (4 * ξ)) * x) := by
            refine setIntegral_mono_on hint_x hdom measurableSet_Ioi fun x hx => ?_
            have h1 : x / (4 * ξ) ≤ Real.exp (x / (4 * ξ)) := by
              linarith [Real.add_one_le_exp (x / (4 * ξ))]
            have h2 : x ≤ 4 * ξ * Real.exp (x / (4 * ξ)) := by
              have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * ξ)
              have hmul : 4 * ξ * (x / (4 * ξ)) = x := by field_simp
              linarith
            have h3 := planckWeight_le_exp hξ hx
            have hexp : Real.exp (x / (4 * ξ)) * Real.exp (-x / (2 * ξ)) =
                Real.exp (-(1 / (4 * ξ)) * x) := by rw [← Real.exp_add]; congr 1; ring
            calc x * planckWeight ξ x
                ≤ (4 * ξ * Real.exp (x / (4 * ξ))) * (2 * ξ * Real.exp (-x / (2 * ξ))) :=
                  mul_le_mul h2 h3 (planckWeight_nonneg hξ hx) (by positivity)
              _ = 8 * ξ ^ 2 * (Real.exp (x / (4 * ξ)) * Real.exp (-x / (2 * ξ))) := by ring
              _ = 8 * ξ ^ 2 * Real.exp (-(1 / (4 * ξ)) * x) := by rw [hexp]
        _ = 32 * ξ ^ 3 := by
            rw [integral_const_mul, integral_exp_neg_mul_Ioi (by positivity) 0]
            simp only [mul_zero, Real.exp_zero]; field_simp; ring
    have hlow_eval : (∫ x in Ioc (M + 3) (K : ℝ), 2 * (x ^ 2 - 4 * x) * planckWeight ξ x) =
        2 * (∫ x in Ioc (M + 3) (K : ℝ), x ^ 2 * planckWeight ξ x) -
        8 * (∫ x in Ioc (M + 3) (K : ℝ), x * planckWeight ξ x) := by
      have hcongr : EqOn (fun x => 2 * (x ^ 2 - 4 * x) * planckWeight ξ x)
          (fun x => 2 * (x ^ 2 * planckWeight ξ x) - 8 * (x * planckWeight ξ x))
          (Ioc (M + 3) (K : ℝ)) := fun x _ => by ring
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        integral_sub ((hint_sq.mono_set hIoc_sub).const_mul 2) ((hint_x.mono_set hIoc_sub).const_mul 8),
        integral_const_mul, integral_const_mul]
    have hfinal_val : 2 * ((Real.pi ^ 4 / 15) * ξ ^ 4) - 2 * ((M + 3) ^ 3 * ξ) -
        2 * (256 * ξ ^ 4 * Real.exp (-(ξ ^ 2 - 1) / (4 * ξ))) - 8 * (32 * ξ ^ 3) ≤
        unifPrimalRaw (planckWeight ξ) B Pi_val := by
      have hsq_val := integral_planckWeight_mul_sq ξ hξ
      linarith [hE_obj_le, hsum_int_eq, hobj_ge1, hlow_eval, hsq_split, herr1, herr2, herr3]
    unfold PsiUnifPrimal
    calc L ξ
        = (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) *
          (2 * ((Real.pi ^ 4 / 15) * ξ ^ 4) - 2 * ((M + 3) ^ 3 * ξ) -
            2 * (256 * ξ ^ 4 * Real.exp (-(ξ ^ 2 - 1) / (4 * ξ))) - 8 * (32 * ξ ^ 3)) := by
          dsimp only [L, M]; field_simp; ring
      _ ≤ (15 / (2 * Real.pi ^ 4 * ξ ^ 4)) * unifPrimalRaw (planckWeight ξ) B Pi_val :=
          mul_le_mul_of_nonneg_left hfinal_val (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    exact hUpper_ge ξ hξ

/-- **Theorem 4(iii), Part 2**: Small-`ξ` slopes `60 M_5/π^3` and `30 M_5/π^3`,
`PsiUnifDual ≤ Psi`, and `PsiUnifDual → 1` as `ξ → ∞`. -/
theorem thm4_part_iii_small_xi_and_large_xi (hIn : Thm4Inputs) :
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · set D : Finset MultipoleChannel := channelsUpTo 1
    have hD_card : D.card = 6 := by
      have h1 := sum_channelsUpTo_deg_pol 1 (fun _ _ => (1 : ℝ))
      norm_num at h1; exact_mod_cast h1
    have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
    have ht := psiUnifDual_small_xi_tendsto budgetGen (Or.inl rfl) (8 * Real.pi)
      (by positivity) D hD_ne
      (fun α hα => by have hle := mem_channelsUpTo.mp hα; have hge := α.ell_pos; omega)
      (fun α _ => by simp [budgetGen])
      (by rw [hD_card]; push_cast; linarith [Real.pi_pos])
    convert ht using 2; field_simp; ring
  · set D : Finset MultipoleChannel :=
      (Finset.univ : Finset (Fin 3)).image (fun i => mkChannel 0 i .TM)
    have hD_card : D.card = 3 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij; have := channelEquiv.symm.injective hij; simpa using this
    have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
    have ht := psiUnifDual_small_xi_tendsto budgetNonMag (Or.inr rfl) (4 * Real.pi)
      (by positivity) D hD_ne
      (fun α hα => by
        simp only [D, Finset.mem_image, Finset.mem_univ, true_and] at hα
        rcases hα with ⟨i, rfl⟩; rfl)
      (fun α hα => by
        simp only [D, Finset.mem_image, Finset.mem_univ, true_and] at hα
        rcases hα with ⟨i, rfl⟩; simp [budgetNonMag])
      (by rw [hD_card]; push_cast; linarith [Real.pi_pos])
    convert ht using 2; field_simp; ring
  · intro ξ Pi_val hξ hPi
    exact ⟨psiUnifDual_le_psiGen hξ hPi, psiUnifDual_le_psiNonMag hξ hPi⟩
  · intro Pi_val hPi
    exact ⟨psiUnifPrimal_large_xi_tendsto hIn budgetGen (Or.inl rfl) hPi
             PsiGen hIn.psiGen_tendsto_one (fun ξ hξ => psiUnifDual_le_psiGen hξ hPi),
           psiUnifPrimal_large_xi_tendsto hIn budgetNonMag (Or.inr rfl) hPi
             PsiNonMag hIn.psiNonMag_tendsto_one (fun ξ hξ => psiUnifDual_le_psiNonMag hξ hPi)⟩

end FiniteStefanBoltzmann
