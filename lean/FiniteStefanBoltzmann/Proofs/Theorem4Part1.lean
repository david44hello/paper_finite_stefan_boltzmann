-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FiniteStefanBoltzmann.Defs
import FiniteStefanBoltzmann.Proofs.PlanckIntegrals
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic

/-!
# Theorem 4 Parts (i-a), (i-b), (iii) (`T^5` Ceiling), and Corollary 4.1

This file proves:
1. `thm4_part_ia_purcell_sum_rule` — Nonlinear global Purcell polarizability sum rule
   `HasPurcellBudget (Π / 2)` for both `channelEmissivity` and `channelAbsorptivity` from
   directional `PurcellSohlInput` (deriving the orientation-averaged VSW optical theorem via
   finite-multipole truncation `L → ∞` on a general probability space `(Ω, μ)`, trace averaging
   from supplied moments, quadratic unitarity `1 - Re S_{αα} ≥ 1 - √(1 - e_α)`, Tonelli, and
   `x = k R` change of variables).
2. `thm4_part_ib_bounding_sphere_caps` — Bounding-sphere polarizability trace caps
   `Tr α_e ≤ 12π R^3`, `Tr α_m ≤ 12π R^3`, `Π/2 ≤ 4π` derived from unevaluated Green's first
   identities and explicit sphere surface integration (`StaticPolarizabilityInput`), and
   `Tr α_m ≤ 0`, `Π/2 ≤ 2π` from real-Laplace magnetostatic equations (`NonMagStaticInput`).
3. `thm4_part_iii_shape_t5_direct` — Direct all-temperature shape-dependent `T^5` ceiling from
   `HasPurcellBudget (trAlphaSum / (6 R^3))` and `pow_five_div_exp_sub_one_le_M5`.
4. `corollary_4_1_thinfilm_ceiling_proof` — Complete proof of Corollary 4.1
   (`corollary_4_1_thinfilm_ceiling`).
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology
open Filter MeasureTheory Set

/-! ### Section 1: Countability, Measurability, and Scaling Helpers -/

private lemma countable_multipoleChannel : Countable MultipoleChannel := by
  let f : MultipoleChannel → ℕ × ℤ × Bool :=
    fun α => (α.ell, α.m, match α.pol with | .TM => true | .TE => false)
  refine Function.Injective.countable (f := f) ?_
  intro a b hab
  cases a with | mk ell1 h1 m1 hm1 pol1 =>
  cases b with | mk ell2 h2 m2 hm2 pol2 =>
  simp only [f, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl, hpol⟩
  cases pol1 <;> cases pol2 <;> simp at hpol ⊢

private lemma measurable_ennreal_tsum {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {f : ι → α → ENNReal} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑' i : ι, f i x) := by
  have heq : (fun x => ∑' i : ι, f i x) = fun x => ⨆ s : Finset ι, ∑ i ∈ s, f i x := by
    ext x; exact tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ => hf i

private lemma measurable_tsum_of_nonneg {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {f : ι → α → ℝ} (hf_meas : ∀ i, Measurable (f i)) (hf_nonneg : ∀ i x, 0 ≤ f i x) :
    Measurable (fun x => ∑' i : ι, f i x) := by
  have heq : (fun x => ∑' i : ι, f i x) =
      (fun x => (∑' i : ι, ENNReal.ofReal (f i x)).toReal) := by
    ext x
    by_cases hs : Summable (fun i : ι => f i x)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hf_nonneg i x) hs,
        ENNReal.toReal_ofReal (tsum_nonneg fun i => hf_nonneg i x)]
    · rw [tsum_eq_zero_of_not_summable hs]
      have htop : (∑' i : ι, ENNReal.ofReal (f i x)) = ⊤ := by
        by_contra hne
        have hsum_nn : Summable (fun i : ι => (ENNReal.ofReal (f i x)).toReal) :=
          ENNReal.summable_toReal hne
        have hsum' : Summable (fun i : ι => f i x) :=
          hsum_nn.congr fun i => ENNReal.toReal_ofReal (hf_nonneg i x)
        exact hs hsum'
      rw [htop, ENNReal.toReal_top]
  rw [heq]
  exact (measurable_ennreal_tsum fun i => (hf_meas i).ennreal_ofReal).ennreal_toReal

private lemma ae_comp_mul_right_Ioi {a : ℝ} (ha : 0 < a) {P : ℝ → Prop}
    (hP : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), P x) :
    ∀ᵐ k : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), P (k * a) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at hP ⊢
  rw [ae_iff] at hP ⊢
  have hsub : {k : ℝ | ¬ (k ∈ Ioi (0 : ℝ) → P (k * a))} =
      (fun k : ℝ => a * k) ⁻¹' {x : ℝ | ¬ (x ∈ Ioi (0 : ℝ) → P x)} := by
    ext k
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi, not_imp, mul_comm k a]
    constructor
    · rintro ⟨hk, hnp⟩
      exact ⟨mul_pos ha hk, hnp⟩
    · rintro ⟨hak, hnp⟩
      exact ⟨(mul_pos_iff_of_pos_left ha).mp hak, hnp⟩
  rw [hsub, Real.volume_preimage_mul_left ha.ne', hP, mul_zero]

private lemma setLIntegral_Ioi_comp_mul_right {a : ℝ} (ha : 0 < a) {f : ℝ → ENNReal}
    (hf : Measurable f) :
    (∫⁻ x in Ioi (0 : ℝ), f x) =
      ENNReal.ofReal a * ∫⁻ k in Ioi (0 : ℝ), f (k * a) := by
  have hind : (fun k : ℝ => (Ioi (0 : ℝ)).indicator f (a * k)) =
      (Ioi (0 : ℝ)).indicator (fun k : ℝ => f (k * a)) := by
    ext k
    by_cases hk : 0 < k
    · have hak : 0 < a * k := mul_pos ha hk
      simp [Set.indicator_of_mem, mem_Ioi, hk, hak, mul_comm]
    · have hak : ¬ (0 < a * k) := fun h => hk ((mul_pos_iff_of_pos_left ha).mp h)
      simp [Set.indicator_of_notMem, mem_Ioi, hk, hak]
  have hmap : Measure.map (fun k : ℝ => a * k) volume = ENNReal.ofReal a⁻¹ • volume := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul a) hs, smul_apply, smul_eq_mul,
      Real.volume_preimage_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha)]
  have hlint := lintegral_map (μ := volume) (f := (Ioi (0 : ℝ)).indicator f)
    (hf.indicator measurableSet_Ioi) (measurable_const_mul a)
  rw [hmap, lintegral_smul_measure] at hlint
  simp only [hind, lintegral_indicator measurableSet_Ioi, smul_eq_mul] at hlint
  calc (∫⁻ x in Ioi (0 : ℝ), f x)
      = ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * ∫⁻ x in Ioi (0 : ℝ), f x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal a * ∫⁻ k in Ioi (0 : ℝ), f (k * a) := by
        rw [← hlint]

private lemma integrable_finset_sum' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {μ : Measure α} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {μ : Measure α} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### Section 2: VSH Hilbert Space Identities and Quadratic Unitarity -/

private lemma inner_basisVec_left (α : MultipoleChannel) (v : VSHSpace) :
    @inner ℂ VSHSpace _ (basisVec α) v = v α := by
  unfold basisVec
  rw [lp.inner_single_left]
  simp

private lemma norm_basisVec (α : MultipoleChannel) : ‖basisVec α‖ = 1 := by
  simp [basisVec, lp.norm_single]

private lemma vsh_norm_sq_eq_tsum (v : VSHSpace) :
    Summable (fun β : MultipoleChannel => ‖v β‖ ^ 2) ∧
      ‖v‖ ^ 2 = ∑' β : MultipoleChannel, ‖v β‖ ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hsum : Summable (fun β : MultipoleChannel => ‖v β‖ ^ (2 : ℝ)) :=
    (lp.memℓp v).summable hp
  have hnorm : ‖v‖ ^ (2 : ℝ) = ∑' β : MultipoleChannel, ‖v β‖ ^ (2 : ℝ) :=
    lp.norm_rpow_eq_tsum hp v
  have hcongr : (fun β : MultipoleChannel => ‖v β‖ ^ (2 : ℝ)) =
      (fun β : MultipoleChannel => ‖v β‖ ^ 2) := by
    ext β; exact Real.rpow_two ‖v β‖
  rw [hcongr] at hsum hnorm
  rw [Real.rpow_two] at hnorm
  exact ⟨hsum, hnorm⟩

private lemma channelEmissivity_eq_absorptivity_adjoint
    (T : VSHSpace →L[ℂ] VSHSpace) (α : MultipoleChannel) :
    channelEmissivity T α = channelAbsorptivity T.adjoint α := by
  unfold channelEmissivity channelAbsorptivity
  congr 1
  refine tsum_congr fun β => ?_
  have h1 : @inner ℂ VSHSpace _ (basisVec α) (T (basisVec β)) =
      @inner ℂ VSHSpace _ (T.adjoint (basisVec α)) (basisVec β) :=
    (ContinuousLinearMap.adjoint_inner_left T (basisVec β) (basisVec α)).symm
  have h2 : @inner ℂ VSHSpace _ (T.adjoint (basisVec α)) (basisVec β) =
      starRingEnd ℂ (@inner ℂ VSHSpace _ (basisVec β) (T.adjoint (basisVec α))) :=
    (inner_conj_symm (T.adjoint (basisVec α)) (basisVec β)).symm
  rw [h1, h2, RCLike.norm_conj]

private lemma channelAbsorptivity_bounds
    {T : VSHSpace →L[ℂ] VSHSpace} (hT : ‖T‖ ≤ 1) (α : MultipoleChannel) :
    0 ≤ channelAbsorptivity T α ∧
      channelAbsorptivity T α ≤ 1 ∧
      ‖@inner ℂ VSHSpace _ (basisVec α) (T (basisVec α))‖ ^ 2 ≤
        1 - channelAbsorptivity T α := by
  have hterm : (fun β : MultipoleChannel =>
      ‖@inner ℂ VSHSpace _ (basisVec β) (T (basisVec α))‖ ^ 2) =
      (fun β : MultipoleChannel => ‖(T (basisVec α)) β‖ ^ 2) := by
    ext β; rw [inner_basisVec_left]
  obtain ⟨hsum, hnorm_sq⟩ := vsh_norm_sq_eq_tsum (T (basisVec α))
  have htsum_eq : (∑' β : MultipoleChannel,
      ‖@inner ℂ VSHSpace _ (basisVec β) (T (basisVec α))‖ ^ 2) =
      ‖T (basisVec α)‖ ^ 2 := by
    rw [hterm, ← hnorm_sq]
  have hnorm_le : ‖T (basisVec α)‖ ≤ 1 := by
    calc ‖T (basisVec α)‖ ≤ ‖T‖ * ‖basisVec α‖ := T.le_opNorm (basisVec α)
      _ = ‖T‖ := by rw [norm_basisVec, mul_one]
      _ ≤ 1 := hT
  have hsq_le : ‖T (basisVec α)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (T (basisVec α))]
  have hdiag : ‖@inner ℂ VSHSpace _ (basisVec α) (T (basisVec α))‖ ^ 2 ≤
      ‖T (basisVec α)‖ ^ 2 := by
    rw [← htsum_eq, hterm]
    rw [inner_basisVec_left]
    exact hsum.le_tsum α (fun β _ => sq_nonneg _)
  unfold channelAbsorptivity
  rw [htsum_eq]
  refine ⟨by linarith, by nlinarith [norm_nonneg (T (basisVec α))], by linarith⟩

private lemma channelEmissivity_bounds
    {T : VSHSpace →L[ℂ] VSHSpace} (hT : ‖T‖ ≤ 1) (α : MultipoleChannel) :
    0 ≤ channelEmissivity T α ∧
      channelEmissivity T α ≤ 1 ∧
      ‖@inner ℂ VSHSpace _ (basisVec α) (T (basisVec α))‖ ^ 2 ≤
        1 - channelEmissivity T α := by
  have hTadj : ‖T.adjoint‖ ≤ 1 := by
    simpa [ContinuousLinearMap.adjoint.norm_map] using hT
  obtain ⟨h0, h1, hdiag⟩ := channelAbsorptivity_bounds hTadj α
  rw [channelEmissivity_eq_absorptivity_adjoint]
  have hdiag_eq : ‖@inner ℂ VSHSpace _ (basisVec α) (T (basisVec α))‖ =
      ‖@inner ℂ VSHSpace _ (basisVec α) (T.adjoint (basisVec α))‖ := by
    have h1' : @inner ℂ VSHSpace _ (basisVec α) (T (basisVec α)) =
        @inner ℂ VSHSpace _ (T.adjoint (basisVec α)) (basisVec α) :=
      (ContinuousLinearMap.adjoint_inner_left T (basisVec α) (basisVec α)).symm
    have h2' : @inner ℂ VSHSpace _ (T.adjoint (basisVec α)) (basisVec α) =
        starRingEnd ℂ (@inner ℂ VSHSpace _ (basisVec α) (T.adjoint (basisVec α))) :=
      (inner_conj_symm (T.adjoint (basisVec α)) (basisVec α)).symm
    rw [h1', h2', RCLike.norm_conj]
  rw [hdiag_eq]
  exact ⟨h0, h1, hdiag⟩

private lemma one_sub_sqrt_le_one_sub_re
    {z : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hz : ‖z‖ ^ 2 ≤ 1 - y) :
    0 ≤ 1 - Real.sqrt (1 - y) ∧ 1 - Real.sqrt (1 - y) ≤ 1 - z.re := by
  have hsq : Real.sqrt (1 - y) ≤ 1 := by
    calc Real.sqrt (1 - y) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hnorm_le : ‖z‖ ≤ Real.sqrt (1 - y) := by
    rw [← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt hz
  have hre : z.re ≤ Real.sqrt (1 - y) := le_trans (Complex.re_le_norm z) hnorm_le
  exact ⟨by linarith, by linarith⟩

/-! ### Section 3: Theorem 4 Part (i-a) — Nonlinear Purcell Sum Rule -/

/-- Membership characterization for the finite multipole truncation `multipoleShellUpTo L`. -/
private lemma mem_multipoleShellUpTo {L : ℕ} {α : MultipoleChannel} :
    α ∈ multipoleShellUpTo L ↔ α.ell ≤ L := by
  unfold multipoleShellUpTo
  constructor
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨ℓ, hℓ, hm⟩
    rcases Finset.mem_biUnion.mp hm with ⟨m, _, hpol⟩
    split_ifs at hpol with hc
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpol
      rcases hpol with rfl | rfl <;> exact (Finset.mem_Icc.mp hℓ).2
    · exact absurd hpol (Finset.notMem_empty _)
  · intro hL
    refine Finset.mem_biUnion.mpr ⟨α.ell, Finset.mem_Icc.mpr ⟨α.ell_pos, hL⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨α.m, Finset.mem_Icc.mpr (by have := α.m_le; omega), ?_⟩
    have hc : 1 ≤ α.ell ∧ α.m.natAbs ≤ α.ell := ⟨α.ell_pos, α.m_le⟩
    simp only [hc]
    cases α with
    | mk ell ell_pos m m_le pol =>
      cases pol <;> simp

/-- Derive the orientation-averaged VSW optical theorem and `μ`-integrability of `sigmaExtDir · k`
for a.e. `k > 0` from finite-multipole truncation convergence `L → ∞` (`dir_optical`) and supplied
normalized incident-wave covariance (`aInc_schur`), without assuming double-series absolute
summability. -/
private lemma optical_theorem_of_purcellSohl
    (R : ℝ) (S : ℝ → VSHSpace →L[ℂ] VSHSpace)
    (alphaE alphaM alphaEM alphaME : Fin 3 → Fin 3 → ℝ)
    (hS_norm : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖S x‖ ≤ 1)
    (hPS : PurcellSohlInput R S alphaE alphaM alphaEM alphaME) :
    ∀ᵐ k : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      Integrable (fun ω => hPS.sigmaExtDir ω k) hPS.μ ∧
      HasSum
        (fun α : MultipoleChannel =>
          1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re)
        ((k ^ 2 / Real.pi) * (∫ ω, hPS.sigmaExtDir ω k ∂hPS.μ)) := by
  let _ : MeasurableSpace hPS.Ω := hPS.instMeas
  let _ : IsProbabilityMeasure hPS.μ := hPS.instProb
  have _ : Countable MultipoleChannel := countable_multipoleChannel
  have hS_norm_k : ∀ᵐ k : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖S (k * R)‖ ≤ 1 :=
    ae_comp_mul_right_Ioi hPS.R_pos hS_norm
  filter_upwards [hPS.dir_optical, hS_norm_k, ae_restrict_mem measurableSet_Ioi]
    with k hopt hSk hk_pos
  have hk : 0 < k := hk_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  set T : MultipoleChannel → MultipoleChannel → ℂ := fun α β =>
    (if α = β then (1 : ℂ) else 0) - @inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec β))
  set extTrunc : ℕ → hPS.Ω → ℝ := fun L ω =>
    ∑ α ∈ multipoleShellUpTo L, ∑ β ∈ multipoleShellUpTo L, (star (hPS.aInc ω α) * T α β * hPS.aInc ω β).re
  set target : hPS.Ω → ℝ := fun ω => (k ^ 2 / (2 * Real.pi)) * hPS.sigmaExtDir ω k
  have hterm_int : ∀ α β : MultipoleChannel,
      Integrable (fun ω => (star (hPS.aInc ω α) * T α β * hPS.aInc ω β).re) hPS.μ := by
    intro α β
    have hrew : (fun ω => star (hPS.aInc ω α) * T α β * hPS.aInc ω β) =
        fun ω => T α β * (star (hPS.aInc ω α) * hPS.aInc ω β) := by
      ext ω; ring
    have hg : Integrable (fun ω => star (hPS.aInc ω α) * T α β * hPS.aInc ω β) hPS.μ := by
      rw [hrew]; exact (hPS.aInc_int α β).const_mul (T α β)
    exact Complex.reCLM.integrable_comp hg
  have hterm_eval : ∀ α β : MultipoleChannel,
      (∫ ω, (star (hPS.aInc ω α) * T α β * hPS.aInc ω β).re ∂hPS.μ) =
        if α = β then (1 / 2 : ℝ) * (T α α).re else 0 := by
    intro α β
    have hrew : (fun ω => (star (hPS.aInc ω α) * T α β * hPS.aInc ω β).re) =
        fun ω => Complex.reCLM (T α β * (star (hPS.aInc ω α) * hPS.aInc ω β)) := by
      ext ω; simp only [Complex.reCLM_apply]; congr 1; ring
    rw [hrew, ContinuousLinearMap.integral_comp_comm Complex.reCLM
      ((hPS.aInc_int α β).const_mul (T α β)), integral_const_mul, hPS.aInc_schur α β]
    by_cases h : α = β
    · rw [ite_eq_left h, ite_eq_left h, h]
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im]
      ring
    · simp [h, Complex.reCLM_apply]
  have hint_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → hPS.Ω → ℝ),
      (∀ i ∈ s, Integrable (F i) hPS.μ) →
      Integrable (fun ω => ∑ i ∈ s, F i ω) hPS.μ ∧
        (∫ ω, ∑ i ∈ s, F i ω ∂hPS.μ) = ∑ i ∈ s, ∫ ω, F i ω ∂hPS.μ := by
    intro ι s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_int : Integrable (F a) hPS.μ := hF a (Finset.mem_insert_self a s)
      have ⟨hs_int, hs_eq⟩ := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hfun : (fun ω => ∑ i ∈ insert a s, F i ω) = fun ω => F a ω + ∑ i ∈ s, F i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hfun]
      refine ⟨ha_int.add hs_int, ?_⟩
      rw [integral_add ha_int hs_int, hs_eq, Finset.sum_insert ha]
  have hext_int : ∀ L : ℕ, Integrable (extTrunc L) hPS.μ := fun L =>
    (hint_sum (multipoleShellUpTo L) _ fun α _ =>
      (hint_sum (multipoleShellUpTo L) _ fun β _ => hterm_int α β).1).1
  have hext_eval : ∀ L : ℕ,
      (∫ ω, extTrunc L ω ∂hPS.μ) =
        (1 / 2 : ℝ) * ∑ α ∈ multipoleShellUpTo L,
          (1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re) := by
    intro L
    simp only [extTrunc]
    rw [(hint_sum (multipoleShellUpTo L) _ fun α _ =>
      (hint_sum (multipoleShellUpTo L) _ fun β _ => hterm_int α β).1).2]
    have hinner : ∀ α ∈ multipoleShellUpTo L,
        (∫ ω, ∑ β ∈ multipoleShellUpTo L, (star (hPS.aInc ω α) * T α β * hPS.aInc ω β).re ∂hPS.μ) =
          (1 / 2 : ℝ) * (1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re) := by
      intro α hα
      rw [(hint_sum (multipoleShellUpTo L) _ fun β _ => hterm_int α β).2]
      simp_rw [hterm_eval]
      rw [Finset.sum_ite_eq (multipoleShellUpTo L) α, ite_eq_left hα]
      simp [T]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  -- Integrability of target (and sigmaExtDir · k) from uniform a.e. approximation at ε = 1
  have hsig_meas_k : Measurable (fun ω => hPS.sigmaExtDir ω k) :=
    hPS.sigmaExt_meas.comp (measurable_id.prodMk measurable_const)
  have htarget_int : Integrable target hPS.μ := by
    obtain ⟨L1, hL1⟩ := hopt 1 one_pos
    have hbound : ∀ᵐ ω ∂hPS.μ, ‖target ω‖ ≤ ‖extTrunc L1 ω‖ + 1 := by
      filter_upwards [hL1 L1 le_rfl] with ω hω
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at *
      have htri : |target ω| ≤ |extTrunc L1 ω| + |extTrunc L1 ω - target ω| := by
        have := abs_sub_abs_le_abs_sub (target ω) (extTrunc L1 ω)
        rw [abs_sub_comm] at this
        linarith
      linarith
    have hdom_int : Integrable (fun ω => ‖extTrunc L1 ω‖ + (1 : ℝ)) hPS.μ :=
      (hext_int L1).norm.add (integrable_const 1)
    exact hdom_int.mono' ((hsig_meas_k.const_mul _).aestronglyMeasurable) hbound
  have hscale_pos : 0 < k ^ 2 / (2 * Real.pi) := by positivity
  have hsig_int : Integrable (fun ω => hPS.sigmaExtDir ω k) hPS.μ := by
    have hdiv := htarget_int.const_mul (k ^ 2 / (2 * Real.pi))⁻¹
    exact hdiv.congr (Eventually.of_forall fun ω => by
      simp only [target, inv_mul_cancel_left₀ hscale_pos.ne'])
  -- Limit of integrals: ∫ extTrunc L → ∫ target as L → ∞
  have hlim_int : Tendsto (fun L : ℕ => ∫ ω, extTrunc L ω ∂hPS.μ) atTop (𝓝 (∫ ω, target ω ∂hPS.μ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨L0, hL0⟩ := hopt (ε / 2) (by linarith)
    refine ⟨L0, fun L hL => ?_⟩
    rw [Real.dist_eq, ← integral_sub (hext_int L) htarget_int]
    calc |∫ ω, (extTrunc L ω - target ω) ∂hPS.μ|
        ≤ ∫ ω, |extTrunc L ω - target ω| ∂hPS.μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, (ε / 2 : ℝ) ∂hPS.μ := by
          refine integral_mono_ae ((hext_int L).sub htarget_int).abs (integrable_const (ε / 2)) ?_
          exact hL0 L hL
      _ = ε / 2 := by simp [Measure.real, measure_univ]
      _ < ε := by linarith
  -- Nonnegativity of diagonal terms 1 - Re S_{αα}(k R) from ‖S(k R)‖ ≤ 1
  have hdiag_nn : ∀ α : MultipoleChannel,
      0 ≤ 1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re := by
    intro α
    have h1 : (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re ≤
        ‖@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))‖ := Complex.re_le_norm _
    have h2 : ‖@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))‖ ≤ 1 := by
      have hop : ‖S (k * R) (basisVec α)‖ ≤ 1 := by
        calc ‖S (k * R) (basisVec α)‖ ≤ ‖S (k * R)‖ * ‖basisVec α‖ := (S (k * R)).le_opNorm _
          _ = ‖S (k * R)‖ := by rw [norm_basisVec, mul_one]
          _ ≤ 1 := hSk
      calc ‖@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))‖
          ≤ ‖basisVec α‖ * ‖S (k * R) (basisVec α)‖ := norm_inner_le_norm _ _
        _ = ‖S (k * R) (basisVec α)‖ := by rw [norm_basisVec, one_mul]
        _ ≤ 1 := hop
    linarith
  have hlim_sum : Tendsto
      (fun L : ℕ => ∑ α ∈ multipoleShellUpTo L,
        (1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re))
      atTop (𝓝 ((k ^ 2 / Real.pi) * ∫ ω, hPS.sigmaExtDir ω k ∂hPS.μ)) := by
    have h2 := hlim_int.const_mul 2
    have hfun : (fun L : ℕ => 2 * ∫ ω, extTrunc L ω ∂hPS.μ) =
        fun L : ℕ => ∑ α ∈ multipoleShellUpTo L,
          (1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re) := by
      ext L; rw [hext_eval L]; ring
    have hrhs : 2 * ∫ ω, target ω ∂hPS.μ =
        (k ^ 2 / Real.pi) * ∫ ω, hPS.sigmaExtDir ω k ∂hPS.μ := by
      simp only [target, integral_const_mul]; ring
    rwa [hfun, hrhs] at h2
  -- Monotone nonneg partial sums over exhausting finsets multipoleShellUpTo L yield HasSum
  have hmono_L : Monotone (fun L : ℕ => ∑ α ∈ multipoleShellUpTo L,
      (1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re)) := by
    intro L1 L2 h12
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun α hα => ?_) (fun α _ _ => hdiag_nn α)
    exact mem_multipoleShellUpTo.mpr (le_trans (mem_multipoleShellUpTo.mp hα) h12)
  have hle_lim : ∀ L : ℕ,
      (∑ α ∈ multipoleShellUpTo L,
        (1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re)) ≤
        (k ^ 2 / Real.pi) * ∫ ω, hPS.sigmaExtDir ω k ∂hPS.μ :=
    fun L => ge_of_tendsto hlim_sum (eventually_atTop.mpr ⟨L, fun m hm => hmono_L hm⟩)
  have hsummable : Summable (fun α : MultipoleChannel =>
      1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re) := by
    refine summable_of_sum_le (c := (k ^ 2 / Real.pi) * ∫ ω, hPS.sigmaExtDir ω k ∂hPS.μ)
      hdiag_nn fun F => ?_
    set L : ℕ := F.sup (fun α => α.ell)
    have hsub : F ⊆ multipoleShellUpTo L := fun α hα =>
      mem_multipoleShellUpTo.mpr (Finset.le_sup (f := fun α : MultipoleChannel => α.ell) hα)
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun α _ _ => hdiag_nn α) (hle_lim L)
  have htsum_eq : (∑' α : MultipoleChannel,
      (1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re)) =
      (k ^ 2 / Real.pi) * ∫ ω, hPS.sigmaExtDir ω k ∂hPS.μ := by
    apply le_antisymm
    · refine hsummable.tsum_le_of_sum_le fun F => ?_
      set L : ℕ := F.sup (fun α => α.ell)
      have hsub : F ⊆ multipoleShellUpTo L := fun α hα =>
        mem_multipoleShellUpTo.mpr (Finset.le_sup (f := fun α : MultipoleChannel => α.ell) hα)
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun α _ _ => hdiag_nn α) (hle_lim L)
    · exact le_of_tendsto hlim_sum (Eventually.of_forall fun L =>
        hsummable.sum_le_tsum (multipoleShellUpTo L) fun α _ => hdiag_nn α)
  refine ⟨hsig_int, ?_⟩
  rw [← htsum_eq]
  exact hsummable.hasSum

/-- Average the directional Sohl--Gustafsson--Kristensson (2007) sum rule over the general `SO(3)`
probability space `(Ω, μ)` via Tonelli's theorem, proving off-diagonal and chiral/bianisotropic
cross-term cancellation and exact `1/3 Tr` averaging. -/
private lemma avg_dir_sum_rule_lintegral
    (R : ℝ) (S : ℝ → VSHSpace →L[ℂ] VSHSpace)
    (alphaE alphaM alphaEM alphaME : Fin 3 → Fin 3 → ℝ)
    (hPS : PurcellSohlInput R S alphaE alphaM alphaEM alphaME)
    (hopt : ∀ᵐ k : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      Integrable (fun ω => hPS.sigmaExtDir ω k) hPS.μ ∧
      HasSum
        (fun α : MultipoleChannel =>
          1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re)
        ((k ^ 2 / Real.pi) * (∫ ω, hPS.sigmaExtDir ω k ∂hPS.μ))) :
    0 ≤ (Real.pi / 6) * ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) ∧
    (∫⁻ k in Ioi (0 : ℝ),
        ENNReal.ofReal ((∫ ω, hPS.sigmaExtDir ω k ∂hPS.μ) / k ^ 2)) ≤
      ENNReal.ofReal ((Real.pi / 6) * ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i))) := by
  let _ : MeasurableSpace hPS.Ω := hPS.instMeas
  let _ : IsProbabilityMeasure hPS.μ := hPS.instProb
  have hpi : 0 < Real.pi := Real.pi_pos
  set Q : hPS.Ω → ℝ := fun ω =>
    ∑ i : Fin 3, ∑ j : Fin 3,
      (hPS.eVec ω i * alphaE i j * hPS.eVec ω j +
       hPS.hVec ω i * alphaM i j * hPS.hVec ω j +
       hPS.eVec ω i * alphaEM i j * hPS.hVec ω j +
       hPS.hVec ω i * alphaME i j * hPS.eVec ω j)
  have hterm_int : ∀ i j : Fin 3, Integrable (fun ω =>
      hPS.eVec ω i * alphaE i j * hPS.eVec ω j +
      hPS.hVec ω i * alphaM i j * hPS.hVec ω j +
      hPS.eVec ω i * alphaEM i j * hPS.hVec ω j +
      hPS.hVec ω i * alphaME i j * hPS.eVec ω j) hPS.μ := by
    intro i j
    have h1 : Integrable (fun ω => hPS.eVec ω i * alphaE i j * hPS.eVec ω j) hPS.μ := by
      have := (hPS.eVec_int i j).const_mul (alphaE i j)
      exact this.congr (Eventually.of_forall fun ω => by ring)
    have h2 : Integrable (fun ω => hPS.hVec ω i * alphaM i j * hPS.hVec ω j) hPS.μ := by
      have := (hPS.hVec_int i j).const_mul (alphaM i j)
      exact this.congr (Eventually.of_forall fun ω => by ring)
    have h3 : Integrable (fun ω => hPS.eVec ω i * alphaEM i j * hPS.hVec ω j) hPS.μ := by
      have := (hPS.eh_int i j).const_mul (alphaEM i j)
      exact this.congr (Eventually.of_forall fun ω => by ring)
    have h4 : Integrable (fun ω => hPS.hVec ω i * alphaME i j * hPS.eVec ω j) hPS.μ := by
      have := (hPS.eh_int j i).const_mul (alphaME i j)
      exact this.congr (Eventually.of_forall fun ω => by ring)
    exact ((h1.add h2).add h3).add h4
  have hQ_int : Integrable Q hPS.μ :=
    integrable_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ => hterm_int i j
  have hQ_integral : (∫ ω, Q ω ∂hPS.μ) =
      (1 / 3 : ℝ) * ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) := by
    have h1 : (∫ ω, Q ω ∂hPS.μ) = ∑ i : Fin 3, ∑ j : Fin 3,
        (alphaE i j * (∫ ω, hPS.eVec ω i * hPS.eVec ω j ∂hPS.μ) +
         alphaM i j * (∫ ω, hPS.hVec ω i * hPS.hVec ω j ∂hPS.μ) +
         alphaEM i j * (∫ ω, hPS.eVec ω i * hPS.hVec ω j ∂hPS.μ) +
         alphaME i j * (∫ ω, hPS.eVec ω j * hPS.hVec ω i ∂hPS.μ)) := by
      simp only [Q]
      rw [integral_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ => hterm_int i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum' _ fun j _ => hterm_int i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi1 : Integrable (fun ω => hPS.eVec ω i * alphaE i j * hPS.eVec ω j) hPS.μ :=
        ((hPS.eVec_int i j).const_mul (alphaE i j)).congr (Eventually.of_forall fun ω => by ring)
      have hi2 : Integrable (fun ω => hPS.hVec ω i * alphaM i j * hPS.hVec ω j) hPS.μ :=
        ((hPS.hVec_int i j).const_mul (alphaM i j)).congr (Eventually.of_forall fun ω => by ring)
      have hi3 : Integrable (fun ω => hPS.eVec ω i * alphaEM i j * hPS.hVec ω j) hPS.μ :=
        ((hPS.eh_int i j).const_mul (alphaEM i j)).congr (Eventually.of_forall fun ω => by ring)
      have hi4 : Integrable (fun ω => hPS.hVec ω i * alphaME i j * hPS.eVec ω j) hPS.μ :=
        ((hPS.eh_int j i).const_mul (alphaME i j)).congr (Eventually.of_forall fun ω => by ring)
      have hi12 : Integrable (fun ω => hPS.eVec ω i * alphaE i j * hPS.eVec ω j +
          hPS.hVec ω i * alphaM i j * hPS.hVec ω j) hPS.μ := hi1.add hi2
      have hi123 : Integrable (fun ω => hPS.eVec ω i * alphaE i j * hPS.eVec ω j +
          hPS.hVec ω i * alphaM i j * hPS.hVec ω j +
          hPS.eVec ω i * alphaEM i j * hPS.hVec ω j) hPS.μ := hi12.add hi3
      rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2]
      have he1 : (∫ ω, hPS.eVec ω i * alphaE i j * hPS.eVec ω j ∂hPS.μ) =
          alphaE i j * ∫ ω, hPS.eVec ω i * hPS.eVec ω j ∂hPS.μ := by
        rw [← integral_const_mul]; congr 1; ext ω; ring
      have he2 : (∫ ω, hPS.hVec ω i * alphaM i j * hPS.hVec ω j ∂hPS.μ) =
          alphaM i j * ∫ ω, hPS.hVec ω i * hPS.hVec ω j ∂hPS.μ := by
        rw [← integral_const_mul]; congr 1; ext ω; ring
      have he3 : (∫ ω, hPS.eVec ω i * alphaEM i j * hPS.hVec ω j ∂hPS.μ) =
          alphaEM i j * ∫ ω, hPS.eVec ω i * hPS.hVec ω j ∂hPS.μ := by
        rw [← integral_const_mul]; congr 1; ext ω; ring
      have he4 : (∫ ω, hPS.hVec ω i * alphaME i j * hPS.eVec ω j ∂hPS.μ) =
          alphaME i j * ∫ ω, hPS.eVec ω j * hPS.hVec ω i ∂hPS.μ := by
        rw [← integral_const_mul]; congr 1; ext ω; ring
      rw [he1, he2, he3, he4]
    rw [h1]
    simp_rw [hPS.eVec_moment, hPS.hVec_moment, hPS.eh_moment]
    simp only [mul_zero, add_zero, mul_ite, mul_zero]
    simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hQ_nonneg_ae : ∀ᵐ ω ∂hPS.μ, 0 ≤ Q ω := by
    filter_upwards [hPS.dir_sum_rule] with ω ⟨_, hle⟩
    have hint_nn : 0 ≤ ∫ k in Ioi (0 : ℝ), hPS.sigmaExtDir ω k / k ^ 2 :=
      integral_nonneg fun k => div_nonneg (hPS.sigmaExt_nonneg ω k) (sq_nonneg k)
    exact le_trans (mul_nonneg (by positivity) hint_nn) hle
  have hQ_int_nonneg : 0 ≤ ∫ ω, Q ω ∂hPS.μ := integral_nonneg_of_ae hQ_nonneg_ae
  have hrhs_nonneg : 0 ≤ (Real.pi / 6) * ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) := by
    have : (Real.pi / 6) * ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) =
        (Real.pi / 2) * ∫ ω, Q ω ∂hPS.μ := by rw [hQ_integral]; ring
    rw [this]; exact mul_nonneg (by positivity) hQ_int_nonneg
  refine ⟨hrhs_nonneg, ?_⟩
  have hmeas_prod : Measurable (fun p : hPS.Ω × ℝ =>
      ENNReal.ofReal (hPS.sigmaExtDir p.1 p.2 / p.2 ^ 2)) :=
    (hPS.sigmaExt_meas.div (measurable_snd.pow_const 2)).ennreal_ofReal
  have hlhs_eq : (∫⁻ k in Ioi (0 : ℝ),
      ENNReal.ofReal ((∫ ω, hPS.sigmaExtDir ω k ∂hPS.μ) / k ^ 2)) =
      ∫⁻ k in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (hPS.sigmaExtDir ω k / k ^ 2) ∂hPS.μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hopt, ae_restrict_mem measurableSet_Ioi] with k ⟨hsig_int, _⟩ hk_pos
    have hdiv_int : Integrable (fun ω => hPS.sigmaExtDir ω k / k ^ 2) hPS.μ :=
      hsig_int.div_const (k ^ 2)
    have hdiv_nn : ∀ᵐ ω ∂hPS.μ, 0 ≤ hPS.sigmaExtDir ω k / k ^ 2 :=
      Eventually.of_forall fun ω => div_nonneg (hPS.sigmaExt_nonneg ω k) (sq_nonneg k)
    rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int hdiv_nn, integral_div]
  rw [hlhs_eq, ← lintegral_prod_symm _ hmeas_prod.aemeasurable,
    lintegral_prod _ hmeas_prod.aemeasurable]
  calc (∫⁻ ω, (∫⁻ k in Ioi (0 : ℝ), ENNReal.ofReal (hPS.sigmaExtDir ω k / k ^ 2)) ∂hPS.μ)
      ≤ ∫⁻ ω, ENNReal.ofReal ((Real.pi / 2) * Q ω) ∂hPS.μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hPS.dir_sum_rule] with ω ⟨hint, hle⟩
        have hnn : ∀ᵐ k : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
            0 ≤ hPS.sigmaExtDir ω k / k ^ 2 :=
          Eventually.of_forall fun k => div_nonneg (hPS.sigmaExt_nonneg ω k) (sq_nonneg k)
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        have hcancel : (Real.pi / 2) * ((2 / Real.pi) *
            ∫ k in Ioi (0 : ℝ), hPS.sigmaExtDir ω k / k ^ 2) =
            ∫ k in Ioi (0 : ℝ), hPS.sigmaExtDir ω k / k ^ 2 := by
          field_simp [hpi.ne']
        linarith
    _ = ENNReal.ofReal (∫ ω, (Real.pi / 2) * Q ω ∂hPS.μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hQ_int.const_mul _)
          (hQ_nonneg_ae.mono fun _ h => mul_nonneg (by positivity) h)]
    _ = ENNReal.ofReal ((Real.pi / 6) * ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i))) := by
        rw [integral_const_mul, hQ_integral]
        congr 1; ring

private lemma purcell_budget_of_domination
    (R : ℝ) (S : ℝ → VSHSpace →L[ℂ] VSHSpace)
    (alphaE alphaM alphaEM alphaME : Fin 3 → Fin 3 → ℝ)
    (hS_norm : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖S x‖ ≤ 1)
    (hPS : PurcellSohlInput R S alphaE alphaM alphaEM alphaME)
    (e : MultipoleChannel → ℝ → ℝ)
    (he_meas : ∀ α : MultipoleChannel, Measurable (e α))
    (he_dom : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ α : MultipoleChannel, 0 ≤ e α x ∧ e α x ≤ 1 ∧
        1 - Real.sqrt (1 - e α x) ≤
          1 - (@inner ℂ VSHSpace _ (basisVec α) (S x (basisVec α))).re) :
    HasPurcellBudget
      ((((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) / (3 * R ^ 3)) / 2) e := by
  let _ : MeasurableSpace hPS.Ω := hPS.instMeas
  let _ : IsProbabilityMeasure hPS.μ := hPS.instProb
  have : Countable MultipoleChannel := countable_multipoleChannel
  have hR : 0 < R := hPS.R_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  let sigmaExtAvg : ℝ → ℝ := fun k => ∫ ω, hPS.sigmaExtDir ω k ∂hPS.μ
  have hopt_all := optical_theorem_of_purcellSohl R S alphaE alphaM alphaEM alphaME hS_norm hPS
  obtain ⟨havg_rhs_nn, havg_lint⟩ :=
    avg_dir_sum_rule_lintegral R S alphaE alphaM alphaEM alphaME hPS hopt_all
  let g : MultipoleChannel → ℝ → ℝ := fun α x => (1 - Real.sqrt (1 - e α x)) / x ^ 4
  have hg_meas : ∀ α : MultipoleChannel, Measurable (g α) := fun α =>
    (measurable_const.sub
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub (he_meas α)))).div
      (measurable_id.pow_const 4)
  have hg_nonneg_ae : ∀ α : MultipoleChannel,
      ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g α x := by
    intro α
    filter_upwards [he_dom, ae_restrict_mem measurableSet_Ioi] with x hx hx_pos
    obtain ⟨h0, h1, _⟩ := hx α
    have hsq : Real.sqrt (1 - e α x) ≤ 1 := by
      calc Real.sqrt (1 - e α x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    exact div_nonneg (by linarith) (pow_nonneg (le_of_lt hx_pos) 4)
  have he_dom_k : ∀ᵐ k : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ α : MultipoleChannel, 0 ≤ e α (k * R) ∧ e α (k * R) ≤ 1 ∧
        1 - Real.sqrt (1 - e α (k * R)) ≤
          1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re :=
    ae_comp_mul_right_Ioi hR he_dom
  have hpointwise_k : ∀ᵐ k : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ sigmaExtAvg k / k ^ 2 ∧
      (∑' α : MultipoleChannel, ENNReal.ofReal (g α (k * R))) ≤
        ENNReal.ofReal ((1 / (Real.pi * R ^ 4)) * (sigmaExtAvg k / k ^ 2)) := by
    filter_upwards [he_dom_k, hopt_all, ae_restrict_mem measurableSet_Ioi]
      with k hk ⟨_, hopt⟩ hk_pos
    have hk' : 0 < k := hk_pos
    have hterm_nonneg : ∀ α : MultipoleChannel,
        0 ≤ 1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re := by
      intro α
      obtain ⟨h0, h1, hle⟩ := hk α
      have hsq : Real.sqrt (1 - e α (k * R)) ≤ 1 := by
        calc Real.sqrt (1 - e α (k * R)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
      linarith
    have hsum_nonneg : 0 ≤ (k ^ 2 / Real.pi) * sigmaExtAvg k :=
      hopt.nonneg hterm_nonneg
    have hsig_nonneg : 0 ≤ sigmaExtAvg k := by
      have hk2pi : 0 < k ^ 2 / Real.pi := div_pos (pow_pos hk' 2) hpi
      exact nonneg_of_mul_nonneg_right hsum_nonneg hk2pi
    have hsig_div_nonneg : 0 ≤ sigmaExtAvg k / k ^ 2 :=
      div_nonneg hsig_nonneg (pow_nonneg hk'.le 2)
    refine ⟨hsig_div_nonneg, ?_⟩
    have hdiv_pos : 0 < (k * R) ^ 4 := pow_pos (mul_pos hk' hR) 4
    have hopt_div : HasSum
        (fun α : MultipoleChannel =>
          (1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re) / (k * R) ^ 4)
        ((1 / (Real.pi * R ^ 4)) * (sigmaExtAvg k / k ^ 2)) := by
      have h1 := hopt.div_const ((k * R) ^ 4)
      have heq : (k ^ 2 / Real.pi) * sigmaExtAvg k / (k * R) ^ 4 =
          (1 / (Real.pi * R ^ 4)) * (sigmaExtAvg k / k ^ 2) := by
        field_simp [hk'.ne', hR.ne', hpi.ne']
      rwa [heq] at h1
    calc (∑' α : MultipoleChannel, ENNReal.ofReal (g α (k * R)))
        ≤ ∑' α : MultipoleChannel, ENNReal.ofReal
            ((1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re) / (k * R) ^ 4) := by
          refine tsum_le_tsum (fun α => ENNReal.ofReal_le_ofReal ?_)
          exact div_le_div_of_nonneg_right (hk α).2.2 hdiv_pos.le
      _ = ENNReal.ofReal (∑' α : MultipoleChannel,
            (1 - (@inner ℂ VSHSpace _ (basisVec α) (S (k * R) (basisVec α))).re) / (k * R) ^ 4) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun α => div_nonneg (hterm_nonneg α) hdiv_pos.le) hopt_div.summable).symm
      _ = ENNReal.ofReal ((1 / (Real.pi * R ^ 4)) * (sigmaExtAvg k / k ^ 2)) := by
          rw [hopt_div.tsum_eq]
  set rhs : ℝ := (((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) / (3 * R ^ 3)) / 2
  have hrhs_eq : (1 / (Real.pi * R ^ 3)) * ((Real.pi / 6) *
      ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i))) = rhs := by
    simp only [rhs]
    field_simp [hpi.ne', hR.ne']
    ring
  have hrhs_nonneg : 0 ≤ rhs := by
    rw [← hrhs_eq]
    exact mul_nonneg (by positivity) havg_rhs_nn
  have htsum_lint : (∑' α : MultipoleChannel, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g α x)) ≤
      ENNReal.ofReal rhs := by
    calc (∑' α : MultipoleChannel, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g α x))
        = ∫⁻ x in Ioi (0 : ℝ), ∑' α : MultipoleChannel, ENNReal.ofReal (g α x) :=
          (lintegral_tsum fun α => (hg_meas α).ennreal_ofReal.aemeasurable).symm
      _ = ENNReal.ofReal R *
            ∫⁻ k in Ioi (0 : ℝ), ∑' α : MultipoleChannel, ENNReal.ofReal (g α (k * R)) :=
          setLIntegral_Ioi_comp_mul_right hR
            (measurable_ennreal_tsum fun α => (hg_meas α).ennreal_ofReal)
      _ ≤ ENNReal.ofReal R *
            ∫⁻ k in Ioi (0 : ℝ), ENNReal.ofReal ((1 / (Real.pi * R ^ 4)) * (sigmaExtAvg k / k ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (lintegral_mono_ae (hpointwise_k.mono fun _ hk => hk.2)) zero_le
      _ = ENNReal.ofReal R *
            (ENNReal.ofReal (1 / (Real.pi * R ^ 4)) *
              ∫⁻ k in Ioi (0 : ℝ), ENNReal.ofReal (sigmaExtAvg k / k ^ 2)) := by
          congr 1
          have hrew : (fun k : ℝ => ENNReal.ofReal ((1 / (Real.pi * R ^ 4)) * (sigmaExtAvg k / k ^ 2))) =
              fun k : ℝ => ENNReal.ofReal (1 / (Real.pi * R ^ 4)) * ENNReal.ofReal (sigmaExtAvg k / k ^ 2) := by
            ext k; exact ENNReal.ofReal_mul (by positivity)
          rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal R *
            (ENNReal.ofReal (1 / (Real.pi * R ^ 4)) *
              ENNReal.ofReal ((Real.pi / 6) * ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)))) := by
          gcongr
      _ = ENNReal.ofReal rhs := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← hrhs_eq]
          field_simp [hR.ne', hpi.ne']
  have hg_int : ∀ α : MultipoleChannel, IntegrableOn (g α) (Ioi (0 : ℝ)) := by
    intro α
    refine ⟨(hg_meas α).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (∫⁻ x in Ioi (0 : ℝ), ‖g α x‖ₑ) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g α x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg_nonneg_ae α] with x hx
      exact Real.eNorm_eq_ofReal hx
    rw [hnorm]
    calc (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g α x))
        ≤ ∑' β : MultipoleChannel, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g β x) :=
          le_tsum (f := fun β : MultipoleChannel => ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g β x)) α
      _ ≤ ENNReal.ofReal rhs := htsum_lint
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hint_nonneg : ∀ α : MultipoleChannel, 0 ≤ ∫ x in Ioi (0 : ℝ), g α x := fun α =>
    integral_nonneg_of_ae (hg_nonneg_ae α)
  have hofReal_eq : ∀ α : MultipoleChannel,
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), g α x) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g α x) := fun α =>
    ofReal_integral_eq_lintegral_ofReal (hg_int α) (hg_nonneg_ae α)
  have htsum_ofReal_le : (∑' α : MultipoleChannel, ENNReal.ofReal (∫ x in Ioi (0 : ℝ), g α x)) ≤
      ENNReal.ofReal rhs := by
    simp_rw [hofReal_eq]
    exact htsum_lint
  have htsum_ne_top : (∑' α : MultipoleChannel, ENNReal.ofReal (∫ x in Ioi (0 : ℝ), g α x)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_ofReal_le
  have hsummable : Summable (fun α : MultipoleChannel => ∫ x in Ioi (0 : ℝ), g α x) :=
    (ENNReal.summable_toReal htsum_ne_top).congr fun α => ENNReal.toReal_ofReal (hint_nonneg α)
  have htsum_le : (∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), g α x) ≤ rhs := by
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nonneg,
      ENNReal.ofReal_tsum_of_nonneg hint_nonneg hsummable]
    exact htsum_ofReal_le
  refine ⟨fun α => ⟨he_meas α, ?_⟩, hg_int, hsummable, htsum_le⟩
  filter_upwards [he_dom] with x hx
  exact ⟨(hx α).1, (hx α).2.1⟩

/-- **Theorem 4 Part (i-a):** Nonlinear Purcell sum rule `HasPurcellBudget (Π / 2)` for both
`channelEmissivity` and `channelAbsorptivity`, derived from directional `PurcellSohlInput`
(chiral/bianisotropic cross-term cancellation, `1/3 Tr` frame averaging, quadratic unitarity,
Tonelli, and `x = k R` scaling). -/
theorem thm4_part_ia_purcell_sum_rule
    (R : ℝ) (S : ℝ → VSHSpace →L[ℂ] VSHSpace)
    (alphaE alphaM alphaEM alphaME : Fin 3 → Fin 3 → ℝ)
    (hS_norm : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖S x‖ ≤ 1)
    (hS_meas : ∀ α β : MultipoleChannel,
      Measurable (fun x : ℝ => @inner ℂ VSHSpace _ (basisVec α) (S x (basisVec β))))
    (hPS : PurcellSohlInput R S alphaE alphaM alphaEM alphaME) :
    let Pi_val : ℝ := ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) / (3 * R ^ 3)
    HasPurcellBudget (Pi_val / 2) (fun α x => channelEmissivity (S x) α) ∧
    HasPurcellBudget (Pi_val / 2) (fun α x => channelAbsorptivity (S x) α) := by
  have : Countable MultipoleChannel := countable_multipoleChannel
  have he_meas : ∀ α : MultipoleChannel, Measurable (fun x : ℝ => channelEmissivity (S x) α) := by
    intro α
    unfold channelEmissivity
    exact measurable_const.sub (measurable_tsum_of_nonneg
      (fun β => (hS_meas α β).norm.pow_const 2) (fun β x => sq_nonneg _))
  have ha_meas : ∀ α : MultipoleChannel, Measurable (fun x : ℝ => channelAbsorptivity (S x) α) := by
    intro α
    unfold channelAbsorptivity
    exact measurable_const.sub (measurable_tsum_of_nonneg
      (fun β => (hS_meas β α).norm.pow_const 2) (fun β x => sq_nonneg _))
  have he_dom : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ α : MultipoleChannel,
        0 ≤ channelEmissivity (S x) α ∧ channelEmissivity (S x) α ≤ 1 ∧
        1 - Real.sqrt (1 - channelEmissivity (S x) α) ≤
          1 - (@inner ℂ VSHSpace _ (basisVec α) (S x (basisVec α))).re := by
    filter_upwards [hS_norm] with x hx α
    obtain ⟨h0, h1, hz⟩ := channelEmissivity_bounds hx α
    exact ⟨h0, h1, (one_sub_sqrt_le_one_sub_re h0 hz).2⟩
  have ha_dom : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ α : MultipoleChannel,
        0 ≤ channelAbsorptivity (S x) α ∧ channelAbsorptivity (S x) α ≤ 1 ∧
        1 - Real.sqrt (1 - channelAbsorptivity (S x) α) ≤
          1 - (@inner ℂ VSHSpace _ (basisVec α) (S x (basisVec α))).re := by
    filter_upwards [hS_norm] with x hx α
    obtain ⟨h0, h1, hz⟩ := channelAbsorptivity_bounds hx α
    exact ⟨h0, h1, (one_sub_sqrt_le_one_sub_re h0 hz).2⟩
  exact ⟨purcell_budget_of_domination R S alphaE alphaM alphaEM alphaME hS_norm hPS _ he_meas he_dom,
    purcell_budget_of_domination R S alphaE alphaM alphaEM alphaME hS_norm hPS _ ha_meas ha_dom⟩

/-! ### Section 4: Theorem 4 Part (i-b) — Bounding-Sphere Polarizability Caps -/

theorem trM_nonpos_of_nonMagStatic
    {alphaM : Fin 3 → Fin 3 → ℝ} (hNM : NonMagStaticInput alphaM) :
    (∑ i : Fin 3, alphaM i i) ≤ 0 := by
  let _ := hNM.instNormed
  let _ := hNM.instInner
  have hdiag : ∀ i : Fin 3, alphaM i i ≤ 0 := by
    intro i
    have hle_s : ∀ s : ℝ, 0 < s → hNM.alphaM_s s i i ≤ 0 := by
      intro s hs
      obtain ⟨E0, Esc, Hsc, Jind, hdip, hibp, hconst⟩ := hNM.magnetostatic_eq s hs i
      set Etot : hNM.E_space := E0 + Esc
      -- Derive the exact eddy-current identity: -α_m(s)_{ii} = ‖H_sc‖^2 + s^2 * epsExcess s Ẽ
      have hinner_add : @inner ℝ hNM.E_space hNM.instInner.toInner Etot Jind =
          @inner ℝ hNM.E_space hNM.instInner.toInner E0 Jind +
          @inner ℝ hNM.E_space hNM.instInner.toInner Esc Jind :=
        inner_add_left E0 Esc Jind
      have hed : -(hNM.alphaM_s s i i) = ‖Hsc‖ ^ 2 + s ^ 2 * hNM.epsExcess s Etot := by
        linarith
      have h1 : 0 ≤ s ^ 2 * hNM.epsExcess s Etot :=
        mul_nonneg (sq_nonneg s) (hNM.epsExcess_nonneg s hs Etot)
      have h2 : 0 ≤ ‖Hsc‖ ^ 2 := sq_nonneg _
      linarith
    exact le_of_tendsto (hNM.alphaM_tendsto i)
      (eventually_mem_nhdsWithin.mono fun s hs => hle_s s hs)
  calc (∑ i : Fin 3, alphaM i i) ≤ ∑ _i : Fin 3, (0 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
    _ = 0 := by simp

/-- Explicit radial normal derivative of the PEC sphere potential
`φ_PEC(r, θ) = (-r + R^3 / r^2) cos θ` at `r = R` is `-3 cos θ`. -/
private lemma deriv_phiPEC_at_R {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    deriv (fun r : ℝ => (-r + R ^ 3 / r ^ 2) * Real.cos θ) R = -3 * Real.cos θ := by
  have h1 : HasDerivAt (fun r : ℝ => -r) (-1) R := (hasDerivAt_id R).neg
  have hpow : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by
    simpa using (hasDerivAt_pow 2 R)
  have hdiv : HasDerivAt (fun r : ℝ => R ^ 3 / r ^ 2) (-(R ^ 3 * (2 * R)) / (R ^ 2) ^ 2) R := by
    have hinv := hpow.inv (pow_ne_zero 2 hR.ne')
    have hmul := hinv.const_mul (R ^ 3)
    convert hmul using 1
    · ext r; rw [div_eq_mul_inv]; rfl
    · ring
  have hsum : HasDerivAt (fun r : ℝ => -r + R ^ 3 / r ^ 2)
      (-1 + -(R ^ 3 * (2 * R)) / (R ^ 2) ^ 2) R := h1.add hdiv
  have hval : -1 + -(R ^ 3 * (2 * R)) / (R ^ 2) ^ 2 = -3 := by
    field_simp [hR.ne']
    ring
  rw [hval] at hsum
  exact (hsum.mul_const (Real.cos θ)).deriv

/-- Explicit sphere angular integral `∫_{(0,π)×(0,2π)} cos^2 θ sin θ dθ dφ = 4π / 3`. -/
private lemma sphere_cos_sq_sin_integral :
    (∫ p : ℝ × ℝ in Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi),
      (Real.cos p.1) ^ 2 * Real.sin p.1) = 4 * Real.pi / 3 := by
  have hprod : (∫ p : ℝ × ℝ in Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi),
      (Real.cos p.1) ^ 2 * Real.sin p.1) =
      (∫ θ in Ioo (0 : ℝ) Real.pi, (Real.cos θ) ^ 2 * Real.sin θ) *
      (∫ _φ in Ioo (0 : ℝ) (2 * Real.pi), (1 : ℝ)) := by
    have hrew : (fun p : ℝ × ℝ => (Real.cos p.1) ^ 2 * Real.sin p.1) =
        fun p : ℝ × ℝ => ((Real.cos p.1) ^ 2 * Real.sin p.1) * (1 : ℝ) := by
      ext p; ring
    rw [hrew, Measure.volume_eq_prod, ← setIntegral_prod_mul]
  rw [hprod]
  have hθ : (∫ θ in Ioo (0 : ℝ) Real.pi, (Real.cos θ) ^ 2 * Real.sin θ) = 2 / 3 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ => -((Real.cos x) ^ 3) / 3) ((Real.cos θ) ^ 2 * Real.sin θ) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => (Real.cos x) ^ 3)
          (3 * (Real.cos θ) ^ 2 * (-Real.sin θ)) θ := by
        convert (Real.hasDerivAt_cos θ).pow 3 using 1
      have h2 := h1.neg.div_const 3
      convert h2 using 1
      ring
    have hint : IntervalIntegrable (fun θ : ℝ => (Real.cos θ) ^ 2 * Real.sin θ) volume 0 Real.pi :=
      ((Real.continuous_cos.pow 2).mul Real.continuous_sin).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.cos_pi, Real.cos_zero]
    norm_num
  have hφ : (∫ _φ in Ioo (0 : ℝ) (2 * Real.pi), (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
    simp
  rw [hθ, hφ]
  ring

/-- Derive the PEC sphere comparison `4π R^3 - α = ‖gradDiff‖^2 + energy ≥ 0` directly from
unevaluated exterior and interior Green's first identities, the radial derivative of `φ_PEC`,
the explicit sphere surface integral, and orthogonality of higher spherical harmonics. -/
private lemma sphere_pec_comparison_bound
    {E_space : Type} [NormedAddCommGroup E_space]
    {R α energy : ℝ} (hR : 0 < R) (henergy : 0 ≤ energy)
    (gradDiff : E_space) (phiBdy dnPhi phiHigher : ℝ → ℝ → ℝ)
    (hintPEC : IntegrableOn (fun p : ℝ × ℝ =>
        phiBdy p.1 p.2 * deriv (fun r => (-r + R ^ 3 / r ^ 2) * Real.cos p.1) R * (R ^ 2 * Real.sin p.1))
      (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)))
    (hintPhi : IntegrableOn (fun p : ℝ × ℝ => phiBdy p.1 p.2 * dnPhi p.1 p.2 * (R ^ 2 * Real.sin p.1))
      (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)))
    (hintHigher : IntegrableOn (fun p : ℝ × ℝ => phiHigher p.1 p.2 * Real.cos p.1 * Real.sin p.1)
      (Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)))
    (hExtGreen : ‖gradDiff‖ ^ 2 = ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi),
      phiBdy p.1 p.2 * (deriv (fun r => (-r + R ^ 3 / r ^ 2) * Real.cos p.1) R - dnPhi p.1 p.2) *
        (R ^ 2 * Real.sin p.1))
    (hIntGreen : (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi),
      phiBdy p.1 p.2 * dnPhi p.1 p.2 * (R ^ 2 * Real.sin p.1)) = energy)
    (hBdyDecomp : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      phiBdy θ φ = (-R + α / (4 * Real.pi * R ^ 2)) * Real.cos θ + phiHigher θ φ)
    (hOrth : (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi),
      phiHigher p.1 p.2 * Real.cos p.1 * Real.sin p.1) = 0) :
    α ≤ 4 * Real.pi * R ^ 3 := by
  set S2 := Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) (2 * Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Step 1: Split exterior Green pairing into φ·∂_r φ_PEC minus φ·∂_r φ
  have hsplit : (∫ p in S2,
      phiBdy p.1 p.2 * (deriv (fun r => (-r + R ^ 3 / r ^ 2) * Real.cos p.1) R - dnPhi p.1 p.2) *
        (R ^ 2 * Real.sin p.1)) =
      (∫ p in S2, phiBdy p.1 p.2 * deriv (fun r => (-r + R ^ 3 / r ^ 2) * Real.cos p.1) R *
        (R ^ 2 * Real.sin p.1)) -
      (∫ p in S2, phiBdy p.1 p.2 * dnPhi p.1 p.2 * (R ^ 2 * Real.sin p.1)) := by
    rw [← integral_sub hintPEC hintPhi]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ => by ring
  -- Step 2: Explicitly evaluate ∫_{∂B_R} φ · (∂_r φ_PEC) dS = 4π R^3 - α
  have hcos_int : IntegrableOn (fun p : ℝ × ℝ => (Real.cos p.1) ^ 2 * Real.sin p.1) S2 := by
    have hcont : Continuous (fun p : ℝ × ℝ => (Real.cos p.1) ^ 2 * Real.sin p.1) :=
      ((Real.continuous_cos.comp continuous_fst).pow 2).mul (Real.continuous_sin.comp continuous_fst)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hPEC_eval : (∫ p in S2, phiBdy p.1 p.2 *
      deriv (fun r => (-r + R ^ 3 / r ^ 2) * Real.cos p.1) R * (R ^ 2 * Real.sin p.1)) =
      4 * Real.pi * R ^ 3 - α := by
    set c1 : ℝ := 3 * R ^ 3 - 3 * α / (4 * Real.pi)
    set c2 : ℝ := -3 * R ^ 2
    have hcongr : EqOn
        (fun p : ℝ × ℝ => phiBdy p.1 p.2 *
          deriv (fun r => (-r + R ^ 3 / r ^ 2) * Real.cos p.1) R * (R ^ 2 * Real.sin p.1))
        (fun p : ℝ × ℝ => c1 * ((Real.cos p.1) ^ 2 * Real.sin p.1) +
          c2 * (phiHigher p.1 p.2 * Real.cos p.1 * Real.sin p.1)) S2 := by
      intro p hp
      dsimp only
      rw [deriv_phiPEC_at_R hR p.1, hBdyDecomp p.1 hp.1 p.2 hp.2]
      simp only [c1, c2]
      field_simp [hR.ne', hpi.ne']
      ring
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr,
      integral_add (hcos_int.const_mul c1) (hintHigher.const_mul c2),
      integral_const_mul, integral_const_mul, sphere_cos_sq_sin_integral, hOrth]
    simp only [c1, mul_zero, add_zero]
    field_simp [hpi.ne']
  have hfinal : 4 * Real.pi * R ^ 3 - α = ‖gradDiff‖ ^ 2 + energy := by
    linarith
  nlinarith [sq_nonneg ‖gradDiff‖]

/-- **Theorem 4 Part (i-b):** Bounding-sphere caps `Tr α_e ≤ 12π R^3`, `Tr α_m ≤ 12π R^3`,
`Π/2 ≤ 4π` derived from unevaluated Green's first identities, explicit `φ_PEC` differentiation,
and sphere surface integration (`StaticPolarizabilityInput`), and `Tr α_m ≤ 0`, `Π/2 ≤ 2π`
derived from real-Laplace magnetostatic equations (`NonMagStaticInput`). -/
theorem thm4_part_ib_bounding_sphere_caps
    (R : ℝ) (alphaE alphaM : Fin 3 → Fin 3 → ℝ)
    (hSP : StaticPolarizabilityInput R alphaE alphaM) :
    let trE : ℝ := ∑ i : Fin 3, alphaE i i
    let trM : ℝ := ∑ i : Fin 3, alphaM i i
    let Pi_val : ℝ := (trE + trM) / (3 * R ^ 3)
    trE ≤ 12 * Real.pi * R ^ 3 ∧ trM ≤ 12 * Real.pi * R ^ 3 ∧ Pi_val / 2 ≤ 4 * Real.pi ∧
    (NonMagStaticInput alphaM → trM ≤ 0 ∧ Pi_val / 2 ≤ 2 * Real.pi) := by
  let _ := hSP.instNormed
  let _ := hSP.instInner
  have hR : 0 < R := hSP.R_pos
  have he_diag : ∀ i : Fin 3, alphaE i i ≤ 4 * Real.pi * R ^ 3 := by
    intro i
    have hle_s : ∀ s : ℝ, 0 < s → hSP.alphaE_s s i i ≤ 4 * Real.pi * R ^ 3 := by
      intro s hs
      obtain ⟨gradDiff, gradPhi, phiBdy, dnPhi, phiHigher,
        hintPEC, hintPhi, hintHigher, hExtGreen, hIntGreen, hBdyDecomp, hOrth⟩ :=
        hSP.elec_green s hs i
      exact sphere_pec_comparison_bound hR (hSP.elecEnergy_nonneg s hs gradPhi)
        gradDiff phiBdy dnPhi phiHigher hintPEC hintPhi hintHigher
        hExtGreen hIntGreen hBdyDecomp hOrth
    exact le_of_tendsto (hSP.alphaE_tendsto i)
      (eventually_mem_nhdsWithin.mono fun s hs => hle_s s hs)
  have hm_diag : ∀ i : Fin 3, alphaM i i ≤ 4 * Real.pi * R ^ 3 := by
    intro i
    have hle_s : ∀ s : ℝ, 0 < s → hSP.alphaM_s s i i ≤ 4 * Real.pi * R ^ 3 := by
      intro s hs
      obtain ⟨gradDiff, gradPsi, psiBdy, dnPsi, psiHigher,
        hintPEC, hintPsi, hintHigher, hExtGreen, hIntGreen, hBdyDecomp, hOrth⟩ :=
        hSP.mag_green s hs i
      exact sphere_pec_comparison_bound hR (hSP.magEnergy_nonneg s hs gradPsi)
        gradDiff psiBdy dnPsi psiHigher hintPEC hintPsi hintHigher
        hExtGreen hIntGreen hBdyDecomp hOrth
    exact le_of_tendsto (hSP.alphaM_tendsto i)
      (eventually_mem_nhdsWithin.mono fun s hs => hle_s s hs)
  have htrE : (∑ i : Fin 3, alphaE i i) ≤ 12 * Real.pi * R ^ 3 := by
    calc (∑ i : Fin 3, alphaE i i)
        ≤ ∑ _i : Fin 3, (4 * Real.pi * R ^ 3) := Finset.sum_le_sum fun i _ => he_diag i
      _ = 12 * Real.pi * R ^ 3 := by simp [Finset.sum_const]; ring
  have htrM : (∑ i : Fin 3, alphaM i i) ≤ 12 * Real.pi * R ^ 3 := by
    calc (∑ i : Fin 3, alphaM i i)
        ≤ ∑ _i : Fin 3, (4 * Real.pi * R ^ 3) := Finset.sum_le_sum fun i _ => hm_diag i
      _ = 12 * Real.pi * R ^ 3 := by simp [Finset.sum_const]; ring
  have h6R3 : 0 < 6 * R ^ 3 := by positivity
  have hPi4 : (((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) / (3 * R ^ 3)) / 2 ≤
      4 * Real.pi := by
    have heq : (((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) / (3 * R ^ 3)) / 2 =
        ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) / (6 * R ^ 3) := by ring
    rw [heq, div_le_iff₀ h6R3]
    linarith
  refine ⟨htrE, htrM, hPi4, fun hNM => ?_⟩
  have htrM0 : (∑ i : Fin 3, alphaM i i) ≤ 0 := trM_nonpos_of_nonMagStatic hNM
  refine ⟨htrM0, ?_⟩
  have heq : (((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) / (3 * R ^ 3)) / 2 =
      ((∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i)) / (6 * R ^ 3) := by ring
  rw [heq, div_le_iff₀ h6R3]
  linarith

/-! ### Section 5: Theorem 4 Part (iii) — Direct All-Temperature Shape-Dependent `T^5` Ceiling -/

/-- **Theorem 4 Part (iii) (`T^5` ceiling):** All-temperature shape-dependent `T^5` ceiling
proved directly from `HasPurcellBudget` and `pow_five_div_exp_sub_one_le_M5`. -/
theorem thm4_part_iii_shape_t5_direct
    (R hbar kB c T trAlphaSum : ℝ) (e : MultipoleChannel → ℝ → ℝ)
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT : 0 < T)
    (htr : 0 ≤ trAlphaSum)
    (he_purcell : HasPurcellBudget (trAlphaSum / (6 * R ^ 3)) e) :
    radiatedPower R hbar kB c T e ≤
      (M5Const / (6 * Real.pi)) * trAlphaSum * (kB * T) ^ 5 / (hbar ^ 4 * c ^ 3) := by
  have : Countable MultipoleChannel := countable_multipoleChannel
  obtain ⟨he_meas_ae, hg_int, hg_sum, hg_le⟩ := he_purcell
  have he_bounds_ae : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ α : MultipoleChannel, 0 ≤ e α x ∧ e α x ≤ 1 :=
    ae_all_iff.mpr fun α => (he_meas_ae α).2
  let g : MultipoleChannel → ℝ → ℝ := fun α x => (1 - Real.sqrt (1 - e α x)) / x ^ 4
  have hg_meas : ∀ α : MultipoleChannel, Measurable (g α) := fun α =>
    (measurable_const.sub
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub (he_meas_ae α).1))).div
      (measurable_id.pow_const 4)
  have hg_nonneg_ae : ∀ α : MultipoleChannel,
      ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g α x := by
    intro α
    filter_upwards [(he_meas_ae α).2, ae_restrict_mem measurableSet_Ioi] with x hx hx_pos
    have hsq : Real.sqrt (1 - e α x) ≤ 1 := by
      calc Real.sqrt (1 - e α x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    exact div_nonneg (by linarith) (pow_nonneg (le_of_lt hx_pos) 4)
  have hint_nonneg : ∀ α : MultipoleChannel, 0 ≤ ∫ x in Ioi (0 : ℝ), g α x := fun α =>
    integral_nonneg_of_ae (hg_nonneg_ae α)
  -- Express `∫⁻ x, ∑'_α ofReal (g α x)` via Tonelli and `HasPurcellBudget`
  have htonelli : (∫⁻ x in Ioi (0 : ℝ), ∑' α : MultipoleChannel, ENNReal.ofReal (g α x)) =
      ENNReal.ofReal (∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), g α x) := by
    rw [lintegral_tsum fun α => (hg_meas α).ennreal_ofReal.aemeasurable]
    have h1 : ∀ α : MultipoleChannel,
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g α x)) =
          ENNReal.ofReal (∫ x in Ioi (0 : ℝ), g α x) := fun α =>
      (ofReal_integral_eq_lintegral_ofReal (hg_int α) (hg_nonneg_ae α)).symm
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg hint_nonneg hg_sum]
  -- Pull back `0 ≤ e α x ≤ 1` and `∑' α, ofReal (g α x) < ⊤` to `ω ↦ ω * (R / c)`
  have hRc : 0 < R / c := div_pos hR hc
  have hsum_fin_x : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      (∑' α : MultipoleChannel, ENNReal.ofReal (g α x)) ≠ ⊤ := by
    have hlt : (∫⁻ x in Ioi (0 : ℝ), ∑' α : MultipoleChannel, ENNReal.ofReal (g α x)) < ⊤ := by
      rw [htonelli]; exact ENNReal.ofReal_lt_top
    exact (ae_lt_top (measurable_ennreal_tsum fun α => (hg_meas α).ennreal_ofReal) hlt.ne).mono
      fun _ h => h.ne
  have hgood_x : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      (∀ α : MultipoleChannel, 0 ≤ e α x ∧ e α x ≤ 1) ∧
      (∑' α : MultipoleChannel, ENNReal.ofReal (g α x)) ≠ ⊤ :=
    he_bounds_ae.and hsum_fin_x
  have hgood_ω : ∀ᵐ ω : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      (∀ α : MultipoleChannel, 0 ≤ e α (ω * (R / c)) ∧ e α (ω * (R / c)) ≤ 1) ∧
      (∑' α : MultipoleChannel, ENNReal.ofReal (g α (ω * (R / c)))) ≠ ⊤ :=
    ae_comp_mul_right_Ioi hRc hgood_x
  -- Define the radiatedPower integrand
  let F : ℝ → ℝ := fun ω =>
    (1 / (2 * Real.pi)) * modalEnergy hbar kB T ω *
      (∑' α : MultipoleChannel, e α (ω * R / c))
  -- Show `F` is a.e. nonnegative and dominated by `C * ∑'_α g α (ω * R / c)`
  let C : ℝ := (M5Const / Real.pi) * (R ^ 4 * (kB * T) ^ 5 / (hbar ^ 4 * c ^ 4))
  have hM5 : 0 < M5Const := M5Const_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hC_nonneg : 0 ≤ C := by positivity
  have hF_dom : ∀ᵐ ω : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ F ω ∧
      ENNReal.ofReal (F ω) ≤
        ENNReal.ofReal C * (∑' α : MultipoleChannel, ENNReal.ofReal (g α (ω * (R / c)))) := by
    filter_upwards [hgood_ω, ae_restrict_mem measurableSet_Ioi] with ω hω hω_pos
    have hω' : 0 < ω := hω_pos
    have hmul_eq : ω * R / c = ω * (R / c) := by ring
    obtain ⟨hbounds, hne_top⟩ := hω
    have hg_nonneg : ∀ α : MultipoleChannel, 0 ≤ g α (ω * (R / c)) := by
      intro α
      have ⟨h0, h1⟩ := hbounds α
      have hsq : Real.sqrt (1 - e α (ω * (R / c))) ≤ 1 := by
        calc Real.sqrt (1 - e α (ω * (R / c))) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
      exact div_nonneg (by linarith) (pow_nonneg (mul_pos hω' hRc).le 4)
    have hsum_g : Summable (fun α : MultipoleChannel => g α (ω * (R / c))) :=
      (ENNReal.summable_toReal hne_top).congr fun α => ENNReal.toReal_ofReal (hg_nonneg α)
    -- Pointwise `e ≤ 2 * x^4 * g`
    have hx_pos : 0 < ω * (R / c) := mul_pos hω' hRc
    have he_le_g : ∀ α : MultipoleChannel,
        e α (ω * (R / c)) ≤ 2 * (ω * (R / c)) ^ 4 * g α (ω * (R / c)) := by
      intro α
      obtain ⟨h0, h1⟩ := hbounds α
      have hsq_nonneg : 0 ≤ Real.sqrt (1 - e α (ω * (R / c))) := Real.sqrt_nonneg _
      have hsq_le : Real.sqrt (1 - e α (ω * (R / c))) ≤ 1 := by
        calc Real.sqrt (1 - e α (ω * (R / c))) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
      have hsq_sq : Real.sqrt (1 - e α (ω * (R / c))) ^ 2 = 1 - e α (ω * (R / c)) :=
        Real.sq_sqrt (by linarith)
      have he_le : e α (ω * (R / c)) ≤ 2 * (1 - Real.sqrt (1 - e α (ω * (R / c)))) := by
        nlinarith
      have hcancel : 2 * (ω * (R / c)) ^ 4 * g α (ω * (R / c)) =
          2 * (1 - Real.sqrt (1 - e α (ω * (R / c)))) := by
        simp only [g]
        field_simp [hx_pos.ne']
      linarith
    have hsum_e : Summable (fun α : MultipoleChannel => e α (ω * (R / c))) :=
      Summable.of_nonneg_of_le (fun α => (hbounds α).1) he_le_g (hsum_g.mul_left _)
    have htsum_e_le : (∑' α : MultipoleChannel, e α (ω * (R / c))) ≤
        2 * (ω * (R / c)) ^ 4 * ∑' α : MultipoleChannel, g α (ω * (R / c)) := by
      rw [← tsum_mul_left]
      exact hsum_e.tsum_le_tsum he_le_g (hsum_g.mul_left _)
    -- Modal energy bound via `M5Const`
    set u : ℝ := hbar * ω / (kB * T)
    have hu : 0 < u := div_pos (mul_pos hhbar hω') (mul_pos hkB hT)
    have hmod_eq : modalEnergy hbar kB T ω = hbar * ω / (Real.exp u - 1) := by
      simp [modalEnergy, not_le.mpr hT, u]
    have hmod_pos : 0 < modalEnergy hbar kB T ω := by
      rw [hmod_eq]
      exact div_pos (mul_pos hhbar hω') (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))
    have hM5_le : u ^ 5 / (Real.exp u - 1) ≤ M5Const := pow_five_div_exp_sub_one_le_M5 hu
    have hprod_eq : (1 / (2 * Real.pi)) * modalEnergy hbar kB T ω * (2 * (ω * (R / c)) ^ 4) =
        ((u ^ 5 / (Real.exp u - 1)) / Real.pi) * (R ^ 4 * (kB * T) ^ 5 / (hbar ^ 4 * c ^ 4)) := by
      rw [hmod_eq]
      simp only [u]
      have hsub_ne : Real.exp (hbar * ω / (kB * T)) - 1 ≠ 0 :=
        sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu).ne'
      field_simp [hpi.ne', hhbar.ne', hkB.ne', hc.ne', hT.ne', hsub_ne]
    have hcoeff_le : (1 / (2 * Real.pi)) * modalEnergy hbar kB T ω * (2 * (ω * (R / c)) ^ 4) ≤ C := by
      rw [hprod_eq]
      simp only [C]
      gcongr
    have hF_nonneg : 0 ≤ F ω := by
      simp only [F, hmul_eq]
      exact mul_nonneg (mul_nonneg (by positivity) hmod_pos.le)
        (tsum_nonneg fun α => (hbounds α).1)
    have hF_le : F ω ≤ C * ∑' α : MultipoleChannel, g α (ω * (R / c)) := by
      simp only [F, hmul_eq]
      calc (1 / (2 * Real.pi)) * modalEnergy hbar kB T ω *
              (∑' α : MultipoleChannel, e α (ω * (R / c)))
          ≤ (1 / (2 * Real.pi)) * modalEnergy hbar kB T ω *
              (2 * (ω * (R / c)) ^ 4 * ∑' α : MultipoleChannel, g α (ω * (R / c))) :=
            mul_le_mul_of_nonneg_left htsum_e_le (mul_nonneg (by positivity) hmod_pos.le)
        _ = ((1 / (2 * Real.pi)) * modalEnergy hbar kB T ω * (2 * (ω * (R / c)) ^ 4)) *
              (∑' α : MultipoleChannel, g α (ω * (R / c))) := by ring
        _ ≤ C * ∑' α : MultipoleChannel, g α (ω * (R / c)) :=
            mul_le_mul_of_nonneg_right hcoeff_le (tsum_nonneg hg_nonneg)
    refine ⟨hF_nonneg, ?_⟩
    calc ENNReal.ofReal (F ω)
        ≤ ENNReal.ofReal (C * ∑' α : MultipoleChannel, g α (ω * (R / c))) :=
          ENNReal.ofReal_le_ofReal hF_le
      _ = ENNReal.ofReal C * ENNReal.ofReal (∑' α : MultipoleChannel, g α (ω * (R / c))) :=
          ENNReal.ofReal_mul hC_nonneg
      _ = ENNReal.ofReal C * ∑' α : MultipoleChannel, ENNReal.ofReal (g α (ω * (R / c))) := by
          rw [ENNReal.ofReal_tsum_of_nonneg hg_nonneg hsum_g]
  -- `F` is AEStronglyMeasurable on `Ioi 0`
  have hF_aemeas : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))) := by
    let Fpos : ℝ → ℝ := fun ω =>
      (1 / (2 * Real.pi)) * (hbar * ω / (Real.exp (hbar * ω / (kB * T)) - 1)) *
        (∑' α : MultipoleChannel, max 0 (e α (ω * (R / c))))
    have hFpos_meas : Measurable Fpos := by
      refine (measurable_const.mul ?_).mul ?_
      · exact (measurable_const.mul measurable_id).div
          ((Real.measurable_exp.comp ((measurable_const.mul measurable_id).div_const _)).sub
            measurable_const)
      · exact measurable_tsum_of_nonneg
          (fun α => measurable_const.max ((he_meas_ae α).1.comp (measurable_id.mul_const (R / c))))
          (fun α ω => le_max_left 0 _)
    refine hFpos_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hgood_ω] with ω hω
    simp only [Fpos, F, modalEnergy, not_le.mpr hT, ↓reduceIte]
    have hmul_eq : ω * R / c = ω * (R / c) := by ring
    rw [hmul_eq]
    congr 1
    refine tsum_congr fun α => max_eq_right (hω.1 α).1
  -- Bound the lintegral of `F` on `Ioi 0`
  set rhs : ℝ := (M5Const / (6 * Real.pi)) * trAlphaSum * (kB * T) ^ 5 / (hbar ^ 4 * c ^ 3)
  have hrhs_nonneg : 0 ≤ rhs := by positivity
  have hlint_F : (∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal (F ω)) ≤ ENNReal.ofReal rhs := by
    have hscale := setLIntegral_Ioi_comp_mul_right hRc
      (measurable_ennreal_tsum fun α => (hg_meas α).ennreal_ofReal)
    have hlint_k : (∫⁻ ω in Ioi (0 : ℝ),
        ∑' α : MultipoleChannel, ENNReal.ofReal (g α (ω * (R / c)))) =
        ENNReal.ofReal (c / R) *
          ENNReal.ofReal (∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), g α x) := by
      rw [← htonelli, hscale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hcancel : (c / R) * (R / c) = 1 := by field_simp [hR.ne', hc.ne']
      rw [hcancel, ENNReal.ofReal_one, one_mul]
    calc (∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal (F ω))
        ≤ ∫⁻ ω in Ioi (0 : ℝ),
            ENNReal.ofReal C * ∑' α : MultipoleChannel, ENNReal.ofReal (g α (ω * (R / c))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hF_dom] with ω hω
          exact hω.2
      _ = ENNReal.ofReal C *
            ∫⁻ ω in Ioi (0 : ℝ), ∑' α : MultipoleChannel, ENNReal.ofReal (g α (ω * (R / c))) :=
          lintegral_const_mul _ (measurable_ennreal_tsum fun α =>
            ((hg_meas α).comp (measurable_id.mul_const (R / c))).ennreal_ofReal)
      _ = ENNReal.ofReal (C * (c / R) * ∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), g α x) := by
          rw [hlint_k, ← mul_assoc, ← ENNReal.ofReal_mul hC_nonneg,
            ← ENNReal.ofReal_mul (mul_nonneg hC_nonneg (by positivity))]
      _ ≤ ENNReal.ofReal (C * (c / R) * (trAlphaSum / (6 * R ^ 3))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg_le (by positivity))
      _ = ENNReal.ofReal rhs := by
          congr 1
          simp only [C, rhs]
          field_simp [hpi.ne', hR.ne', hhbar.ne', hc.ne']
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) := by
    refine ⟨hF_aemeas, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (∫⁻ ω in Ioi (0 : ℝ), ‖F ω‖ₑ) =
        ∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal (F ω) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hF_dom] with ω hω
      exact Real.eNorm_eq_ofReal hω.1
    rw [hnorm]
    exact lt_of_le_of_lt hlint_F ENNReal.ofReal_lt_top
  have hF_nonneg_ae : ∀ᵐ ω : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ F ω := by
    filter_upwards [hF_dom] with ω hω; exact hω.1
  change (∫ ω in Ioi (0 : ℝ), F ω) ≤ rhs
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nonneg,
    ofReal_integral_eq_lintegral_ofReal hF_int hF_nonneg_ae]
  exact hlint_F

/-! ### Section 6: Corollary 4.1 — Dielectric-Volume and Thin-Film Broadband Ceiling -/

/-- **Corollary 4.1 (`cor:thinfilm`):** Dielectric-volume broadband ceiling and exact
shape-independent thin-film ratio ceiling, proved from `LiptonTraceInput`,
`NonMagStaticInput`, and `thm4_part_iii_shape_t5_direct`. -/
theorem corollary_4_1_thinfilm_ceiling_proof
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
          (t / (hbar * c / (kB * T)))) := by
  have htrM : (∑ i : Fin 3, alphaM i i) ≤ 0 := trM_nonpos_of_nonMagStatic hNM
  set trBound : ℝ := V * (epsS - 1) * (2 + epsS⁻¹)
  have heps_pos : 0 < epsS := by linarith [hL.epsS_ge_one]
  have htrBound_nonneg : 0 ≤ trBound := by
    simp only [trBound]
    have h1 : 0 ≤ epsS - 1 := by linarith [hL.epsS_ge_one]
    have h2 : 0 ≤ 2 + epsS⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg hL.V_nonneg h1) h2
  have hsum_le : (∑ i : Fin 3, alphaE i i) + (∑ i : Fin 3, alphaM i i) ≤ trBound := by
    linarith [hL.trAlphaE_le, htrM]
  have he_purcell' : HasPurcellBudget (trBound / (6 * R ^ 3)) e := by
    refine ⟨he_purcell.1, he_purcell.2.1, he_purcell.2.2.1, ?_⟩
    exact le_trans he_purcell.2.2.2 (div_le_div_of_nonneg_right hsum_le (by positivity))
  have hpart1 : radiatedPower R hbar kB c T e ≤
      (M5Const / (6 * Real.pi)) * V * (epsS - 1) * (2 + epsS⁻¹) *
        (kB * T) ^ 5 / (hbar ^ 4 * c ^ 3) := by
    have h := thm4_part_iii_shape_t5_direct R hbar kB c T trBound e
      hR hhbar hkB hc hT htrBound_nonneg he_purcell'
    simpa [trBound, mul_assoc] using h
  refine ⟨hpart1, ?_⟩
  intro t Aface ht hAface hV
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsb : 0 < stefanBoltzmannConst kB hbar c := by
    unfold stefanBoltzmannConst; positivity
  have hden_pos : 0 < 2 * Aface * stefanBoltzmannConst kB hbar c * T ^ 4 := by positivity
  rw [div_le_iff₀ hden_pos]
  refine le_trans hpart1 ?_
  rw [hV]
  unfold stefanBoltzmannConst
  refine le_of_eq ?_
  field_simp [hpi.ne', hhbar.ne', hkB.ne', hc.ne', hT.ne', hAface.ne']
  ring

end FiniteStefanBoltzmann
