-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FiniteStefanBoltzmann.Defs
public import FiniteStefanBoltzmann.Proofs.Lemma1Hankel
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Proof of Theorem 1 (`thm:general`, Exact Nonlinear Multipole Causal Sum Rule)

Self-contained Lean 4 proof of Theorem 1 (Steps 1--8 of Version 2 of the paper),
including unconditional instantiation of `Lemma1Hankel`, proof of normal boundary
convergence `y_α^{(r)}(σ - ix) → y_α^{(r)}(-ix)` from `body.gammaL_bdry`,
the enlarged-sphere `B_{R+ε}` Fatou passage, the explicit resistive-shell
`PassiveBodyInput` witness, and the double-Fatou bridge `thm1_bridge_of_real_bound`
shared with Theorem 2.
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology ComplexConjugate InnerProductSpace ENNReal
open Filter MeasureTheory Set

/-! ### 1. Proved Lemma 1 / Exterior Impedance Inputs -/

/-- Lemma 1 and Chu--Grosswald exterior impedance properties proved in `Lemma1Hankel.lean`. -/
structure Thm1HankelInputs : Prop where
  exterior_pr : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ s : ℂ, 0 < s.re →
    0 ≤ (exteriorImpedance ℓ s - (ℓ : ℂ) / s).re
  exterior_real_gt_one : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ s : ℝ, 0 < s →
    1 < (exteriorImpedance ℓ (s : ℂ)).re
  exterior_imag_axis_re : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
    (exteriorImpedance ℓ (-Complex.I * (x : ℂ))).re = exteriorResistance ℓ x
  exterior_conj : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 →
    exteriorImpedance ℓ (star s) = star (exteriorImpedance ℓ s)
  exterior_low_freq : ∀ ℓ : ℕ, 1 ≤ ℓ →
    Tendsto (fun s : ℝ => (s : ℂ) * exteriorImpedance ℓ (s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (ℓ : ℂ))
  exterior_high_freq : ∀ ℓ : ℕ, 1 ≤ ℓ →
    Tendsto (fun s : ℝ => exteriorImpedance ℓ (s : ℂ)) atTop (𝓝 (1 : ℂ))
  exterior_diff : ∀ ℓ : ℕ, 1 ≤ ℓ →
    DifferentiableOn ℂ (exteriorImpedance ℓ) rightHalfPlane
  exterior_cont : ∀ ℓ : ℕ, 1 ≤ ℓ →
    ContinuousOn (exteriorImpedance ℓ) {s : ℂ | 0 ≤ s.re ∧ s ≠ 0}
  hankel_pos : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : ℝ, 0 < x → 0 < hankelSq ℓ x
  hankel_ge_one : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : ℝ, 0 < x → 1 ≤ x ^ 2 * hankelSq ℓ x
  hankel_strictAnti : ∀ ℓ : ℕ, 1 ≤ ℓ → StrictAntiOn (hankelSq ℓ) (Ioi (0 : ℝ))
  hankel_ge_leading : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
    ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) ≤ hankelSq ℓ x

/-- Unconditional instantiation of `Thm1HankelInputs` directly from `Lemma1Hankel.lean`. -/
theorem thm1HankelInputs : Thm1HankelInputs where
  exterior_pr := fun ℓ hℓ s hs =>
    (chu_grosswald_exterior_pr ℓ hℓ s hs.le (by intro h; simp [h] at hs)).le
  exterior_real_gt_one := fun ℓ hℓ s hs => (exteriorImpedance_real_gt_one ℓ hℓ s hs).1
  exterior_imag_axis_re := exteriorImpedance_imag_axis_re
  exterior_conj := fun ℓ _ s _ _ => exteriorImpedance_conj ℓ s
  exterior_low_freq := exteriorImpedance_low_freq
  exterior_high_freq := exteriorImpedance_high_freq
  exterior_diff := exteriorImpedance_differentiableOn
  exterior_cont := exteriorImpedance_continuousOn
  hankel_pos := fun ℓ hℓ => (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1
  hankel_ge_one := fun ℓ hℓ => (lemma_1_hankel_properties_proof ℓ hℓ).2.1
  hankel_strictAnti := fun ℓ hℓ => (lemma_1_hankel_properties_proof ℓ hℓ).2.2.2.1
  hankel_ge_leading := hankelSq_ge_leading

section BasicHankel

lemma exterior_re_pos (hH : Thm1HankelInputs) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {s : ℂ} (hs : 0 < s.re) :
    0 < (exteriorImpedance ℓ s).re := by
  have h1 := hH.exterior_pr ℓ hℓ s hs
  have h2 : 0 < ((ℓ : ℂ) / s).re := by
    rw [Complex.div_re]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul]
    have hns : 0 < Complex.normSq s := Complex.normSq_pos.mpr (by intro h; simp [h] at hs)
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hsub : (exteriorImpedance ℓ s - (ℓ : ℂ) / s).re =
      (exteriorImpedance ℓ s).re - ((ℓ : ℂ) / s).re := Complex.sub_re _ _
  linarith

lemma exteriorResistance_pos (hH : Thm1HankelInputs) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) :
    0 < exteriorResistance ℓ x := by
  unfold exteriorResistance
  have h1 := hH.hankel_pos ℓ hℓ x hx
  positivity

lemma exteriorResistance_le_one (hH : Thm1HankelInputs) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) :
    exteriorResistance ℓ x ≤ 1 := by
  unfold exteriorResistance
  have h1 := hH.hankel_ge_one ℓ hℓ x hx
  exact inv_le_one_of_one_le₀ h1

lemma exterior_re_pos_closed_rhp (hH : Thm1HankelInputs) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {s : ℂ} (hre : 0 ≤ s.re) (hne : s ≠ 0) :
    0 < (exteriorImpedance ℓ s).re := by
  rcases lt_or_eq_of_le hre with hpos | hzero
  · exact exterior_re_pos hH hℓ hpos
  · have him : s.im ≠ 0 := by
      intro him
      apply hne
      exact Complex.ext hzero.symm him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · have hs : s = -Complex.I * ((-s.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hzero.symm]
      rw [hs, hH.exterior_imag_axis_re ℓ hℓ (-s.im) (neg_pos.mpr hneg)]
      exact exteriorResistance_pos hH hℓ (neg_pos.mpr hneg)
    · have hs : s = star (-Complex.I * (s.im : ℂ)) := by
        apply Complex.ext <;> simp [hzero.symm]
      have hne' : -Complex.I * (s.im : ℂ) ≠ 0 := by
        intro h
        have := congr_arg Complex.im h
        simp at this
        linarith
      rw [hs, hH.exterior_conj ℓ hℓ _ (by simp) hne']
      simp only [Complex.star_def, Complex.conj_re]
      rw [hH.exterior_imag_axis_re ℓ hℓ s.im hpos]
      exact exteriorResistance_pos hH hℓ hpos

lemma continuousOn_reverseBesselPoly (ℓ : ℕ) :
    Continuous (reverseBesselPoly ℓ) := by
  unfold reverseBesselPoly
  fun_prop

lemma continuousOn_sphericalHankel1 (ℓ : ℕ) :
    ContinuousOn (fun x : ℝ => sphericalHankel1 ℓ (x : ℂ)) (Ioi (0 : ℝ)) := by
  unfold sphericalHankel1
  intro x hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  refine (((continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal))).continuousAt.continuousWithinAt).mul ?_).div
    Complex.continuous_ofReal.continuousAt.continuousWithinAt hx0
  have h1 : ContinuousWithinAt (fun t : ℝ => Complex.I / (t : ℂ)) (Ioi 0) x :=
    continuousWithinAt_const.div Complex.continuous_ofReal.continuousAt.continuousWithinAt hx0
  exact (continuousOn_reverseBesselPoly ℓ).continuousAt.comp_continuousWithinAt h1

lemma continuousOn_hankelSq (ℓ : ℕ) :
    ContinuousOn (hankelSq ℓ) (Ioi (0 : ℝ)) := by
  unfold hankelSq
  exact ((continuousOn_sphericalHankel1 ℓ).norm).pow 2

lemma riccatiHankel1_ne_zero (hH : Thm1HankelInputs) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {x : ℝ} (hx : 0 < x) :
    riccatiHankel1 ℓ (x : ℂ) ≠ 0 := by
  unfold riccatiHankel1
  apply mul_ne_zero
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  · intro h
    have hpos := hH.hankel_pos ℓ hℓ x hx
    unfold hankelSq at hpos
    simp [h] at hpos

lemma continuousOn_hankelPhase (hH : Thm1HankelInputs) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ContinuousOn (hankelPhase ℓ) (Ioi (0 : ℝ)) := by
  unfold hankelPhase riccatiHankel1
  have hric : ContinuousOn (fun x : ℝ => (x : ℂ) * sphericalHankel1 ℓ (x : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.mul (continuousOn_sphericalHankel1 ℓ)
  intro x hx
  have hne : (‖(x : ℂ) * sphericalHankel1 ℓ (x : ℂ)‖ : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (riccatiHankel1_ne_zero hH hℓ hx))
  exact (hric x hx).div (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
    (hric.norm x hx)) hne

lemma norm_hankelPhase (hH : Thm1HankelInputs) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) :
    ‖hankelPhase ℓ x‖ = 1 := by
  unfold hankelPhase
  have hne : ‖riccatiHankel1 ℓ (x : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (riccatiHankel1_ne_zero hH hℓ hx)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hne]

lemma hankelPhase_mul_star (hH : Thm1HankelInputs) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) :
    hankelPhase ℓ x * star (hankelPhase ℓ x) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_hankelPhase hH hℓ hx]
  norm_num

lemma polSign_mul_self (p : Polarization) : polSign p * polSign p = 1 := by
  cases p <;> simp [polSign]

lemma norm_polSign (p : Polarization) : ‖polSign p‖ = 1 := by
  cases p <;> simp [polSign]

lemma star_polSign (p : Polarization) : star (polSign p) = polSign p := by
  cases p <;> simp [polSign]

end BasicHankel

/-! ### 2. `MultipoleChannel` Countability, `VSHSpace` Basis, `diagOp`, and `conjVec` -/

section VSHInfrastructure

private instance : Countable MultipoleChannel := by
  refine Function.Injective.countable
    (f := fun α : MultipoleChannel =>
      (α.ell, α.m, match α.pol with | .TM => false | .TE => true)) ?_
  intro α β h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases α; cases β
  simp only at h1 h2 h3
  subst h1; subst h2
  cases ‹Polarization› <;> cases ‹Polarization› <;> simp_all

lemma inner_basisVec_left (α : MultipoleChannel) (f : VSHSpace) :
    @inner ℂ VSHSpace _ (basisVec α) f = f α := by
  unfold basisVec
  rw [lp.inner_single_left]
  simp

lemma inner_basisVec_right (α : MultipoleChannel) (f : VSHSpace) :
    @inner ℂ VSHSpace _ f (basisVec α) = star (f α) := by
  rw [← inner_conj_symm, inner_basisVec_left]
  rfl

lemma norm_basisVec (α : MultipoleChannel) : ‖basisVec α‖ = 1 := by
  unfold basisVec
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  simp

lemma basisVec_apply (α β : MultipoleChannel) :
    (basisVec α) β = if β = α then (1 : ℂ) else 0 := by
  unfold basisVec
  rw [lp.coeFn_single]
  by_cases h : β = α
  · subst h; simp
  · simp [h]

lemma vsh_ext_inner {u v : VSHSpace}
    (h : ∀ α : MultipoleChannel, @inner ℂ VSHSpace _ (basisVec α) u = @inner ℂ VSHSpace _ (basisVec α) v) :
    u = v := by
  ext α
  simpa [inner_basisVec_left] using h α

lemma hasSum_vsh_inner (u v : VSHSpace) :
    HasSum (fun α : MultipoleChannel => star (u α) * v α) (@inner ℂ VSHSpace _ u v) := by
  simpa [RCLike.inner_apply, mul_comm] using
    lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : MultipoleChannel => ℂ) u v

lemma hasSum_vsh_norm_sq (f : VSHSpace) :
    HasSum (fun α : MultipoleChannel => ‖f α‖ ^ 2) (‖f‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_vsh_inner f f)
  have h1 : ∀ α, Complex.reCLM (star (f α) * f α) = ‖f α‖ ^ 2 := by
    intro α
    rw [Complex.reCLM_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  have h2 : Complex.reCLM (@inner ℂ VSHSpace _ f f) = ‖f‖ ^ 2 := by
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  convert h using 1
  · ext α; exact (h1 α).symm
  · exact h2.symm

lemma hasSum_vsh_basis (f : VSHSpace) :
    HasSum (fun α : MultipoleChannel => (f α) • basisVec α) f := by
  have h := lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top f
  convert h using 1
  funext α
  unfold basisVec
  ext β
  rw [FunLike.coe_smul, lp.coeFn_single, lp.coeFn_single]
  by_cases hβα : β = α
  · subst hβα; simp
  · simp [Pi.single_eq_of_ne hβα]

lemma dense_span_basisVec :
    Dense (Submodule.span ℂ (Set.range basisVec) : Set VSHSpace) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hs := hasSum_vsh_basis f
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp hs ε hε).exists
  refine ⟨∑ α ∈ s, (f α) • basisVec α, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun α _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  · rw [dist_comm]
    exact hs

/-- Bounded linear operator norm criterion via bilinear form on the dense basis span. -/
lemma norm_clm_le_of_span {A : VSHSpace →L[ℂ] VSHSpace} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v ∈ Submodule.span ℂ (Set.range basisVec),
         ∀ w ∈ Submodule.span ℂ (Set.range basisVec),
         ‖@inner ℂ VSHSpace _ v (A w)‖ ≤ C * ‖v‖ * ‖w‖) :
    ‖A‖ ≤ C := by
  have hall : ∀ v w : VSHSpace, ‖@inner ℂ VSHSpace _ v (A w)‖ ≤ C * ‖v‖ * ‖w‖ := by
    intro v w
    have h1 : ∀ v' ∈ Submodule.span ℂ (Set.range basisVec),
        ‖@inner ℂ VSHSpace _ v' (A w)‖ ≤ C * ‖v'‖ * ‖w‖ := by
      intro v' hv'
      have hcontL : Continuous (fun x : VSHSpace => ‖@inner ℂ VSHSpace _ v' (A x)‖) :=
        ((continuous_const.inner A.continuous).norm)
      have hcontR : Continuous (fun x : VSHSpace => C * ‖v'‖ * ‖x‖) :=
        continuous_const.mul continuous_norm
      have hclosed : IsClosed {x : VSHSpace | ‖@inner ℂ VSHSpace _ v' (A x)‖ ≤ C * ‖v'‖ * ‖x‖} :=
        isClosed_le hcontL hcontR
      have hsub : (Submodule.span ℂ (Set.range basisVec) : Set VSHSpace) ⊆
          {x : VSHSpace | ‖@inner ℂ VSHSpace _ v' (A x)‖ ≤ C * ‖v'‖ * ‖x‖} := fun x hx => h v' hv' x hx
      exact (dense_span_basisVec.closure_eq ▸ closure_minimal hsub hclosed) (Set.mem_univ w)
    have hcontL : Continuous (fun y : VSHSpace => ‖@inner ℂ VSHSpace _ y (A w)‖) :=
      (continuous_id.inner continuous_const).norm
    have hcontR : Continuous (fun y : VSHSpace => C * ‖y‖ * ‖w‖) :=
      (continuous_const.mul continuous_norm).mul continuous_const
    have hclosed : IsClosed {y : VSHSpace | ‖@inner ℂ VSHSpace _ y (A w)‖ ≤ C * ‖y‖ * ‖w‖} :=
      isClosed_le hcontL hcontR
    have hsub : (Submodule.span ℂ (Set.range basisVec) : Set VSHSpace) ⊆
        {y : VSHSpace | ‖@inner ℂ VSHSpace _ y (A w)‖ ≤ C * ‖y‖ * ‖w‖} := fun y hy => h1 y hy
    exact (dense_span_basisVec.closure_eq ▸ closure_minimal hsub hclosed) (Set.mem_univ v)
  refine ContinuousLinearMap.opNorm_le_bound A hC fun w => ?_
  by_cases hw : ‖A w‖ = 0
  · rw [hw]; positivity
  · have hpos : 0 < ‖A w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have hsq := hall (A w) w
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at hsq
    nlinarith

lemma memℓp_diag (d : MultipoleChannel → ℂ) (C : ℝ) (_hC : 0 ≤ C)
    (hd : ∀ β : MultipoleChannel, ‖d β‖ ≤ C) (f : VSHSpace) :
    Memℓp (fun β => d β * f β) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hf : Summable (fun β => ‖f β‖ ^ 2) := (hasSum_vsh_norm_sq f).summable
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun β => ?_) (hf.mul_left (C ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd β) 2) (sq_nonneg _)

/-- Bounded diagonal operator `diag(d_β)` on `VSHSpace`. -/
noncomputable def diagOp (d : MultipoleChannel → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ β : MultipoleChannel, ‖d β‖ ≤ C) : VSHSpace →L[ℂ] VSHSpace :=
  LinearMap.mkContinuous
    ({ toFun := fun f : VSHSpace => ⟨fun β => d β * f β, memℓp_diag d C hC hd f⟩
       map_add' := fun f g => by ext β; simp [mul_add]
       map_smul' := fun c f => by ext β; simp [mul_left_comm] } : VSHSpace →ₗ[ℂ] VSHSpace)
    C
    (fun f => by
      set g : VSHSpace := ⟨fun β => d β * f β, memℓp_diag d C hC hd f⟩
      have hle : ‖g‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
        have hsum1 := hasSum_vsh_norm_sq g
        have hsum2 := (hasSum_vsh_norm_sq f).mul_left (C ^ 2)
        have hterm : ∀ β, ‖g β‖ ^ 2 ≤ C ^ 2 * ‖f β‖ ^ 2 := by
          intro β
          change ‖d β * f β‖ ^ 2 ≤ C ^ 2 * ‖f β‖ ^ 2
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd β) 2) (sq_nonneg _)
        have h := hasSum_le hterm hsum1 hsum2
        linarith [mul_pow C ‖f‖ 2]
      change ‖g‖ ≤ C * ‖f‖
      nlinarith [norm_nonneg g, mul_nonneg hC (norm_nonneg f)])

lemma diagOp_apply (d : MultipoleChannel → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ β, ‖d β‖ ≤ C) (f : VSHSpace) (β : MultipoleChannel) :
    (diagOp d C hC hd f) β = d β * f β := rfl

lemma inner_basisVec_diagOp (d : MultipoleChannel → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ β, ‖d β‖ ≤ C) (f : VSHSpace) (β : MultipoleChannel) :
    @inner ℂ VSHSpace _ (basisVec β) (diagOp d C hC hd f) =
      d β * @inner ℂ VSHSpace _ (basisVec β) f := by
  simp [inner_basisVec_left, diagOp_apply]

lemma diagOp_basisVec (d : MultipoleChannel → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ β, ‖d β‖ ≤ C) (α : MultipoleChannel) :
    diagOp d C hC hd (basisVec α) = (d α) • basisVec α := by
  apply vsh_ext_inner
  intro β
  rw [inner_basisVec_diagOp, inner_smul_right, inner_basisVec_left, basisVec_apply]
  split_ifs with h
  · subst h; simp
  · simp

lemma norm_diagOp_le (d : MultipoleChannel → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ β, ‖d β‖ ≤ C) :
    ‖diagOp d C hC hd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Coordinatewise complex conjugation on `VSHSpace`. -/
noncomputable def conjVec (f : VSHSpace) : VSHSpace :=
  ⟨fun β => star (f β), by
    refine Memℓp.mono' f.2 fun β => ?_
    simp⟩

lemma conjVec_apply (f : VSHSpace) (β : MultipoleChannel) :
    (conjVec f) β = star (f β) := rfl

lemma conjVec_conjVec (f : VSHSpace) : conjVec (conjVec f) = f := by
  ext β; simp [conjVec_apply]

lemma conjVec_add (f g : VSHSpace) : conjVec (f + g) = conjVec f + conjVec g := by
  ext β; simp [conjVec_apply]

lemma conjVec_sub (f g : VSHSpace) : conjVec (f - g) = conjVec f - conjVec g := by
  ext β; simp [conjVec_apply]

lemma conjVec_smul (c : ℂ) (f : VSHSpace) : conjVec (c • f) = (star c) • conjVec f := by
  ext β; simp [conjVec_apply]

lemma conjVec_basisVec (α : MultipoleChannel) : conjVec (basisVec α) = basisVec α := by
  ext β
  rw [conjVec_apply, basisVec_apply]
  split_ifs with h
  · subst h; simp
  · simp

lemma norm_conjVec (f : VSHSpace) : ‖conjVec f‖ = ‖f‖ := by
  have h1 := hasSum_vsh_norm_sq (conjVec f)
  have h2 := hasSum_vsh_norm_sq f
  have heq : (fun β => ‖(conjVec f) β‖ ^ 2) = (fun β => ‖f β‖ ^ 2) := by
    ext β; simp [conjVec_apply]
  rw [heq] at h1
  have hsq : ‖conjVec f‖ ^ 2 = ‖f‖ ^ 2 := h1.unique h2
  nlinarith [norm_nonneg (conjVec f), norm_nonneg f]

lemma continuous_conjVec : Continuous conjVec := by
  refine Isometry.continuous fun f g => ?_
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← conjVec_sub, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
  congr 1
  exact NNReal.eq (norm_conjVec (f - g))

end VSHInfrastructure

/-! ### 3. Operator-Norm Holomorphicity from Weak Holomorphicity + Uniform Bound -/

section WeakHolomorphicity

/-- A uniformly bounded operator family on `rightHalfPlane` whose matrix elements on `basisVec`
are holomorphic is operator-norm `DifferentiableOn ℂ _ rightHalfPlane`. -/
lemma differentiableOn_clm_of_weak
    (T : ℂ → (VSHSpace →L[ℂ] VSHSpace)) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ s : ℂ, 0 < s.re → ‖T s‖ ≤ M)
    (hweak : ∀ α β : MultipoleChannel,
      DifferentiableOn ℂ (fun s : ℂ => @inner ℂ VSHSpace _ (basisVec α) (T s (basisVec β)))
        rightHalfPlane) :
    DifferentiableOn ℂ T rightHalfPlane := by
  have hopen : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  intro s₀ hs₀
  refine DifferentiableAt.differentiableWithinAt ?_
  set ρ : ℝ := s₀.re / 2 with hρ_def
  have hρ_pos : 0 < ρ := by simp only [hρ_def]; exact half_pos hs₀
  have hball_sub : Metric.closedBall s₀ ρ ⊆ rightHalfPlane := by
    intro z hz
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have hre : |z.re - s₀.re| ≤ ρ := by
      calc |z.re - s₀.re| = |(z - s₀).re| := by simp
        _ ≤ ‖z - s₀‖ := Complex.abs_re_le_norm _
        _ ≤ ρ := hz
    have := neg_le_of_abs_le hre
    show 0 < z.re
    linarith [hρ_def]
  -- For v, w in the finite span of basisVec, s ↦ ⟪v, T s w⟫ is holomorphic on rightHalfPlane
  have hspan_holo : ∀ v ∈ Submodule.span ℂ (Set.range basisVec),
      ∀ w ∈ Submodule.span ℂ (Set.range basisVec),
      DifferentiableOn ℂ (fun s : ℂ => @inner ℂ VSHSpace _ v (T s w)) rightHalfPlane := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨α, rfl⟩ w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨β, rfl⟩
        exact hweak α β
      · simp
      · intro x y _ _ hx hy s hs
        convert (hx s hs).add (hy s hs) using 1
        ext z; simp [map_add, inner_add_right]
      · intro c x _ hx s hs
        simpa [map_smul, inner_smul_right] using (hx s hs).const_mul c
    · intro w _
      simp
    · intro x y _ _ hx hy w hw s hs
      convert (hx w hw s hs).add (hy w hw s hs) using 1
      ext z; simp [inner_add_left]
    · intro c x _ hx w hw s hs
      simpa [inner_smul_left] using (hx w hw s hs).const_mul (star c)
  -- Cauchy bound on difference of slopes for s, t ∈ ball s₀ (ρ / 2) \ {s₀}
  have hslope_cauchy : ∀ s ∈ Metric.ball s₀ (ρ / 2), s ≠ s₀ →
      ∀ t ∈ Metric.ball s₀ (ρ / 2), t ≠ s₀ →
      ‖slope T s₀ s - slope T s₀ t‖ ≤ (4 * M / ρ ^ 2) * ‖s - t‖ := by
    intro s hs hsn t ht htn
    have hC_nonneg : 0 ≤ (4 * M / ρ ^ 2) * ‖s - t‖ := by positivity
    refine norm_clm_le_of_span hC_nonneg fun v hv w hw => ?_
    set f : ℂ → ℂ := fun z => @inner ℂ VSHSpace _ v (T z w)
    have hf_diff : DifferentiableOn ℂ f (Metric.closedBall s₀ ρ) :=
      (hspan_holo v hv w hw).mono hball_sub
    have hs_in : s ∈ Metric.ball s₀ ρ :=
      Metric.ball_subset_ball (by linarith) hs
    have ht_in : t ∈ Metric.ball s₀ ρ :=
      Metric.ball_subset_ball (by linarith) ht
    have hs₀_in : s₀ ∈ Metric.ball s₀ ρ := Metric.mem_ball_self hρ_pos
    have hfs := hf_diff.circleIntegral_sub_inv_smul hs_in
    have hft := hf_diff.circleIntegral_sub_inv_smul ht_in
    have hfs₀ := hf_diff.circleIntegral_sub_inv_smul hs₀_in
    -- Express ⟪v, (slope T s₀ s - slope T s₀ t) w⟫ in terms of f
    have hlhs : @inner ℂ VSHSpace _ v ((slope T s₀ s - slope T s₀ t) w) =
        (s - s₀)⁻¹ * (f s - f s₀) - (t - s₀)⁻¹ * (f t - f s₀) := by
      simp [f, slope, vsub_eq_sub, inner_sub_right, inner_smul_right]
    rw [hlhs]
    -- Use Cauchy's integral formula to represent the difference of slopes as a single circle integral
    set c : ℂ := (2 * Real.pi * Complex.I)⁻¹
    have hc_ne : 2 * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrep : ∀ u ∈ Metric.ball s₀ ρ, f u = c * ∮ z in C(s₀, ρ), (z - u)⁻¹ * f z := by
      intro u hu
      have h := hf_diff.circleIntegral_sub_inv_smul hu
      rw [smul_eq_mul] at h
      simp only [c, smul_eq_mul] at h ⊢
      rw [h, inv_mul_cancel_left₀ hc_ne]
    -- Circle integrability of z ↦ (z - u)⁻¹ * f z on C(s₀, ρ)
    have hint : ∀ u ∈ Metric.ball s₀ ρ,
        CircleIntegrable (fun z : ℂ => (z - u)⁻¹ * f z) s₀ ρ := by
      intro u hu
      refine ContinuousOn.circleIntegrable hρ_pos.le ?_
      intro z hz
      have hz_sphere : z ∈ Metric.sphere s₀ ρ := by
        simpa [abs_of_pos hρ_pos] using hz
      have hzu : z - u ≠ 0 := by
        intro heq
        have hz_eq : z = u := sub_eq_zero.mp heq
        rw [hz_eq] at hz_sphere
        rw [Metric.mem_sphere] at hz_sphere
        rw [Metric.mem_ball] at hu
        linarith
      have hz_cb : z ∈ Metric.closedBall s₀ ρ := Metric.sphere_subset_closedBall hz_sphere
      have hfc : ContinuousWithinAt f (Metric.sphere s₀ ρ) z :=
        (hf_diff.continuousOn.mono Metric.sphere_subset_closedBall) z hz_sphere
      have hsub : ContinuousWithinAt (fun z : ℂ => (z - u)⁻¹) (Metric.sphere s₀ ρ) z :=
        (continuousWithinAt_id.sub continuousWithinAt_const).inv₀ hzu
      exact hsub.mul hfc
    have hdiff_int : (s - s₀)⁻¹ * (f s - f s₀) - (t - s₀)⁻¹ * (f t - f s₀) =
        c * ∮ z in C(s₀, ρ),
          ((s - t) * ((z - s) * (z - t) * (z - s₀))⁻¹) * f z := by
      rw [hrep s hs_in, hrep t ht_in, hrep s₀ hs₀_in]
      have hsub1 : c * (∮ z in C(s₀, ρ), (z - s)⁻¹ * f z) -
          c * (∮ z in C(s₀, ρ), (z - s₀)⁻¹ * f z) =
          c * ∮ z in C(s₀, ρ), ((z - s)⁻¹ * f z - (z - s₀)⁻¹ * f z) := by
        rw [← mul_sub, ← circleIntegral.integral_sub (hint s hs_in) (hint s₀ hs₀_in)]
      have hsub2 : c * (∮ z in C(s₀, ρ), (z - t)⁻¹ * f z) -
          c * (∮ z in C(s₀, ρ), (z - s₀)⁻¹ * f z) =
          c * ∮ z in C(s₀, ρ), ((z - t)⁻¹ * f z - (z - s₀)⁻¹ * f z) := by
        rw [← mul_sub, ← circleIntegral.integral_sub (hint t ht_in) (hint s₀ hs₀_in)]
      rw [hsub1, hsub2]
      have hcomm1 : (s - s₀)⁻¹ * (c * ∮ z in C(s₀, ρ), ((z - s)⁻¹ * f z - (z - s₀)⁻¹ * f z)) =
          c * ((s - s₀)⁻¹ * ∮ z in C(s₀, ρ), ((z - s)⁻¹ * f z - (z - s₀)⁻¹ * f z)) := by ring
      have hcomm2 : (t - s₀)⁻¹ * (c * ∮ z in C(s₀, ρ), ((z - t)⁻¹ * f z - (z - s₀)⁻¹ * f z)) =
          c * ((t - s₀)⁻¹ * ∮ z in C(s₀, ρ), ((z - t)⁻¹ * f z - (z - s₀)⁻¹ * f z)) := by ring
      rw [hcomm1, hcomm2, ← mul_sub]
      congr 1
      have hsc1 : (s - s₀)⁻¹ * (∮ z in C(s₀, ρ), ((z - s)⁻¹ * f z - (z - s₀)⁻¹ * f z)) =
          ∮ z in C(s₀, ρ), (s - s₀)⁻¹ * ((z - s)⁻¹ * f z - (z - s₀)⁻¹ * f z) := by
        simp
      have hsc2 : (t - s₀)⁻¹ * (∮ z in C(s₀, ρ), ((z - t)⁻¹ * f z - (z - s₀)⁻¹ * f z)) =
          ∮ z in C(s₀, ρ), (t - s₀)⁻¹ * ((z - t)⁻¹ * f z - (z - s₀)⁻¹ * f z) := by
        simp
      have hint1 : CircleIntegrable (fun z => (s - s₀)⁻¹ * ((z - s)⁻¹ * f z - (z - s₀)⁻¹ * f z)) s₀ ρ := by
        simpa [smul_eq_mul] using
          ((hint s hs_in).sub (hint s₀ hs₀_in)).const_fun_smul (a := (s - s₀)⁻¹)
      have hint2 : CircleIntegrable (fun z => (t - s₀)⁻¹ * ((z - t)⁻¹ * f z - (z - s₀)⁻¹ * f z)) s₀ ρ := by
        simpa [smul_eq_mul] using
          ((hint t ht_in).sub (hint s₀ hs₀_in)).const_fun_smul (a := (t - s₀)⁻¹)
      rw [hsc1, hsc2, ← circleIntegral.integral_sub hint1 hint2]
      refine circleIntegral.integral_congr hρ_pos.le fun z hz => ?_
      rw [Metric.mem_sphere, Complex.dist_eq] at hz
      have hzs₀ : z - s₀ ≠ 0 := by
        intro h; rw [h, norm_zero] at hz; linarith
      have hzs : z - s ≠ 0 := by
        intro h
        have h1 : z = s := sub_eq_zero.mp h
        rw [h1] at hz
        rw [Metric.mem_ball, Complex.dist_eq] at hs_in
        linarith
      have hzt : z - t ≠ 0 := by
        intro h
        have h1 : z = t := sub_eq_zero.mp h
        rw [h1] at hz
        rw [Metric.mem_ball, Complex.dist_eq] at ht_in
        linarith
      have hsn' : s - s₀ ≠ 0 := sub_ne_zero.mpr hsn
      have htn' : t - s₀ ≠ 0 := sub_ne_zero.mpr htn
      field_simp [hzs₀, hzs, hzt, hsn', htn']
      ring
    rw [hdiff_int, norm_mul]
    have hnorm_c : ‖c‖ = (2 * Real.pi)⁻¹ := by
      simp [c, Complex.norm_I, abs_of_pos Real.pi_pos]
    rw [hnorm_c]
    have hbound_int : ‖∮ z in C(s₀, ρ),
        ((s - t) * ((z - s) * (z - t) * (z - s₀))⁻¹) * f z‖ ≤
        2 * Real.pi * ρ * ((4 * M / ρ ^ 3) * ‖s - t‖ * ‖v‖ * ‖w‖) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hρ_pos.le fun z hz => ?_
      rw [Metric.mem_sphere, Complex.dist_eq] at hz
      rw [Metric.mem_ball, Complex.dist_eq] at hs ht
      have hzs_ge : ρ / 2 ≤ ‖z - s‖ := by
        have htri : ‖z - s₀‖ ≤ ‖z - s‖ + ‖s - s₀‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub z s s₀
        linarith
      have hzt_ge : ρ / 2 ≤ ‖z - t‖ := by
        have htri : ‖z - s₀‖ ≤ ‖z - t‖ + ‖t - s₀‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub z t s₀
        linarith
      have hf_le : ‖f z‖ ≤ M * ‖v‖ * ‖w‖ := by
        have hz_rhp : 0 < z.re := hball_sub (by rw [Metric.mem_closedBall, Complex.dist_eq]; linarith)
        calc ‖@inner ℂ VSHSpace _ v (T z w)‖
            ≤ ‖v‖ * ‖T z w‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖T z‖ * ‖w‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖v‖ * (M * ‖w‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbound z hz_rhp) (norm_nonneg _)) (norm_nonneg _)
          _ = M * ‖v‖ * ‖w‖ := by ring
      have hden_ge : ρ ^ 3 / 4 ≤ ‖(z - s) * (z - t) * (z - s₀)‖ := by
        rw [norm_mul, norm_mul, hz]
        have h1 : (ρ / 2) * (ρ / 2) ≤ ‖z - s‖ * ‖z - t‖ :=
          mul_le_mul hzs_ge hzt_ge (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hρ_pos.le
        linarith
      have hinv_le : ‖((z - s) * (z - t) * (z - s₀))⁻¹‖ ≤ 4 / ρ ^ 3 := by
        rw [norm_inv]
        have hpos : 0 < ρ ^ 3 / 4 := by positivity
        have hle := inv_anti₀ hpos hden_ge
        simpa [div_eq_mul_inv] using hle
      calc ‖((s - t) * ((z - s) * (z - t) * (z - s₀))⁻¹) * f z‖
          = ‖s - t‖ * ‖((z - s) * (z - t) * (z - s₀))⁻¹‖ * ‖f z‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖s - t‖ * (4 / ρ ^ 3) * (M * ‖v‖ * ‖w‖) := by
            have h1 := mul_le_mul_of_nonneg_left hinv_le (norm_nonneg (s - t))
            exact mul_le_mul h1 hf_le (norm_nonneg _) (by positivity)
        _ = (4 * M / ρ ^ 3) * ‖s - t‖ * ‖v‖ * ‖w‖ := by ring
    calc (2 * Real.pi)⁻¹ * ‖∮ z in C(s₀, ρ),
            ((s - t) * ((z - s) * (z - t) * (z - s₀))⁻¹) * f z‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * ((4 * M / ρ ^ 3) * ‖s - t‖ * ‖v‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hbound_int (by positivity)
      _ = (4 * M / ρ ^ 2) * ‖s - t‖ * ‖v‖ * ‖w‖ := by
          have hpi : (2 * Real.pi) ≠ 0 := by positivity
          have hρne : ρ ≠ 0 := ne_of_gt hρ_pos
          field_simp [hpi, hρne]
  -- Deduce that `slope T s₀` is Cauchy along `𝓝[≠] s₀`, hence converges in complete Banach space
  have hcauchy : Cauchy (Filter.map (slope T s₀) (𝓝[≠] s₀)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map (by infer_instance) _, fun ε hε => ?_⟩
    set K : ℝ := 4 * M / ρ ^ 2 + 1
    have hK_pos : 0 < K := by positivity
    set δ : ℝ := min (ρ / 2) (ε / (2 * K))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨slope T s₀ '' (Metric.ball s₀ δ \ {s₀}), ?_, ?_⟩
    · rw [Filter.mem_map]
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds s₀ hδ_pos)) ?_
      intro x hx
      exact ⟨x, ⟨hx.2, hx.1⟩, rfl⟩
    · rintro _ ⟨s, ⟨hsδ, hsn⟩, rfl⟩ _ ⟨t, ⟨htδ, htn⟩, rfl⟩
      have hs : s ∈ Metric.ball s₀ (ρ / 2) :=
        Metric.ball_subset_ball (min_le_left _ _) hsδ
      have ht : t ∈ Metric.ball s₀ (ρ / 2) :=
        Metric.ball_subset_ball (min_le_left _ _) htδ
      rw [dist_eq_norm]
      have hst : ‖s - t‖ < ε / K := by
        rw [Metric.mem_ball, dist_eq_norm] at hsδ htδ
        have h1 : ‖s - t‖ ≤ ‖s - s₀‖ + ‖t - s₀‖ := by
          simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub s s₀ t
        have h2 : δ ≤ ε / (2 * K) := min_le_right _ _
        calc ‖s - t‖ ≤ ‖s - s₀‖ + ‖t - s₀‖ := h1
          _ < δ + δ := add_lt_add hsδ htδ
          _ ≤ ε / (2 * K) + ε / (2 * K) := add_le_add h2 h2
          _ = ε / K := by field_simp [ne_of_gt hK_pos]; ring
      calc ‖slope T s₀ s - slope T s₀ t‖
          ≤ (4 * M / ρ ^ 2) * ‖s - t‖ := hslope_cauchy s hs hsn t ht htn
        _ ≤ K * ‖s - t‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hst hK_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hK_pos)
  obtain ⟨L, hL⟩ := cauchy_iff_exists_le_nhds.mp hcauchy
  exact (hasDerivAt_iff_tendsto_slope.mpr hL).differentiableAt

end WeakHolomorphicity

/-! ### 4. Cayley Contraction, Regularized Coupled Solver, and Admittance -/

section CoupledSolver

lemma norm_add_one_ge_one {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖z + 1‖ := by
  calc (1 : ℝ) ≤ z.re + 1 := by linarith
    _ = |(z + 1).re| := by simp [abs_of_nonneg (by linarith : 0 ≤ z.re + 1)]
    _ ≤ ‖z + 1‖ := Complex.abs_re_le_norm _

lemma add_one_ne_zero {z : ℂ} (hz : 0 ≤ z.re) : z + 1 ≠ 0 := by
  intro h
  have := norm_add_one_ge_one hz
  simp [h] at this
  linarith

lemma norm_cayley_le_one {z : ℂ} (hz : 0 ≤ z.re) : ‖(z - 1) / (z + 1)‖ ≤ 1 := by
  rw [norm_div]
  have hpos : 0 < ‖z + 1‖ := lt_of_lt_of_le zero_lt_one (norm_add_one_ge_one hz)
  rw [div_le_one hpos]
  have hsq : ‖z - 1‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, sub_zero, Complex.add_re, Complex.add_im, add_zero]
    nlinarith
  nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]

lemma norm_two_div_add_one_le_two {z : ℂ} (hz : 0 ≤ z.re) : ‖(2 : ℂ) / (z + 1)‖ ≤ 2 := by
  rw [norm_div]
  have hge := norm_add_one_ge_one hz
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  exact div_le_self (by norm_num) hge

/-- Exterior Cayley reflection operator `Γ_ext = diag((Z_β - 1)/(Z_β + 1))`. -/
noncomputable def cayleyExtOp (Z : MultipoleChannel → ℂ)
    (hZ : ∀ β : MultipoleChannel, 0 ≤ (Z β).re) : VSHSpace →L[ℂ] VSHSpace :=
  diagOp (fun β => (Z β - 1) / (Z β + 1)) 1 zero_le_one (fun β => norm_cayley_le_one (hZ β))

/-- Exterior Cayley contraction bound `‖Γ_ext‖ ≤ 1`. -/
theorem cayley_ext_contraction (Z : MultipoleChannel → ℂ)
    (hZ : ∀ β : MultipoleChannel, 0 ≤ (Z β).re) :
    ‖cayleyExtOp Z hZ‖ ≤ 1 :=
  norm_diagOp_le _ 1 zero_le_one _

/-- Driving diagonal operator `D = diag(2/(Z_β + 1))` with `‖D‖ ≤ 2`. -/
noncomputable def driveExtOp (Z : MultipoleChannel → ℂ)
    (hZ : ∀ β : MultipoleChannel, 0 ≤ (Z β).re) : VSHSpace →L[ℂ] VSHSpace :=
  diagOp (fun β => (2 : ℂ) / (Z β + 1)) 2 (by norm_num) (fun β => norm_two_div_add_one_le_two (hZ β))

lemma norm_driveExtOp_le (Z : MultipoleChannel → ℂ)
    (hZ : ∀ β : MultipoleChannel, 0 ≤ (Z β).re) :
    ‖driveExtOp Z hZ‖ ≤ 2 :=
  norm_diagOp_le _ 2 (by norm_num) _

/-- Operator `I + r Γ_ext Γ` is a unit whenever `0 < r < 1` and `‖Γ‖ ≤ 1`. -/
lemma isUnit_one_add_reg (Z : MultipoleChannel → ℂ)
    (hZ : ∀ β : MultipoleChannel, 0 ≤ (Z β).re)
    (Γ : VSHSpace →L[ℂ] VSHSpace) (hΓ : ‖Γ‖ ≤ 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsUnit ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • ((cayleyExtOp Z hZ).comp Γ)) := by
  set K : VSHSpace →L[ℂ] VSHSpace := (r : ℂ) • ((cayleyExtOp Z hZ).comp Γ)
  have hK : ‖-K‖ < 1 := by
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖(cayleyExtOp Z hZ).comp Γ‖
        ≤ r * (‖cayleyExtOp Z hZ‖ * ‖Γ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hr0.le
      _ ≤ r * (1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (cayley_ext_contraction Z hZ) hΓ (norm_nonneg _) zero_le_one) hr0.le
      _ = r := by ring
      _ < 1 := hr1
  have hu := (Units.oneSub (-K) hK).isUnit
  rwa [Units.val_oneSub, sub_neg_eq_add] at hu

/-- Coupled solution operator `g ↦ c_+ = (I + r Γ_ext Γ)⁻¹ D g`. -/
noncomputable def regCPlusOp (Z : MultipoleChannel → ℂ)
    (hZ : ∀ β : MultipoleChannel, 0 ≤ (Z β).re)
    (Γ : VSHSpace →L[ℂ] VSHSpace) (r : ℝ) : VSHSpace →L[ℂ] VSHSpace :=
  (Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • ((cayleyExtOp Z hZ).comp Γ))).comp
    (driveExtOp Z hZ)

/-- Coupled solution operator `g ↦ j = (1/2)(I + r Γ) c_+`. -/
noncomputable def regJOp (Z : MultipoleChannel → ℂ)
    (hZ : ∀ β : MultipoleChannel, 0 ≤ (Z β).re)
    (Γ : VSHSpace →L[ℂ] VSHSpace) (r : ℝ) : VSHSpace →L[ℂ] VSHSpace :=
  ((1 / 2 : ℂ) • ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • Γ)).comp (regCPlusOp Z hZ Γ r)

/-- Coupled solution operator `g ↦ u = (1/2)(I - r Γ) c_+`. -/
noncomputable def regUOp (Z : MultipoleChannel → ℂ)
    (hZ : ∀ β : MultipoleChannel, 0 ≤ (Z β).re)
    (Γ : VSHSpace →L[ℂ] VSHSpace) (r : ℝ) : VSHSpace →L[ℂ] VSHSpace :=
  ((1 / 2 : ℂ) • ((1 : VSHSpace →L[ℂ] VSHSpace) - (r : ℂ) • Γ)).comp (regCPlusOp Z hZ Γ r)

/-- Exact existence and uniqueness of the regularized coupled boundary solution `(u, j)`. -/
theorem reg_coupled_solve (Z : MultipoleChannel → ℂ)
    (hZ : ∀ β : MultipoleChannel, 0 ≤ (Z β).re)
    (Γ : VSHSpace →L[ℂ] VSHSpace) (hΓ : ‖Γ‖ ≤ 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (g : VSHSpace) :
    let u := regUOp Z hZ Γ r g
    let j := regJOp Z hZ Γ r g
    (∀ β : MultipoleChannel,
      @inner ℂ VSHSpace _ (basisVec β) u + Z β * @inner ℂ VSHSpace _ (basisVec β) j =
        @inner ℂ VSHSpace _ (basisVec β) g) ∧
    j - u = (r : ℂ) • Γ (j + u) ∧
    (∀ u' j' : VSHSpace,
      (∀ β : MultipoleChannel,
        @inner ℂ VSHSpace _ (basisVec β) u' + Z β * @inner ℂ VSHSpace _ (basisVec β) j' =
          @inner ℂ VSHSpace _ (basisVec β) g) →
      j' - u' = (r : ℂ) • Γ (j' + u') →
      u' = u ∧ j' = j) := by
  set K : VSHSpace →L[ℂ] VSHSpace := (r : ℂ) • ((cayleyExtOp Z hZ).comp Γ)
  have hunit : IsUnit ((1 : VSHSpace →L[ℂ] VSHSpace) + K) :=
    isUnit_one_add_reg Z hZ Γ hΓ hr0 hr1
  set cP : VSHSpace := regCPlusOp Z hZ Γ r g
  set u : VSHSpace := regUOp Z hZ Γ r g
  set j : VSHSpace := regJOp Z hZ Γ r g
  have hju_add : j + u = cP := by
    apply vsh_ext_inner
    intro β
    simp [j, u, regJOp, regUOp, cP, inner_add_right, inner_smul_right, inner_sub_right]
    ring
  have hju_sub : j - u = (r : ℂ) • Γ cP := by
    apply vsh_ext_inner
    intro β
    simp [j, u, regJOp, regUOp, cP, inner_sub_right, inner_smul_right, inner_add_right]
    ring
  have hKcP : ((1 : VSHSpace →L[ℂ] VSHSpace) + K) cP = driveExtOp Z hZ g := by
    have hmul : ((1 : VSHSpace →L[ℂ] VSHSpace) + K) * Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + K) = 1 :=
      Ring.mul_inverse_cancel _ hunit
    change (((1 : VSHSpace →L[ℂ] VSHSpace) + K) *
      Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + K)) (driveExtOp Z hZ g) = driveExtOp Z hZ g
    rw [hmul]
    rfl
  have heq : ∀ β : MultipoleChannel,
      @inner ℂ VSHSpace _ (basisVec β) u + Z β * @inner ℂ VSHSpace _ (basisVec β) j =
        @inner ℂ VSHSpace _ (basisVec β) g := by
    intro β
    have hβ := congr_arg (fun v : VSHSpace => @inner ℂ VSHSpace _ (basisVec β) v) hKcP
    simp only [K] at hβ
    have hβ1 : @inner ℂ VSHSpace _ (basisVec β) cP +
        (r : ℂ) * @inner ℂ VSHSpace _ (basisVec β) (cayleyExtOp Z hZ (Γ cP)) =
        @inner ℂ VSHSpace _ (basisVec β) (driveExtOp Z hZ g) := by
      have h1 : ((1 : VSHSpace →L[ℂ] VSHSpace) + K) cP = cP + (r : ℂ) • cayleyExtOp Z hZ (Γ cP) := rfl
      rw [h1, inner_add_right, inner_smul_right] at hβ
      exact hβ
    rw [cayleyExtOp, inner_basisVec_diagOp, driveExtOp, inner_basisVec_diagOp] at hβ1
    have huβ : @inner ℂ VSHSpace _ (basisVec β) u =
        (1 / 2 : ℂ) * (@inner ℂ VSHSpace _ (basisVec β) cP -
          (r : ℂ) * @inner ℂ VSHSpace _ (basisVec β) (Γ cP)) := by
      have h1 : u = (1 / 2 : ℂ) • (cP - (r : ℂ) • Γ cP) := rfl
      rw [h1, inner_smul_right, inner_sub_right, inner_smul_right]
    have hjβ : @inner ℂ VSHSpace _ (basisVec β) j =
        (1 / 2 : ℂ) * (@inner ℂ VSHSpace _ (basisVec β) cP +
          (r : ℂ) * @inner ℂ VSHSpace _ (basisVec β) (Γ cP)) := by
      have h1 : j = (1 / 2 : ℂ) • (cP + (r : ℂ) • Γ cP) := rfl
      rw [h1, inner_smul_right, inner_add_right, inner_smul_right]
    rw [huβ, hjβ]
    have hne : Z β + 1 ≠ 0 := add_one_ne_zero (hZ β)
    have hβ' : @inner ℂ VSHSpace _ (basisVec β) cP * (Z β + 1) +
        (r : ℂ) * (Z β - 1) * @inner ℂ VSHSpace _ (basisVec β) (Γ cP) =
        2 * @inner ℂ VSHSpace _ (basisVec β) g := by
      have hmul := congr_arg (fun z : ℂ => z * (Z β + 1)) hβ1
      field_simp [hne] at hmul ⊢
      linear_combination hmul
    linear_combination hβ' / 2
  refine ⟨heq, by rw [hju_add, hju_sub], ?_⟩
  intro u' j' heq' href'
  set cP' : VSHSpace := j' + u'
  have hKcP' : ((1 : VSHSpace →L[ℂ] VSHSpace) + K) cP' = driveExtOp Z hZ g := by
    apply vsh_ext_inner
    intro β
    have hstep : @inner ℂ VSHSpace _ (basisVec β) (((1 : VSHSpace →L[ℂ] VSHSpace) + K) cP') =
        @inner ℂ VSHSpace _ (basisVec β) cP' +
          (r : ℂ) * @inner ℂ VSHSpace _ (basisVec β) (cayleyExtOp Z hZ (Γ cP')) := by
      have h1 : ((1 : VSHSpace →L[ℂ] VSHSpace) + K) cP' = cP' + (r : ℂ) • cayleyExtOp Z hZ (Γ cP') := rfl
      rw [h1, inner_add_right, inner_smul_right]
    rw [hstep, cayleyExtOp, inner_basisVec_diagOp, driveExtOp, inner_basisVec_diagOp]
    have hsubβ : @inner ℂ VSHSpace _ (basisVec β) j' - @inner ℂ VSHSpace _ (basisVec β) u' =
        (r : ℂ) * @inner ℂ VSHSpace _ (basisVec β) (Γ cP') := by
      have := congr_arg (fun v : VSHSpace => @inner ℂ VSHSpace _ (basisVec β) v) href'
      rw [inner_sub_right, inner_smul_right] at this
      exact this
    have haddβ : @inner ℂ VSHSpace _ (basisVec β) cP' =
        @inner ℂ VSHSpace _ (basisVec β) j' + @inner ℂ VSHSpace _ (basisVec β) u' := by
      simp [cP', inner_add_right]
    have hne : Z β + 1 ≠ 0 := add_one_ne_zero (hZ β)
    have hβ' := heq' β
    rw [haddβ]
    field_simp [hne]
    linear_combination 2 * hβ' - (Z β - 1) * hsubβ
  have hcP_eq : cP' = cP := by
    have hinv : Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + K) *
        ((1 : VSHSpace →L[ℂ] VSHSpace) + K) = 1 :=
      Ring.inverse_mul_cancel _ hunit
    calc cP' = (1 : VSHSpace →L[ℂ] VSHSpace) cP' := rfl
      _ = (Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + K) *
          ((1 : VSHSpace →L[ℂ] VSHSpace) + K)) cP' := by rw [hinv]
      _ = Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + K)
          (((1 : VSHSpace →L[ℂ] VSHSpace) + K) cP') := rfl
      _ = Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + K) (driveExtOp Z hZ g) := by rw [hKcP']
      _ = cP := rfl
  have hsub_eq : j' - u' = j - u := by
    rw [href', hju_sub, ← hcP_eq]
  have hadd_eq : j' + u' = j + u := by
    rw [hju_add, ← hcP_eq]
  constructor
  · apply vsh_ext_inner
    intro β
    have h1 := congr_arg (fun v : VSHSpace => @inner ℂ VSHSpace _ (basisVec β) v) hadd_eq
    have h2 := congr_arg (fun v : VSHSpace => @inner ℂ VSHSpace _ (basisVec β) v) hsub_eq
    simp only [inner_add_right, inner_sub_right] at h1 h2
    linear_combination (h1 - h2) / 2
  · apply vsh_ext_inner
    intro β
    have h1 := congr_arg (fun v : VSHSpace => @inner ℂ VSHSpace _ (basisVec β) v) hadd_eq
    have h2 := congr_arg (fun v : VSHSpace => @inner ℂ VSHSpace _ (basisVec β) v) hsub_eq
    simp only [inner_add_right, inner_sub_right] at h1 h2
    linear_combination (h1 + h2) / 2

/-- Energy identity for any coupled pair `(u, j)` with `u_β + Z_β j_β = g_β`. -/
lemma coupled_energy_identity (Z : MultipoleChannel → ℂ)
    {g u j : VSHSpace}
    (heq : ∀ β : MultipoleChannel,
      @inner ℂ VSHSpace _ (basisVec β) u + Z β * @inner ℂ VSHSpace _ (basisVec β) j =
        @inner ℂ VSHSpace _ (basisVec β) g) :
    HasSum (fun β : MultipoleChannel => (Z β).re * ‖@inner ℂ VSHSpace _ (basisVec β) j‖ ^ 2)
      ((@inner ℂ VSHSpace _ g j).re - (@inner ℂ VSHSpace _ u j).re) := by
  have h := Complex.reCLM.hasSum (hasSum_vsh_inner (g - u) j)
  have hterm : ∀ β, Complex.reCLM (star ((g - u) β) * j β) =
      (Z β).re * ‖@inner ℂ VSHSpace _ (basisVec β) j‖ ^ 2 := by
    intro β
    have hgu : (g - u) β = Z β * j β := by
      have hβ := heq β
      simp only [inner_basisVec_left] at hβ
      change g β - u β = Z β * j β
      linear_combination -hβ
    rw [hgu, inner_basisVec_left]
    simp only [Complex.reCLM_apply, star_mul', mul_assoc, Complex.star_def]
    have hsq : conj (j β) * j β = ((‖j β‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']
      norm_cast
    rw [hsq]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hsum : Complex.reCLM (@inner ℂ VSHSpace _ (g - u) j) =
      (@inner ℂ VSHSpace _ g j).re - (@inner ℂ VSHSpace _ u j).re := by
    simp [inner_sub_left]
  convert h using 1
  · ext β; exact (hterm β).symm
  · exact hsum.symm

/-- Passive boundary power identity: `4 Re ⟪u, j⟫ = ‖j + u‖² - ‖j - u‖² ≥ 0`. -/
lemma inner_re_nonneg_of_contraction {Γ : VSHSpace →L[ℂ] VSHSpace} (hΓ : ‖Γ‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {u j : VSHSpace}
    (href : j - u = (r : ℂ) • Γ (j + u)) :
    0 ≤ (@inner ℂ VSHSpace _ u j).re := by
  have hpol : ‖j + u‖ ^ 2 - ‖j - u‖ ^ 2 = 4 * (@inner ℂ VSHSpace _ u j).re := by
    have h1 := norm_add_sq (𝕜 := ℂ) j u
    have h2 := norm_sub_sq (𝕜 := ℂ) j u
    have hsym : RCLike.re (@inner ℂ VSHSpace _ j u) = (@inner ℂ VSHSpace _ u j).re := by
      rw [RCLike.re_eq_complex_re, ← inner_conj_symm, Complex.conj_re]
    linarith
  have hnorm : ‖j - u‖ ≤ ‖j + u‖ := by
    rw [href, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
    calc r * ‖Γ (j + u)‖
        ≤ r * (‖Γ‖ * ‖j + u‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hr0
      _ ≤ 1 * (1 * ‖j + u‖) :=
          mul_le_mul hr1 (mul_le_mul_of_nonneg_right hΓ (norm_nonneg _))
            (by positivity) zero_le_one
      _ = ‖j + u‖ := by ring
  nlinarith [norm_nonneg (j - u), norm_nonneg (j + u)]

/-- Regularized scalar one-port admittance `y_α^{(r)}(s) = ⟪e_α, j^{(r)}(s)⟫` on `ℂ_+`. -/
noncomputable def regAdmittance (hH : Thm1HankelInputs) (body : PassiveBodyInput)
    (r : ℝ) (α : MultipoleChannel) (s : ℂ) : ℂ :=
  if hs : 0 < s.re then
    @inner ℂ VSHSpace _ (basisVec α)
      (regJOp (fun β => exteriorImpedance β.ell s)
        (fun β => (exterior_re_pos hH β.ell_pos hs).le) (body.gammaL s) r (basisVec α))
  else 0

/-- Regularized boundary scalar one-port admittance `y_α^{(r)}(-ix)` on `(0, ∞)`. -/
noncomputable def regAdmittanceBdry (hH : Thm1HankelInputs) (body : PassiveBodyInput)
    (r : ℝ) (α : MultipoleChannel) (x : ℝ) : ℂ :=
  if hx : 0 < x then
    @inner ℂ VSHSpace _ (basisVec α)
      (regJOp (fun β => exteriorImpedance β.ell (-Complex.I * (x : ℂ)))
        (fun β => by
          rw [hH.exterior_imag_axis_re β.ell β.ell_pos x hx]
          exact (exteriorResistance_pos hH β.ell_pos hx).le)
        (body.gammaLb x) r (basisVec α))
  else 0

/-- `regAdmittance` is holomorphic on `rightHalfPlane`, positive-real, conjugate-symmetric,
and obeys the uniform real-axis low-frequency bound `0 ≤ Re y_α^{(r)}(s) ≤ 1 / Re Z_ℓ(s)`. -/
theorem reg_admittance_properties (hH : Thm1HankelInputs) (body : PassiveBodyInput)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : MultipoleChannel) :
    DifferentiableOn ℂ (regAdmittance hH body r α) rightHalfPlane ∧
    (∀ s : ℂ, 0 < s.re → 0 ≤ (regAdmittance hH body r α s).re) ∧
    (∀ s : ℂ, 0 < s.re → regAdmittance hH body r α (star s) = star (regAdmittance hH body r α s)) ∧
    (∀ s : ℝ, 0 < s →
      (regAdmittance hH body r α (s : ℂ)).re ≤ 1 / (exteriorImpedance α.ell (s : ℂ)).re) := by
  -- 1. Holomorphicity via operator-norm DifferentiableOn of gammaL, cayleyExt, driveExt, and Ring.inverse
  have hGamma_diff : DifferentiableOn ℂ body.gammaL rightHalfPlane :=
    differentiableOn_clm_of_weak body.gammaL 1 zero_le_one body.contraction body.holomorphic
  set Gext : ℂ → (VSHSpace →L[ℂ] VSHSpace) := fun s =>
    if hs : 0 < s.re then
      cayleyExtOp (fun β => exteriorImpedance β.ell s)
        (fun β => (exterior_re_pos hH β.ell_pos hs).le)
    else 0
  set Dext : ℂ → (VSHSpace →L[ℂ] VSHSpace) := fun s =>
    if hs : 0 < s.re then
      driveExtOp (fun β => exteriorImpedance β.ell s)
        (fun β => (exterior_re_pos hH β.ell_pos hs).le)
    else 0
  have hGext_diff : DifferentiableOn ℂ Gext rightHalfPlane := by
    refine differentiableOn_clm_of_weak Gext 1 zero_le_one ?_ ?_
    · intro s hs
      have hG : Gext s = cayleyExtOp (fun β => exteriorImpedance β.ell s)
          (fun β => (exterior_re_pos hH β.ell_pos hs).le) := by
        dsimp only [Gext]; split_ifs; rfl
      rw [hG]
      exact cayley_ext_contraction _ _
    · intro γ δ
      have hEq : Set.EqOn
          (fun s => @inner ℂ VSHSpace _ (basisVec γ) (Gext s (basisVec δ)))
          (fun s => ((exteriorImpedance γ.ell s - 1) / (exteriorImpedance γ.ell s + 1)) *
            (if γ = δ then (1 : ℂ) else 0))
          rightHalfPlane := by
        intro s hs
        have hs' : 0 < s.re := hs
        have hG : Gext s = cayleyExtOp (fun β => exteriorImpedance β.ell s)
            (fun β => (exterior_re_pos hH β.ell_pos hs').le) := by
          dsimp only [Gext]; split_ifs; rfl
        dsimp only
        rw [hG, cayleyExtOp, inner_basisVec_diagOp, inner_basisVec_left, basisVec_apply]
      refine DifferentiableOn.congr ?_ hEq
      have hZ := hH.exterior_diff γ.ell γ.ell_pos
      refine (((hZ.sub (differentiableOn_const 1)).div (hZ.add (differentiableOn_const 1))
        (fun s hs => add_one_ne_zero (exterior_re_pos hH γ.ell_pos hs).le))).mul
        (differentiableOn_const _)
  have hDext_diff : DifferentiableOn ℂ Dext rightHalfPlane := by
    refine differentiableOn_clm_of_weak Dext 2 (by norm_num) ?_ ?_
    · intro s hs
      have hD : Dext s = driveExtOp (fun β => exteriorImpedance β.ell s)
          (fun β => (exterior_re_pos hH β.ell_pos hs).le) := by
        dsimp only [Dext]; split_ifs; rfl
      rw [hD]
      exact norm_driveExtOp_le _ _
    · intro γ δ
      have hEq : Set.EqOn
          (fun s => @inner ℂ VSHSpace _ (basisVec γ) (Dext s (basisVec δ)))
          (fun s => ((2 : ℂ) / (exteriorImpedance γ.ell s + 1)) *
            (if γ = δ then (1 : ℂ) else 0))
          rightHalfPlane := by
        intro s hs
        have hs' : 0 < s.re := hs
        have hD : Dext s = driveExtOp (fun β => exteriorImpedance β.ell s)
            (fun β => (exterior_re_pos hH β.ell_pos hs').le) := by
          dsimp only [Dext]; split_ifs; rfl
        dsimp only
        rw [hD, driveExtOp, inner_basisVec_diagOp, inner_basisVec_left, basisVec_apply]
      refine DifferentiableOn.congr ?_ hEq
      have hZ := hH.exterior_diff γ.ell γ.ell_pos
      refine ((differentiableOn_const 2).div (hZ.add (differentiableOn_const 1))
        (fun s hs => add_one_ne_zero (exterior_re_pos hH γ.ell_pos hs).le)).mul
        (differentiableOn_const _)
  have hM_diff : DifferentiableOn ℂ
      (fun s : ℂ => (1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • (Gext s * body.gammaL s))
      rightHalfPlane :=
    (differentiableOn_const 1).add ((hGext_diff.mul hGamma_diff).const_smul (r : ℂ))
  have hInv_diff : DifferentiableOn ℂ
      (fun s : ℂ => Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • (Gext s * body.gammaL s)))
      rightHalfPlane := by
    intro s hs
    have hs' : 0 < s.re := hs
    have hunit : IsUnit ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • (Gext s * body.gammaL s)) := by
      have hG : Gext s = cayleyExtOp (fun β => exteriorImpedance β.ell s)
          (fun β => (exterior_re_pos hH β.ell_pos hs').le) := by
        dsimp only [Gext]; split_ifs; rfl
      rw [hG, ContinuousLinearMap.mul_def]
      exact isUnit_one_add_reg _ _ (body.gammaL s) (body.contraction s hs') hr0 hr1
    obtain ⟨u, hu⟩ := hunit
    have hdiff_inv : DifferentiableAt ℂ (@Ring.inverse (VSHSpace →L[ℂ] VSHSpace) _)
        ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • (Gext s * body.gammaL s)) := by
      rw [← hu]; exact (hasFDerivAt_ringInverse u).differentiableAt
    exact hdiff_inv.comp_differentiableWithinAt s (hM_diff s hs)
  have hJ_diff : DifferentiableOn ℂ
      (fun s : ℂ =>
        (((1 / 2 : ℂ) • ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • body.gammaL s)) *
          (Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • (Gext s * body.gammaL s)) *
            Dext s)))
      rightHalfPlane := by
    have h1 := ((differentiableOn_const 1).add (hGamma_diff.const_smul (r : ℂ))).const_smul (1 / 2 : ℂ)
    exact h1.mul (hInv_diff.mul hDext_diff)
  have hy_diff : DifferentiableOn ℂ (regAdmittance hH body r α) rightHalfPlane := by
    have heval : DifferentiableOn ℂ
        (fun s : ℂ =>
          @inner ℂ VSHSpace _ (basisVec α)
            ((((1 / 2 : ℂ) • ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • body.gammaL s)) *
              (Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • (Gext s * body.gammaL s)) *
                Dext s)) (basisVec α)))
        rightHalfPlane := by
      intro s hs
      have hL1 : DifferentiableWithinAt ℂ
          (fun s => (((1 / 2 : ℂ) • ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • body.gammaL s)) *
              (Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + (r : ℂ) • (Gext s * body.gammaL s)) *
                Dext s)) (basisVec α))
          rightHalfPlane s :=
        ((ContinuousLinearMap.apply ℂ VSHSpace (basisVec α)).differentiableAt).comp_differentiableWithinAt
          s (hJ_diff s hs)
      exact ((innerSL ℂ (basisVec α)).differentiableAt).comp_differentiableWithinAt s hL1
    refine heval.congr fun s hs => ?_
    have hs' : 0 < s.re := hs
    dsimp only [regAdmittance, Gext, Dext]
    split_ifs
    simp only [regJOp, regCPlusOp, ContinuousLinearMap.mul_def]
  -- 2. Positive-realness and real-axis bound via coupled_energy_identity
  have hpos_and_bound : ∀ s : ℂ, 0 < s.re →
      0 ≤ (regAdmittance hH body r α s).re ∧
      (exteriorImpedance α.ell s).re * ((regAdmittance hH body r α s).re) ^ 2 ≤
        (regAdmittance hH body r α s).re := by
    intro s hs
    set Z := fun β : MultipoleChannel => exteriorImpedance β.ell s
    have hZ : ∀ β, 0 ≤ (Z β).re := fun β => (exterior_re_pos hH β.ell_pos hs).le
    obtain ⟨heq, href, _⟩ := reg_coupled_solve Z hZ (body.gammaL s) (body.contraction s hs)
      hr0 hr1 (basisVec α)
    set u := regUOp Z hZ (body.gammaL s) r (basisVec α)
    set j := regJOp Z hZ (body.gammaL s) r (basisVec α)
    have hy_eq : regAdmittance hH body r α s = @inner ℂ VSHSpace _ (basisVec α) j := by
      dsimp only [regAdmittance, j, Z]
      split_ifs; rfl
    rw [hy_eq]
    have henergy := coupled_energy_identity Z heq
    have huj : 0 ≤ (@inner ℂ VSHSpace _ u j).re :=
      inner_re_nonneg_of_contraction (body.contraction s hs) hr0.le hr1.le href
    have hterm_nonneg : ∀ β, 0 ≤ (Z β).re * ‖@inner ℂ VSHSpace _ (basisVec β) j‖ ^ 2 :=
      fun β => mul_nonneg (hZ β) (sq_nonneg _)
    have hsum_nonneg : 0 ≤ (@inner ℂ VSHSpace _ (basisVec α) j).re - (@inner ℂ VSHSpace _ u j).re :=
      henergy.nonneg hterm_nonneg
    have hsingle : (Z α).re * ‖@inner ℂ VSHSpace _ (basisVec α) j‖ ^ 2 ≤
        (@inner ℂ VSHSpace _ (basisVec α) j).re - (@inner ℂ VSHSpace _ u j).re :=
      le_hasSum henergy α fun β _ => hterm_nonneg β
    have hre_le : ((@inner ℂ VSHSpace _ (basisVec α) j).re) ^ 2 ≤
        ‖@inner ℂ VSHSpace _ (basisVec α) j‖ ^ 2 := by
      have h := Complex.abs_re_le_norm (@inner ℂ VSHSpace _ (basisVec α) j)
      nlinarith [abs_nonneg (@inner ℂ VSHSpace _ (basisVec α) j).re, sq_abs (@inner ℂ VSHSpace _ (basisVec α) j).re]
    constructor
    · linarith
    · have h1 : (Z α).re * ((@inner ℂ VSHSpace _ (basisVec α) j).re) ^ 2 ≤
          (Z α).re * ‖@inner ℂ VSHSpace _ (basisVec α) j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hre_le (hZ α)
      linarith
  -- 3. Conjugate symmetry via conjVec and uniqueness of coupled solution
  have hconj : ∀ s : ℂ, 0 < s.re →
      regAdmittance hH body r α (star s) = star (regAdmittance hH body r α s) := by
    intro s hs
    have hs' : 0 < (star s).re := by simpa using hs
    have hgamma_conj : ∀ v : VSHSpace, body.gammaL (star s) (conjVec v) = conjVec (body.gammaL s v) := by
      -- Two continuous ℂ-linear maps agreeing on basisVec agree everywhere
      let L : VSHSpace →L[ℂ] VSHSpace :=
        LinearMap.mkContinuous
          { toFun := fun v => conjVec (body.gammaL (star s) (conjVec v))
            map_add' := fun x y => by simp [conjVec_add, map_add]
            map_smul' := fun c x => by simp [conjVec_smul, map_smul] }
          1
          (fun v => by
            change ‖conjVec (body.gammaL (star s) (conjVec v))‖ ≤ 1 * ‖v‖
            rw [norm_conjVec]
            calc ‖body.gammaL (star s) (conjVec v)‖
                ≤ ‖body.gammaL (star s)‖ * ‖conjVec v‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * ‖v‖ := by
                rw [norm_conjVec]
                exact mul_le_mul_of_nonneg_right (body.contraction (star s) hs') (norm_nonneg _)
              _ = 1 * ‖v‖ := rfl)
      have hL_eq : L = body.gammaL s := by
        have hdiff : ‖L - body.gammaL s‖ ≤ 0 := by
          refine norm_clm_le_of_span le_rfl fun v hv w hw => ?_
          have hzero : ∀ w' ∈ Submodule.span ℂ (Set.range basisVec),
              (L - body.gammaL s) w' = 0 := by
            intro w' hw'
            refine Submodule.span_induction ?_ (by simp)
              (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
              (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hw'
            rintro _ ⟨β, rfl⟩
            apply vsh_ext_inner
            intro γ
            rw [inner_zero_right]
            change @inner ℂ VSHSpace _ (basisVec γ)
              (conjVec (body.gammaL (star s) (conjVec (basisVec β))) - body.gammaL s (basisVec β)) = 0
            rw [inner_sub_right, conjVec_basisVec, inner_basisVec_left, conjVec_apply,
              ← inner_basisVec_left, body.conj_symm s γ β hs, star_star, sub_self]
          rw [hzero w hw, inner_zero_right, norm_zero]
          simp
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)
      intro v
      have hv := congr_arg (fun T : VSHSpace →L[ℂ] VSHSpace => conjVec (T v)) hL_eq
      simpa [L, conjVec_conjVec] using hv
    set Z := fun β : MultipoleChannel => exteriorImpedance β.ell s
    set Z' := fun β : MultipoleChannel => exteriorImpedance β.ell (star s)
    have hZ : ∀ β, 0 ≤ (Z β).re := fun β => (exterior_re_pos hH β.ell_pos hs).le
    have hZ' : ∀ β, 0 ≤ (Z' β).re := fun β => (exterior_re_pos hH β.ell_pos hs').le
    obtain ⟨heq, href, _⟩ := reg_coupled_solve Z hZ (body.gammaL s) (body.contraction s hs)
      hr0 hr1 (basisVec α)
    obtain ⟨_, _, huniq'⟩ := reg_coupled_solve Z' hZ' (body.gammaL (star s)) (body.contraction (star s) hs')
      hr0 hr1 (basisVec α)
    set u := regUOp Z hZ (body.gammaL s) r (basisVec α)
    set j := regJOp Z hZ (body.gammaL s) r (basisVec α)
    have hconj_sol := huniq' (conjVec u) (conjVec j)
      (by
        intro β
        have hβ := congr_arg star (heq β)
        have hZconj : Z' β = star (Z β) :=
          hH.exterior_conj β.ell β.ell_pos s hs.le (by intro h; simp [h] at hs)
        simp only [inner_basisVec_left, conjVec_apply, hZconj]
        simp only [inner_basisVec_left, star_add, star_mul', basisVec_apply] at hβ
        have hif : star (if β = α then (1 : ℂ) else 0) = if β = α then (1 : ℂ) else 0 := by
          split_ifs <;> simp
        rw [hif] at hβ
        simpa [mul_comm, basisVec_apply] using hβ)
      (by
        rw [← conjVec_sub, href, conjVec_smul, ← hgamma_conj, conjVec_add]
        simp)
    dsimp only [regAdmittance]
    split_ifs
    rw [← hconj_sol.2]
    simp [inner_basisVec_left, conjVec_apply, j, Z]
  refine ⟨hy_diff, fun s hs => (hpos_and_bound s hs).1, hconj, ?_⟩
  intro s hs
  have hsC : 0 < (s : ℂ).re := by simpa using hs
  obtain ⟨hnn, hquad⟩ := hpos_and_bound (s : ℂ) hsC
  have hZpos : 0 < (exteriorImpedance α.ell (s : ℂ)).re := exterior_re_pos hH α.ell_pos hsC
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hZpos]
    nlinarith

end CoupledSolver

/-! ### 5. Parameterized Herglotz--Nevanlinna Integral Bounds and Equality -/

section HerglotzBounds

/-- Parameterized Herglotz--Nevanlinna upper bound (reused by both Theorem 1 and Theorem 2!):
if `y` is positive-real, conjugate-symmetric, holomorphic on `ℂ_+` with boundary real part `f`
and `Re y(s)/s ≤ C_lim + ε` eventually as `s → 0⁺`, then
`∫_0^∞ f(x)/x² dx ≤ (π/2) * C_lim` (with integrability). -/
theorem herglotz_bound_of_lim_le (hHN : HerglotzNevanlinnaInput)
    (y : ℂ → ℂ) (f : ℝ → ℝ) (C_lim : ℝ) (hC : 0 ≤ C_lim)
    (hdiff : DifferentiableOn ℂ y rightHalfPlane)
    (hpr : ∀ s : ℂ, 0 < s.re → 0 ≤ (y s).re)
    (hconj : ∀ s : ℂ, 0 < s.re → y (star s) = star (y s))
    (hf_meas : Measurable f)
    (hf_nn : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x)
    (hbdry : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun σ : ℝ => (y ((σ : ℂ) - Complex.I * (x : ℂ))).re) (𝓝[>] (0 : ℝ)) (𝓝 (f x)))
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (y (s : ℂ)).re / s ≤ C_lim + ε) :
    IntegrableOn (fun x : ℝ => f x / x ^ 2) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), f x / x ^ 2) ≤ Real.pi / 2 * C_lim := by
  obtain ⟨aInf, a0, νSing, haInf, ha0, _, _, hrep⟩ :=
    hHN.rep y f hdiff hpr hconj hf_meas hf_nn hbdry
  -- Sequence s_n = 1 / (n + 1) → 0⁺
  set sSeq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hsSeq_pos : ∀ n, 0 < sSeq n := fun n => by positivity
  have hsSeq_tendsto : Tendsto sSeq atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall hsSeq_pos⟩
  -- For every s > 0, (2/π) ∫ (1/(s² + x²)) f(x) ≤ Re y(s)/s
  have hstep : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * f x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), (1 / (s ^ 2 + x ^ 2)) * f x) ≤ Real.pi / 2 * ((y (s : ℂ)).re / s) := by
    intro s hs
    obtain ⟨hint, _, heq⟩ := hrep s hs
    have hsing_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), s / (s ^ 2 + x ^ 2) ∂νSing :=
      integral_nonneg fun x => by positivity
    have hdrop : (2 / Real.pi) * (∫ x in Ioi (0 : ℝ), (s / (s ^ 2 + x ^ 2)) * f x) ≤
        (y (s : ℂ)).re := by
      have h1 : 0 ≤ aInf * s := mul_nonneg haInf hs.le
      have h2 : 0 ≤ a0 / s := div_nonneg ha0 hs.le
      have h3 : 0 ≤ (2 / Real.pi) * (∫ x in Ioi (0 : ℝ), s / (s ^ 2 + x ^ 2) ∂νSing) :=
        mul_nonneg (by positivity) hsing_nn
      linarith
    have hrew : (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * f x) =
        fun x : ℝ => s⁻¹ * ((s / (s ^ 2 + x ^ 2)) * f x) := by
      ext x; field_simp [ne_of_gt hs]
    have hint' : IntegrableOn (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * f x) (Ioi (0 : ℝ)) := by
      rw [hrew]; exact hint.const_mul s⁻¹
    refine ⟨hint', ?_⟩
    rw [hrew, integral_const_mul]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hdiv : (∫ x in Ioi (0 : ℝ), (s / (s ^ 2 + x ^ 2)) * f x) ≤
        Real.pi / 2 * (y (s : ℂ)).re := by
      have h1 := mul_le_mul_of_nonneg_left hdrop (by positivity : 0 ≤ Real.pi / 2)
      have hmul : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [ne_of_gt hpi]
      rw [← mul_assoc, hmul, one_mul] at h1
      exact h1
    calc s⁻¹ * (∫ x in Ioi (0 : ℝ), (s / (s ^ 2 + x ^ 2)) * f x)
        ≤ s⁻¹ * (Real.pi / 2 * (y (s : ℂ)).re) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = Real.pi / 2 * ((y (s : ℂ)).re / s) := by ring
  -- Apply Fatou's lemma (lintegral_liminf_le) on ENNReal.ofReal ((1/(s_n² + x²)) * f x)
  set F : ℕ → ℝ → ℝ≥0∞ := fun n x => ENNReal.ofReal ((1 / ((sSeq n) ^ 2 + x ^ 2)) * f x)
  have hF_meas : ∀ n, Measurable (F n) := fun n =>
    (((continuous_const.div (continuous_const.add (continuous_pow 2))
      (fun x => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hsSeq_pos n)) (sq_nonneg x)))).measurable.mul
      hf_meas).ennreal_ofReal)
  have hliminf_eq : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (f x / x ^ 2) = Filter.liminf (fun n => F n x) atTop := by
    filter_upwards [hf_nn, ae_restrict_mem measurableSet_Ioi] with x hfx hx
    have hxpos : 0 < x := hx
    have htend : Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (f x / x ^ 2))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hsq : Tendsto (fun n => (sSeq n) ^ 2 + x ^ 2) atTop (𝓝 (0 ^ 2 + x ^ 2)) :=
        ((hsSeq_tendsto.mono_right nhdsWithin_le_nhds).pow 2).add tendsto_const_nhds
      have hden : (0 : ℝ) ^ 2 + x ^ 2 ≠ 0 := by positivity
      have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).div hsq hden).mul_const (f x)
      simpa [div_eq_mul_inv, mul_comm] using hdiv
    exact htend.liminf_eq.symm
  have hlint_le : ∀ ε : ℝ, 0 < ε →
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x / x ^ 2) ≤
        ENNReal.ofReal (Real.pi / 2 * (C_lim + ε)) := by
    intro ε hε
    rw [lintegral_congr_ae hliminf_eq]
    calc ∫⁻ x in Ioi (0 : ℝ), Filter.liminf (fun n => F n x) atTop
        ≤ Filter.liminf (fun n => ∫⁻ x in Ioi (0 : ℝ), F n x) atTop :=
          lintegral_liminf_le hF_meas
      _ ≤ ENNReal.ofReal (Real.pi / 2 * (C_lim + ε)) := by
          have hev : ∀ᶠ n : ℕ in atTop,
              ∫⁻ x in Ioi (0 : ℝ), F n x ≤ ENNReal.ofReal (Real.pi / 2 * (C_lim + ε)) := by
            filter_upwards [hsSeq_tendsto.eventually (hlim ε hε)] with n hn
            obtain ⟨hintn, hlen⟩ := hstep (sSeq n) (hsSeq_pos n)
            have hnn_n : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
                0 ≤ (1 / ((sSeq n) ^ 2 + x ^ 2)) * f x := by
              filter_upwards [hf_nn] with x hfx
              exact mul_nonneg (by positivity) hfx
            rw [← ofReal_integral_eq_lintegral_ofReal hintn hnn_n]
            exact ENNReal.ofReal_le_ofReal (hlen.trans (mul_le_mul_of_nonneg_left hn (by positivity)))
          exact Filter.liminf_le_of_frequently_le' hev.frequently
  have hlint_bound :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x / x ^ 2) ≤ ENNReal.ofReal (Real.pi / 2 * C_lim) := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    have hε : 0 < (δ : ℝ) / (Real.pi / 2) := by
      have : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
      positivity
    calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x / x ^ 2)
        ≤ ENNReal.ofReal (Real.pi / 2 * (C_lim + (δ : ℝ) / (Real.pi / 2))) := hlint_le _ hε
      _ = ENNReal.ofReal (Real.pi / 2 * C_lim + (δ : ℝ)) := by
          congr 1; field_simp [ne_of_gt Real.pi_pos]
      _ ≤ ENNReal.ofReal (Real.pi / 2 * C_lim) + ENNReal.ofReal (δ : ℝ) :=
          ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (Real.pi / 2 * C_lim) + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]
  have hmeas_div : Measurable (fun x : ℝ => f x / x ^ 2) :=
    hf_meas.div (continuous_pow 2).measurable
  have hnn_div : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x / x ^ 2 := by
    filter_upwards [hf_nn] with x hfx
    exact div_nonneg hfx (sq_nonneg _)
  have hint_div : IntegrableOn (fun x : ℝ => f x / x ^ 2) (Ioi (0 : ℝ)) := by
    refine ⟨hmeas_div.aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x / x ^ 2) < ⊤ :=
      lt_of_le_of_lt hlint_bound ENNReal.ofReal_lt_top
    have hcongr : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖f x / x ^ 2‖ₑ = ENNReal.ofReal (f x / x ^ 2) := by
      filter_upwards [hnn_div] with x hx
      rw [Real.eNorm_eq_ofReal hx]
    rw [HasFiniteIntegral, lintegral_congr_ae hcongr]
    exact hlt
  refine ⟨hint_div, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_div hnn_div
  rw [← h1] at hlint_bound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_bound

/-- Parameterized Herglotz--Nevanlinna exact equality (for Step 8 sharpness and Theorem 2 Ohmic sphere). -/
theorem herglotz_eq_of_cont (hHN : HerglotzNevanlinnaInput)
    (y : ℂ → ℂ) (f : ℝ → ℝ) (C_lim : ℝ) (hC : 0 ≤ C_lim)
    (hdiff : DifferentiableOn ℂ y rightHalfPlane)
    (hcont : ContinuousOn y {s : ℂ | 0 ≤ s.re ∧ s ≠ 0})
    (hpr : ∀ s : ℂ, 0 < s.re → 0 ≤ (y s).re)
    (hconj : ∀ s : ℂ, 0 < s.re → y (star s) = star (y s))
    (hf_meas : Measurable f)
    (hf_eq : ∀ x : ℝ, 0 < x → f x = (y (-Complex.I * (x : ℂ))).re)
    (hf_nn : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x)
    (hlow : Tendsto (fun s : ℝ => (y (s : ℂ)).re / s) (𝓝[>] (0 : ℝ)) (𝓝 C_lim))
    (hhigh : Tendsto (fun s : ℝ => (y (s : ℂ)).re / s) atTop (𝓝 (0 : ℝ))) :
    IntegrableOn (fun x : ℝ => f x / x ^ 2) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), f x / x ^ 2) = Real.pi / 2 * C_lim := by
  have hbdry : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun σ : ℝ => (y ((σ : ℂ) - Complex.I * (x : ℂ))).re) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hf_eq x hx]
    have hmem : -Complex.I * (x : ℂ) ∈ {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} := by
      refine ⟨by simp, ?_⟩
      intro h
      have := congr_arg Complex.im h
      simp at this
      linarith [show (0 : ℝ) < x from hx]
    have hmap : Tendsto (fun σ : ℝ => (σ : ℂ) - Complex.I * (x : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝[{s : ℂ | 0 ≤ s.re ∧ s ≠ 0}] (-Complex.I * (x : ℂ))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun σ : ℝ => (σ : ℂ) - Complex.I * (x : ℂ)) (𝓝 (0 : ℝ))
            (𝓝 ((0 : ℂ) - Complex.I * (x : ℂ))) :=
          (Complex.continuous_ofReal.tendsto 0).sub tendsto_const_nhds
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        refine ⟨by simp [le_of_lt hσ], ?_⟩
        intro h
        have := congr_arg Complex.re h
        simp at this
        linarith [show (0 : ℝ) < σ from hσ]
    exact (Complex.continuous_re.continuousAt.tendsto.comp ((hcont _ hmem).tendsto.comp hmap))
  have hlim_le : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (y (s : ℂ)).re / s ≤ C_lim + ε := by
    intro ε hε
    filter_upwards [hlow.eventually (gt_mem_nhds (by linarith : C_lim < C_lim + ε))] with s hs
    exact hs.le
  obtain ⟨hint, hle⟩ :=
    herglotz_bound_of_lim_le hHN y f C_lim hC hdiff hpr hconj hf_meas hf_nn hbdry hlim_le
  obtain ⟨aInf, a0, νSing, haInf, ha0, haInf_lim, hsing_zero, hrep⟩ :=
    hHN.rep y f hdiff hpr hconj hf_meas hf_nn hbdry
  have hν : νSing = 0 := hsing_zero ⟨hcont, hf_eq⟩
  have haInf0 : aInf = 0 := tendsto_nhds_unique haInf_lim hhigh
  have ha0_zero : a0 = 0 := by
    have hmul : Tendsto (fun s : ℝ => s * (y (s : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hsq : Tendsto (fun s : ℝ => s ^ 2 * ((y (s : ℂ)).re / s)) (𝓝[>] (0 : ℝ))
          (𝓝 (0 ^ 2 * C_lim)) :=
        (((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds).mul hlow
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] at hsq
      refine hsq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hne : s ≠ 0 := ne_of_gt hs
      field_simp [hne]
    have hle_a0 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), a0 ≤ s * (y (s : ℂ)).re := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      obtain ⟨_, _, heq⟩ := hrep s hs
      have hint_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), (s / (s ^ 2 + x ^ 2)) * f x :=
        integral_nonneg_of_ae (by
          filter_upwards [hf_nn] with x hfx
          have hspos : 0 < s := hs
          exact mul_nonneg (by positivity) hfx)
      rw [hν, haInf0] at heq
      simp only [zero_mul, zero_add, Measure.restrict_zero, integral_zero_measure, mul_zero, add_zero] at heq
      have h1 : a0 / s ≤ (y (s : ℂ)).re := by linarith [mul_nonneg (by positivity : 0 ≤ 2 / Real.pi) hint_nn]
      have h2 := mul_le_mul_of_nonneg_left h1 hs.le
      rwa [mul_div_cancel₀ _ (ne_of_gt hs)] at h2
    exact le_antisymm (ge_of_tendsto hmul hle_a0) ha0
  have hge : Real.pi / 2 * C_lim ≤ ∫ x in Ioi (0 : ℝ), f x / x ^ 2 := by
    have hpt : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        (y (s : ℂ)).re / s ≤ (2 / Real.pi) * ∫ x in Ioi (0 : ℝ), f x / x ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      obtain ⟨hint_s, _, heq⟩ := hrep s hs
      rw [hν, haInf0, ha0_zero] at heq
      simp only [zero_mul, zero_div, zero_add, Measure.restrict_zero, integral_zero_measure,
        mul_zero, add_zero] at heq
      rw [heq]
      have hrew : (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * f x) =
          fun x : ℝ => s⁻¹ * ((s / (s ^ 2 + x ^ 2)) * f x) := by
        ext x; field_simp [ne_of_gt hs]
      have hmono : ∫ x in Ioi (0 : ℝ), (1 / (s ^ 2 + x ^ 2)) * f x ≤
          ∫ x in Ioi (0 : ℝ), f x / x ^ 2 := by
        refine integral_mono_ae (by rw [hrew]; exact hint_s.const_mul s⁻¹) hint ?_
        filter_upwards [hf_nn, ae_restrict_mem measurableSet_Ioi] with x hfx hx
        have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
        have hinv : 1 / (s ^ 2 + x ^ 2) ≤ 1 / x ^ 2 :=
          one_div_le_one_div_of_le hx2 (by linarith [sq_nonneg s])
        calc (1 / (s ^ 2 + x ^ 2)) * f x ≤ (1 / x ^ 2) * f x :=
              mul_le_mul_of_nonneg_right hinv hfx
          _ = f x / x ^ 2 := by ring
      have hmul : (2 / Real.pi * ∫ x in Ioi (0 : ℝ), (s / (s ^ 2 + x ^ 2)) * f x) / s =
          (2 / Real.pi) * ∫ x in Ioi (0 : ℝ), (1 / (s ^ 2 + x ^ 2)) * f x := by
        rw [hrew, integral_const_mul]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    have hlim_le2 : C_lim ≤ (2 / Real.pi) * ∫ x in Ioi (0 : ℝ), f x / x ^ 2 :=
      le_of_tendsto hlow hpt
    have hmul := mul_le_mul_of_nonneg_left hlim_le2 (by positivity : 0 ≤ Real.pi / 2)
    have hcancel : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [ne_of_gt Real.pi_pos]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  exact ⟨hint, le_antisymm hle hge⟩

/-- Strong convergence on all of `VSHSpace` from uniform norm bound and convergence on `basisVec`. -/
lemma tendsto_clm_apply_of_basis {F : Filter ℝ}
    (T : ℝ → (VSHSpace →L[ℂ] VSHSpace)) (T₀ : VSHSpace →L[ℂ] VSHSpace)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ σ in F, ‖T σ‖ ≤ C) (hbound₀ : ‖T₀‖ ≤ C)
    (hbasis : ∀ β : MultipoleChannel, Tendsto (fun σ => T σ (basisVec β)) F (𝓝 (T₀ (basisVec β)))) :
    ∀ v : VSHSpace, Tendsto (fun σ => T σ v) F (𝓝 (T₀ v)) := by
  have hspan : ∀ w ∈ Submodule.span ℂ (Set.range basisVec),
      Tendsto (fun σ => T σ w) F (𝓝 (T₀ w)) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hβ =>
      obtain ⟨β, rfl⟩ := hβ
      exact hbasis β
    | zero => simpa using tendsto_const_nhds
    | add x y _ _ hx hy =>
      simpa [map_add] using hx.add hy
    | smul c x _ hx =>
      simpa [map_smul] using hx.const_smul c
  intro v
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (3 * (C + 1)) := by positivity
  obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp (dense_span_basisVec v) _ hδ
  rw [dist_eq_norm] at hw_dist
  have hw_tend : ∀ᶠ σ in F, ‖T σ w - T₀ w‖ < ε / 3 := by
    simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp (hspan w hw_mem) (ε / 3) (by positivity))
  filter_upwards [hbound, hw_tend] with σ hTσ hwσ
  rw [dist_eq_norm]
  have h1 : T σ v - T₀ v = T σ (v - w) + (T σ w - T₀ w) + T₀ (w - v) := by
    rw [map_sub, map_sub]; abel
  rw [h1]
  have hn1 : ‖T σ (v - w)‖ ≤ C * ‖v - w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hTσ (norm_nonneg _))
  have hn2 : ‖T₀ (w - v)‖ ≤ C * ‖v - w‖ := by
    rw [norm_sub_rev]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hbound₀ (norm_nonneg _))
  have hCw : C * ‖v - w‖ < ε / 3 := by
    have hlt1 : C * ‖v - w‖ ≤ (C + 1) * ‖v - w‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlt2 : (C + 1) * ‖v - w‖ < (C + 1) * (ε / (3 * (C + 1))) :=
      mul_lt_mul_of_pos_left hw_dist (by positivity)
    have heq : (C + 1) * (ε / (3 * (C + 1))) = ε / 3 := by
      have hne : C + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  calc ‖T σ (v - w) + (T σ w - T₀ w) + T₀ (w - v)‖
      ≤ ‖T σ (v - w) + (T σ w - T₀ w)‖ + ‖T₀ (w - v)‖ := norm_add_le _ _
    _ ≤ ‖T σ (v - w)‖ + ‖T σ w - T₀ w‖ + ‖T₀ (w - v)‖ := by linarith [norm_add_le (T σ (v - w)) (T σ w - T₀ w)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Strong convergence of operator application `A σ (v σ) → A₀ v₀` under uniform bound on `A σ`. -/
lemma tendsto_clm_apply_of_tendsto {F : Filter ℝ}
    (A : ℝ → (VSHSpace →L[ℂ] VSHSpace)) (A₀ : VSHSpace →L[ℂ] VSHSpace)
    (v : ℝ → VSHSpace) (v₀ : VSHSpace) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᶠ σ in F, ‖A σ‖ ≤ M)
    (hA : Tendsto (fun σ => A σ v₀) F (𝓝 (A₀ v₀)))
    (hv : Tendsto v F (𝓝 v₀)) :
    Tendsto (fun σ => A σ (v σ)) F (𝓝 (A₀ v₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ σ in F, ‖A σ v₀ - A₀ v₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hA (ε / 2) (by positivity)
  have h2 : ∀ᶠ σ in F, ‖v σ - v₀‖ < ε / (2 * (M + 1)) := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hv (ε / (2 * (M + 1))) (by positivity)
  filter_upwards [hbound, h1, h2] with σ hAσ h1σ h2σ
  rw [dist_eq_norm]
  have hsplit : A σ (v σ) - A₀ v₀ = A σ (v σ - v₀) + (A σ v₀ - A₀ v₀) := by
    rw [map_sub]; abel
  rw [hsplit]
  have hMle : ‖A σ (v σ - v₀)‖ < ε / 2 := by
    calc ‖A σ (v σ - v₀)‖ ≤ ‖A σ‖ * ‖v σ - v₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖v σ - v₀‖ := mul_le_mul_of_nonneg_right hAσ (norm_nonneg _)
      _ ≤ (M + 1) * ‖v σ - v₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left h2σ (by positivity)
      _ = ε / 2 := by
          have hne : M + 1 ≠ 0 := by positivity
          field_simp [hne]
  calc ‖A σ (v σ - v₀) + (A σ v₀ - A₀ v₀)‖
      ≤ ‖A σ (v σ - v₀)‖ + ‖A σ v₀ - A₀ v₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hMle h1σ
    _ = ε := by ring

/-- Neumann series evaluation: `Ring.inverse (1 + K) v = ∑' n, ((-K) ^ n) v` for `‖K‖ < 1`. -/
lemma ring_inverse_one_add_apply_eq_tsum (K : VSHSpace →L[ℂ] VSHSpace) (hK : ‖K‖ < 1)
    (v : VSHSpace) :
    Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + K) v =
      ∑' n : ℕ, ((-K) ^ n) v := by
  have hK' : ‖-K‖ < 1 := by simpa using hK
  have hinv : Ring.inverse ((1 : VSHSpace →L[ℂ] VSHSpace) + K) = ∑' n : ℕ, (-K) ^ n := by
    have h := NormedRing.inverse_one_sub (-K) hK'
    rw [sub_neg_eq_add] at h
    exact h
  have hsum : Summable (fun n : ℕ => (-K) ^ n) := _root_.summable_geometric_of_norm_lt_one hK'
  rw [hinv]
  exact ((ContinuousLinearMap.apply ℂ VSHSpace v).hasSum hsum.hasSum).tsum_eq.symm

/-- Normal boundary convergence of `regAdmittance` to `regAdmittanceBdry` proved directly from
`body.gammaL_bdry` via strong operator convergence and Neumann-series dominated convergence. -/
theorem reg_admittance_bdry_limit (hH : Thm1HankelInputs) (body : PassiveBodyInput)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : MultipoleChannel) :
    ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ (regAdmittanceBdry hH body r α x).re ∧
      Tendsto (fun σ : ℝ => (regAdmittance hH body r α ((σ : ℂ) - Complex.I * (x : ℂ))).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (regAdmittanceBdry hH body r α x).re) := by
  filter_upwards [body.gammaL_bdry, ae_restrict_mem measurableSet_Ioi] with x ⟨hcontr_x, hgamma_basis⟩ hx
  have hxpos : 0 < x := hx
  set s0 : ℂ := -Complex.I * (x : ℂ)
  set Zb : MultipoleChannel → ℂ := fun β => exteriorImpedance β.ell s0
  have hZb : ∀ β : MultipoleChannel, 0 ≤ (Zb β).re := fun β => by
    rw [hH.exterior_imag_axis_re β.ell β.ell_pos x hxpos]
    exact (exteriorResistance_pos hH β.ell_pos hxpos).le
  -- Nonnegativity of Re(regAdmittanceBdry)
  have hnn_b : 0 ≤ (regAdmittanceBdry hH body r α x).re := by
    obtain ⟨heq_b, href_b, _⟩ := reg_coupled_solve Zb hZb (body.gammaLb x) hcontr_x hr0 hr1 (basisVec α)
    have hb_eq : regAdmittanceBdry hH body r α x =
        @inner ℂ VSHSpace _ (basisVec α) (regJOp Zb hZb (body.gammaLb x) r (basisVec α)) := by
      dsimp only [regAdmittanceBdry, Zb, s0]; split_ifs; rfl
    rw [hb_eq]
    have hen := coupled_energy_identity Zb heq_b
    have huj := inner_re_nonneg_of_contraction hcontr_x hr0.le hr1.le href_b
    have hsn := hen.nonneg fun β => mul_nonneg (hZb β) (sq_nonneg _)
    linarith
  refine ⟨hnn_b, ?_⟩
  -- Strong convergence of gammaL (σ - ix) → gammaLb x
  set sMap : ℝ → ℂ := fun σ => (σ : ℂ) - Complex.I * (x : ℂ)
  have hsMap_re : ∀ σ : ℝ, 0 < σ → 0 < (sMap σ).re := fun σ hσ => by
    simp only [sMap, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero]
    exact hσ
  have hsMap_tend : Tendsto sMap (𝓝[>] (0 : ℝ)) (𝓝[{s : ℂ | 0 ≤ s.re ∧ s ≠ 0}] s0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto sMap (𝓝 (0 : ℝ)) (𝓝 ((0 : ℂ) - Complex.I * (x : ℂ))) :=
        (Complex.continuous_ofReal.tendsto 0).sub tendsto_const_nhds
      simpa [s0] using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hre : 0 < (sMap σ).re := hsMap_re σ hσ
      exact ⟨hre.le, by intro h; rw [h] at hre; simp at hre⟩
  have hs0_mem : s0 ∈ {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} := by
    refine ⟨by simp [s0], ?_⟩
    intro h; have := congr_arg Complex.im h; simp [s0] at this; linarith
  have hZ_tend : ∀ β : MultipoleChannel,
      Tendsto (fun σ : ℝ => exteriorImpedance β.ell (sMap σ)) (𝓝[>] (0 : ℝ)) (𝓝 (Zb β)) :=
    fun β => ((hH.exterior_cont β.ell β.ell_pos s0 hs0_mem).tendsto).comp hsMap_tend
  have hGamma_strong : ∀ v : VSHSpace,
      Tendsto (fun σ : ℝ => body.gammaL (sMap σ) v) (𝓝[>] (0 : ℝ)) (𝓝 (body.gammaLb x v)) :=
    tendsto_clm_apply_of_basis (fun σ => body.gammaL (sMap σ)) (body.gammaLb x) 1 zero_le_one
      (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact body.contraction _ (hsMap_re σ hσ))
      hcontr_x hgamma_basis
  -- Strong convergence of cayleyExt and driveExt
  set Gext : ℝ → (VSHSpace →L[ℂ] VSHSpace) := fun σ =>
    if hσ : 0 < σ then
      cayleyExtOp (fun β => exteriorImpedance β.ell (sMap σ))
        (fun β => (exterior_re_pos hH β.ell_pos (hsMap_re σ hσ)).le)
    else 0
  set Gext₀ : VSHSpace →L[ℂ] VSHSpace := cayleyExtOp Zb hZb
  set Dext : ℝ → (VSHSpace →L[ℂ] VSHSpace) := fun σ =>
    if hσ : 0 < σ then
      driveExtOp (fun β => exteriorImpedance β.ell (sMap σ))
        (fun β => (exterior_re_pos hH β.ell_pos (hsMap_re σ hσ)).le)
    else 0
  set Dext₀ : VSHSpace →L[ℂ] VSHSpace := driveExtOp Zb hZb
  have hGext_norm : ∀ σ : ℝ, 0 < σ → ‖Gext σ‖ ≤ 1 := fun σ hσ => by
    dsimp only [Gext]; split_ifs; exact cayley_ext_contraction _ _
  have hDext_norm : ∀ σ : ℝ, 0 < σ → ‖Dext σ‖ ≤ 2 := fun σ hσ => by
    dsimp only [Dext]; split_ifs; exact norm_driveExtOp_le _ _
  have hGext_strong : ∀ v : VSHSpace,
      Tendsto (fun σ : ℝ => Gext σ v) (𝓝[>] (0 : ℝ)) (𝓝 (Gext₀ v)) := by
    refine tendsto_clm_apply_of_basis Gext Gext₀ 1 zero_le_one
      (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact hGext_norm σ hσ)
      (cayley_ext_contraction Zb hZb) fun β => ?_
    have hcoeff : Tendsto
        (fun σ : ℝ => (exteriorImpedance β.ell (sMap σ) - 1) / (exteriorImpedance β.ell (sMap σ) + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 ((Zb β - 1) / (Zb β + 1))) :=
      ((hZ_tend β).sub tendsto_const_nhds).div ((hZ_tend β).add tendsto_const_nhds)
        (add_one_ne_zero (hZb β))
    have hsmul := hcoeff.smul_const (basisVec β)
    rw [show Gext₀ (basisVec β) = ((Zb β - 1) / (Zb β + 1)) • basisVec β from
      diagOp_basisVec _ _ _ _ β]
    refine hsmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσpos : 0 < σ := hσ
    dsimp only [Gext]; split_ifs
    rw [cayleyExtOp, diagOp_basisVec]
  have hDext_basis_α :
      Tendsto (fun σ : ℝ => Dext σ (basisVec α)) (𝓝[>] (0 : ℝ)) (𝓝 (Dext₀ (basisVec α))) := by
    have hcoeff : Tendsto
        (fun σ : ℝ => (2 : ℂ) / (exteriorImpedance α.ell (sMap σ) + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℂ) / (Zb α + 1))) :=
      tendsto_const_nhds.div ((hZ_tend α).add tendsto_const_nhds) (add_one_ne_zero (hZb α))
    have hsmul := hcoeff.smul_const (basisVec α)
    rw [show Dext₀ (basisVec α) = ((2 : ℂ) / (Zb α + 1)) • basisVec α from
      diagOp_basisVec _ _ _ _ α]
    refine hsmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσpos : 0 < σ := hσ
    dsimp only [Dext]; split_ifs
    rw [driveExtOp, diagOp_basisVec]
  -- Strong convergence of K(σ) = r • (Gext σ ∘L gammaL (sMap σ)) → K₀
  set K : ℝ → (VSHSpace →L[ℂ] VSHSpace) := fun σ => (r : ℂ) • ((Gext σ).comp (body.gammaL (sMap σ)))
  set K₀ : VSHSpace →L[ℂ] VSHSpace := (r : ℂ) • (Gext₀.comp (body.gammaLb x))
  have hK_norm : ∀ σ : ℝ, 0 < σ → ‖K σ‖ ≤ r := fun σ hσ => by
    simp only [K, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖(Gext σ).comp (body.gammaL (sMap σ))‖
        ≤ r * (‖Gext σ‖ * ‖body.gammaL (sMap σ)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hr0.le
      _ ≤ r * (1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hGext_norm σ hσ) (body.contraction _ (hsMap_re σ hσ)) (norm_nonneg _) zero_le_one)
            hr0.le
      _ = r := by ring
  have hK₀_norm : ‖K₀‖ ≤ r := by
    simp only [K₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖Gext₀.comp (body.gammaLb x)‖
        ≤ r * (‖Gext₀‖ * ‖body.gammaLb x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hr0.le
      _ ≤ r * (1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (cayley_ext_contraction Zb hZb) hcontr_x (norm_nonneg _) zero_le_one)
            hr0.le
      _ = r := by ring
  have hK_strong : ∀ v : VSHSpace,
      Tendsto (fun σ : ℝ => (-K σ) v) (𝓝[>] (0 : ℝ)) (𝓝 ((-K₀) v)) := by
    intro v
    have hcomp : Tendsto (fun σ : ℝ => Gext σ (body.gammaL (sMap σ) v)) (𝓝[>] (0 : ℝ))
        (𝓝 (Gext₀ (body.gammaLb x v))) :=
      tendsto_clm_apply_of_tendsto Gext Gext₀ (fun σ => body.gammaL (sMap σ) v)
        (body.gammaLb x v) 1 zero_le_one
        (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact hGext_norm σ hσ)
        (hGext_strong (body.gammaLb x v)) (hGamma_strong v)
    have hsmul := (hcomp.const_smul (r : ℂ)).neg
    simpa [K, K₀] using hsmul
  -- Termwise convergence of Neumann series ((-K σ)^n) (Dext σ e_α) → ((-K₀)^n) (Dext₀ e_α)
  have hterm_tend : ∀ n : ℕ,
      Tendsto (fun σ : ℝ => ((-K σ) ^ n) (Dext σ (basisVec α))) (𝓝[>] (0 : ℝ))
        (𝓝 (((-K₀) ^ n) (Dext₀ (basisVec α)))) := by
    intro n
    induction n with
    | zero => simpa using hDext_basis_α
    | succ k ih =>
      have hpow : ∀ (A : VSHSpace →L[ℂ] VSHSpace) (w : VSHSpace),
          (A ^ (k + 1)) w = A ((A ^ k) w) := fun A w => by rw [pow_succ']; rfl
      simp_rw [hpow]
      exact tendsto_clm_apply_of_tendsto (fun σ => -K σ) (-K₀)
        (fun σ => ((-K σ) ^ k) (Dext σ (basisVec α))) (((-K₀) ^ k) (Dext₀ (basisVec α)))
        r hr0.le
        (by filter_upwards [self_mem_nhdsWithin] with σ hσ; rw [norm_neg]; exact hK_norm σ hσ)
        (hK_strong _) ih
  -- Dominated convergence of the Neumann series for c_+
  have hcP_tend : Tendsto
      (fun σ : ℝ => ∑' n : ℕ, ((-K σ) ^ n) (Dext σ (basisVec α)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' n : ℕ, ((-K₀) ^ n) (Dext₀ (basisVec α)))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left 2) hterm_tend ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ n
    have hσpos : 0 < σ := hσ
    have hpow_le : ‖(-K σ) ^ n‖ ≤ r ^ n := by
      cases n with
      | zero =>
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)
      | succ k =>
        calc ‖(-K σ) ^ (k + 1)‖ ≤ ‖-K σ‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
          _ ≤ r ^ (k + 1) := by
              rw [norm_neg]
              exact pow_le_pow_left₀ (norm_nonneg _) (hK_norm σ hσpos) _
    calc ‖((-K σ) ^ n) (Dext σ (basisVec α))‖
        ≤ ‖(-K σ) ^ n‖ * ‖Dext σ (basisVec α)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ r ^ n * (‖Dext σ‖ * ‖basisVec α‖) :=
          mul_le_mul hpow_le (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
      _ ≤ r ^ n * (2 * 1) := by
          rw [norm_basisVec]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hDext_norm σ hσpos) zero_le_one) (by positivity)
      _ = 2 * r ^ n := by ring
  -- Identify sums with c_+(σ) and c_+₀, then pass to j and Re ⟪e_α, j⟫
  set cP₀ : VSHSpace := regCPlusOp Zb hZb (body.gammaLb x) r (basisVec α)
  have hcP₀_eq : ∑' n : ℕ, ((-K₀) ^ n) (Dext₀ (basisVec α)) = cP₀ :=
    (ring_inverse_one_add_apply_eq_tsum K₀ (lt_of_le_of_lt hK₀_norm hr1) (Dext₀ (basisVec α))).symm
  rw [hcP₀_eq] at hcP_tend
  have hGamma_cP : Tendsto
      (fun σ : ℝ => body.gammaL (sMap σ) (∑' n : ℕ, ((-K σ) ^ n) (Dext σ (basisVec α))))
      (𝓝[>] (0 : ℝ)) (𝓝 (body.gammaLb x cP₀)) :=
    tendsto_clm_apply_of_tendsto (fun σ => body.gammaL (sMap σ)) (body.gammaLb x)
      (fun σ => ∑' n : ℕ, ((-K σ) ^ n) (Dext σ (basisVec α))) cP₀ 1 zero_le_one
      (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact body.contraction _ (hsMap_re σ hσ))
      (hGamma_strong cP₀) hcP_tend
  have hj_tend : Tendsto
      (fun σ : ℝ => (1 / 2 : ℂ) •
        ((∑' n : ℕ, ((-K σ) ^ n) (Dext σ (basisVec α))) +
          (r : ℂ) • body.gammaL (sMap σ) (∑' n : ℕ, ((-K σ) ^ n) (Dext σ (basisVec α)))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (regJOp Zb hZb (body.gammaLb x) r (basisVec α))) := by
    have h1 := (hcP_tend.add (hGamma_cP.const_smul (r : ℂ))).const_smul (1 / 2 : ℂ)
    exact h1
  have hy_tend := Complex.continuous_re.continuousAt.tendsto.comp
    (((innerSL ℂ (basisVec α)).continuous.tendsto _).comp hj_tend)
  have hb_eq : (regAdmittanceBdry hH body r α x).re =
      (@inner ℂ VSHSpace _ (basisVec α) (regJOp Zb hZb (body.gammaLb x) r (basisVec α))).re := by
    dsimp only [regAdmittanceBdry, Zb, s0]; split_ifs; rfl
  rw [hb_eq]
  refine hy_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσpos : 0 < σ := hσ
  have hre := hsMap_re σ hσpos
  have hG_eq : Gext σ = cayleyExtOp (fun β => exteriorImpedance β.ell (sMap σ))
      (fun β => (exterior_re_pos hH β.ell_pos hre).le) := by
    dsimp only [Gext]; split_ifs; rfl
  have hD_eq : Dext σ = driveExtOp (fun β => exteriorImpedance β.ell (sMap σ))
      (fun β => (exterior_re_pos hH β.ell_pos hre).le) := by
    dsimp only [Dext]; split_ifs; rfl
  have hsum_eq : ∑' n : ℕ, ((-K σ) ^ n) (Dext σ (basisVec α)) =
      regCPlusOp (fun β => exteriorImpedance β.ell (sMap σ))
        (fun β => (exterior_re_pos hH β.ell_pos hre).le) (body.gammaL (sMap σ)) r (basisVec α) := by
    rw [← ring_inverse_one_add_apply_eq_tsum (K σ) (lt_of_le_of_lt (hK_norm σ hσ) hr1)
      (Dext σ (basisVec α))]
    dsimp only [K, regCPlusOp]
    rw [hG_eq, hD_eq]
    rfl
  have hre' : 0 < ((σ : ℂ) - Complex.I * (x : ℂ)).re := hre
  simp only [Function.comp_def, innerSL_apply_apply, regAdmittance]
  split_ifs
  rw [hsum_eq]
  rfl

/-- Fixed-`s > 0` Herglotz integral inequality for `regAdmittanceBdry` (used by `thm1_bridge_of_real_bound`). -/
lemma reg_herglotz_fixed_s_bound (hH : Thm1HankelInputs) (hHN : HerglotzNevanlinnaInput)
    (body : PassiveBodyInput) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : MultipoleChannel)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * (regAdmittanceBdry hH body r α x).re) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), (1 / (s ^ 2 + x ^ 2)) * (regAdmittanceBdry hH body r α x).re) ≤
      Real.pi / 2 * ((regAdmittance hH body r α (s : ℂ)).re / s) := by
  obtain ⟨hdiff, hpr, hconj, _⟩ := reg_admittance_properties hH body hr0 hr1 α
  set y := regAdmittance hH body r α
  set gSeq : ℕ → ℝ → ℝ := fun n x =>
    (y (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - Complex.I * (x : ℂ))).re
  have hg_cont : ∀ n, Continuous (gSeq n) := by
    intro n
    have hmap : Continuous (fun x : ℝ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - Complex.I * (x : ℂ)) :=
      continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
    have hmapsTo : ∀ x : ℝ, ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - Complex.I * (x : ℂ) ∈ rightHalfPlane := by
      intro x
      show 0 < (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - Complex.I * (x : ℂ)).re
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero]
      positivity
    exact Complex.continuous_re.comp (hdiff.continuousOn.comp_continuous hmap hmapsTo)
  set f : ℝ → ℝ := fun x =>
    (Filter.liminf (fun n : ℕ => ENNReal.ofReal (gSeq n x)) atTop).toReal
  have hf_meas : Measurable f :=
    (Measurable.liminf fun n => (hg_cont n).measurable.ennreal_ofReal).ennreal_toReal
  have hf_nn : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hbdry_raw := reg_admittance_bdry_limit hH body hr0 hr1 α
  have hf_ae_eq : f =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x => (regAdmittanceBdry hH body r α x).re := by
    have hσ_tend : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall fun _ => by show (0 : ℝ) < _; positivity⟩
    filter_upwards [hbdry_raw] with x ⟨hnn, htend⟩
    have hg_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (gSeq n x)) atTop
        (𝓝 (ENNReal.ofReal (regAdmittanceBdry hH body r α x).re)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htend.comp hσ_tend)
    simp only [f, hg_tend.liminf_eq, ENNReal.toReal_ofReal hnn]
  have hbdry_f : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun σ : ℝ => (y ((σ : ℂ) - Complex.I * (x : ℂ))).re) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    filter_upwards [hbdry_raw, hf_ae_eq] with x ⟨_, htend⟩ heq
    rwa [heq]
  obtain ⟨aInf, a0, νSing, haInf, ha0, _, _, hrep⟩ :=
    hHN.rep y f hdiff hpr hconj hf_meas hf_nn hbdry_f
  obtain ⟨hint, _, heq⟩ := hrep s hs
  have hsing_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), s / (s ^ 2 + x ^ 2) ∂νSing :=
    integral_nonneg fun x => by positivity
  have hdrop : (2 / Real.pi) * (∫ x in Ioi (0 : ℝ), (s / (s ^ 2 + x ^ 2)) * f x) ≤
      (y (s : ℂ)).re := by
    have h1 : 0 ≤ aInf * s := mul_nonneg haInf hs.le
    have h2 : 0 ≤ a0 / s := div_nonneg ha0 hs.le
    have h3 : 0 ≤ (2 / Real.pi) * (∫ x in Ioi (0 : ℝ), s / (s ^ 2 + x ^ 2) ∂νSing) :=
      mul_nonneg (by positivity) hsing_nn
    linarith
  have hrew : (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * f x) =
      fun x : ℝ => s⁻¹ * ((s / (s ^ 2 + x ^ 2)) * f x) := by
    ext x; field_simp [ne_of_gt hs]
  have hint_f : IntegrableOn (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * f x) (Ioi (0 : ℝ)) := by
    rw [hrew]; exact hint.const_mul s⁻¹
  have hle_f : (∫ x in Ioi (0 : ℝ), (1 / (s ^ 2 + x ^ 2)) * f x) ≤
      Real.pi / 2 * ((y (s : ℂ)).re / s) := by
    rw [hrew, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hdrop (by positivity : 0 ≤ Real.pi / 2)
    have hmul : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [ne_of_gt Real.pi_pos]
    rw [← mul_assoc, hmul, one_mul] at h1
    calc s⁻¹ * (∫ x in Ioi (0 : ℝ), (s / (s ^ 2 + x ^ 2)) * f x)
        ≤ s⁻¹ * (Real.pi / 2 * (y (s : ℂ)).re) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.pi / 2 * ((y (s : ℂ)).re / s) := by ring
  have hcongr : (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * f x) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * (regAdmittanceBdry hH body r α x).re) := by
    filter_upwards [hf_ae_eq] with x hx
    rw [hx]
  exact ⟨hint_f.congr_fun_ae hcongr, by rw [← integral_congr_ae hcongr]; exact hle_f⟩

/-- Parameterized regularized Herglotz bound for `regAdmittanceBdry` (also reusable by Theorem 2!). -/
theorem reg_herglotz_bound_of_lim_le (hH : Thm1HankelInputs) (hHN : HerglotzNevanlinnaInput)
    (body : PassiveBodyInput) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : MultipoleChannel)
    (C_lim : ℝ) (hC : 0 ≤ C_lim)
    (hlim : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (regAdmittance hH body r α (s : ℂ)).re / s ≤ C_lim + ε) :
    IntegrableOn (fun x : ℝ => (regAdmittanceBdry hH body r α x).re / x ^ 2) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), (regAdmittanceBdry hH body r α x).re / x ^ 2) ≤ Real.pi / 2 * C_lim := by
  obtain ⟨hdiff, hpr, hconj, _⟩ := reg_admittance_properties hH body hr0 hr1 α
  -- Construct a strictly measurable representative `f` via liminf along σ_n = 1/(n+1) → 0⁺
  set y := regAdmittance hH body r α
  set gSeq : ℕ → ℝ → ℝ := fun n x =>
    (y (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - Complex.I * (x : ℂ))).re
  have hg_cont : ∀ n, Continuous (gSeq n) := by
    intro n
    have hmap : Continuous (fun x : ℝ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - Complex.I * (x : ℂ)) :=
      continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
    have hmapsTo : ∀ x : ℝ, ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - Complex.I * (x : ℂ) ∈ rightHalfPlane := by
      intro x
      show 0 < (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - Complex.I * (x : ℂ)).re
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero]
      positivity
    exact Complex.continuous_re.comp
      (hdiff.continuousOn.comp_continuous hmap hmapsTo)
  set f : ℝ → ℝ := fun x =>
    (Filter.liminf (fun n : ℕ => ENNReal.ofReal (gSeq n x)) atTop).toReal
  have hf_meas : Measurable f :=
    (Measurable.liminf fun n => (hg_cont n).measurable.ennreal_ofReal).ennreal_toReal
  have hf_nn : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hbdry_raw := reg_admittance_bdry_limit hH body hr0 hr1 α
  have hf_ae_eq : f =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x => (regAdmittanceBdry hH body r α x).re := by
    have hσ_tend : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall fun _ => by show (0 : ℝ) < _; positivity⟩
    filter_upwards [hbdry_raw] with x ⟨hnn, htend⟩
    have hg_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (gSeq n x)) atTop
        (𝓝 (ENNReal.ofReal (regAdmittanceBdry hH body r α x).re)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htend.comp hσ_tend)
    simp only [f, hg_tend.liminf_eq, ENNReal.toReal_ofReal hnn]
  have hbdry_f : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun σ : ℝ => (y ((σ : ℂ) - Complex.I * (x : ℂ))).re) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    filter_upwards [hbdry_raw, hf_ae_eq] with x ⟨_, htend⟩ heq
    rwa [heq]
  obtain ⟨hint, hle⟩ :=
    herglotz_bound_of_lim_le hHN y f C_lim hC hdiff hpr hconj hf_meas hf_nn hbdry_f hlim
  have hdiv_eq : (fun x : ℝ => f x / x ^ 2) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun x : ℝ => (regAdmittanceBdry hH body r α x).re / x ^ 2) := by
    filter_upwards [hf_ae_eq] with x hx
    rw [hx]
  exact ⟨hint.congr_fun_ae hdiv_eq, by rw [← integral_congr_ae hdiv_eq]; exact hle⟩

/-- Theorem 1 regularized Herglotz bound: `∫_0^∞ Re y_α^{(r)}(-ix) / x² dx ≤ π / (2ℓ)`. -/
theorem reg_herglotz_bound (hH : Thm1HankelInputs) (hHN : HerglotzNevanlinnaInput)
    (body : PassiveBodyInput) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : MultipoleChannel) :
    IntegrableOn (fun x : ℝ => (regAdmittanceBdry hH body r α x).re / x ^ 2) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), (regAdmittanceBdry hH body r α x).re / x ^ 2) ≤
      Real.pi / (2 * (α.ell : ℝ)) := by
  have hℓpos : (0 : ℝ) < (α.ell : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one α.ell_pos)
  have hlim : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        (regAdmittance hH body r α (s : ℂ)).re / s ≤ 1 / (α.ell : ℝ) + ε := by
    intro ε hε
    have hlow_re : Tendsto (fun s : ℝ => s * (exteriorImpedance α.ell (s : ℂ)).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (α.ell : ℝ)) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp (hH.exterior_low_freq α.ell α.ell_pos)
      simpa [Function.comp_def, Complex.mul_re] using h
    have hinv : Tendsto (fun s : ℝ => (s * (exteriorImpedance α.ell (s : ℂ)).re)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 ((α.ell : ℝ)⁻¹)) :=
      hlow_re.inv₀ (ne_of_gt hℓpos)
    have hlt : (α.ell : ℝ)⁻¹ < 1 / (α.ell : ℝ) + ε := by
      rw [one_div]; linarith
    filter_upwards [self_mem_nhdsWithin, hinv.eventually (gt_mem_nhds hlt)] with s hs hbound
    have hrb := (reg_admittance_properties hH body hr0 hr1 α).2.2.2 s hs
    have h1 : (regAdmittance hH body r α (s : ℂ)).re / s ≤
        (s * (exteriorImpedance α.ell (s : ℂ)).re)⁻¹ := by
      have := div_le_div_of_nonneg_right hrb (le_of_lt hs)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
    exact h1.trans hbound.le
  obtain ⟨hint, hle⟩ := reg_herglotz_bound_of_lim_le hH hHN body hr0 hr1 α
    (1 / (α.ell : ℝ)) (by positivity) hlim
  exact ⟨hint, by convert hle using 1; ring⟩

end HerglotzBounds

/-! ### 6. Regularized Scattering Operator, `r ↑ 1` Passage, and Quadratic Unitarity Bounds -/

section ScatteringAndUnitarity

/-- Diagonal sign-flip operator `diag(polSign β.pol)`. -/
noncomputable def polSignOp : VSHSpace →L[ℂ] VSHSpace :=
  diagOp (fun β => polSign β.pol) 1 zero_le_one (fun β => by rw [norm_polSign])

/-- Diagonal unimodular conjugate-phase operator `diag(star (hankelPhase β.ell x))` for `x > 0`. -/
noncomputable def phaseStarOp (hH : Thm1HankelInputs) {x : ℝ} (hx : 0 < x) :
    VSHSpace →L[ℂ] VSHSpace :=
  diagOp (fun β => star (hankelPhase β.ell x)) 1 zero_le_one (fun β => by
    rw [norm_star, norm_hankelPhase hH β.ell_pos hx])

/-- Diagonal exterior square-root resistance operator `diag(√R_{ext,β}(x))` for `x > 0`. -/
noncomputable def resSqrtOp (hH : Thm1HankelInputs) {x : ℝ} (hx : 0 < x) :
    VSHSpace →L[ℂ] VSHSpace :=
  diagOp (fun β => (Real.sqrt (exteriorResistance β.ell x) : ℂ)) 1 zero_le_one (fun β => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (exteriorResistance β.ell x) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (exteriorResistance_le_one hH β.ell_pos hx)
      _ = 1 := Real.sqrt_one)

/-- Regularized coupled scattering operator `Sreg(x, r)` matching `body.scat_from_reg`. -/
noncomputable def regScatOp (hH : Thm1HankelInputs) (body : PassiveBodyInput)
    {x : ℝ} (hx : 0 < x) (r : ℝ) : VSHSpace →L[ℂ] VSHSpace :=
  let Zb : MultipoleChannel → ℂ := fun β => exteriorImpedance β.ell (-Complex.I * (x : ℂ))
  let hZb : ∀ β : MultipoleChannel, 0 ≤ (Zb β).re := fun β => by
    rw [hH.exterior_imag_axis_re β.ell β.ell_pos x hx]
    exact (exteriorResistance_pos hH β.ell_pos hx).le
  let Gdrive := (2 : ℂ) • ((resSqrtOp hH hx).comp ((phaseStarOp hH hx).comp polSignOp))
  polSignOp.comp
    (((phaseStarOp hH hx).comp ((resSqrtOp hH hx).comp ((regJOp Zb hZb (body.gammaLb x) r).comp Gdrive))) -
     ((phaseStarOp hH hx).comp ((phaseStarOp hH hx).comp polSignOp)))

/-- `regScatOp` satisfies the exact coupled boundary equations of `body.scat_from_reg`,
is a contraction `‖regScatOp‖ ≤ 1`, and satisfies the exact diagonal admittance identity. -/
theorem reg_scattering_op (hH : Thm1HankelInputs) (body : PassiveBodyInput)
    {x : ℝ} (hx : 0 < x) (hcontr : ‖body.gammaLb x‖ ≤ 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ a : VSHSpace,
      ∃ u j : VSHSpace,
        (∀ γ : MultipoleChannel,
          @inner ℂ VSHSpace _ (basisVec γ) u +
            exteriorImpedance γ.ell (-Complex.I * (x : ℂ)) *
              @inner ℂ VSHSpace _ (basisVec γ) j =
            2 * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) *
              star (hankelPhase γ.ell x) * (polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) a)) ∧
        j - u = (r : ℂ) • body.gammaLb x (j + u) ∧
        ∀ γ : MultipoleChannel,
          polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) (regScatOp hH body hx r a) =
            star (hankelPhase γ.ell x) * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) *
              @inner ℂ VSHSpace _ (basisVec γ) j -
              (star (hankelPhase γ.ell x)) ^ 2 *
                (polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) a)) ∧
    ‖regScatOp hH body hx r‖ ≤ 1 ∧
    (∀ α : MultipoleChannel,
      exteriorResistance α.ell x * (regAdmittanceBdry hH body r α x).re =
        (1 + (hankelPhase α.ell x ^ 2 *
          @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hx r (basisVec α))).re) / 2) := by
  set Zb : MultipoleChannel → ℂ := fun β => exteriorImpedance β.ell (-Complex.I * (x : ℂ))
  have hZb : ∀ β : MultipoleChannel, 0 ≤ (Zb β).re := fun β => by
    rw [hH.exterior_imag_axis_re β.ell β.ell_pos x hx]
    exact (exteriorResistance_pos hH β.ell_pos hx).le
  set Gdrive : VSHSpace →L[ℂ] VSHSpace :=
    (2 : ℂ) • ((resSqrtOp hH hx).comp ((phaseStarOp hH hx).comp polSignOp))
  have hGdrive_coord : ∀ (a : VSHSpace) (γ : MultipoleChannel),
      @inner ℂ VSHSpace _ (basisVec γ) (Gdrive a) =
        2 * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) *
          star (hankelPhase γ.ell x) * (polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) a) := by
    intro a γ
    have h1 : Gdrive a = (2 : ℂ) • (resSqrtOp hH hx (phaseStarOp hH hx (polSignOp a))) := rfl
    rw [h1, inner_smul_right, resSqrtOp, inner_basisVec_diagOp, phaseStarOp, inner_basisVec_diagOp,
      polSignOp, inner_basisVec_diagOp]
    ring
  have hS_coord : ∀ (a : VSHSpace) (γ : MultipoleChannel),
      polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) (regScatOp hH body hx r a) =
        star (hankelPhase γ.ell x) * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) *
          @inner ℂ VSHSpace _ (basisVec γ) (regJOp Zb hZb (body.gammaLb x) r (Gdrive a)) -
          (star (hankelPhase γ.ell x)) ^ 2 *
            (polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) a) := by
    intro a γ
    have h1 : regScatOp hH body hx r a =
        polSignOp (phaseStarOp hH hx (resSqrtOp hH hx (regJOp Zb hZb (body.gammaLb x) r (Gdrive a))) -
          phaseStarOp hH hx (phaseStarOp hH hx (polSignOp a))) := rfl
    rw [h1, polSignOp, inner_basisVec_diagOp, ← mul_assoc, polSign_mul_self, one_mul,
      inner_sub_right, phaseStarOp, inner_basisVec_diagOp, resSqrtOp, inner_basisVec_diagOp,
      inner_basisVec_diagOp, inner_basisVec_diagOp, inner_basisVec_diagOp]
    ring
  -- 1. Coupled equations
  have hcoupled : ∀ a : VSHSpace,
      ∃ u j : VSHSpace,
        (∀ γ : MultipoleChannel,
          @inner ℂ VSHSpace _ (basisVec γ) u +
            exteriorImpedance γ.ell (-Complex.I * (x : ℂ)) *
              @inner ℂ VSHSpace _ (basisVec γ) j =
            2 * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) *
              star (hankelPhase γ.ell x) * (polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) a)) ∧
        j - u = (r : ℂ) • body.gammaLb x (j + u) ∧
        ∀ γ : MultipoleChannel,
          polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) (regScatOp hH body hx r a) =
            star (hankelPhase γ.ell x) * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) *
              @inner ℂ VSHSpace _ (basisVec γ) j -
              (star (hankelPhase γ.ell x)) ^ 2 *
                (polSign γ.pol * @inner ℂ VSHSpace _ (basisVec γ) a) := by
    intro a
    obtain ⟨heq, href, _⟩ := reg_coupled_solve Zb hZb (body.gammaLb x) hcontr hr0 hr1 (Gdrive a)
    refine ⟨regUOp Zb hZb (body.gammaLb x) r (Gdrive a),
      regJOp Zb hZb (body.gammaLb x) r (Gdrive a), ?_, href, hS_coord a⟩
    intro γ
    simpa [Zb, hGdrive_coord a γ] using heq γ
  -- 2. Contraction ‖regScatOp‖ ≤ 1 via exact energy identity
  have hnorm : ‖regScatOp hH body hx r‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    rw [one_mul]
    set g := Gdrive a
    set u := regUOp Zb hZb (body.gammaLb x) r g
    set j := regJOp Zb hZb (body.gammaLb x) r g
    set b := regScatOp hH body hx r a
    obtain ⟨heq, href, _⟩ := reg_coupled_solve Zb hZb (body.gammaLb x) hcontr hr0 hr1 g
    have hen := coupled_energy_identity Zb heq
    have huj : 0 ≤ (@inner ℂ VSHSpace _ u j).re :=
      inner_re_nonneg_of_contraction hcontr hr0.le hr1.le href
    have hinner := Complex.reCLM.hasSum (hasSum_vsh_inner g j)
    have hsum_a := hasSum_vsh_norm_sq a
    have hsum_b := hasSum_vsh_norm_sq b
    have hpt : ∀ γ : MultipoleChannel,
        ‖a γ‖ ^ 2 - ‖b γ‖ ^ 2 =
          Complex.reCLM (star (g γ) * j γ) -
            (Zb γ).re * ‖@inner ℂ VSHSpace _ (basisVec γ) j‖ ^ 2 := by
      intro γ
      have hR : (Zb γ).re = exteriorResistance γ.ell x :=
        hH.exterior_imag_axis_re γ.ell γ.ell_pos x hx
      have hRpos : 0 ≤ exteriorResistance γ.ell x := (exteriorResistance_pos hH γ.ell_pos hx).le
      have hsc := hS_coord a γ
      simp only [inner_basisVec_left] at hsc
      have hb_norm : ‖b γ‖ =
          ‖(Real.sqrt (exteriorResistance γ.ell x) : ℂ) * j γ -
            star (hankelPhase γ.ell x) * (polSign γ.pol * a γ)‖ := by
        have h1 : ‖polSign γ.pol * b γ‖ = ‖b γ‖ := by rw [norm_mul, norm_polSign, one_mul]
        rw [← h1, hsc]
        have hfac : star (hankelPhase γ.ell x) * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) * j γ -
            star (hankelPhase γ.ell x) ^ 2 * (polSign γ.pol * a γ) =
            star (hankelPhase γ.ell x) *
              ((Real.sqrt (exteriorResistance γ.ell x) : ℂ) * j γ -
                star (hankelPhase γ.ell x) * (polSign γ.pol * a γ)) := by ring
        rw [hfac, norm_mul, norm_star, norm_hankelPhase hH γ.ell_pos hx, one_mul]
      set w1 : ℂ := (Real.sqrt (exteriorResistance γ.ell x) : ℂ) * j γ
      set w2 : ℂ := star (hankelPhase γ.ell x) * (polSign γ.pol * a γ)
      have hw1_sq : ‖w1‖ ^ 2 = exteriorResistance γ.ell x * ‖j γ‖ ^ 2 := by
        simp only [w1, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hRpos]
      have hw2_sq : ‖w2‖ ^ 2 = ‖a γ‖ ^ 2 := by
        simp only [w2, norm_mul, norm_star, norm_hankelPhase hH γ.ell_pos hx, norm_polSign, one_mul]
      have hsub_sq : ‖w1 - w2‖ ^ 2 = ‖w1‖ ^ 2 + ‖w2‖ ^ 2 - 2 * (star w2 * w1).re := by
        have h := norm_sub_sq (𝕜 := ℂ) w1 w2
        have hre : RCLike.re (@inner ℂ ℂ _ w1 w2) = (star w2 * w1).re := by
          rw [RCLike.re_eq_complex_re, ← inner_conj_symm, Complex.conj_re]
          simp [RCLike.inner_apply, mul_comm]
        linarith
      have hcross : 2 * (star w2 * w1).re = Complex.reCLM (star (g γ) * j γ) := by
        have hgγ : g γ = 2 * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) * w2 := by
          have := hGdrive_coord a γ
          simp only [inner_basisVec_left] at this
          rw [this]; simp only [w2]; ring
        rw [Complex.reCLM_apply, hgγ]
        have hstar : star (2 * (Real.sqrt (exteriorResistance γ.ell x) : ℂ) * w2) * j γ =
            (2 : ℂ) * (star w2 * w1) := by
          simp only [w1, star_mul', star_ofNat, Complex.star_def, Complex.conj_ofReal]
          ring
        rw [hstar]
        simp [Complex.mul_re]
      rw [hb_norm, hsub_sq, hw1_sq, hw2_sq, hcross, hR, inner_basisVec_left]
      ring
    have htot := (hsum_a.sub hsum_b).unique (by
      convert hinner.sub hen using 1
      ext γ; exact hpt γ)
    have hdiff : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (@inner ℂ VSHSpace _ u j).re := by
      simp only [Complex.reCLM_apply] at htot
      linarith
    nlinarith [norm_nonneg a, norm_nonneg b]
  -- 3. Exact diagonal identity
  have hdiag : ∀ α : MultipoleChannel,
      exteriorResistance α.ell x * (regAdmittanceBdry hH body r α x).re =
        (1 + (hankelPhase α.ell x ^ 2 *
          @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hx r (basisVec α))).re) / 2 := by
    intro α
    set c : ℂ := 2 * (Real.sqrt (exteriorResistance α.ell x) : ℂ) *
      star (hankelPhase α.ell x) * polSign α.pol
    have hGa : Gdrive (basisVec α) = c • basisVec α := by
      apply vsh_ext_inner
      intro γ
      rw [hGdrive_coord, inner_smul_right, inner_basisVec_left, basisVec_apply]
      split_ifs with h
      · subst h; simp [c]
      · simp
    have hsc := hS_coord (basisVec α) α
    have hba : @inner ℂ VSHSpace _ (basisVec α) (basisVec α) = 1 := by
      rw [inner_basisVec_left, basisVec_apply]; simp
    rw [hGa, map_smul, inner_smul_right, hba, mul_one] at hsc
    have hj_eq : @inner ℂ VSHSpace _ (basisVec α)
        (regJOp Zb hZb (body.gammaLb x) r (basisVec α)) =
        regAdmittanceBdry hH body r α x := by
      dsimp only [regAdmittanceBdry, Zb]
      split_ifs; rfl
    rw [hj_eq] at hsc
    have hRpos : 0 ≤ exteriorResistance α.ell x := (exteriorResistance_pos hH α.ell_pos hx).le
    have hsqR : (Real.sqrt (exteriorResistance α.ell x) : ℂ) *
        (Real.sqrt (exteriorResistance α.ell x) : ℂ) = (exteriorResistance α.ell x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hRpos]
    have hmul_pol := congr_arg (fun z : ℂ => polSign α.pol * (hankelPhase α.ell x ^ 2 * z)) hsc
    have hphase2 : hankelPhase α.ell x ^ 2 * star (hankelPhase α.ell x) ^ 2 = 1 := by
      have h := hankelPhase_mul_star hH α.ell_pos hx
      calc hankelPhase α.ell x ^ 2 * star (hankelPhase α.ell x) ^ 2
          = (hankelPhase α.ell x * star (hankelPhase α.ell x)) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [h]
        _ = 1 := one_pow 2
    have hcx : hankelPhase α.ell x ^ 2 *
        @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hx r (basisVec α)) =
        2 * (exteriorResistance α.ell x : ℂ) * regAdmittanceBdry hH body r α x - 1 := by
      have hlhs : polSign α.pol * (hankelPhase α.ell x ^ 2 *
          (polSign α.pol * @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hx r (basisVec α)))) =
          hankelPhase α.ell x ^ 2 *
            @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hx r (basisVec α)) := by
        calc polSign α.pol * (hankelPhase α.ell x ^ 2 *
              (polSign α.pol * @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hx r (basisVec α))))
            = (polSign α.pol * polSign α.pol) * (hankelPhase α.ell x ^ 2 *
                @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hx r (basisVec α))) := by ring
          _ = hankelPhase α.ell x ^ 2 *
                @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hx r (basisVec α)) := by
              rw [polSign_mul_self, one_mul]
      have hrhs : polSign α.pol * (hankelPhase α.ell x ^ 2 *
          (star (hankelPhase α.ell x) * (Real.sqrt (exteriorResistance α.ell x) : ℂ) *
            (c * regAdmittanceBdry hH body r α x) -
            star (hankelPhase α.ell x) ^ 2 * polSign α.pol)) =
          2 * (exteriorResistance α.ell x : ℂ) * regAdmittanceBdry hH body r α x - 1 := by
        simp only [c]
        have h1 : polSign α.pol * (hankelPhase α.ell x ^ 2 *
            (star (hankelPhase α.ell x) * (Real.sqrt (exteriorResistance α.ell x) : ℂ) *
              (2 * (Real.sqrt (exteriorResistance α.ell x) : ℂ) *
                star (hankelPhase α.ell x) * polSign α.pol * regAdmittanceBdry hH body r α x) -
              star (hankelPhase α.ell x) ^ 2 * polSign α.pol)) =
            2 * (polSign α.pol * polSign α.pol) *
              (hankelPhase α.ell x ^ 2 * star (hankelPhase α.ell x) ^ 2) *
              ((Real.sqrt (exteriorResistance α.ell x) : ℂ) *
                (Real.sqrt (exteriorResistance α.ell x) : ℂ)) *
              regAdmittanceBdry hH body r α x -
            (polSign α.pol * polSign α.pol) *
              (hankelPhase α.ell x ^ 2 * star (hankelPhase α.ell x) ^ 2) := by ring
        rw [h1, polSign_mul_self, hphase2, hsqR]
        ring
      rw [hlhs, hrhs] at hmul_pol
      exact hmul_pol
    have hre := congr_arg Complex.re hcx
    have hrhs_re : (2 * (exteriorResistance α.ell x : ℂ) * regAdmittanceBdry hH body r α x - 1).re =
        2 * exteriorResistance α.ell x * (regAdmittanceBdry hH body r α x).re - 1 := by
      rw [Complex.sub_re, Complex.one_re, mul_assoc, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    rw [hrhs_re] at hre
    linarith
  exact ⟨hcoupled, hnorm, hdiag⟩

/-- Unregularized scattering operator contraction `‖body.scatOp x‖ ≤ 1` a.e. on `(0, ∞)`. -/
theorem scatOp_contraction_ae (hH : Thm1HankelInputs) (body : PassiveBodyInput) :
    ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖body.scatOp x‖ ≤ 1 := by
  filter_upwards [body.scat_from_reg, body.gammaL_bdry, ae_restrict_mem measurableSet_Ioi] with
    x hscat ⟨hcontr, _⟩ hx
  have hxpos : 0 < x := hx
  set Sreg : ℝ → VSHSpace →L[ℂ] VSHSpace := fun r => regScatOp hH body hxpos r
  have hlim : ∀ α β : MultipoleChannel,
      Tendsto (fun r : ℝ => @inner ℂ VSHSpace _ (basisVec α) (Sreg r (basisVec β)))
        (𝓝[<] (1 : ℝ)) (𝓝 (@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec β)))) :=
    hscat Sreg fun r hr0 hr1 => (reg_scattering_op hH body hxpos hcontr hr0 hr1).1
  refine norm_clm_le_of_span zero_le_one fun v hv w hw => ?_
  have hlim_vw : Tendsto (fun r : ℝ => @inner ℂ VSHSpace _ v (Sreg r w))
      (𝓝[<] (1 : ℝ)) (𝓝 (@inner ℂ VSHSpace _ v (body.scatOp x w))) := by
    induction hv using Submodule.span_induction with
    | mem _ hα =>
      obtain ⟨α, rfl⟩ := hα
      induction hw using Submodule.span_induction with
      | mem _ hβ =>
        obtain ⟨β, rfl⟩ := hβ
        exact hlim α β
      | zero => simp
      | add y z _ _ hy hz =>
        simpa [map_add, inner_add_right] using hy.add hz
      | smul c y _ hy =>
        simpa [map_smul, inner_smul_right] using hy.const_mul c
    | zero => simp
    | add y z _ _ hy hz =>
      simpa [inner_add_left] using hy.add hz
    | smul c y _ hy =>
      simpa [inner_smul_left] using hy.const_mul (star c)
  have hbound : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      ‖@inner ℂ VSHSpace _ v (Sreg r w)‖ ≤ 1 * ‖v‖ * ‖w‖ := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hmem] with r ⟨hr0, hr1⟩
    have hSn : ‖Sreg r‖ ≤ 1 := (reg_scattering_op hH body hxpos hcontr hr0 hr1).2.1
    calc ‖@inner ℂ VSHSpace _ v (Sreg r w)‖
        ≤ ‖v‖ * ‖Sreg r w‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Sreg r‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖v‖ * (1 * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSn (norm_nonneg _)) (norm_nonneg _)
      _ = 1 * ‖v‖ * ‖w‖ := by ring
  exact le_of_tendsto hlim_vw.norm hbound

/-- Real diagonal phase-rotated scattering parameter `u_α(x) = (1 + Re(d_α(x)² S_{αα}(x)))/2`. -/
noncomputable def scatU (body : PassiveBodyInput) (α : MultipoleChannel) (x : ℝ) : ℝ :=
  (1 + (hankelPhase α.ell x ^ 2 *
    @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))).re) / 2

lemma aemeasurable_scatU (hH : Thm1HankelInputs) (body : PassiveBodyInput)
    (α : MultipoleChannel) :
    AEMeasurable (scatU body α) (volume.restrict (Ioi (0 : ℝ))) := by
  have hph : AEMeasurable (hankelPhase α.ell) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuousOn_hankelPhase hH α.ell_pos).aemeasurable measurableSet_Ioi
  have hs : AEMeasurable (fun x : ℝ => @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (body.scat_measurable α α).aemeasurable
  have hprod : AEMeasurable (fun x : ℝ => (hankelPhase α.ell x ^ 2 *
      @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))).re)
      (volume.restrict (Ioi (0 : ℝ))) :=
    Complex.continuous_re.measurable.comp_aemeasurable ((hph.pow_const 2).mul hs)
  exact (aemeasurable_const.add hprod).div_const 2

/-- Parameterized `r ↑ 1` Fatou passage for `scatU` (reused by BOTH Theorem 1 and Theorem 2!). -/
theorem scatOp_u_bound_of_reg (hH : Thm1HankelInputs) (body : PassiveBodyInput)
    (α : MultipoleChannel) (B_half : ℝ) (hB : 0 ≤ B_half)
    (hreg : ∀ r : ℝ, 0 < r → r < 1 →
      IntegrableOn (fun x : ℝ => (regAdmittanceBdry hH body r α x).re / x ^ 2) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), (regAdmittanceBdry hH body r α x).re / x ^ 2) ≤ B_half) :
    IntegrableOn (fun x : ℝ => hankelSq α.ell x * scatU body α x) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * scatU body α x) ≤ B_half := by
  set rSeq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n, 0 < rSeq n := fun n => by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    dsimp only [rSeq]; linarith
  have hr1 : ∀ n, rSeq n < 1 := fun n => by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp only [rSeq]; linarith
  have hr_tend : Tendsto rSeq atTop (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hr1⟩
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hshift := h.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using hshift
    simpa [rSeq] using tendsto_const_nhds.sub h0
  set F : ℕ → ℝ → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal ((regAdmittanceBdry hH body (rSeq n) α x).re / x ^ 2)
  have hF_meas : ∀ n, AEMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) := fun n =>
    ((hreg (rSeq n) (hr0 n) (hr1 n)).1.aemeasurable).ennreal_ofReal
  -- Pointwise a.e. convergence F n x → ENNReal.ofReal (hankelSq α.ell x * scatU body α x)
  have hae_lim : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ scatU body α x ∧
      Tendsto (fun n : ℕ => F n x) atTop
        (𝓝 (ENNReal.ofReal (hankelSq α.ell x * scatU body α x))) := by
    filter_upwards [body.scat_from_reg, body.gammaL_bdry,
      ae_restrict_mem measurableSet_Ioi] with x hscat ⟨hcontr, _⟩ hx
    have hxpos : 0 < x := hx
    set Sreg : ℝ → VSHSpace →L[ℂ] VSHSpace := fun r => regScatOp hH body hxpos r
    have hlim_aa : Tendsto (fun r : ℝ => @inner ℂ VSHSpace _ (basisVec α) (Sreg r (basisVec α)))
        (𝓝[<] (1 : ℝ)) (𝓝 (@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α)))) :=
      (hscat Sreg fun r h0 h1 => (reg_scattering_op hH body hxpos hcontr h0 h1).1) α α
    have hu_lim : Tendsto
        (fun n : ℕ => (1 + (hankelPhase α.ell x ^ 2 *
          @inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))).re) / 2)
        atTop (𝓝 (scatU body α x)) := by
      unfold scatU
      refine (tendsto_const_nhds.add ?_).div_const 2
      exact Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hlim_aa.comp hr_tend))
    have hu_nn_n : ∀ n : ℕ,
        0 ≤ (1 + (hankelPhase α.ell x ^ 2 *
          @inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))).re) / 2 := by
      intro n
      have hSn : ‖Sreg (rSeq n)‖ ≤ 1 := (reg_scattering_op hH body hxpos hcontr (hr0 n) (hr1 n)).2.1
      have hre_ge : -1 ≤ (hankelPhase α.ell x ^ 2 *
          @inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))).re := by
        have hle : |(hankelPhase α.ell x ^ 2 *
            @inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))).re| ≤ 1 := by
          calc _ ≤ ‖hankelPhase α.ell x ^ 2 *
                @inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))‖ :=
                Complex.abs_re_le_norm _
            _ = ‖@inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))‖ := by
                rw [norm_mul, norm_pow, norm_hankelPhase hH α.ell_pos hxpos, one_pow, one_mul]
            _ ≤ ‖basisVec α‖ * ‖Sreg (rSeq n) (basisVec α)‖ := norm_inner_le_norm _ _
            _ ≤ 1 * (‖Sreg (rSeq n)‖ * 1) := by
                have h1 := ContinuousLinearMap.le_opNorm (Sreg (rSeq n)) (basisVec α)
                rw [norm_basisVec] at h1 ⊢
                exact mul_le_mul_of_nonneg_left h1 zero_le_one
            _ ≤ 1 * (1 * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSn zero_le_one) zero_le_one
            _ = 1 := by ring
        linarith [(abs_le.mp hle).1]
      linarith
    have hu_nn : 0 ≤ scatU body α x := ge_of_tendsto' hu_lim hu_nn_n
    refine ⟨hu_nn, ?_⟩
    have hEq_n : ∀ n : ℕ,
        (regAdmittanceBdry hH body (rSeq n) α x).re / x ^ 2 =
          hankelSq α.ell x * ((1 + (hankelPhase α.ell x ^ 2 *
            @inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))).re) / 2) := by
      intro n
      have hdiag := (reg_scattering_op hH body hxpos hcontr (hr0 n) (hr1 n)).2.2 α
      have hR : hankelSq α.ell x * exteriorResistance α.ell x = 1 / x ^ 2 := by
        unfold exteriorResistance
        have hh : hankelSq α.ell x ≠ 0 := ne_of_gt (hH.hankel_pos α.ell α.ell_pos x hxpos)
        have hx2 : x ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hxpos)
        field_simp [hh, hx2]
      calc (regAdmittanceBdry hH body (rSeq n) α x).re / x ^ 2
          = (1 / x ^ 2) * (regAdmittanceBdry hH body (rSeq n) α x).re := by ring
        _ = hankelSq α.ell x * (exteriorResistance α.ell x *
              (regAdmittanceBdry hH body (rSeq n) α x).re) := by rw [← hR]; ring
        _ = hankelSq α.ell x * ((1 + (hankelPhase α.ell x ^ 2 *
              @inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))).re) / 2) := by
            rw [hdiag]
    have htend_real : Tendsto (fun n : ℕ => (regAdmittanceBdry hH body (rSeq n) α x).re / x ^ 2)
        atTop (𝓝 (hankelSq α.ell x * scatU body α x)) := by
      simp_rw [hEq_n]
      exact tendsto_const_nhds.mul hu_lim
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  -- Fatou's lemma in ℝ≥0∞
  have hlint_le :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (hankelSq α.ell x * scatU body α x) ≤
        ENNReal.ofReal B_half := by
    have hliminf_eq : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        ENNReal.ofReal (hankelSq α.ell x * scatU body α x) = Filter.liminf (fun n => F n x) atTop := by
      filter_upwards [hae_lim] with x ⟨_, ht⟩
      exact ht.liminf_eq.symm
    rw [lintegral_congr_ae hliminf_eq]
    calc ∫⁻ x in Ioi (0 : ℝ), Filter.liminf (fun n => F n x) atTop
        ≤ Filter.liminf (fun n => ∫⁻ x in Ioi (0 : ℝ), F n x) atTop :=
          lintegral_liminf_le' hF_meas
      _ ≤ ENNReal.ofReal B_half := by
          refine Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently
            (Filter.Eventually.of_forall fun n => ?_))
          obtain ⟨hintn, hlen⟩ := hreg (rSeq n) (hr0 n) (hr1 n)
          have hnn_n : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
              0 ≤ (regAdmittanceBdry hH body (rSeq n) α x).re / x ^ 2 := by
            filter_upwards [body.gammaL_bdry, ae_restrict_mem measurableSet_Ioi] with x ⟨hcontr, _⟩ hx
            have hxpos : 0 < x := hx
            have hdiag := (reg_scattering_op hH body hxpos hcontr (hr0 n) (hr1 n)).2.2 α
            have hSn : ‖regScatOp hH body hxpos (rSeq n)‖ ≤ 1 :=
              (reg_scattering_op hH body hxpos hcontr (hr0 n) (hr1 n)).2.1
            have hre_ge : -1 ≤ (hankelPhase α.ell x ^ 2 *
                @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hxpos (rSeq n) (basisVec α))).re := by
              have hle : |(hankelPhase α.ell x ^ 2 *
                  @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hxpos (rSeq n) (basisVec α))).re| ≤ 1 := by
                calc _ ≤ ‖hankelPhase α.ell x ^ 2 *
                      @inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hxpos (rSeq n) (basisVec α))‖ :=
                      Complex.abs_re_le_norm _
                  _ = ‖@inner ℂ VSHSpace _ (basisVec α) (regScatOp hH body hxpos (rSeq n) (basisVec α))‖ := by
                      rw [norm_mul, norm_pow, norm_hankelPhase hH α.ell_pos hxpos, one_pow, one_mul]
                  _ ≤ ‖basisVec α‖ * ‖regScatOp hH body hxpos (rSeq n) (basisVec α)‖ := norm_inner_le_norm _ _
                  _ ≤ 1 * (‖regScatOp hH body hxpos (rSeq n)‖ * 1) := by
                      have h1 := ContinuousLinearMap.le_opNorm (regScatOp hH body hxpos (rSeq n)) (basisVec α)
                      rw [norm_basisVec] at h1 ⊢
                      exact mul_le_mul_of_nonneg_left h1 zero_le_one
                  _ ≤ 1 * (1 * 1) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSn zero_le_one) zero_le_one
                  _ = 1 := by ring
              linarith [(abs_le.mp hle).1]
            have hRpos : 0 < exteriorResistance α.ell x := exteriorResistance_pos hH α.ell_pos hxpos
            have hy_nn : 0 ≤ (regAdmittanceBdry hH body (rSeq n) α x).re := by
              have h1 : 0 ≤ exteriorResistance α.ell x * (regAdmittanceBdry hH body (rSeq n) α x).re := by
                rw [hdiag]; linarith
              exact nonneg_of_mul_nonneg_right h1 hRpos
            exact div_nonneg hy_nn (sq_nonneg _)
          rw [← ofReal_integral_eq_lintegral_ofReal hintn hnn_n]
          exact ENNReal.ofReal_le_ofReal hlen
  have hae_nn : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ hankelSq α.ell x * scatU body α x := by
    filter_upwards [hae_lim, ae_restrict_mem measurableSet_Ioi] with x ⟨hu_nn, _⟩ hx
    exact mul_nonneg (hH.hankel_pos α.ell α.ell_pos x hx).le hu_nn
  have hae_meas : AEMeasurable (fun x : ℝ => hankelSq α.ell x * scatU body α x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuousOn_hankelSq α.ell).aemeasurable measurableSet_Ioi).mul (aemeasurable_scatU hH body α)
  have hint : IntegrableOn (fun x : ℝ => hankelSq α.ell x * scatU body α x) (Ioi (0 : ℝ)) := by
    refine ⟨hae_meas.aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (hankelSq α.ell x * scatU body α x) < ⊤ :=
      lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    have hcongr : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖hankelSq α.ell x * scatU body α x‖ₑ = ENNReal.ofReal (hankelSq α.ell x * scatU body α x) := by
      filter_upwards [hae_nn] with x hx
      rw [Real.eNorm_eq_ofReal hx]
    rw [HasFiniteIntegral, lintegral_congr_ae hcongr]
    exact hlt
  refine ⟨hint, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hae_nn
  rw [← h1] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hlint_le

/-- Parseval identities and `[0, 1]` bounds for emissivity and absorptivity of a contraction. -/
lemma emissivity_absorptivity_bounds_of_contraction {S : VSHSpace →L[ℂ] VSHSpace} (hS : ‖S‖ ≤ 1)
    (α : MultipoleChannel) :
    (HasSum (fun β : MultipoleChannel => ‖@inner ℂ VSHSpace _ (basisVec α) (S (basisVec β))‖ ^ 2)
      (1 - channelEmissivity S α)) ∧
    (HasSum (fun β : MultipoleChannel => ‖@inner ℂ VSHSpace _ (basisVec β) (S (basisVec α))‖ ^ 2)
      (1 - channelAbsorptivity S α)) ∧
    (0 ≤ channelEmissivity S α ∧ channelEmissivity S α ≤ 1) ∧
    (0 ≤ channelAbsorptivity S α ∧ channelAbsorptivity S α ≤ 1) := by
  have hsum_a : HasSum (fun β => ‖@inner ℂ VSHSpace _ (basisVec β) (S (basisVec α))‖ ^ 2)
      (‖S (basisVec α)‖ ^ 2) := by
    simpa [inner_basisVec_left] using hasSum_vsh_norm_sq (S (basisVec α))
  have hS_a_le : ‖S (basisVec α)‖ ^ 2 ≤ 1 := by
    have h1 : ‖S (basisVec α)‖ ≤ 1 := by
      calc ‖S (basisVec α)‖ ≤ ‖S‖ * ‖basisVec α‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * 1 := by rw [norm_basisVec]; exact mul_le_mul_of_nonneg_right hS zero_le_one
        _ = 1 := one_mul 1
    nlinarith [norm_nonneg (S (basisVec α))]
  have ha_eq : 1 - channelAbsorptivity S α = ‖S (basisVec α)‖ ^ 2 := by
    unfold channelAbsorptivity
    rw [hsum_a.tsum_eq]; ring
  have hsum_e : HasSum (fun β => ‖@inner ℂ VSHSpace _ (basisVec α) (S (basisVec β))‖ ^ 2)
      (‖(ContinuousLinearMap.adjoint S) (basisVec α)‖ ^ 2) := by
    have h := hasSum_vsh_norm_sq ((ContinuousLinearMap.adjoint S) (basisVec α))
    convert h using 1
    ext β
    rw [← inner_basisVec_left]
    have h1 : @inner ℂ VSHSpace _ (basisVec β) ((ContinuousLinearMap.adjoint S) (basisVec α)) =
        star (@inner ℂ VSHSpace _ (basisVec α) (S (basisVec β))) := by
      rw [← inner_conj_symm, ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [h1, norm_star]
  have hSadj_norm : ‖ContinuousLinearMap.adjoint S‖ ≤ 1 := by
    simpa [LinearIsometryEquiv.norm_map] using hS
  have hS_e_le : ‖(ContinuousLinearMap.adjoint S) (basisVec α)‖ ^ 2 ≤ 1 := by
    have h1 : ‖(ContinuousLinearMap.adjoint S) (basisVec α)‖ ≤ 1 := by
      calc ‖(ContinuousLinearMap.adjoint S) (basisVec α)‖
          ≤ ‖ContinuousLinearMap.adjoint S‖ * ‖basisVec α‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * 1 := by rw [norm_basisVec]; exact mul_le_mul_of_nonneg_right hSadj_norm zero_le_one
        _ = 1 := one_mul 1
    nlinarith [norm_nonneg ((ContinuousLinearMap.adjoint S) (basisVec α))]
  have he_eq : 1 - channelEmissivity S α = ‖(ContinuousLinearMap.adjoint S) (basisVec α)‖ ^ 2 := by
    unfold channelEmissivity
    rw [hsum_e.tsum_eq]; ring
  refine ⟨he_eq.symm ▸ hsum_e, ha_eq.symm ▸ hsum_a, ?_, ?_⟩
  · constructor <;> linarith [sq_nonneg ‖(ContinuousLinearMap.adjoint S) (basisVec α)‖]
  · constructor <;> linarith [sq_nonneg ‖S (basisVec α)‖]

lemma measurable_channelEmissivity (body : PassiveBodyInput) (α : MultipoleChannel) :
    Measurable (fun x : ℝ => channelEmissivity (body.scatOp x) α) := by
  have hmeas : Measurable (fun x : ℝ =>
      1 - (∑' β : MultipoleChannel,
        ENNReal.ofReal (‖@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec β))‖ ^ 2)).toReal) :=
    measurable_const.sub
      ((Measurable.tsum fun β =>
        ((body.scat_measurable α β).norm.pow_const 2).ennreal_ofReal).ennreal_toReal)
  convert hmeas using 1
  ext x
  unfold channelEmissivity
  congr 1
  by_cases hs : Summable (fun β : MultipoleChannel =>
      ‖@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec β))‖ ^ 2)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]
  · rw [tsum_eq_zero_of_not_summable hs]
    have htop : (∑' β : MultipoleChannel,
        ENNReal.ofReal (‖@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec β))‖ ^ 2)) = ⊤ := by
      by_contra hne
      have hst := ENNReal.summable_toReal hne
      exact hs (by simpa [fun β => ENNReal.toReal_ofReal (sq_nonneg _)] using hst)
    rw [htop, ENNReal.toReal_top]

lemma measurable_channelAbsorptivity (body : PassiveBodyInput) (α : MultipoleChannel) :
    Measurable (fun x : ℝ => channelAbsorptivity (body.scatOp x) α) := by
  have hmeas : Measurable (fun x : ℝ =>
      1 - (∑' β : MultipoleChannel,
        ENNReal.ofReal (‖@inner ℂ VSHSpace _ (basisVec β) (body.scatOp x (basisVec α))‖ ^ 2)).toReal) :=
    measurable_const.sub
      ((Measurable.tsum fun β =>
        ((body.scat_measurable β α).norm.pow_const 2).ennreal_ofReal).ennreal_toReal)
  convert hmeas using 1
  ext x
  unfold channelAbsorptivity
  congr 1
  by_cases hs : Summable (fun β : MultipoleChannel =>
      ‖@inner ℂ VSHSpace _ (basisVec β) (body.scatOp x (basisVec α))‖ ^ 2)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]
  · rw [tsum_eq_zero_of_not_summable hs]
    have htop : (∑' β : MultipoleChannel,
        ENNReal.ofReal (‖@inner ℂ VSHSpace _ (basisVec β) (body.scatOp x (basisVec α))‖ ^ 2)) = ⊤ := by
      by_contra hne
      have hst := ENNReal.summable_toReal hne
      exact hs (by simpa [fun β => ENNReal.toReal_ofReal (sq_nonneg _)] using hst)
    rw [htop, ENNReal.toReal_top]

lemma aemeasurable_channelEmissivity (_hH : Thm1HankelInputs) (body : PassiveBodyInput)
    (α : MultipoleChannel) :
    AEMeasurable (fun x : ℝ => channelEmissivity (body.scatOp x) α)
      (volume.restrict (Ioi (0 : ℝ))) :=
  (measurable_channelEmissivity body α).aemeasurable

lemma aemeasurable_channelAbsorptivity (_hH : Thm1HankelInputs) (body : PassiveBodyInput)
    (α : MultipoleChannel) :
    AEMeasurable (fun x : ℝ => channelAbsorptivity (body.scatOp x) α)
      (volume.restrict (Ioi (0 : ℝ))) :=
  (measurable_channelAbsorptivity body α).aemeasurable

/-- Elementary quadratic unitarity inequality: if `(2 u - 1)² ≤ 1 - t` and `0 ≤ t ≤ 1`,
then `0 ≤ 1 - √(1 - t) ≤ 2 u`. -/
lemma one_sub_sqrt_le_two_mul_of_sq {u t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1)
    (hsq : (2 * u - 1) ^ 2 ≤ 1 - t) :
    0 ≤ 1 - Real.sqrt (1 - t) ∧ 1 - Real.sqrt (1 - t) ≤ 2 * u := by
  have hsqrt_le_one : Real.sqrt (1 - t) ≤ 1 := by
    calc Real.sqrt (1 - t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have h1 : 1 - 2 * u ≤ Real.sqrt (1 - t) := by
    have hsq' : (1 - 2 * u) ^ 2 ≤ 1 - t := by linarith
    have habs : |1 - 2 * u| ≤ Real.sqrt (1 - t) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq'
    exact (le_abs_self _).trans habs
  exact ⟨by linarith, by linarith⟩

/-- Elementary linear relaxation: `t / 2 ≤ 1 - √(1 - t)` for `0 ≤ t ≤ 1`. -/
lemma half_le_one_sub_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.sqrt (1 - t) := by
  have hsq : 1 - t ≤ (1 - t / 2) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - t) ≤ 1 - t / 2 := by
    calc Real.sqrt (1 - t) ≤ Real.sqrt ((1 - t / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 - t / 2 := Real.sqrt_sq (by linarith)
  linarith

/-- Parameterized nonlinear causal sum rule from `scatU` bound (reused by BOTH Theorem 1 and Theorem 2!). -/
theorem nonlinear_sum_rules_of_u_bound (hH : Thm1HankelInputs) (body : PassiveBodyInput)
    (α : MultipoleChannel) (B_half : ℝ)
    (hu_int : IntegrableOn (fun x : ℝ => hankelSq α.ell x * scatU body α x) (Ioi (0 : ℝ)))
    (hu_le : (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * scatU body α x) ≤ B_half) :
    IntegrableOn (fun x : ℝ => hankelSq α.ell x *
      (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α))) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
      (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α))) ≤ 2 * B_half ∧
    IntegrableOn (fun x : ℝ => hankelSq α.ell x *
      (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α))) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
      (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α))) ≤ 2 * B_half := by
  have hdom_int : IntegrableOn (fun x : ℝ => 2 * (hankelSq α.ell x * scatU body α x)) (Ioi (0 : ℝ)) :=
    hu_int.const_mul 2
  have hpt : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      (0 ≤ hankelSq α.ell x * (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α)) ∧
       hankelSq α.ell x * (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α)) ≤
         2 * (hankelSq α.ell x * scatU body α x)) ∧
      (0 ≤ hankelSq α.ell x * (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α)) ∧
       hankelSq α.ell x * (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α)) ≤
         2 * (hankelSq α.ell x * scatU body α x)) := by
    filter_upwards [scatOp_contraction_ae hH body, ae_restrict_mem measurableSet_Ioi] with x hcontr hx
    obtain ⟨hsum_e, hsum_a, ⟨he0, he1⟩, ⟨ha0, ha1⟩⟩ :=
      emissivity_absorptivity_bounds_of_contraction hcontr α
    have hhk : 0 < hankelSq α.ell x := hH.hankel_pos α.ell α.ell_pos x hx
    have hdiag_sq : (2 * scatU body α x - 1) ^ 2 ≤
        ‖@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))‖ ^ 2 := by
      have h2u : 2 * scatU body α x - 1 =
          (hankelPhase α.ell x ^ 2 *
            @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))).re := by
        unfold scatU; ring
      rw [h2u]
      have h1 : |(hankelPhase α.ell x ^ 2 *
          @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))).re| ≤
          ‖@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))‖ := by
        calc _ ≤ ‖hankelPhase α.ell x ^ 2 *
              @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))‖ :=
              Complex.abs_re_le_norm _
          _ = ‖@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))‖ := by
              rw [norm_mul, norm_pow, norm_hankelPhase hH α.ell_pos hx, one_pow, one_mul]
      nlinarith [sq_abs (hankelPhase α.ell x ^ 2 *
        @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))).re,
        abs_nonneg (hankelPhase α.ell x ^ 2 *
        @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))).re,
        norm_nonneg (@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α)))]
    have hsq_e : (2 * scatU body α x - 1) ^ 2 ≤ 1 - channelEmissivity (body.scatOp x) α :=
      hdiag_sq.trans (le_hasSum hsum_e α fun _ _ => sq_nonneg _)
    have hsq_a : (2 * scatU body α x - 1) ^ 2 ≤ 1 - channelAbsorptivity (body.scatOp x) α :=
      hdiag_sq.trans (le_hasSum hsum_a α fun _ _ => sq_nonneg _)
    obtain ⟨he_nn, he_le⟩ := one_sub_sqrt_le_two_mul_of_sq he0 he1 hsq_e
    obtain ⟨ha_nn, ha_le⟩ := one_sub_sqrt_le_two_mul_of_sq ha0 ha1 hsq_a
    exact ⟨⟨mul_nonneg hhk.le he_nn, by nlinarith⟩, ⟨mul_nonneg hhk.le ha_nn, by nlinarith⟩⟩
  have hmeas_e : AEMeasurable (fun x : ℝ => hankelSq α.ell x *
      (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α))) (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuousOn_hankelSq α.ell).aemeasurable measurableSet_Ioi).mul
      (aemeasurable_const.sub ((aemeasurable_const.sub (aemeasurable_channelEmissivity hH body α)).sqrt))
  have hmeas_a : AEMeasurable (fun x : ℝ => hankelSq α.ell x *
      (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α))) (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuousOn_hankelSq α.ell).aemeasurable measurableSet_Ioi).mul
      (aemeasurable_const.sub ((aemeasurable_const.sub (aemeasurable_channelAbsorptivity hH body α)).sqrt))
  have hint_e : IntegrableOn (fun x : ℝ => hankelSq α.ell x *
      (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α))) (Ioi (0 : ℝ)) := by
    refine hdom_int.mono' hmeas_e.aestronglyMeasurable ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_of_nonneg hx.1.1]
    exact hx.1.2
  have hint_a : IntegrableOn (fun x : ℝ => hankelSq α.ell x *
      (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α))) (Ioi (0 : ℝ)) := by
    refine hdom_int.mono' hmeas_a.aestronglyMeasurable ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_of_nonneg hx.2.1]
    exact hx.2.2
  have hle_e : (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
      (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α))) ≤ 2 * B_half := by
    calc _ ≤ ∫ x in Ioi (0 : ℝ), 2 * (hankelSq α.ell x * scatU body α x) :=
          integral_mono_ae hint_e hdom_int (by filter_upwards [hpt] with x hx; exact hx.1.2)
      _ = 2 * ∫ x in Ioi (0 : ℝ), hankelSq α.ell x * scatU body α x := integral_const_mul _ _
      _ ≤ 2 * B_half := mul_le_mul_of_nonneg_left hu_le (by norm_num)
  have hle_a : (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
      (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α))) ≤ 2 * B_half := by
    calc _ ≤ ∫ x in Ioi (0 : ℝ), 2 * (hankelSq α.ell x * scatU body α x) :=
          integral_mono_ae hint_a hdom_int (by filter_upwards [hpt] with x hx; exact hx.2.2)
      _ = 2 * ∫ x in Ioi (0 : ℝ), hankelSq α.ell x * scatU body α x := integral_const_mul _ _
      _ ≤ 2 * B_half := mul_le_mul_of_nonneg_left hu_le (by norm_num)
  exact ⟨hint_e, hle_e, hint_a, hle_a⟩

end ScatteringAndUnitarity

/-! ### 7. Global Nonreciprocal Kirchhoff Identity (Step 7) -/

section GlobalKirchhoff

/-- Fiber of multipole channels of degree `ℓ` is equivalent to `Icc (-ℓ) ℓ × Bool`. -/
def multipoleFiberEquiv (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    {α : MultipoleChannel // α.ell = ℓ} ≃ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) × Bool where
  toFun α :=
    (⟨α.1.m, Finset.mem_Icc.mpr (by
      have hm : α.1.m.natAbs ≤ ℓ := le_of_le_of_eq α.1.m_le α.2
      exact ⟨by omega, by omega⟩)⟩,
     match α.1.pol with | .TM => false | .TE => true)
  invFun p :=
    ⟨⟨ℓ, hℓ, p.1.1, by
        have hmem := Finset.mem_Icc.mp p.1.2
        omega,
      match p.2 with | false => .TM | true => .TE⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨ell, ell_pos, m, m_le, pol⟩, rfl⟩
    cases pol <;> rfl
  right_inv := by
    rintro ⟨⟨m, hm⟩, b⟩
    cases b <;> rfl

lemma card_multipoleFiber (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Nat.card {α : MultipoleChannel // α.ell = ℓ} = 2 * (2 * ℓ + 1) := by
  rw [Nat.card_congr (multipoleFiberEquiv ℓ hℓ), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_bool, Int.card_Icc]
  omega

lemma factorial_le_doubleFactorial_two_mul_add_one (n : ℕ) :
    Nat.factorial n ≤ Nat.doubleFactorial (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.doubleFactorial (2 * (k + 1) + 1) =
        (2 * k + 3) * Nat.doubleFactorial (2 * k + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.doubleFactorial_add_two]
    rw [Nat.factorial_succ, h1]
    exact Nat.mul_le_mul (by omega) ih

/-- Global nonreciprocal Kirchhoff identity: `∑'_α e_α(x) = ∑'_α a_α(x)` for a.e. `x > 0`. -/
theorem global_kirchhoff_identity (hH : Thm1HankelInputs) (hHN : HerglotzNevanlinnaInput)
    (body : PassiveBodyInput) :
    ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      Summable (fun α : MultipoleChannel => channelEmissivity (body.scatOp x) α) ∧
      Summable (fun α : MultipoleChannel => channelAbsorptivity (body.scatOp x) α) ∧
      (∑' α : MultipoleChannel, channelEmissivity (body.scatOp x) α) =
        (∑' α : MultipoleChannel, channelAbsorptivity (body.scatOp x) α) := by
  -- 1. First prove `∀ᵐ x ∈ Ioi 0, Summable (fun α => scatU body α x)` via Tonelli on Ioc 0 (N + 1)
  have hu_bound : ∀ α : MultipoleChannel,
      IntegrableOn (fun x : ℝ => hankelSq α.ell x * scatU body α x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * scatU body α x) ≤ Real.pi / (2 * (α.ell : ℝ)) :=
    fun α => scatOp_u_bound_of_reg hH body α (Real.pi / (2 * (α.ell : ℝ))) (by positivity)
      (fun r hr0 hr1 => reg_herglotz_bound hH hHN body hr0 hr1 α)
  have hu_nn : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ α : MultipoleChannel, 0 ≤ scatU body α x := by
    rw [ae_all_iff]
    intro α
    filter_upwards [scatOp_contraction_ae hH body, ae_restrict_mem measurableSet_Ioi] with x hcontr hx
    have hle : |(hankelPhase α.ell x ^ 2 *
        @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))).re| ≤ 1 := by
      calc _ ≤ ‖hankelPhase α.ell x ^ 2 *
            @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))‖ :=
            Complex.abs_re_le_norm _
        _ = ‖@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))‖ := by
            rw [norm_mul, norm_pow, norm_hankelPhase hH α.ell_pos hx, one_pow, one_mul]
        _ ≤ ‖basisVec α‖ * ‖body.scatOp x (basisVec α)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖body.scatOp x‖ * 1) := by
            have h1 := ContinuousLinearMap.le_opNorm (body.scatOp x) (basisVec α)
            rw [norm_basisVec] at h1 ⊢
            exact mul_le_mul_of_nonneg_left h1 zero_le_one
        _ ≤ 1 * (1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcontr zero_le_one) zero_le_one
        _ = 1 := by ring
    unfold scatU
    linarith [(abs_le.mp hle).1]
  have hu_summable_ae : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      Summable (fun α : MultipoleChannel => scatU body α x) := by
    have hIoc : ∀ N : ℕ, ∀ᵐ x : ℝ ∂(volume.restrict (Ioc (0 : ℝ) ((N : ℝ) + 1))),
        Summable (fun α : MultipoleChannel => scatU body α x) := by
      intro N
      set b : ℝ := (N : ℝ) + 1
      have hb_pos : 0 < b := by positivity
      have hsub : Ioc (0 : ℝ) b ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
      have hlt_top : ∫⁻ x in Ioc (0 : ℝ) b, ∑' α : MultipoleChannel,
          ENNReal.ofReal (scatU body α x) < ⊤ := by
        rw [lintegral_tsum (fun α =>
          ((aemeasurable_scatU hH body α).mono_measure (Measure.restrict_mono hsub le_rfl)).ennreal_ofReal)]
        -- Bound each channel's integral on Ioc 0 b by π / (2 * α.ell * hankelSq α.ell b)
        have hch : ∀ α : MultipoleChannel,
            ∫⁻ x in Ioc (0 : ℝ) b, ENNReal.ofReal (scatU body α x) ≤
              ENNReal.ofReal (Real.pi / (2 * (α.ell : ℝ) * hankelSq α.ell b)) := by
          intro α
          have hhb : 0 < hankelSq α.ell b := hH.hankel_pos α.ell α.ell_pos b hb_pos
          have hmul_le : ENNReal.ofReal (hankelSq α.ell b) *
              ∫⁻ x in Ioc (0 : ℝ) b, ENNReal.ofReal (scatU body α x) ≤
              ENNReal.ofReal (Real.pi / (2 * (α.ell : ℝ))) := by
            rw [← lintegral_const_mul'' _
              (((aemeasurable_scatU hH body α).mono_measure (Measure.restrict_mono hsub le_rfl)).ennreal_ofReal)]
            calc ∫⁻ x in Ioc (0 : ℝ) b, ENNReal.ofReal (hankelSq α.ell b) * ENNReal.ofReal (scatU body α x)
                ≤ ∫⁻ x in Ioc (0 : ℝ) b, ENNReal.ofReal (hankelSq α.ell x * scatU body α x) := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x ⟨hx0, hxb⟩
                  rw [← ENNReal.ofReal_mul hhb.le]
                  by_cases hu0 : 0 ≤ scatU body α x
                  · refine ENNReal.ofReal_le_ofReal ?_
                    have hanti : hankelSq α.ell b ≤ hankelSq α.ell x := by
                      rcases eq_or_lt_of_le hxb with rfl | hlt
                      · exact le_rfl
                      · exact (hH.hankel_strictAnti α.ell α.ell_pos hx0 hb_pos hlt).le
                    exact mul_le_mul_of_nonneg_right hanti hu0
                  · have h1 : hankelSq α.ell b * scatU body α x ≤ 0 :=
                      mul_nonpos_of_nonneg_of_nonpos hhb.le (le_of_not_ge hu0)
                    rw [ENNReal.ofReal_eq_zero.mpr h1]
                    exact bot_le
              _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (hankelSq α.ell x * scatU body α x) :=
                  lintegral_mono_set hsub
              _ = ENNReal.ofReal (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * scatU body α x) := by
                  refine (ofReal_integral_eq_lintegral_ofReal (hu_bound α).1 ?_).symm
                  filter_upwards [hu_nn, ae_restrict_mem measurableSet_Ioi] with x hnn hx
                  exact mul_nonneg (hH.hankel_pos α.ell α.ell_pos x hx).le (hnn α)
              _ ≤ ENNReal.ofReal (Real.pi / (2 * (α.ell : ℝ))) :=
                  ENNReal.ofReal_le_ofReal (hu_bound α).2
          have hne0 : ENNReal.ofReal (hankelSq α.ell b) ≠ 0 := by
            simp [ENNReal.ofReal_eq_zero, not_le.mpr hhb]
          have hnetop : ENNReal.ofReal (hankelSq α.ell b) ≠ ⊤ := ENNReal.ofReal_ne_top
          calc ∫⁻ x in Ioc (0 : ℝ) b, ENNReal.ofReal (scatU body α x)
              ≤ ENNReal.ofReal (Real.pi / (2 * (α.ell : ℝ))) / ENNReal.ofReal (hankelSq α.ell b) :=
                (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).mpr
                  (by rw [mul_comm]; exact hmul_le)
            _ = ENNReal.ofReal (Real.pi / (2 * (α.ell : ℝ) * hankelSq α.ell b)) := by
                rw [← ENNReal.ofReal_div_of_pos hhb, div_div]
        -- Group by degree ℓ = n + 1 via equivalence MultipoleChannel ≃ Σ n : ℕ, {α // α.ell = n + 1}
        let eSig : MultipoleChannel ≃ Σ n : ℕ, {α : MultipoleChannel // α.ell = n + 1} :=
          { toFun := fun α => ⟨α.ell - 1, ⟨α, (Nat.sub_add_cancel α.ell_pos).symm⟩⟩
            invFun := fun p => p.2.1
            left_inv := fun _ => rfl
            right_inv := by
              rintro ⟨n, ⟨⟨ell, ell_pos, m, m_le, pol⟩, hα⟩⟩
              dsimp at hα
              subst hα
              simp }
        have hsum_le : ∑' α : MultipoleChannel,
            ∫⁻ x in Ioc (0 : ℝ) b, ENNReal.ofReal (scatU body α x) ≤
            ∑' n : ℕ, ENNReal.ofReal (3 * Real.pi * b ^ 4 * ((b ^ 2) ^ n / (Nat.factorial n : ℝ))) := by
          calc ∑' α : MultipoleChannel, ∫⁻ x in Ioc (0 : ℝ) b, ENNReal.ofReal (scatU body α x)
              ≤ ∑' α : MultipoleChannel,
                  ENNReal.ofReal (Real.pi / (2 * (α.ell : ℝ) * hankelSq α.ell b)) :=
                tsum_le_tsum hch
            _ = ∑' p : (Σ n : ℕ, {α : MultipoleChannel // α.ell = n + 1}),
                  ENNReal.ofReal (Real.pi / (2 * (p.2.1.ell : ℝ) * hankelSq p.2.1.ell b)) :=
                eSig.tsum_eq (fun p : (Σ n : ℕ, {α : MultipoleChannel // α.ell = n + 1}) =>
                  ENNReal.ofReal (Real.pi / (2 * (p.2.1.ell : ℝ) * hankelSq p.2.1.ell b)))
            _ = ∑' n : ℕ, ∑' α : {α : MultipoleChannel // α.ell = n + 1},
                  ENNReal.ofReal (Real.pi / (2 * (α.1.ell : ℝ) * hankelSq α.1.ell b)) :=
                tsum_sigma (fun (n : ℕ) (α : {α : MultipoleChannel // α.ell = n + 1}) =>
                  ENNReal.ofReal (Real.pi / (2 * (α.1.ell : ℝ) * hankelSq α.1.ell b)))
            _ ≤ ∑' n : ℕ,
                  ENNReal.ofReal (3 * Real.pi * b ^ 4 * ((b ^ 2) ^ n / (Nat.factorial n : ℝ))) := by
                refine tsum_le_tsum fun n => ?_
                have hfin : Finite {α : MultipoleChannel // α.ell = n + 1} :=
                  Finite.of_equiv _ (multipoleFiberEquiv (n + 1) (by omega)).symm
                have : Fintype {α : MultipoleChannel // α.ell = n + 1} := Fintype.ofFinite _
                have hconst : ∀ α : {α : MultipoleChannel // α.ell = n + 1},
                    ENNReal.ofReal (Real.pi / (2 * (α.1.ell : ℝ) * hankelSq α.1.ell b)) =
                    ENNReal.ofReal (Real.pi / (2 * ((n + 1 : ℕ) : ℝ) * hankelSq (n + 1) b)) := by
                  intro α; rw [α.2]
                simp_rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                have hcard : (Fintype.card {α : MultipoleChannel // α.ell = n + 1} : ℝ≥0∞) =
                    ENNReal.ofReal ((2 * (2 * (n + 1) + 1) : ℕ) : ℝ) := by
                  rw [← Nat.card_eq_fintype_card, card_multipoleFiber (n + 1) (by omega),
                    ENNReal.ofReal_natCast]
                rw [hcard, ← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                -- Use hankel_ge_leading: hankelSq (n+1) b ≥ ((2n+1)!!)^2 * b^{-(2n+4)}
                have hlead := hH.hankel_ge_leading (n + 1) (by omega) b hb_pos
                have h2n : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
                rw [h2n] at hlead
                have hfac : (Nat.factorial n : ℝ) ≤ (Nat.doubleFactorial (2 * n + 1) : ℝ) := by
                  exact_mod_cast factorial_le_doubleFactorial_two_mul_add_one n
                have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
                have hfac_sq : (Nat.factorial n : ℝ) ≤ (Nat.doubleFactorial (2 * n + 1) : ℝ) ^ 2 := by
                  have hge1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by
                    exact_mod_cast Nat.factorial_pos n
                  nlinarith
                have hpow : b ^ (-(2 * ((n + 1 : ℕ) : ℤ) + 2)) = (b ^ 4 * (b ^ 2) ^ n)⁻¹ := by
                  have hexp : -(2 * ((n + 1 : ℕ) : ℤ) + 2) = -((4 + 2 * n : ℕ) : ℤ) := by omega
                  rw [hexp, zpow_neg, zpow_natCast, pow_add, pow_mul]
                rw [hpow] at hlead
                have hhb_pos : 0 < hankelSq (n + 1) b := hH.hankel_pos (n + 1) (by omega) b hb_pos
                have hden_ge : (Nat.factorial n : ℝ) * (b ^ 4 * (b ^ 2) ^ n)⁻¹ ≤ hankelSq (n + 1) b :=
                  (mul_le_mul_of_nonneg_right hfac_sq (by positivity)).trans hlead
                have hinv_le : (hankelSq (n + 1) b)⁻¹ ≤
                    b ^ 4 * ((b ^ 2) ^ n / (Nat.factorial n : ℝ)) := by
                  have h1 : (hankelSq (n + 1) b)⁻¹ ≤
                      ((Nat.factorial n : ℝ) * (b ^ 4 * (b ^ 2) ^ n)⁻¹)⁻¹ :=
                    inv_anti₀ (by positivity) hden_ge
                  rw [mul_inv, inv_inv] at h1
                  linarith [show (Nat.factorial n : ℝ)⁻¹ * (b ^ 4 * (b ^ 2) ^ n) =
                    b ^ 4 * ((b ^ 2) ^ n / (Nat.factorial n : ℝ)) by ring]
                have hratio : ((2 * (2 * (n + 1) + 1) : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) ≤ 3 := by
                  rw [div_le_iff₀ (by positivity)]
                  push_cast
                  linarith
                calc ((2 * (2 * (n + 1) + 1) : ℕ) : ℝ) *
                      (Real.pi / (2 * ((n + 1 : ℕ) : ℝ) * hankelSq (n + 1) b))
                    = (((2 * (2 * (n + 1) + 1) : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) *
                        Real.pi * (hankelSq (n + 1) b)⁻¹ := by ring
                  _ ≤ 3 * Real.pi * (b ^ 4 * ((b ^ 2) ^ n / (Nat.factorial n : ℝ))) := by
                      have h1 := mul_le_mul_of_nonneg_right hratio Real.pi_pos.le
                      exact mul_le_mul h1 hinv_le (by positivity) (by positivity)
                  _ = 3 * Real.pi * b ^ 4 * ((b ^ 2) ^ n / (Nat.factorial n : ℝ)) := by ring
        have hsum_fin : ∑' n : ℕ,
            ENNReal.ofReal (3 * Real.pi * b ^ 4 * ((b ^ 2) ^ n / (Nat.factorial n : ℝ))) < ⊤ := by
          have hs : Summable (fun n : ℕ => 3 * Real.pi * b ^ 4 * ((b ^ 2) ^ n / (Nat.factorial n : ℝ))) :=
            (Real.summable_pow_div_factorial (b ^ 2)).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
          exact ENNReal.ofReal_lt_top
        exact lt_of_le_of_lt hsum_le hsum_fin
      have hae_fin : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc (0 : ℝ) b)),
          (∑' α : MultipoleChannel, ENNReal.ofReal (scatU body α x)) < ⊤ :=
        ae_lt_top'
          (AEMeasurable.tsum fun α =>
            ((aemeasurable_scatU hH body α).mono_measure (Measure.restrict_mono hsub le_rfl)).ennreal_ofReal)
          hlt_top.ne
      have hu_nn_Ioc : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc (0 : ℝ) b)),
          ∀ α : MultipoleChannel, 0 ≤ scatU body α x :=
        ae_mono (Measure.restrict_mono hsub le_rfl) hu_nn
      filter_upwards [hae_fin, hu_nn_Ioc] with x hx_lt hx_nn
      have hst := ENNReal.summable_toReal hx_lt.ne
      simpa [fun α => ENNReal.toReal_ofReal (hx_nn α)] using hst
    -- Union Ioi 0 = ⋃ N : ℕ, Ioc 0 (N + 1)
    have hunion : Ioi (0 : ℝ) = ⋃ N : ℕ, Ioc (0 : ℝ) ((N : ℝ) + 1) := by
      ext x
      simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      constructor
      · intro hx
        obtain ⟨N, hN⟩ := exists_nat_gt x
        exact ⟨N, hx, by linarith⟩
      · rintro ⟨_, hx, _⟩; exact hx
    rw [hunion, ae_restrict_iUnion_iff]
    exact hIoc
  -- 2. At a.e. x > 0 where ‖S(x)‖ ≤ 1 and ∑_α u_α(x) < ∞, derive Kirchhoff identity via M_{αβ}
  filter_upwards [scatOp_contraction_ae hH body, hu_summable_ae, hu_nn,
    ae_restrict_mem measurableSet_Ioi] with x hcontr hu_sum hu_nn_x hx
  set S := body.scatOp x
  set M : MultipoleChannel → MultipoleChannel → ℂ := fun α β =>
    ((if α = β then (1 : ℂ) else 0) +
      hankelPhase α.ell x * @inner ℂ VSHSpace _ (basisVec α) (S (basisVec β)) *
        hankelPhase β.ell x) / 2
  have hM_row : ∀ α : MultipoleChannel,
      HasSum (fun β : MultipoleChannel => ‖M α β‖ ^ 2)
        (scatU body α x - channelEmissivity S α / 4) := by
    intro α
    obtain ⟨hsum_e, _, _, _⟩ := emissivity_absorptivity_bounds_of_contraction hcontr α
    have hdiag_eq : 4 * ‖M α α‖ ^ 2 - ‖@inner ℂ VSHSpace _ (basisVec α) (S (basisVec α))‖ ^ 2 =
        4 * scatU body α x - 1 := by
      set z : ℂ := hankelPhase α.ell x ^ 2 * @inner ℂ VSHSpace _ (basisVec α) (S (basisVec α))
      have hMαα : 2 * M α α = 1 + z := by
        simp only [M, ↓reduceIte, z]; ring
      have hnorm4 : 4 * ‖M α α‖ ^ 2 = ‖1 + z‖ ^ 2 := by
        rw [← hMαα, norm_mul, Complex.norm_ofNat]; ring
      have hz_norm : ‖z‖ ^ 2 = ‖@inner ℂ VSHSpace _ (basisVec α) (S (basisVec α))‖ ^ 2 := by
        simp only [z, norm_mul, norm_pow, norm_hankelPhase hH α.ell_pos hx, one_pow, one_mul]
      have hadd_sq : ‖(1 : ℂ) + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
          Complex.one_im, zero_add]
        ring
      have hu_eq : 4 * scatU body α x - 1 = 1 + 2 * z.re := by
        unfold scatU; simp only [z]; ring
      linarith
    have hoff : ∀ β : MultipoleChannel, β ≠ α →
        4 * ‖M α β‖ ^ 2 = ‖@inner ℂ VSHSpace _ (basisVec α) (S (basisVec β))‖ ^ 2 := by
      intro β hne
      have hMαβ : 2 * M α β =
          hankelPhase α.ell x * @inner ℂ VSHSpace _ (basisVec α) (S (basisVec β)) *
            hankelPhase β.ell x := by
        simp only [M, ite_eq_right_iff.mpr (fun (h : α = β) => absurd h.symm hne)]; ring
      have hnorm4 : 4 * ‖M α β‖ ^ 2 = ‖2 * M α β‖ ^ 2 := by
        rw [norm_mul, Complex.norm_ofNat]; ring
      rw [hnorm4, hMαβ, norm_mul, norm_mul, norm_hankelPhase hH α.ell_pos hx,
        norm_hankelPhase hH β.ell_pos hx, one_mul, mul_one]
    have hsum_diff : HasSum
        (fun β : MultipoleChannel =>
          4 * ‖M α β‖ ^ 2 - ‖@inner ℂ VSHSpace _ (basisVec α) (S (basisVec β))‖ ^ 2)
        (4 * scatU body α x - 1) := by
      rw [← hdiag_eq]
      refine hasSum_ite_eq α _ |>.congr_fun fun β => ?_
      by_cases h : β = α
      · subst h; simp
      · simp [h, hoff β h]
    have hsum4 : HasSum (fun β => 4 * ‖M α β‖ ^ 2)
        (4 * scatU body α x - channelEmissivity S α) := by
      have h := hsum_diff.add hsum_e
      convert h using 1
      · ext β; ring
      · ring
    have hdiv := hsum4.mul_left (1 / 4 : ℝ)
    convert hdiv using 1
    · ext β; ring
    · ring
  have hM_col : ∀ α : MultipoleChannel,
      HasSum (fun β : MultipoleChannel => ‖M β α‖ ^ 2)
        (scatU body α x - channelAbsorptivity S α / 4) := by
    intro α
    obtain ⟨_, hsum_a, _, _⟩ := emissivity_absorptivity_bounds_of_contraction hcontr α
    have hdiag_eq : 4 * ‖M α α‖ ^ 2 - ‖@inner ℂ VSHSpace _ (basisVec α) (S (basisVec α))‖ ^ 2 =
        4 * scatU body α x - 1 := by
      set z : ℂ := hankelPhase α.ell x ^ 2 * @inner ℂ VSHSpace _ (basisVec α) (S (basisVec α))
      have hMαα : 2 * M α α = 1 + z := by
        simp only [M, ↓reduceIte, z]; ring
      have hnorm4 : 4 * ‖M α α‖ ^ 2 = ‖1 + z‖ ^ 2 := by
        rw [← hMαα, norm_mul, Complex.norm_ofNat]; ring
      have hz_norm : ‖z‖ ^ 2 = ‖@inner ℂ VSHSpace _ (basisVec α) (S (basisVec α))‖ ^ 2 := by
        simp only [z, norm_mul, norm_pow, norm_hankelPhase hH α.ell_pos hx, one_pow, one_mul]
      have hadd_sq : ‖(1 : ℂ) + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
          Complex.one_im, zero_add]
        ring
      have hu_eq : 4 * scatU body α x - 1 = 1 + 2 * z.re := by
        unfold scatU; simp only [z]; ring
      linarith
    have hoff : ∀ β : MultipoleChannel, β ≠ α →
        4 * ‖M β α‖ ^ 2 = ‖@inner ℂ VSHSpace _ (basisVec β) (S (basisVec α))‖ ^ 2 := by
      intro β hne
      have hMβα : 2 * M β α =
          hankelPhase β.ell x * @inner ℂ VSHSpace _ (basisVec β) (S (basisVec α)) *
            hankelPhase α.ell x := by
        simp only [M, ite_eq_right_iff.mpr (fun h => absurd h hne)]; ring
      have hnorm4 : 4 * ‖M β α‖ ^ 2 = ‖2 * M β α‖ ^ 2 := by
        rw [norm_mul, Complex.norm_ofNat]; ring
      rw [hnorm4, hMβα, norm_mul, norm_mul, norm_hankelPhase hH β.ell_pos hx,
        norm_hankelPhase hH α.ell_pos hx, one_mul, mul_one]
    have hsum_diff : HasSum
        (fun β : MultipoleChannel =>
          4 * ‖M β α‖ ^ 2 - ‖@inner ℂ VSHSpace _ (basisVec β) (S (basisVec α))‖ ^ 2)
        (4 * scatU body α x - 1) := by
      rw [← hdiag_eq]
      refine hasSum_ite_eq α _ |>.congr_fun fun β => ?_
      by_cases h : β = α
      · subst h; simp
      · simp [h, hoff β h]
    have hsum4 : HasSum (fun β => 4 * ‖M β α‖ ^ 2)
        (4 * scatU body α x - channelAbsorptivity S α) := by
      have h := hsum_diff.add hsum_a
      convert h using 1
      · ext β; ring
      · ring
    have hdiv := hsum4.mul_left (1 / 4 : ℝ)
    convert hdiv using 1
    · ext β; ring
    · ring
  have he_le_4u : ∀ α, 0 ≤ channelEmissivity S α ∧ channelEmissivity S α ≤ 4 * scatU body α x := by
    intro α
    obtain ⟨_, _, ⟨he0, _⟩, _⟩ := emissivity_absorptivity_bounds_of_contraction hcontr α
    have hnn := (hM_row α).nonneg fun _ => sq_nonneg _
    exact ⟨he0, by linarith⟩
  have ha_le_4u : ∀ α, 0 ≤ channelAbsorptivity S α ∧ channelAbsorptivity S α ≤ 4 * scatU body α x := by
    intro α
    obtain ⟨_, _, _, ⟨ha0, _⟩⟩ := emissivity_absorptivity_bounds_of_contraction hcontr α
    have hnn := (hM_col α).nonneg fun _ => sq_nonneg _
    exact ⟨ha0, by linarith⟩
  have he_sum : Summable (fun α => channelEmissivity S α) :=
    Summable.of_nonneg_of_le (fun α => (he_le_4u α).1) (fun α => (he_le_4u α).2) (hu_sum.mul_left 4)
  have ha_sum : Summable (fun α => channelAbsorptivity S α) :=
    Summable.of_nonneg_of_le (fun α => (ha_le_4u α).1) (fun α => (ha_le_4u α).2) (hu_sum.mul_left 4)
  -- Commute ∑_α ∑_β ‖M α β‖² = ∑_α ∑_β ‖M β α‖² via ℝ≥0∞ Tonelli (ENNReal.tsum_comm)
  have hrow_sum_eq : ∀ α, ∑' β, ‖M α β‖ ^ 2 = scatU body α x - channelEmissivity S α / 4 :=
    fun α => (hM_row α).tsum_eq
  have hcol_sum_eq : ∀ α, ∑' β, ‖M β α‖ ^ 2 = scatU body α x - channelAbsorptivity S α / 4 :=
    fun α => (hM_col α).tsum_eq
  have hrow_summable : Summable (fun α => ∑' β, ‖M α β‖ ^ 2) := by
    simp_rw [hrow_sum_eq]
    exact hu_sum.sub (he_sum.div_const 4)
  have hcol_summable : Summable (fun α => ∑' β, ‖M β α‖ ^ 2) := by
    simp_rw [hcol_sum_eq]
    exact hu_sum.sub (ha_sum.div_const 4)
  have hcomm : (∑' α, ∑' β, ‖M α β‖ ^ 2) = ∑' α, ∑' β, ‖M β α‖ ^ 2 := by
    have hlhs : ENNReal.ofReal (∑' α, ∑' β, ‖M α β‖ ^ 2) =
        ∑' α, ∑' β, ENNReal.ofReal (‖M α β‖ ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun α => tsum_nonneg fun _ => sq_nonneg _) hrow_summable]
      congr 1; ext α
      exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hM_row α).summable
    have hrhs : ENNReal.ofReal (∑' α, ∑' β, ‖M β α‖ ^ 2) =
        ∑' α, ∑' β, ENNReal.ofReal (‖M β α‖ ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun α => tsum_nonneg fun _ => sq_nonneg _) hcol_summable]
      congr 1; ext α
      exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hM_col α).summable
    have heq_enn : ENNReal.ofReal (∑' α, ∑' β, ‖M α β‖ ^ 2) =
        ENNReal.ofReal (∑' α, ∑' β, ‖M β α‖ ^ 2) := by
      rw [hlhs, hrhs, tsum_comm]
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => tsum_nonneg fun _ => sq_nonneg _)
      (tsum_nonneg fun _ => tsum_nonneg fun _ => sq_nonneg _)).mp heq_enn
  refine ⟨he_sum, ha_sum, ?_⟩
  have h1 : (∑' α, ∑' β, ‖M α β‖ ^ 2) = (∑' α, scatU body α x) - (∑' α, channelEmissivity S α) / 4 := by
    simp_rw [hrow_sum_eq]
    rw [Summable.tsum_sub hu_sum (he_sum.div_const 4), tsum_div_const]
  have h2 : (∑' α, ∑' β, ‖M β α‖ ^ 2) = (∑' α, scatU body α x) - (∑' α, channelAbsorptivity S α) / 4 := by
    simp_rw [hcol_sum_eq]
    rw [Summable.tsum_sub hu_sum (ha_sum.div_const 4), tsum_div_const]
  linarith

end GlobalKirchhoff

/-! ### 8. Exact Analytic Sharpness (Step 8) -/

section ExactSharpness

theorem resistive_shell_sharpness (hH : Thm1HankelInputs) (hHN : HerglotzNevanlinnaInput)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let eRes (R0 x : ℝ) : ℝ :=
      4 * R0 * exteriorResistance ℓ x /
        ‖(R0 : ℂ) + exteriorImpedance ℓ (-Complex.I * (x : ℂ))‖ ^ 2
    (∀ R0 : ℝ, 0 < R0 →
      (∀ x : ℝ, 0 < x → 0 ≤ eRes R0 x ∧ eRes R0 x ≤ 1) ∧
      IntegrableOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - eRes R0 x))) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x : ℝ => hankelSq ℓ x * eRes R0 x) (Ioi (0 : ℝ))) ∧
    Tendsto (fun R0 : ℝ =>
      ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eRes R0 x)))
      atTop (𝓝 (Real.pi / (ℓ : ℝ))) ∧
    Tendsto (fun R0 : ℝ =>
      ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * eRes R0 x)
      atTop (𝓝 (2 * Real.pi / (ℓ : ℝ))) := by
  intro eRes
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hℓ)
  -- Helper: pointwise algebraic inequalities for R0 > 0, x > 0
  have hpt_alg : ∀ (R0 x : ℝ), 0 < R0 → 0 < x →
      let z := exteriorImpedance ℓ (-Complex.I * (x : ℂ))
      let R := exteriorResistance ℓ x
      let uRes := R * (R0 + R) / ‖(R0 : ℂ) + z‖ ^ 2
      (0 ≤ eRes R0 x ∧ eRes R0 x ≤ 1) ∧
      (2 * R0 / (R0 + 1)) * uRes ≤ eRes R0 x / 2 ∧
      eRes R0 x / 2 ≤ 1 - Real.sqrt (1 - eRes R0 x) ∧
      1 - Real.sqrt (1 - eRes R0 x) ≤ 2 * uRes := by
    intro R0 x hR0 hx z R uRes
    have hRpos : 0 < R := exteriorResistance_pos hH hℓ hx
    have hRle : R ≤ 1 := exteriorResistance_le_one hH hℓ hx
    have hzre : z.re = R := hH.exterior_imag_axis_re ℓ hℓ x hx
    have hD_eq : ‖(R0 : ℂ) + z‖ ^ 2 = (R0 + R) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, hzre,
        Complex.add_im, Complex.ofReal_im, zero_add]
      ring
    have hD_pos : 0 < ‖(R0 : ℂ) + z‖ ^ 2 := by rw [hD_eq]; positivity
    have he0 : 0 ≤ eRes R0 x := by dsimp only [eRes]; positivity
    have he1 : eRes R0 x ≤ 1 := by
      dsimp only [eRes]
      rw [div_le_one hD_pos, hD_eq]
      nlinarith [sq_nonneg (R0 - R), sq_nonneg z.im]
    have hlow : (2 * R0 / (R0 + 1)) * uRes ≤ eRes R0 x / 2 := by
      dsimp only [uRes, eRes]
      have h1 : (2 * R0 / (R0 + 1)) * (R * (R0 + R) / ‖(R0 : ℂ) + z‖ ^ 2) ≤
          (2 * R0 / (R0 + R)) * (R * (R0 + R) / ‖(R0 : ℂ) + z‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h2 : (2 * R0 / (R0 + R)) * (R * (R0 + R) / ‖(R0 : ℂ) + z‖ ^ 2) =
          4 * R0 * R / ‖(R0 : ℂ) + z‖ ^ 2 / 2 := by
        have hne : R0 + R ≠ 0 := by positivity
        field_simp [hne, ne_of_gt hD_pos]
        ring
      linarith
    have hmid : eRes R0 x / 2 ≤ 1 - Real.sqrt (1 - eRes R0 x) :=
      half_le_one_sub_sqrt he0 he1
    have hup : 1 - Real.sqrt (1 - eRes R0 x) ≤ 2 * uRes := by
      have hsq : (2 * uRes - 1) ^ 2 ≤ 1 - eRes R0 x := by
        set D : ℝ := ‖(R0 : ℂ) + z‖ ^ 2
        have hDne : D ≠ 0 := ne_of_gt hD_pos
        dsimp only [uRes, eRes]
        change (2 * (R * (R0 + R) / D) - 1) ^ 2 ≤ 1 - 4 * R0 * R / D
        rw [← sub_nonneg]
        have hrew : 1 - 4 * R0 * R / D - (2 * (R * (R0 + R) / D) - 1) ^ 2 =
            4 * R ^ 2 * z.im ^ 2 / D ^ 2 := by
          field_simp [hDne]
          have hD' : D = (R0 + R) ^ 2 + z.im ^ 2 := hD_eq
          rw [hD']
          ring
        rw [hrew]
        positivity
      exact (one_sub_sqrt_le_two_mul_of_sq he0 he1 hsq).2
    exact ⟨⟨he0, he1⟩, hlow, hmid, hup⟩
  -- For every R0 > 0, prove exact integral bounds via herglotz_eq_of_cont
  have hint_bounds : ∀ R0 : ℝ, 0 < R0 →
      IntegrableOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - eRes R0 x))) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x : ℝ => hankelSq ℓ x * eRes R0 x) (Ioi (0 : ℝ)) ∧
      (R0 / (R0 + 1)) * (Real.pi / (ℓ : ℝ)) ≤
        (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eRes R0 x))) ∧
      (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eRes R0 x))) ≤
        Real.pi / (ℓ : ℝ) ∧
      (R0 / (R0 + 1)) * (2 * Real.pi / (ℓ : ℝ)) ≤
        (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * eRes R0 x) ∧
      (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * eRes R0 x) ≤
        2 * Real.pi / (ℓ : ℝ) := by
    intro R0 hR0
    set y : ℂ → ℂ := fun s => ((R0 : ℂ) + exteriorImpedance ℓ s)⁻¹
    set f : ℝ → ℝ := fun x => if 0 < x then (y (-Complex.I * (x : ℂ))).re else 0
    have hden_pos : ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 → 0 < ((R0 : ℂ) + exteriorImpedance ℓ s).re := by
      intro s hre hne
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [exterior_re_pos_closed_rhp hH hℓ hre hne]
    have hden_ne : ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 → (R0 : ℂ) + exteriorImpedance ℓ s ≠ 0 := by
      intro s hre hne h0
      have := hden_pos s hre hne
      simp [h0] at this
    have hdiff_y : DifferentiableOn ℂ y rightHalfPlane :=
      ((differentiableOn_const (R0 : ℂ)).add (hH.exterior_diff ℓ hℓ)).inv fun s hs =>
        hden_ne s (le_of_lt hs) (by intro h; have hs' : 0 < s.re := hs; rw [h] at hs'; simp at hs')
    have hcont_y : ContinuousOn y {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} :=
      (continuousOn_const.add (hH.exterior_cont ℓ hℓ)).inv₀ fun s hs => hden_ne s hs.1 hs.2
    have hpr_y : ∀ s : ℂ, 0 < s.re → 0 ≤ (y s).re := by
      intro s hs
      simp only [y, Complex.inv_re]
      exact div_nonneg (hden_pos s hs.le (by intro h; simp [h] at hs)).le (Complex.normSq_nonneg _)
    have hconj_y : ∀ s : ℂ, 0 < s.re → y (star s) = star (y s) := by
      intro s hs
      simp only [y, hH.exterior_conj ℓ hℓ s hs.le (by intro h; simp [h] at hs)]
      simp
    have hf_cont : ContinuousOn (fun x : ℝ => (y (-Complex.I * (x : ℂ))).re) (Ioi (0 : ℝ)) := by
      have hmap : ContinuousOn (fun x : ℝ => -Complex.I * (x : ℂ)) (Ioi (0 : ℝ)) :=
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
      have hmapsTo : MapsTo (fun x : ℝ => -Complex.I * (x : ℂ)) (Ioi (0 : ℝ)) {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} := by
        intro x hx
        refine ⟨by simp, ?_⟩
        intro h
        have := congr_arg Complex.im h
        simp at this
        linarith [show (0 : ℝ) < x from hx]
      exact Complex.continuous_re.comp_continuousOn (hcont_y.comp hmap hmapsTo)
    have hf_meas : Measurable f :=
      hf_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
    have hf_eq : ∀ x : ℝ, 0 < x → f x = (y (-Complex.I * (x : ℂ))).re := by
      intro x hx; simp [f, hx]
    have hf_nn : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [hf_eq x hx]
      simp only [y, Complex.inv_re]
      have hne : -Complex.I * (x : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith [show (0 : ℝ) < x from hx]
      exact div_nonneg (hden_pos _ (by simp) hne).le (Complex.normSq_nonneg _)
    have hlow_y : Tendsto (fun s : ℝ => (y (s : ℂ)).re / s) (𝓝[>] (0 : ℝ)) (𝓝 (1 / (ℓ : ℝ))) := by
      have hprod : Tendsto (fun s : ℝ => (s : ℂ) * ((R0 : ℂ) + exteriorImpedance ℓ (s : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℂ) * (R0 : ℂ) + (ℓ : ℂ))) := by
        have h1 : Tendsto (fun s : ℝ => (s : ℂ) * (R0 : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℂ) * (R0 : ℂ))) :=
          ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const _
        have h2 := h1.add (hH.exterior_low_freq ℓ hℓ)
        simpa [mul_add] using h2
      simp only [zero_mul, zero_add] at hprod
      have hinv := hprod.inv₀ (Nat.cast_ne_zero.mpr (by omega))
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hinv
      have hlim_val : (((ℓ : ℂ)⁻¹).re) = 1 / (ℓ : ℝ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
      rw [hlim_val] at hre
      refine hre.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
      simp only [Function.comp_def, y, mul_inv]
      rw [mul_comm (s : ℂ)⁻¹, ← div_eq_mul_inv, Complex.div_ofReal_re]
    have hhigh_y : Tendsto (fun s : ℝ => (y (s : ℂ)).re / s) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun s : ℝ => (R0 : ℂ) + exteriorImpedance ℓ (s : ℂ)) atTop (𝓝 ((R0 : ℂ) + 1)) :=
        tendsto_const_nhds.add (hH.exterior_high_freq ℓ hℓ)
      have hne : (R0 : ℂ) + 1 ≠ 0 := by
        intro h
        have := congr_arg Complex.re h
        simp at this
        linarith
      have hinv := Complex.continuous_re.continuousAt.tendsto.comp (h1.inv₀ hne)
      simpa [Function.comp_def, y] using hinv.div_atTop tendsto_id
    obtain ⟨hint_f, heq_f⟩ := herglotz_eq_of_cont hHN y f (1 / (ℓ : ℝ)) (by positivity)
      hdiff_y hcont_y hpr_y hconj_y hf_meas hf_eq hf_nn hlow_y hhigh_y
    -- Rewrite f x / x² = hankelSq ℓ x * uRes x on Ioi 0
    set uRes : ℝ → ℝ := fun x =>
      exteriorResistance ℓ x * (R0 + exteriorResistance ℓ x) /
        ‖(R0 : ℂ) + exteriorImpedance ℓ (-Complex.I * (x : ℂ))‖ ^ 2
    have hcongr_u : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        f x / x ^ 2 = hankelSq ℓ x * uRes x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [hf_eq x hx]
      have hzre : (exteriorImpedance ℓ (-Complex.I * (x : ℂ))).re = exteriorResistance ℓ x :=
        hH.exterior_imag_axis_re ℓ hℓ x hx
      have hy_re : (y (-Complex.I * (x : ℂ))).re =
          (R0 + exteriorResistance ℓ x) /
            ‖(R0 : ℂ) + exteriorImpedance ℓ (-Complex.I * (x : ℂ))‖ ^ 2 := by
        simp only [y, Complex.inv_re, Complex.add_re, Complex.ofReal_re, hzre,
          Complex.normSq_eq_norm_sq]
      rw [hy_re]
      have hR : hankelSq ℓ x * exteriorResistance ℓ x = 1 / x ^ 2 := by
        unfold exteriorResistance
        have hh : hankelSq ℓ x ≠ 0 := ne_of_gt (hH.hankel_pos ℓ hℓ x hx)
        have hx2 : x ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hx)
        field_simp [hh, hx2]
      dsimp only [uRes]
      calc (R0 + exteriorResistance ℓ x) /
              ‖(R0 : ℂ) + exteriorImpedance ℓ (-Complex.I * (x : ℂ))‖ ^ 2 / x ^ 2
          = (1 / x ^ 2) * ((R0 + exteriorResistance ℓ x) /
              ‖(R0 : ℂ) + exteriorImpedance ℓ (-Complex.I * (x : ℂ))‖ ^ 2) := by ring
        _ = hankelSq ℓ x * (exteriorResistance ℓ x * (R0 + exteriorResistance ℓ x) /
              ‖(R0 : ℂ) + exteriorImpedance ℓ (-Complex.I * (x : ℂ))‖ ^ 2) := by
            rw [← hR]; ring
    have hint_u : IntegrableOn (fun x : ℝ => hankelSq ℓ x * uRes x) (Ioi (0 : ℝ)) :=
      hint_f.congr_fun_ae hcongr_u
    have heq_u : ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * uRes x = Real.pi / (2 * (ℓ : ℝ)) := by
      rw [← integral_congr_ae hcongr_u, heq_f]; ring
    -- Continuity / measurability of eRes R0 on Ioi 0
    have heRes_cont : ContinuousOn (eRes R0) (Ioi (0 : ℝ)) := by
      have hR_cont : ContinuousOn (exteriorResistance ℓ) (Ioi (0 : ℝ)) := by
        unfold exteriorResistance
        exact ((continuousOn_pow 2).mul (continuousOn_hankelSq ℓ)).inv₀ fun x hx =>
          ne_of_gt (mul_pos (sq_pos_of_pos hx) (hH.hankel_pos ℓ hℓ x hx))
      have hZ_cont : ContinuousOn (fun x : ℝ => exteriorImpedance ℓ (-Complex.I * (x : ℂ))) (Ioi (0 : ℝ)) := by
        refine (hH.exterior_cont ℓ hℓ).comp (continuous_const.mul Complex.continuous_ofReal).continuousOn ?_
        intro x hx
        refine ⟨by simp, ?_⟩
        intro h; have := congr_arg Complex.im h; simp at this; linarith [show (0 : ℝ) < x from hx]
      refine (continuousOn_const.mul hR_cont).div ((continuousOn_const.add hZ_cont).norm.pow 2) ?_
      intro x hx
      have hne : -Complex.I * (x : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith [show (0 : ℝ) < x from hx]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hden_ne _ (by simp) hne))
    have hint_nl : IntegrableOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - eRes R0 x))) (Ioi (0 : ℝ)) := by
      refine (hint_u.const_mul 2).mono'
        (((continuousOn_hankelSq ℓ).mul
          (continuousOn_const.sub ((continuousOn_const.sub heRes_cont).sqrt))).aemeasurable
          measurableSet_Ioi).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨⟨he0, he1⟩, _, hmid, hup⟩ := hpt_alg R0 x hR0 hx
      have hhk := (hH.hankel_pos ℓ hℓ x hx).le
      rw [Real.norm_of_nonneg (mul_nonneg hhk (by linarith))]
      nlinarith
    have hint_lin : IntegrableOn (fun x : ℝ => hankelSq ℓ x * eRes R0 x) (Ioi (0 : ℝ)) := by
      refine (hint_u.const_mul 4).mono'
        (((continuousOn_hankelSq ℓ).mul heRes_cont).aemeasurable measurableSet_Ioi).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨⟨he0, he1⟩, _, hmid, hup⟩ := hpt_alg R0 x hR0 hx
      have hhk := (hH.hankel_pos ℓ hℓ x hx).le
      rw [Real.norm_of_nonneg (mul_nonneg hhk he0)]
      nlinarith
    refine ⟨hint_nl, hint_lin, ?_, ?_, ?_, ?_⟩
    · calc (R0 / (R0 + 1)) * (Real.pi / (ℓ : ℝ))
          = (2 * R0 / (R0 + 1)) * (Real.pi / (2 * (ℓ : ℝ))) := by ring
        _ = (2 * R0 / (R0 + 1)) * ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * uRes x := by rw [heq_u]
        _ = ∫ x in Ioi (0 : ℝ), (2 * R0 / (R0 + 1)) * (hankelSq ℓ x * uRes x) :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eRes R0 x)) := by
            refine integral_mono_ae (hint_u.const_mul _) hint_nl ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            obtain ⟨_, hlow, hmid, _⟩ := hpt_alg R0 x hR0 hx
            have hhk := (hH.hankel_pos ℓ hℓ x hx).le
            nlinarith
    · calc ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eRes R0 x))
          ≤ ∫ x in Ioi (0 : ℝ), 2 * (hankelSq ℓ x * uRes x) := by
            refine integral_mono_ae hint_nl (hint_u.const_mul 2) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            obtain ⟨_, _, _, hup⟩ := hpt_alg R0 x hR0 hx
            have hhk := (hH.hankel_pos ℓ hℓ x hx).le
            nlinarith
        _ = 2 * ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * uRes x := integral_const_mul _ _
        _ = Real.pi / (ℓ : ℝ) := by rw [heq_u]; ring
    · calc (R0 / (R0 + 1)) * (2 * Real.pi / (ℓ : ℝ))
          = (4 * R0 / (R0 + 1)) * (Real.pi / (2 * (ℓ : ℝ))) := by ring
        _ = (4 * R0 / (R0 + 1)) * ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * uRes x := by rw [heq_u]
        _ = ∫ x in Ioi (0 : ℝ), (4 * R0 / (R0 + 1)) * (hankelSq ℓ x * uRes x) :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * eRes R0 x := by
            refine integral_mono_ae (hint_u.const_mul _) hint_lin ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            obtain ⟨_, hlow, _, _⟩ := hpt_alg R0 x hR0 hx
            have hhk := (hH.hankel_pos ℓ hℓ x hx).le
            dsimp only [uRes]
            have h4 : 4 * R0 / (R0 + 1) = 2 * (2 * R0 / (R0 + 1)) := by ring
            have h2 : 4 * R0 / (R0 + 1) *
                (exteriorResistance ℓ x * (R0 + exteriorResistance ℓ x) /
                  ‖(R0 : ℂ) + exteriorImpedance ℓ (-Complex.I * (x : ℂ))‖ ^ 2) ≤ eRes R0 x := by
              rw [h4]; linarith
            nlinarith
    · calc ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * eRes R0 x
          ≤ ∫ x in Ioi (0 : ℝ), 4 * (hankelSq ℓ x * uRes x) := by
            refine integral_mono_ae hint_lin (hint_u.const_mul 4) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            obtain ⟨_, _, hmid, hup⟩ := hpt_alg R0 x hR0 hx
            have hhk := (hH.hankel_pos ℓ hℓ x hx).le
            nlinarith
        _ = 4 * ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * uRes x := integral_const_mul _ _
        _ = 2 * Real.pi / (ℓ : ℝ) := by rw [heq_u]; ring
  -- Squeeze theorem as R0 → ∞
  have hratio_tend : Tendsto (fun R0 : ℝ => R0 / (R0 + 1)) atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun R0 : ℝ => (1 + R0⁻¹)⁻¹) atTop (𝓝 ((1 + 0)⁻¹ : ℝ)) :=
      (tendsto_const_nhds.add tendsto_inv_atTop_zero).inv₀ (by norm_num)
    simp only [add_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R0 hR0
    have hne : R0 ≠ 0 := ne_of_gt hR0
    have hne1 : R0 + 1 ≠ 0 := by positivity
    field_simp [hne, hne1]
  refine ⟨fun R0 hR0 => ⟨fun x hx => (hpt_alg R0 x hR0 hx).1,
      (hint_bounds R0 hR0).1, (hint_bounds R0 hR0).2.1⟩, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hratio_tend.mul_const (Real.pi / (ℓ : ℝ)))
      tendsto_const_nhds
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R0 hR0; exact (hint_bounds R0 hR0).2.2.1)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R0 hR0; exact (hint_bounds R0 hR0).2.2.2.1)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hratio_tend.mul_const (2 * Real.pi / (ℓ : ℝ)))
      tendsto_const_nhds
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R0 hR0; exact (hint_bounds R0 hR0).2.2.2.2.1)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R0 hR0; exact (hint_bounds R0 hR0).2.2.2.2.2)

/-- Explicit `PassiveBodyInput` witness for a decoupled resistive shell `W_{L,α}(s) = R_0 > 0`. -/
noncomputable def resistiveShellBody (R0 : ℝ) (hR0 : 0 < R0) : PassiveBodyInput :=
  let hH := thm1HankelInputs
  let q : ℝ := (1 - R0) / (1 + R0)
  have hq_abs : |q| < 1 := by
    dsimp only [q]
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + R0), div_lt_one (by linarith : 0 < 1 + R0),
      abs_lt]
    constructor <;> linarith
  have hq_le : |q| ≤ 1 := hq_abs.le
  have hq_norm : ‖(q : ℂ) • ContinuousLinearMap.id ℂ VSHSpace‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |q| * ‖ContinuousLinearMap.id ℂ VSHSpace‖
        ≤ |q| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ = |q| := mul_one _
      _ ≤ 1 := hq_le
  have hscat_diag_norm : ∀ (x : ℝ) (hx : 0 < x) (α : MultipoleChannel),
      ‖(star (hankelPhase α.ell x)) ^ 2 *
        (2 * (exteriorResistance α.ell x : ℂ) /
          ((R0 : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ))) - 1)‖ ≤ 1 := by
    intro x hx α
    rw [norm_mul, norm_pow, norm_star, norm_hankelPhase hH α.ell_pos hx, one_pow, one_mul]
    set z : ℂ := exteriorImpedance α.ell (-Complex.I * (x : ℂ))
    have hzre : z.re = exteriorResistance α.ell x := hH.exterior_imag_axis_re α.ell α.ell_pos x hx
    have hRpos : 0 < exteriorResistance α.ell x := exteriorResistance_pos hH α.ell_pos hx
    have hden_ne : (R0 : ℂ) + z ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp [hzre] at this; linarith
    have hsub : 2 * (exteriorResistance α.ell x : ℂ) / ((R0 : ℂ) + z) - 1 =
        (2 * (exteriorResistance α.ell x : ℂ) - ((R0 : ℂ) + z)) / ((R0 : ℂ) + z) := by
      field_simp [hden_ne]
    rw [hsub, norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
    have hsq : ‖2 * (exteriorResistance α.ell x : ℂ) - ((R0 : ℂ) + z)‖ ^ 2 ≤ ‖(R0 : ℂ) + z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, hzre,
        Complex.sub_im, Complex.add_im, Complex.mul_im, zero_mul, mul_zero, add_zero, sub_zero, zero_add]
      nlinarith
    nlinarith [norm_nonneg (2 * (exteriorResistance α.ell x : ℂ) - ((R0 : ℂ) + z)),
      norm_nonneg ((R0 : ℂ) + z)]
  { gammaL := fun _ => (q : ℂ) • ContinuousLinearMap.id ℂ VSHSpace
    gammaLb := fun _ => (q : ℂ) • ContinuousLinearMap.id ℂ VSHSpace
    scatOp := fun x =>
      if hx : 0 < x then
        diagOp (fun α => (star (hankelPhase α.ell x)) ^ 2 *
          (2 * (exteriorResistance α.ell x : ℂ) /
            ((R0 : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ))) - 1))
          1 zero_le_one (hscat_diag_norm x hx)
      else 0
    holomorphic := fun _ _ => differentiableOn_const _
    contraction := fun _ _ => hq_norm
    conj_symm := fun _ α β _ => by
      change @inner ℂ VSHSpace _ (basisVec α) ((q : ℂ) • basisVec β) =
        star (@inner ℂ VSHSpace _ (basisVec α) ((q : ℂ) • basisVec β))
      rw [inner_smul_right, inner_basisVec_left, basisVec_apply]
      split_ifs <;> simp
    gammaL_bdry := Filter.Eventually.of_forall fun _ => ⟨hq_norm, fun _ => tendsto_const_nhds⟩
    bdry_measurable := fun _ _ => measurable_const
    scat_measurable := fun α β => by
      by_cases hαβ : α = β
      · subst hαβ
        have hcont : ContinuousOn (fun x : ℝ =>
            (star (hankelPhase α.ell x)) ^ 2 *
              (2 * (exteriorResistance α.ell x : ℂ) /
                ((R0 : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ))) - 1)) (Ioi (0 : ℝ)) := by
          have hph : ContinuousOn (fun x : ℝ => star (hankelPhase α.ell x)) (Ioi (0 : ℝ)) :=
            Complex.continuous_conj.comp_continuousOn (continuousOn_hankelPhase hH α.ell_pos)
          have hR : ContinuousOn (fun x : ℝ => (exteriorResistance α.ell x : ℂ)) (Ioi (0 : ℝ)) := by
            unfold exteriorResistance
            exact Complex.continuous_ofReal.comp_continuousOn
              (((continuousOn_pow 2).mul (continuousOn_hankelSq α.ell)).inv₀ fun x hx =>
                ne_of_gt (mul_pos (sq_pos_of_pos hx) (hH.hankel_pos α.ell α.ell_pos x hx)))
          have hZ : ContinuousOn (fun x : ℝ => exteriorImpedance α.ell (-Complex.I * (x : ℂ))) (Ioi (0 : ℝ)) := by
            refine (hH.exterior_cont α.ell α.ell_pos).comp
              (continuous_const.mul Complex.continuous_ofReal).continuousOn fun x hx => ?_
            refine ⟨by simp, ?_⟩
            intro h; have := congr_arg Complex.im h; simp at this; linarith [show (0 : ℝ) < x from hx]
          refine (hph.pow 2).mul (((continuousOn_const.mul hR).div (continuousOn_const.add hZ) ?_).sub continuousOn_const)
          intro x hx h0
          have hzre := hH.exterior_imag_axis_re α.ell α.ell_pos x hx
          have hRpos := exteriorResistance_pos hH α.ell_pos hx
          have hre := congr_arg Complex.re h0
          change ((R0 : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ))).re = (0 : ℂ).re at hre
          rw [Complex.add_re, Complex.ofReal_re, hzre, Complex.zero_re] at hre
          linarith
        have hm : Measurable (Set.piecewise (Ioi (0 : ℝ))
            (fun x : ℝ => (star (hankelPhase α.ell x)) ^ 2 *
              (2 * (exteriorResistance α.ell x : ℂ) /
                ((R0 : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ))) - 1))
            (fun _ => (0 : ℂ))) :=
          hcont.measurable_piecewise continuousOn_const measurableSet_Ioi
        convert hm using 1
        ext x
        by_cases hx : 0 < x
        · have hxmem : x ∈ Ioi (0 : ℝ) := hx
          simp only [Set.piecewise, hxmem, ↓reduceIte]
          split_ifs
          rw [inner_basisVec_diagOp, inner_basisVec_left, basisVec_apply]
          simp
        · have hxmem : x ∉ Ioi (0 : ℝ) := hx
          simp [Set.piecewise, hxmem, hx]
      · have hzero : (fun x : ℝ => @inner ℂ VSHSpace _ (basisVec α)
            ((if hx : 0 < x then
              diagOp (fun γ => (star (hankelPhase γ.ell x)) ^ 2 *
                (2 * (exteriorResistance γ.ell x : ℂ) /
                  ((R0 : ℂ) + exteriorImpedance γ.ell (-Complex.I * (x : ℂ))) - 1))
                1 zero_le_one (hscat_diag_norm x hx)
            else 0) (basisVec β))) = fun _ => (0 : ℂ) := by
          ext x
          split_ifs with hx
          · rw [inner_basisVec_diagOp, inner_basisVec_left, basisVec_apply]
            simp [hαβ]
          · simp
        rw [hzero]
        exact measurable_const
    scat_from_reg := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx Sreg hSreg α β
      have hxpos : 0 < x := hx
      have hSreg_eq : ∀ r : ℝ, 0 < r → r < 1 →
          @inner ℂ VSHSpace _ (basisVec α) (Sreg r (basisVec β)) =
            if α = β then
              (star (hankelPhase α.ell x)) ^ 2 *
                (2 * (exteriorResistance α.ell x : ℂ) /
                  ((((1 - r * q) / (1 + r * q) : ℝ) : ℂ) +
                    exteriorImpedance α.ell (-Complex.I * (x : ℂ))) - 1)
            else 0 := by
        intro r hr0 hr1
        obtain ⟨u, j, heq, href, hS⟩ := hSreg r hr0 hr1 (basisVec β)
        have hrq_abs : |r * q| < 1 := by
          rw [abs_mul, abs_of_pos hr0]
          calc r * |q| < 1 * 1 := mul_lt_mul' hr1.le hq_abs (abs_nonneg _) zero_lt_one
            _ = 1 := one_mul 1
        have h1prq : 0 < 1 + r * q := by linarith [(abs_lt.mp hrq_abs).1]
        have h1mrq : 0 < 1 - r * q := by linarith [(abs_lt.mp hrq_abs).2]
        set Rr : ℝ := (1 - r * q) / (1 + r * q)
        have hRr_pos : 0 < Rr := div_pos h1mrq h1prq
        have hu_eq : @inner ℂ VSHSpace _ (basisVec α) u =
            (Rr : ℂ) * @inner ℂ VSHSpace _ (basisVec α) j := by
          have href_α := congr_arg (fun v : VSHSpace => @inner ℂ VSHSpace _ (basisVec α) v) href
          have hqid : ((q : ℂ) • ContinuousLinearMap.id ℂ VSHSpace) (j + u) = (q : ℂ) • (j + u) := rfl
          rw [hqid, inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right] at href_α
          have h1prq_ne : ((1 + r * q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1prq)
          have hlin : ((1 + r * q : ℝ) : ℂ) * @inner ℂ VSHSpace _ (basisVec α) u =
              ((1 - r * q : ℝ) : ℂ) * @inner ℂ VSHSpace _ (basisVec α) j := by
            push_cast; linear_combination -href_α
          have hRrC : (Rr : ℂ) = ((1 - r * q : ℝ) : ℂ) / ((1 + r * q : ℝ) : ℂ) := by
            dsimp only [Rr]; push_cast; rfl
          rw [hRrC]
          field_simp [h1prq_ne]
          linear_combination hlin
        have hba : @inner ℂ VSHSpace _ (basisVec α) (basisVec β) = if α = β then (1 : ℂ) else 0 := by
          rw [inner_basisVec_left, basisVec_apply]
        have heq_α := heq α
        rw [hu_eq, ← add_mul, hba] at heq_α
        have hden_ne : (Rr : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ)) ≠ 0 := by
          intro h0
          have hzre := hH.exterior_imag_axis_re α.ell α.ell_pos x hxpos
          have hRpos := exteriorResistance_pos hH α.ell_pos hxpos
          have hre := congr_arg Complex.re h0
          rw [Complex.add_re, Complex.ofReal_re, hzre, Complex.zero_re] at hre
          linarith
        have hS_α := hS α
        rw [hba] at hS_α
        by_cases hαβ : α = β
        · simp only [hαβ, ↓reduceIte, mul_one] at heq_α hS_α ⊢
          have hj_α : @inner ℂ VSHSpace _ (basisVec β) j =
              2 * (Real.sqrt (exteriorResistance β.ell x) : ℂ) *
                star (hankelPhase β.ell x) * polSign β.pol /
                ((Rr : ℂ) + exteriorImpedance β.ell (-Complex.I * (x : ℂ))) := by
            have hden' : (Rr : ℂ) + exteriorImpedance β.ell (-Complex.I * (x : ℂ)) ≠ 0 := by
              rwa [← hαβ]
            rw [eq_div_iff hden', mul_comm]; exact heq_α
          rw [hj_α] at hS_α
          have hRpos := (exteriorResistance_pos hH β.ell_pos hxpos).le
          have hsqR : (Real.sqrt (exteriorResistance β.ell x) : ℂ) *
              (Real.sqrt (exteriorResistance β.ell x) : ℂ) = (exteriorResistance β.ell x : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hRpos]
          have hmul := congr_arg (fun z : ℂ => polSign β.pol * z) hS_α
          rw [← mul_assoc, polSign_mul_self, one_mul] at hmul
          rw [hmul]
          have h1 : polSign β.pol *
              (star (hankelPhase β.ell x) * (Real.sqrt (exteriorResistance β.ell x) : ℂ) *
                (2 * (Real.sqrt (exteriorResistance β.ell x) : ℂ) *
                  star (hankelPhase β.ell x) * polSign β.pol /
                  ((Rr : ℂ) + exteriorImpedance β.ell (-Complex.I * (x : ℂ)))) -
                star (hankelPhase β.ell x) ^ 2 * polSign β.pol) =
              (polSign β.pol * polSign β.pol) * star (hankelPhase β.ell x) ^ 2 *
                (2 * ((Real.sqrt (exteriorResistance β.ell x) : ℂ) *
                  (Real.sqrt (exteriorResistance β.ell x) : ℂ)) /
                  ((Rr : ℂ) + exteriorImpedance β.ell (-Complex.I * (x : ℂ))) - 1) := by
            ring
          rw [h1, polSign_mul_self, one_mul, hsqR]
        · simp only [hαβ, ↓reduceIte, mul_zero] at heq_α hS_α ⊢
          have hj_α : @inner ℂ VSHSpace _ (basisVec α) j = 0 :=
            (mul_eq_zero.mp heq_α).resolve_left hden_ne
          rw [hj_α, mul_zero, sub_zero] at hS_α
          have hmul := congr_arg (fun z : ℂ => polSign α.pol * z) hS_α
          rw [← mul_assoc, polSign_mul_self, one_mul, mul_zero] at hmul
          exact hmul
      by_cases hαβ : α = β
      · subst hαβ
        have htgt : @inner ℂ VSHSpace _ (basisVec α)
            ((if hx : 0 < x then
              diagOp (fun γ => (star (hankelPhase γ.ell x)) ^ 2 *
                (2 * (exteriorResistance γ.ell x : ℂ) /
                  ((R0 : ℂ) + exteriorImpedance γ.ell (-Complex.I * (x : ℂ))) - 1))
                1 zero_le_one (hscat_diag_norm x hx)
            else 0) (basisVec α)) =
            (star (hankelPhase α.ell x)) ^ 2 *
              (2 * (exteriorResistance α.ell x : ℂ) /
                ((R0 : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ))) - 1) := by
          split_ifs
          rw [inner_basisVec_diagOp, inner_basisVec_left, basisVec_apply]
          simp
        rw [htgt]
        have hRr_tend : Tendsto (fun r : ℝ => (1 - r * q) / (1 + r * q)) (𝓝[<] (1 : ℝ)) (𝓝 R0) := by
          have h1pq : 1 + 1 * q ≠ 0 := by
            have h1 : 1 + 1 * q = 2 / (1 + R0) := by
              dsimp only [q]; field_simp [show 1 + R0 ≠ 0 by linarith]; ring
            rw [h1]; positivity
          have hval : (1 - 1 * q) / (1 + 1 * q) = R0 := by
            dsimp only [q]; field_simp [show 1 + R0 ≠ 0 by linarith]; ring
          rw [← hval]
          exact ((tendsto_const_nhds.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const q)).div
            (tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const q)) h1pq)
        have hden_ne : (R0 : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ)) ≠ 0 := by
          intro h0
          have hzre := hH.exterior_imag_axis_re α.ell α.ell_pos x hxpos
          have hRpos := exteriorResistance_pos hH α.ell_pos hxpos
          have hre := congr_arg Complex.re h0
          rw [Complex.add_re, Complex.ofReal_re, hzre, Complex.zero_re] at hre
          linarith
        have hlim : Tendsto (fun r : ℝ =>
            (star (hankelPhase α.ell x)) ^ 2 *
              (2 * (exteriorResistance α.ell x : ℂ) /
                ((((1 - r * q) / (1 + r * q) : ℝ) : ℂ) +
                  exteriorImpedance α.ell (-Complex.I * (x : ℂ))) - 1))
            (𝓝[<] (1 : ℝ))
            (𝓝 ((star (hankelPhase α.ell x)) ^ 2 *
              (2 * (exteriorResistance α.ell x : ℂ) /
                ((R0 : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ))) - 1))) :=
          tendsto_const_nhds.mul
            ((tendsto_const_nhds.div
              ((Complex.continuous_ofReal.continuousAt.tendsto.comp hRr_tend).add tendsto_const_nhds)
              hden_ne).sub tendsto_const_nhds)
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
        simp [hSreg_eq r hr0 hr1]
      · have htgt : @inner ℂ VSHSpace _ (basisVec α)
            ((if hx : 0 < x then
              diagOp (fun γ => (star (hankelPhase γ.ell x)) ^ 2 *
                (2 * (exteriorResistance γ.ell x : ℂ) /
                  ((R0 : ℂ) + exteriorImpedance γ.ell (-Complex.I * (x : ℂ))) - 1))
                1 zero_le_one (hscat_diag_norm x hx)
            else 0) (basisVec β)) = 0 := by
          split_ifs
          rw [inner_basisVec_diagOp, inner_basisVec_left, basisVec_apply]
          simp [hαβ]
        rw [htgt]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
        simp [hSreg_eq r hr0 hr1, hαβ] }

/-- Emissivity and absorptivity of `resistiveShellBody R0 hR0` both equal `eRes R0 x`. -/
lemma resistiveShellBody_emissivity_absorptivity (R0 : ℝ) (hR0 : 0 < R0)
    (α : MultipoleChannel) {x : ℝ} (hx : 0 < x) :
    let eRes : ℝ := 4 * R0 * exteriorResistance α.ell x /
      ‖(R0 : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ))‖ ^ 2
    channelEmissivity ((resistiveShellBody R0 hR0).scatOp x) α = eRes ∧
    channelAbsorptivity ((resistiveShellBody R0 hR0).scatOp x) α = eRes := by
  have hH := thm1HankelInputs
  set d : MultipoleChannel → ℂ := fun γ => (star (hankelPhase γ.ell x)) ^ 2 *
    (2 * (exteriorResistance γ.ell x : ℂ) /
      ((R0 : ℂ) + exteriorImpedance γ.ell (-Complex.I * (x : ℂ))) - 1)
  have hmat : ∀ γ δ : MultipoleChannel,
      @inner ℂ VSHSpace _ (basisVec γ) ((resistiveShellBody R0 hR0).scatOp x (basisVec δ)) =
        if γ = δ then d γ else 0 := by
    intro γ δ
    dsimp only [resistiveShellBody]
    split_ifs with h1
    · subst h1; rw [inner_basisVec_diagOp, inner_basisVec_left, basisVec_apply]; simp [d]
    · rw [inner_basisVec_diagOp, inner_basisVec_left, basisVec_apply]; simp [h1]
  have hnorm_sq : 1 - ‖d α‖ ^ 2 =
      4 * R0 * exteriorResistance α.ell x /
        ‖(R0 : ℂ) + exteriorImpedance α.ell (-Complex.I * (x : ℂ))‖ ^ 2 := by
    dsimp only [d]
    rw [norm_mul, norm_pow, norm_star, norm_hankelPhase hH α.ell_pos hx, one_pow, one_mul]
    set z : ℂ := exteriorImpedance α.ell (-Complex.I * (x : ℂ))
    have hzre : z.re = exteriorResistance α.ell x := hH.exterior_imag_axis_re α.ell α.ell_pos x hx
    have hRpos : 0 < exteriorResistance α.ell x := exteriorResistance_pos hH α.ell_pos hx
    have hden_ne : (R0 : ℂ) + z ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp [hzre] at this; linarith
    have hsub : 2 * (exteriorResistance α.ell x : ℂ) / ((R0 : ℂ) + z) - 1 =
        (2 * (exteriorResistance α.ell x : ℂ) - ((R0 : ℂ) + z)) / ((R0 : ℂ) + z) := by
      field_simp [hden_ne]
    rw [hsub, norm_div, div_pow]
    have hD_ne : ‖(R0 : ℂ) + z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_ne)
    rw [one_sub_div hD_ne]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, hzre,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_mul, mul_zero, add_zero, sub_zero, zero_add]
    ring
  constructor
  · unfold channelEmissivity
    have hts : (∑' β : MultipoleChannel,
        ‖@inner ℂ VSHSpace _ (basisVec α) ((resistiveShellBody R0 hR0).scatOp x (basisVec β))‖ ^ 2) =
        ‖d α‖ ^ 2 := by
      have hfn : (fun β : MultipoleChannel =>
          ‖@inner ℂ VSHSpace _ (basisVec α) ((resistiveShellBody R0 hR0).scatOp x (basisVec β))‖ ^ 2) =
          fun β => if β = α then ‖d α‖ ^ 2 else 0 := by
        ext β
        rw [hmat α β]
        by_cases h : β = α
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hfn, tsum_ite_eq]
    rw [hts, hnorm_sq]
  · unfold channelAbsorptivity
    have hts : (∑' β : MultipoleChannel,
        ‖@inner ℂ VSHSpace _ (basisVec β) ((resistiveShellBody R0 hR0).scatOp x (basisVec α))‖ ^ 2) =
        ‖d α‖ ^ 2 := by
      have hfn : (fun β : MultipoleChannel =>
          ‖@inner ℂ VSHSpace _ (basisVec β) ((resistiveShellBody R0 hR0).scatOp x (basisVec α))‖ ^ 2) =
          fun β => if β = α then ‖d α‖ ^ 2 else 0 := by
        ext β
        rw [hmat β α]
        by_cases h : β = α
        · subst h; simp
        · simp [h]
      rw [hfn, tsum_ite_eq]
    rw [hts, hnorm_sq]

end ExactSharpness

/-! ### 9. Enlarged-Sphere `B_{R+ε}` Fatou Passage & Double-Fatou Bridge for Theorem 2 -/

section EnlargedSphereAndBridge

/-- Enlarged-sphere `B_{R+ε}` Fatou passage (`ε ↓ 0`) for any positive budget `B > 0`. -/
theorem enlarged_sphere_fatou_budget (R : ℝ) (hR : 0 < R) (e : ℝ → ℝ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (B : ℝ) (hB : 0 < B)
    (he_meas : Measurable e)
    (he_bounds : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ e x ∧ e x ≤ 1)
    (hε : ∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun x : ℝ => hankelSq ℓ ((1 + ε / R) * x) *
        (1 - Real.sqrt (1 - e x)) * (1 + ε / R)) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), hankelSq ℓ ((1 + ε / R) * x) *
        (1 - Real.sqrt (1 - e x)) * (1 + ε / R)) ≤ B) :
    IsFeasibleSpectrum ℓ B e := by
  have hH := thm1HankelInputs
  set εSeq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < εSeq n := fun n => by positivity
  have hscale_tend : Tendsto (fun n : ℕ => 1 + εSeq n / R) atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ => εSeq n / R) atTop (𝓝 (0 : ℝ)) := by
      simpa [εSeq, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const R
    simpa using tendsto_const_nhds.add h0
  set F : ℕ → ℝ → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (hankelSq ℓ ((1 + εSeq n / R) * x) *
      (1 - Real.sqrt (1 - e x)) * (1 + εSeq n / R))
  have hF_meas : ∀ n, AEMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) := fun n =>
    (hε (εSeq n) (hε_pos n)).1.aemeasurable.ennreal_ofReal
  have hae_lim : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) =
        Filter.liminf (fun n => F n x) atTop := by
    filter_upwards [he_bounds, ae_restrict_mem measurableSet_Ioi] with x _ hx
    have hxpos : 0 < x := hx
    have harg_tend : Tendsto (fun n : ℕ => (1 + εSeq n / R) * x) atTop (𝓝[Ioi (0 : ℝ)] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using hscale_tend.mul_const x, Filter.Eventually.of_forall fun n => ?_⟩
      show 0 < (1 + εSeq n / R) * x
      have := hε_pos n
      positivity
    have hhk_tend : Tendsto (fun n : ℕ => hankelSq ℓ ((1 + εSeq n / R) * x)) atTop
        (𝓝 (hankelSq ℓ x)) :=
      ((hankelSq_continuousOn ℓ x hxpos).tendsto).comp harg_tend
    have hprod_tend : Tendsto (fun n : ℕ =>
        hankelSq ℓ ((1 + εSeq n / R) * x) * (1 - Real.sqrt (1 - e x)) * (1 + εSeq n / R))
        atTop (𝓝 (hankelSq ℓ x * (1 - Real.sqrt (1 - e x)))) := by
      simpa using (hhk_tend.mul_const (1 - Real.sqrt (1 - e x))).mul hscale_tend
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprod_tend).liminf_eq.symm
  have hlint_le :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) ≤
        ENNReal.ofReal B := by
    rw [lintegral_congr_ae hae_lim]
    calc ∫⁻ x in Ioi (0 : ℝ), Filter.liminf (fun n => F n x) atTop
        ≤ Filter.liminf (fun n => ∫⁻ x in Ioi (0 : ℝ), F n x) atTop :=
          lintegral_liminf_le' hF_meas
      _ ≤ ENNReal.ofReal B := by
          refine Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently
            (Filter.Eventually.of_forall fun n => ?_))
          obtain ⟨hintn, hlen⟩ := hε (εSeq n) (hε_pos n)
          have hnn_n : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
              0 ≤ hankelSq ℓ ((1 + εSeq n / R) * x) *
                (1 - Real.sqrt (1 - e x)) * (1 + εSeq n / R) := by
            filter_upwards [he_bounds, ae_restrict_mem measurableSet_Ioi] with x ⟨he0, _⟩ hx
            have h1 : 0 < 1 + εSeq n / R := by have := hε_pos n; positivity
            have h2 : 0 < hankelSq ℓ ((1 + εSeq n / R) * x) :=
              hH.hankel_pos ℓ hℓ _ (mul_pos h1 hx)
            have h3 : Real.sqrt (1 - e x) ≤ 1 := by
              calc Real.sqrt (1 - e x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
                _ = 1 := Real.sqrt_one
            exact mul_nonneg (mul_nonneg h2.le (by linarith)) h1.le
          rw [← ofReal_integral_eq_lintegral_ofReal hintn hnn_n]
          exact ENNReal.ofReal_le_ofReal hlen
  have hae_nn : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) := by
    filter_upwards [he_bounds, ae_restrict_mem measurableSet_Ioi] with x ⟨he0, _⟩ hx
    have h3 : Real.sqrt (1 - e x) ≤ 1 := by
      calc Real.sqrt (1 - e x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    exact mul_nonneg (hH.hankel_pos ℓ hℓ x hx).le (by linarith)
  have hae_meas : AEMeasurable (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - e x)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((hankelSq_continuousOn ℓ).aemeasurable measurableSet_Ioi).mul
      (aemeasurable_const.sub ((aemeasurable_const.sub he_meas.aemeasurable).sqrt))
  have hint : IntegrableOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) (Ioi (0 : ℝ)) := by
    refine ⟨hae_meas.aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) < ⊤ :=
      lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    have hcongr : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖hankelSq ℓ x * (1 - Real.sqrt (1 - e x))‖ₑ =
          ENNReal.ofReal (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
      filter_upwards [hae_nn] with x hx
      rw [Real.eNorm_eq_ofReal hx]
    rw [HasFiniteIntegral, lintegral_congr_ae hcongr]
    exact hlt
  refine ⟨he_meas, he_bounds, hint, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hae_nn
  rw [← h1] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hB.le).mp hlint_le

/-- Enlarged-sphere `B_{R+ε}` Fatou passage (`ε ↓ 0`) for physical 3D bodies (general budget `π / ℓ`). -/
theorem enlarged_sphere_fatou (R : ℝ) (hR : 0 < R) (e : ℝ → ℝ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (he_meas : Measurable e)
    (he_bounds : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ e x ∧ e x ≤ 1)
    (hε : ∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun x : ℝ => hankelSq ℓ ((1 + ε / R) * x) *
        (1 - Real.sqrt (1 - e x)) * (1 + ε / R)) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), hankelSq ℓ ((1 + ε / R) * x) *
        (1 - Real.sqrt (1 - e x)) * (1 + ε / R)) ≤ Real.pi / (ℓ : ℝ)) :
    IsFeasibleSpectrum ℓ (Real.pi / (ℓ : ℝ)) e :=
  enlarged_sphere_fatou_budget R hR e ℓ hℓ (Real.pi / (ℓ : ℝ)) (by positivity) he_meas he_bounds hε

/-- Double-Fatou bridge (`r ↑ 1` at fixed `s > 0`, then `s ↓ 0`) exported for `Theorem2NonMag.lean`:
any real-axis limit bound `y_s = lim_{r ↑ 1} Re y_α^{(r)}(s) ≤ C * s` yields
`IsFeasibleSpectrum α.ell (π * C)` for both `e_α` and `a_α`. -/
theorem thm1_bridge_of_real_bound (hHN : HerglotzNevanlinnaInput)
    (body : PassiveBodyInput) (α : MultipoleChannel) (C : ℝ) (hC : 0 < C)
    (hlim : ∀ s : ℝ, 0 < s →
      ∃ y_s : ℝ, y_s ≤ C * s ∧
        ∀ (ur jr : ℝ → VSHSpace),
          (∀ r : ℝ, 0 < r → r < 1 →
            (∀ β : MultipoleChannel,
              @inner ℂ VSHSpace _ (basisVec β) (ur r) +
                exteriorImpedance β.ell (s : ℂ) * @inner ℂ VSHSpace _ (basisVec β) (jr r) =
                if β = α then (1 : ℂ) else 0) ∧
            jr r - ur r = (r : ℂ) • body.gammaL (s : ℂ) (jr r + ur r)) →
          Tendsto (fun r : ℝ => (@inner ℂ VSHSpace _ (basisVec α) (jr r)).re)
            (𝓝[<] (1 : ℝ)) (𝓝 y_s)) :
    IsFeasibleSpectrum α.ell (Real.pi * C) (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
    IsFeasibleSpectrum α.ell (Real.pi * C) (fun x : ℝ => channelAbsorptivity (body.scatOp x) α) := by
  have hH := thm1HankelInputs
  -- Step 1: Fatou r ↑ 1 at each fixed s > 0
  have hfixed_s : ∀ s : ℝ, 0 < s →
      ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal ((x ^ 2 / (s ^ 2 + x ^ 2)) * (hankelSq α.ell x * scatU body α x)) ≤
        ENNReal.ofReal (Real.pi / 2 * C) := by
    intro s hs
    have hsC : 0 < (s : ℂ).re := by simpa using hs
    obtain ⟨y_s, hy_le, hy_tend⟩ := hlim s hs
    set Zs : MultipoleChannel → ℂ := fun β => exteriorImpedance β.ell (s : ℂ)
    have hZs : ∀ β : MultipoleChannel, 0 ≤ (Zs β).re := fun β =>
      (exterior_re_pos hH β.ell_pos hsC).le
    have hy_reg_tend : Tendsto (fun r : ℝ => (regAdmittance hH body r α (s : ℂ)).re)
        (𝓝[<] (1 : ℝ)) (𝓝 y_s) := by
      have h := hy_tend
        (fun r => regUOp Zs hZs (body.gammaL (s : ℂ)) r (basisVec α))
        (fun r => regJOp Zs hZs (body.gammaL (s : ℂ)) r (basisVec α))
        (fun r hr0 hr1 => by
          obtain ⟨heq, href, _⟩ := reg_coupled_solve Zs hZs (body.gammaL (s : ℂ))
            (body.contraction (s : ℂ) hsC) hr0 hr1 (basisVec α)
          exact ⟨fun β => by simpa [Zs, inner_basisVec_left, basisVec_apply] using heq β, href⟩)
      refine h.congr fun r => ?_
      dsimp only [regAdmittance, Zs]; split_ifs; rfl
    set rSeq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hr0 : ∀ n, 0 < rSeq n := fun n => by
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      dsimp only [rSeq]; linarith
    have hr1 : ∀ n, rSeq n < 1 := fun n => by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      dsimp only [rSeq]; linarith
    have hr_tend : Tendsto rSeq atTop (𝓝[<] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall hr1⟩
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
          h.comp (tendsto_add_atTop_nat 1)
      simpa [rSeq] using tendsto_const_nhds.sub h0
    set F : ℕ → ℝ → ℝ≥0∞ := fun n x =>
      ENNReal.ofReal ((1 / (s ^ 2 + x ^ 2)) * (regAdmittanceBdry hH body (rSeq n) α x).re)
    have hF_meas : ∀ n, AEMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) := fun n =>
      (reg_herglotz_fixed_s_bound hH hHN body (hr0 n) (hr1 n) α hs).1.aemeasurable.ennreal_ofReal
    have hae_lim : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        ENNReal.ofReal ((x ^ 2 / (s ^ 2 + x ^ 2)) * (hankelSq α.ell x * scatU body α x)) =
          Filter.liminf (fun n => F n x) atTop := by
      filter_upwards [body.scat_from_reg, body.gammaL_bdry,
        ae_restrict_mem measurableSet_Ioi] with x hscat ⟨hcontr, _⟩ hx
      have hxpos : 0 < x := hx
      set Sreg : ℝ → VSHSpace →L[ℂ] VSHSpace := fun r => regScatOp hH body hxpos r
      have hlim_aa : Tendsto (fun r : ℝ => @inner ℂ VSHSpace _ (basisVec α) (Sreg r (basisVec α)))
          (𝓝[<] (1 : ℝ)) (𝓝 (@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α)))) :=
        (hscat Sreg fun r h0 h1 => (reg_scattering_op hH body hxpos hcontr h0 h1).1) α α
      have hu_lim : Tendsto
          (fun n : ℕ => (1 + (hankelPhase α.ell x ^ 2 *
            @inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))).re) / 2)
          atTop (𝓝 (scatU body α x)) := by
        unfold scatU
        refine (tendsto_const_nhds.add ?_).div_const 2
        exact Complex.continuous_re.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (hlim_aa.comp hr_tend))
      have hEq_n : ∀ n : ℕ,
          (1 / (s ^ 2 + x ^ 2)) * (regAdmittanceBdry hH body (rSeq n) α x).re =
            (x ^ 2 / (s ^ 2 + x ^ 2)) * (hankelSq α.ell x *
              ((1 + (hankelPhase α.ell x ^ 2 *
                @inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))).re) / 2)) := by
        intro n
        have hdiag := (reg_scattering_op hH body hxpos hcontr (hr0 n) (hr1 n)).2.2 α
        have hR : x ^ 2 * hankelSq α.ell x * exteriorResistance α.ell x = 1 := by
          unfold exteriorResistance
          have hne : x ^ 2 * hankelSq α.ell x ≠ 0 :=
            ne_of_gt (mul_pos (sq_pos_of_pos hxpos) (hH.hankel_pos α.ell α.ell_pos x hxpos))
          exact mul_inv_cancel₀ hne
        calc (1 / (s ^ 2 + x ^ 2)) * (regAdmittanceBdry hH body (rSeq n) α x).re
            = (1 / (s ^ 2 + x ^ 2)) *
                ((x ^ 2 * hankelSq α.ell x * exteriorResistance α.ell x) *
                  (regAdmittanceBdry hH body (rSeq n) α x).re) := by rw [hR, one_mul]
          _ = (x ^ 2 / (s ^ 2 + x ^ 2)) *
                (hankelSq α.ell x * (exteriorResistance α.ell x *
                  (regAdmittanceBdry hH body (rSeq n) α x).re)) := by ring
          _ = (x ^ 2 / (s ^ 2 + x ^ 2)) * (hankelSq α.ell x *
                ((1 + (hankelPhase α.ell x ^ 2 *
                  @inner ℂ VSHSpace _ (basisVec α) (Sreg (rSeq n) (basisVec α))).re) / 2)) := by
              rw [hdiag]
      have htend_real : Tendsto
          (fun n : ℕ => (1 / (s ^ 2 + x ^ 2)) * (regAdmittanceBdry hH body (rSeq n) α x).re)
          atTop (𝓝 ((x ^ 2 / (s ^ 2 + x ^ 2)) * (hankelSq α.ell x * scatU body α x))) := by
        simp_rw [hEq_n]
        exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hu_lim)
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real).liminf_eq.symm
    have hupper_tend : Tendsto
        (fun n : ℕ => ENNReal.ofReal (Real.pi / 2 * ((regAdmittance hH body (rSeq n) α (s : ℂ)).re / s)))
        atTop (𝓝 (ENNReal.ofReal (Real.pi / 2 * (y_s / s)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ((hy_reg_tend.comp hr_tend).div_const s))
    rw [lintegral_congr_ae hae_lim]
    calc ∫⁻ x in Ioi (0 : ℝ), Filter.liminf (fun n => F n x) atTop
        ≤ Filter.liminf (fun n => ∫⁻ x in Ioi (0 : ℝ), F n x) atTop :=
          lintegral_liminf_le' hF_meas
      _ ≤ Filter.liminf (fun n =>
            ENNReal.ofReal (Real.pi / 2 * ((regAdmittance hH body (rSeq n) α (s : ℂ)).re / s))) atTop := by
          refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => ?_)
          obtain ⟨hintn, hlen⟩ := reg_herglotz_fixed_s_bound hH hHN body (hr0 n) (hr1 n) α hs
          have hnn_n : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
              0 ≤ (1 / (s ^ 2 + x ^ 2)) * (regAdmittanceBdry hH body (rSeq n) α x).re := by
            filter_upwards [reg_admittance_bdry_limit hH body (hr0 n) (hr1 n) α] with x ⟨hnn, _⟩
            exact mul_nonneg (by positivity) hnn
          rw [← ofReal_integral_eq_lintegral_ofReal hintn hnn_n]
          exact ENNReal.ofReal_le_ofReal hlen
      _ = ENNReal.ofReal (Real.pi / 2 * (y_s / s)) := hupper_tend.liminf_eq
      _ ≤ ENNReal.ofReal (Real.pi / 2 * C) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact (div_le_iff₀ hs).mpr hy_le
  -- Step 2: Fatou s ↓ 0
  set sSeq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hs_pos : ∀ m, 0 < sSeq m := fun m => by positivity
  have hs_tend : Tendsto sSeq atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  set G : ℕ → ℝ → ℝ≥0∞ := fun m x =>
    ENNReal.ofReal ((x ^ 2 / ((sSeq m) ^ 2 + x ^ 2)) * (hankelSq α.ell x * scatU body α x))
  have hG_meas : ∀ m, AEMeasurable (G m) (volume.restrict (Ioi (0 : ℝ))) := fun m =>
    (((continuous_pow 2).div (continuous_const.add (continuous_pow 2))
      (fun x => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hs_pos m)) (sq_nonneg x)))).measurable.aemeasurable.mul
      (((hankelSq_continuousOn α.ell).aemeasurable measurableSet_Ioi).mul
        (aemeasurable_scatU hH body α))).ennreal_ofReal
  have hae_lim_s : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (hankelSq α.ell x * scatU body α x) = Filter.liminf (fun m => G m x) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    have hrat : Tendsto (fun m : ℕ => x ^ 2 / ((sSeq m) ^ 2 + x ^ 2)) atTop (𝓝 (1 : ℝ)) := by
      have hden : Tendsto (fun m : ℕ => (sSeq m) ^ 2 + x ^ 2) atTop (𝓝 (0 ^ 2 + x ^ 2)) :=
        (hs_tend.pow 2).add tendsto_const_nhds
      have hdiv : Tendsto (fun m : ℕ => x ^ 2 / ((sSeq m) ^ 2 + x ^ 2)) atTop
          (𝓝 (x ^ 2 / (0 ^ 2 + x ^ 2))) :=
        tendsto_const_nhds.div hden (by positivity : (0 : ℝ) ^ 2 + x ^ 2 ≠ 0)
      simpa [div_self (ne_of_gt hx2)] using hdiv
    have hprod : Tendsto (fun m : ℕ => (x ^ 2 / ((sSeq m) ^ 2 + x ^ 2)) * (hankelSq α.ell x * scatU body α x))
        atTop (𝓝 (hankelSq α.ell x * scatU body α x)) := by
      simpa using hrat.mul_const (hankelSq α.ell x * scatU body α x)
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprod).liminf_eq.symm
  have hlint_u : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (hankelSq α.ell x * scatU body α x) ≤
      ENNReal.ofReal (Real.pi / 2 * C) := by
    rw [lintegral_congr_ae hae_lim_s]
    calc ∫⁻ x in Ioi (0 : ℝ), Filter.liminf (fun m => G m x) atTop
        ≤ Filter.liminf (fun m => ∫⁻ x in Ioi (0 : ℝ), G m x) atTop :=
          lintegral_liminf_le' hG_meas
      _ ≤ ENNReal.ofReal (Real.pi / 2 * C) :=
          Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently
            (Filter.Eventually.of_forall fun m => hfixed_s (sSeq m) (hs_pos m)))
  -- Deduce IntegrableOn and integral bound for hankelSq * scatU
  have hu_nn : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ hankelSq α.ell x * scatU body α x := by
    filter_upwards [scatOp_contraction_ae hH body, ae_restrict_mem measurableSet_Ioi] with x hcontr hx
    have hle : |(hankelPhase α.ell x ^ 2 *
        @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))).re| ≤ 1 := by
      calc _ ≤ ‖hankelPhase α.ell x ^ 2 *
            @inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))‖ :=
            Complex.abs_re_le_norm _
        _ = ‖@inner ℂ VSHSpace _ (basisVec α) (body.scatOp x (basisVec α))‖ := by
            rw [norm_mul, norm_pow, norm_hankelPhase hH α.ell_pos hx, one_pow, one_mul]
        _ ≤ ‖basisVec α‖ * ‖body.scatOp x (basisVec α)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖body.scatOp x‖ * 1) := by
            have h1 := ContinuousLinearMap.le_opNorm (body.scatOp x) (basisVec α)
            rw [norm_basisVec] at h1 ⊢
            exact mul_le_mul_of_nonneg_left h1 zero_le_one
        _ ≤ 1 * (1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcontr zero_le_one) zero_le_one
        _ = 1 := by ring
    have hunn : 0 ≤ scatU body α x := by unfold scatU; linarith [(abs_le.mp hle).1]
    exact mul_nonneg (hH.hankel_pos α.ell α.ell_pos x hx).le hunn
  have hu_int : IntegrableOn (fun x : ℝ => hankelSq α.ell x * scatU body α x) (Ioi (0 : ℝ)) := by
    refine ⟨(((hankelSq_continuousOn α.ell).aemeasurable measurableSet_Ioi).mul
      (aemeasurable_scatU hH body α)).aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (hankelSq α.ell x * scatU body α x) < ⊤ :=
      lt_of_le_of_lt hlint_u ENNReal.ofReal_lt_top
    have hcongr : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖hankelSq α.ell x * scatU body α x‖ₑ = ENNReal.ofReal (hankelSq α.ell x * scatU body α x) := by
      filter_upwards [hu_nn] with x hx; rw [Real.eNorm_eq_ofReal hx]
    rw [HasFiniteIntegral, lintegral_congr_ae hcongr]
    exact hlt
  have hu_le : (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * scatU body α x) ≤ Real.pi / 2 * C := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hu_int hu_nn
    rw [← h1] at hlint_u
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_u
  obtain ⟨he_int, he_le, ha_int, ha_le⟩ :=
    nonlinear_sum_rules_of_u_bound hH body α (Real.pi / 2 * C) hu_int hu_le
  have h2 : 2 * (Real.pi / 2 * C) = Real.pi * C := by ring
  rw [h2] at he_le ha_le
  have he_bounds : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ channelEmissivity (body.scatOp x) α ∧ channelEmissivity (body.scatOp x) α ≤ 1 := by
    filter_upwards [scatOp_contraction_ae hH body] with x hcontr
    exact (emissivity_absorptivity_bounds_of_contraction hcontr α).2.2.1
  have ha_bounds : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ channelAbsorptivity (body.scatOp x) α ∧ channelAbsorptivity (body.scatOp x) α ≤ 1 := by
    filter_upwards [scatOp_contraction_ae hH body] with x hcontr
    exact (emissivity_absorptivity_bounds_of_contraction hcontr α).2.2.2
  exact ⟨⟨measurable_channelEmissivity body α, he_bounds, he_int, he_le⟩,
         ⟨measurable_channelAbsorptivity body α, ha_bounds, ha_int, ha_le⟩⟩

end EnlargedSphereAndBridge

/-! ### 9b. Physical Scattering-Limit Passage from Elliptic Regularity (`r ↑ 1` & `B_{R+ε}`) -/

section PhysicalBodyReduction

/-- **Matrix-element `r ↑ 1` scattering-limit passage from boundary elliptic regularity:**
for any passive contraction data `d` with unregularized boundary fields `HasEllipticRegBdry d`,
proves convergence of the `r ↑ 1` scattering matrix elements `⟨e_α, S^{(r)} e_β⟩ → ⟨e_α, S e_β⟩`
directly (constructing a `PassiveBodyInput` with NO `scat_from_reg` assumption). -/
noncomputable def passiveBodyOfEllipticReg (d : PassiveContractionData)
    (hEll : HasEllipticRegBdry d) : PassiveBodyInput :=
  let hH := thm1HankelInputs
  { toPassiveContractionData := d
    scat_from_reg := by
      filter_upwards [d.gammaL_bdry, hEll, ae_restrict_mem measurableSet_Ioi]
        with x ⟨hcontr, _⟩ hEll_x hx
      have hxpos : 0 < x := hx
      intro Sreg hSreg α β
      obtain ⟨u, j, hext, hload, hscat⟩ := hEll_x β
      have hdiff_bound : ∀ r : ℝ, 0 < r → r < 1 →
          ‖@inner ℂ VSHSpace _ (basisVec α) (Sreg r (basisVec β)) -
            @inner ℂ VSHSpace _ (basisVec α) (d.scatOp x (basisVec β))‖ ≤
            Real.sqrt (((1 - r) / 2) * ‖j + u‖ ^ 2) := by
        intro r hr0 hr1
        obtain ⟨ur, jr, hext_r, hload_r, hscat_r⟩ := hSreg r hr0 hr1 (basisVec β)
        set Δj : VSHSpace := j - jr
        set Δu : VSHSpace := u - ur
        have hΔu_coord : ∀ γ : MultipoleChannel,
            Δu γ = -exteriorImpedance γ.ell (-Complex.I * (x : ℂ)) * Δj γ := by
          intro γ
          have h1 := hext γ
          have h2 := hext_r γ
          rw [inner_basisVec_left, inner_basisVec_left] at h1 h2
          have hdu : Δu γ = u γ - ur γ := rfl
          have hdj : Δj γ = j γ - jr γ := rfl
          rw [hdu, hdj]
          linear_combination h1 - h2
        have hsum_inner : HasSum (fun γ : MultipoleChannel =>
            exteriorResistance γ.ell x * ‖Δj γ‖ ^ 2) (-(@inner ℂ VSHSpace _ Δu Δj).re) := by
          have h0 := (Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) Δu Δj)).neg
          refine h0.congr_fun fun γ => ?_
          rw [hΔu_coord γ]
          set Z : ℂ := exteriorImpedance γ.ell (-Complex.I * (x : ℂ))
          have hZre : Z.re = exteriorResistance γ.ell x :=
            hH.exterior_imag_axis_re γ.ell γ.ell_pos x hxpos
          simp only [Complex.reCLM_apply, RCLike.inner_apply, map_mul, map_neg]
          have hrew : Δj γ * (-(starRingEnd ℂ Z) * starRingEnd ℂ (Δj γ)) =
              -(starRingEnd ℂ Z * (Δj γ * starRingEnd ℂ (Δj γ))) := by ring
          rw [hrew, Complex.neg_re, neg_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.mul_re, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, hZre]
        have hterm_nn : ∀ γ : MultipoleChannel, 0 ≤ exteriorResistance γ.ell x * ‖Δj γ‖ ^ 2 :=
          fun γ => mul_nonneg (exteriorResistance_pos hH γ.ell_pos hxpos).le (sq_nonneg _)
        have hinner_nn : 0 ≤ -(@inner ℂ VSHSpace _ Δu Δj).re := hsum_inner.nonneg hterm_nn
        have hsingle_le : exteriorResistance α.ell x * ‖Δj α‖ ^ 2 ≤
            -(@inner ℂ VSHSpace _ Δu Δj).re := by
          rw [← hsum_inner.tsum_eq]
          exact hsum_inner.summable.le_tsum α fun γ _ => hterm_nn γ
        have hdiff_eq : Δj - Δu =
            (r : ℂ) • d.gammaLb x (Δj + Δu) +
            ((1 - r : ℝ) : ℂ) • d.gammaLb x (j + u) := by
          have h1 : Δj - Δu = (j - u) - (jr - ur) := by simp only [Δj, Δu]; abel
          have h2 : Δj + Δu = (j + u) - (jr + ur) := by simp only [Δj, Δu]; abel
          rw [h1, hload, hload_r, h2, map_sub, smul_sub, Complex.ofReal_sub, Complex.ofReal_one,
            sub_smul, one_smul]
          abel
        have hnorm_le : ‖Δj - Δu‖ ≤ r * ‖Δj + Δu‖ + (1 - r) * ‖j + u‖ := by
          rw [hdiff_eq]
          calc ‖(r : ℂ) • d.gammaLb x (Δj + Δu) +
                  ((1 - r : ℝ) : ℂ) • d.gammaLb x (j + u)‖
              ≤ ‖(r : ℂ) • d.gammaLb x (Δj + Δu)‖ +
                  ‖((1 - r : ℝ) : ℂ) • d.gammaLb x (j + u)‖ := norm_add_le _ _
            _ = r * ‖d.gammaLb x (Δj + Δu)‖ + (1 - r) * ‖d.gammaLb x (j + u)‖ := by
                rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (by linarith)]
            _ ≤ r * (‖d.gammaLb x‖ * ‖Δj + Δu‖) + (1 - r) * (‖d.gammaLb x‖ * ‖j + u‖) := by
                gcongr
                · exact (d.gammaLb x).le_opNorm _
                · exact (d.gammaLb x).le_opNorm _
            _ ≤ r * ‖Δj + Δu‖ + (1 - r) * ‖j + u‖ := by
                have hA : ‖d.gammaLb x‖ * ‖Δj + Δu‖ ≤ ‖Δj + Δu‖ := by
                  nlinarith [norm_nonneg (Δj + Δu)]
                have hB : ‖d.gammaLb x‖ * ‖j + u‖ ≤ ‖j + u‖ := by
                  nlinarith [norm_nonneg (j + u)]
                nlinarith
        have hsq_le : ‖Δj - Δu‖ ^ 2 ≤ r * ‖Δj + Δu‖ ^ 2 + (1 - r) * ‖j + u‖ ^ 2 := by
          have h1 : ‖Δj - Δu‖ ^ 2 ≤ (r * ‖Δj + Δu‖ + (1 - r) * ‖j + u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          have hconv : (r * ‖Δj + Δu‖ + (1 - r) * ‖j + u‖) ^ 2 ≤
              r * ‖Δj + Δu‖ ^ 2 + (1 - r) * ‖j + u‖ ^ 2 := by
            have hnn : 0 ≤ r * (1 - r) * (‖Δj + Δu‖ - ‖j + u‖) ^ 2 :=
              mul_nonneg (mul_nonneg hr0.le (by linarith)) (sq_nonneg _)
            linarith
          linarith
        have hsub_sq : ‖Δj - Δu‖ ^ 2 =
            ‖Δj‖ ^ 2 - 2 * (@inner ℂ VSHSpace _ Δu Δj).re + ‖Δu‖ ^ 2 := by
          rw [norm_sub_sq (𝕜 := ℂ) Δj Δu]
          have hsym : (@inner ℂ VSHSpace _ Δj Δu).re = (@inner ℂ VSHSpace _ Δu Δj).re := by
            rw [← inner_conj_symm, Complex.conj_re]
          simp only [RCLike.re_to_complex, hsym]
        have hadd_sq : ‖Δj + Δu‖ ^ 2 =
            ‖Δj‖ ^ 2 + 2 * (@inner ℂ VSHSpace _ Δu Δj).re + ‖Δu‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ) Δj Δu]
          have hsym : (@inner ℂ VSHSpace _ Δj Δu).re = (@inner ℂ VSHSpace _ Δu Δj).re := by
            rw [← inner_conj_symm, Complex.conj_re]
          simp only [RCLike.re_to_complex, hsym]
        rw [hsub_sq, hadd_sq] at hsq_le
        have hre_bound : -(@inner ℂ VSHSpace _ Δu Δj).re ≤ ((1 - r) / 2) * ‖j + u‖ ^ 2 := by
          nlinarith [sq_nonneg ‖Δj‖, sq_nonneg ‖Δu‖]
        have hRα_bound : exteriorResistance α.ell x * ‖Δj α‖ ^ 2 ≤ ((1 - r) / 2) * ‖j + u‖ ^ 2 :=
          le_trans hsingle_le hre_bound
        have hSdiff : polSign α.pol *
            (@inner ℂ VSHSpace _ (basisVec α) (d.scatOp x (basisVec β)) -
              @inner ℂ VSHSpace _ (basisVec α) (Sreg r (basisVec β))) =
            star (hankelPhase α.ell x) * (Real.sqrt (exteriorResistance α.ell x) : ℂ) * Δj α := by
          have hs1 := hscat α
          have hs2 := hscat_r α
          simp only [inner_basisVec_left] at hs1 hs2 ⊢
          have hdj : Δj α = j α - jr α := rfl
          rw [hdj]
          linear_combination hs1 - hs2
        have hpol_norm : ‖polSign α.pol‖ = 1 := by
          cases α.pol <;> simp [polSign]
        have hphase_norm : ‖star (hankelPhase α.ell x)‖ = 1 := by
          rw [norm_star, norm_hankelPhase hH α.ell_pos hxpos]
        have hRα_nn : 0 ≤ exteriorResistance α.ell x :=
          (exteriorResistance_pos hH α.ell_pos hxpos).le
        have hnorm_eq : ‖@inner ℂ VSHSpace _ (basisVec α) (Sreg r (basisVec β)) -
            @inner ℂ VSHSpace _ (basisVec α) (d.scatOp x (basisVec β))‖ =
            Real.sqrt (exteriorResistance α.ell x * ‖Δj α‖ ^ 2) := by
          rw [norm_sub_rev]
          have h1 := congr_arg norm hSdiff
          simp only [norm_mul, hpol_norm, one_mul, hphase_norm, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
          rw [h1, Real.sqrt_mul hRα_nn, Real.sqrt_sq (norm_nonneg _)]
        rw [hnorm_eq]
        exact Real.sqrt_le_sqrt hRα_bound
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlim : Tendsto (fun r : ℝ => Real.sqrt (((1 - r) / 2) * ‖j + u‖ ^ 2))
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hcont : Continuous (fun r : ℝ => Real.sqrt (((1 - r) / 2) * ‖j + u‖ ^ 2)) :=
          Real.continuous_sqrt.comp
            (((continuous_const.sub continuous_id).div_const 2).mul continuous_const)
        have h := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
        simpa using h
      filter_upwards [hlim.eventually (gt_mem_nhds hε),
        Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr_lt ⟨hr0, hr1⟩
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hdiff_bound r hr0 hr1) hr_lt }

private lemma ae_comp_mul_left_Ioi_t1 {a : ℝ} (ha : 0 < a) {P : ℝ → Prop}
    (hP : ∀ᵐ y : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), P y) :
    ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), P (a * x) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at hP ⊢
  rw [ae_iff] at hP ⊢
  have hsub : {x : ℝ | ¬ (x ∈ Ioi (0 : ℝ) → P (a * x))} =
      (fun x : ℝ => a * x) ⁻¹' {y : ℝ | ¬ (y ∈ Ioi (0 : ℝ) → P y)} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi, not_imp]
    constructor
    · rintro ⟨hx, hnp⟩; exact ⟨mul_pos ha hx, hnp⟩
    · rintro ⟨hax, hnp⟩; exact ⟨(mul_pos_iff_of_pos_left ha).mp hax, hnp⟩
  rw [hsub, Real.volume_preimage_mul_left ha.ne', hP, mul_zero]

private lemma setLIntegral_Ioi_comp_mul_left_t1 {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ y in Ioi (0 : ℝ), f y) =
      ENNReal.ofReal a * ∫⁻ x in Ioi (0 : ℝ), f (a * x) := by
  have hind : (fun x : ℝ => (Ioi (0 : ℝ)).indicator f (a * x)) =
      (Ioi (0 : ℝ)).indicator (fun x : ℝ => f (a * x)) := by
    ext x
    by_cases hx : 0 < x
    · have hax : 0 < a * x := mul_pos ha hx
      simp [Set.indicator_of_mem, mem_Ioi, hx, hax]
    · have hax : ¬ (0 < a * x) := fun h => hx ((mul_pos_iff_of_pos_left ha).mp h)
      simp [Set.indicator_of_notMem, mem_Ioi, hx, hax]
  have hmap : Measure.map (fun x : ℝ => a * x) volume = ENNReal.ofReal a⁻¹ • volume := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul a) hs, smul_apply, smul_eq_mul,
      Real.volume_preimage_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha)]
  have hlint := lintegral_map (μ := volume) (f := (Ioi (0 : ℝ)).indicator f)
    (hf.indicator measurableSet_Ioi) (measurable_const_mul a)
  rw [hmap, lintegral_smul_measure] at hlint
  simp only [hind, lintegral_indicator measurableSet_Ioi, smul_eq_mul] at hlint
  calc (∫⁻ y in Ioi (0 : ℝ), f y)
      = ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * ∫⁻ y in Ioi (0 : ℝ), f y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal a * ∫⁻ x in Ioi (0 : ℝ), f (a * x) := by
        rw [← hlint]

/-- Enlarged-sphere `B_{R+ε}` change-of-variables + Fatou passage (`ε ↓ 0`) for arbitrary budget `B > 0`. -/
theorem enlarged_sphere_scale_pass (R : ℝ) (hR : 0 < R) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (B : ℝ) (hB : 0 < B) (f : ℝ → ℝ)
    (hf_meas : Measurable f)
    (hf_bds : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x ∧ f x ≤ 1)
    (hfeps : ∀ ε : ℝ, 0 < ε →
      IsFeasibleSpectrum ℓ B (fun y => f (y / (1 + ε / R)))) :
    IsFeasibleSpectrum ℓ B f := by
  have hH := thm1HankelInputs
  refine enlarged_sphere_fatou_budget R hR f ℓ hℓ B hB hf_meas hf_bds fun ε hε => ?_
  set c : ℝ := 1 + ε / R
  have hc : 0 < c := by positivity
  obtain ⟨_, _, hint_y, hle_y⟩ := hfeps ε hε
  have hnn_y : ∀ᵐ y : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ hankelSq ℓ y * (1 - Real.sqrt (1 - f (y / c))) := by
    filter_upwards [(hfeps ε hε).2.1, ae_restrict_mem measurableSet_Ioi] with y ⟨h0, h1⟩ hy
    have hsq : Real.sqrt (1 - f (y / c)) ≤ 1 := by
      calc Real.sqrt (1 - f (y / c)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    exact mul_nonneg (hH.hankel_pos ℓ hℓ y hy).le (by linarith)
  have hnn_x : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c := by
    filter_upwards [hf_bds, ae_restrict_mem measurableSet_Ioi] with x ⟨h0, h1⟩ hx
    have hsq : Real.sqrt (1 - f x) ≤ 1 := by
      calc Real.sqrt (1 - f x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    exact mul_nonneg (mul_nonneg (hH.hankel_pos ℓ hℓ (c * x) (mul_pos hc hx)).le (by linarith)) hc.le
  have hmeas_g : Measurable (fun y : ℝ =>
      ENNReal.ofReal (hankelSq ℓ y * (1 - Real.sqrt (1 - f (y / c))))) := by
    have hhk_m : Measurable (hankelSq ℓ) := by
      unfold hankelSq sphericalHankel1 reverseBesselPoly
      fun_prop
    exact (hhk_m.mul (measurable_const.sub
      (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub (hf_meas.comp (measurable_id.div_const c)))))).ennreal_ofReal
  have hlint_eq : (∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c)) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (hankelSq ℓ y * (1 - Real.sqrt (1 - f (y / c)))) := by
    rw [setLIntegral_Ioi_comp_mul_left_t1 hc hmeas_g, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    have hdiv : c * x / c = x := mul_div_cancel_left₀ x hc.ne'
    rw [hdiv, ← ENNReal.ofReal_mul hc.le]
    congr 1; ring
  have hlint_le : (∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c)) ≤
      ENNReal.ofReal B := by
    rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_y hnn_y]
    exact ENNReal.ofReal_le_ofReal hle_y
  have hint_x : IntegrableOn (fun x : ℝ => hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c)
      (Ioi (0 : ℝ)) := by
    have haesm : AEStronglyMeasurable
        (fun x : ℝ => hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c)
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hhk_c : ContinuousOn (fun x : ℝ => hankelSq ℓ (c * x)) (Ioi (0 : ℝ)) :=
        (continuousOn_hankelSq ℓ).comp (continuous_const.mul continuous_id).continuousOn
          fun x hx => mul_pos hc hx
      exact (((hhk_c.aemeasurable measurableSet_Ioi).mul
        (measurable_const.sub (Real.continuous_sqrt.measurable.comp
          (measurable_const.sub hf_meas))).aemeasurable).mul_const c).aestronglyMeasurable
    refine ⟨haesm, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c‖ₑ =
          ENNReal.ofReal (hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c) :=
      hnn_x.mono fun _ h => Real.eNorm_eq_ofReal h
    rw [lintegral_congr_ae hcongr]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_x, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB.le, ofReal_integral_eq_lintegral_ofReal hint_x hnn_x]
  exact hlint_le

end PhysicalBodyReduction

/-! ### 10. Main Headline Theorem 1 (`thm:general`, Version 3) -/

/-- **Proof of Theorem 1 (`thm:general`, Exact Nonlinear Multipole Causal Sum Rule, v3).**
Assumes ONLY `hHN : HerglotzNevanlinnaInput` and proves: (1) abstract passive boundary-port loads
(`PassiveBodyInput`); (2) physical 3D bodies in `B̄_R` (`PhysicalBodyInput`, proving the `r ↑ 1`
scattering limit from elliptic regularity and the `ε ↓ 0` Fatou passage directly, with NO
`scat_from_reg` assumed); (3) exact sharpness via the explicit `PassiveBodyInput` resistive shell. -/
theorem theorem_1_multipole_causal_sum_rule_proof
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
  have hH := thm1HankelInputs
  have hAbstract : ∀ body : PassiveBodyInput,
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
        (fun α x => channelAbsorptivity (body.scatOp x) α) := by
    intro body
    have hcontr := scatOp_contraction_ae hH body
    have hpart1 : ∀ α : MultipoleChannel,
        ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
          (0 ≤ channelEmissivity (body.scatOp x) α ∧ channelEmissivity (body.scatOp x) α ≤ 1) ∧
          (0 ≤ channelAbsorptivity (body.scatOp x) α ∧ channelAbsorptivity (body.scatOp x) α ≤ 1) := by
      intro α
      filter_upwards [hcontr] with x hx
      obtain ⟨_, _, he, ha⟩ := emissivity_absorptivity_bounds_of_contraction hx α
      exact ⟨he, ha⟩
    have hpart2 : ∀ α : MultipoleChannel,
        IsFeasibleSpectrum α.ell (budgetGen α.ell α.pol)
          (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
        IsFeasibleSpectrum α.ell (budgetGen α.ell α.pol)
          (fun x : ℝ => channelAbsorptivity (body.scatOp x) α) := by
      intro α
      obtain ⟨hu_int, hu_le⟩ := scatOp_u_bound_of_reg hH body α (Real.pi / (2 * (α.ell : ℝ)))
        (by positivity) (fun r hr0 hr1 => reg_herglotz_bound hH hHN body hr0 hr1 α)
      obtain ⟨he_int, he_le, ha_int, ha_le⟩ :=
        nonlinear_sum_rules_of_u_bound hH body α (Real.pi / (2 * (α.ell : ℝ))) hu_int hu_le
      have h2 : 2 * (Real.pi / (2 * (α.ell : ℝ))) = budgetGen α.ell α.pol := by
        unfold budgetGen; ring
      rw [h2] at he_le ha_le
      exact ⟨⟨measurable_channelEmissivity body α,
              (hpart1 α).mono fun _ h => h.1, he_int, he_le⟩,
             ⟨measurable_channelAbsorptivity body α,
              (hpart1 α).mono fun _ h => h.2, ha_int, ha_le⟩⟩
    have hpart3 : ∀ α : MultipoleChannel,
        IntegrableOn (fun x : ℝ => hankelSq α.ell x *
          channelEmissivity (body.scatOp x) α) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
          channelEmissivity (body.scatOp x) α) ≤ 2 * Real.pi / (α.ell : ℝ) ∧
        IntegrableOn (fun x : ℝ => hankelSq α.ell x *
          channelAbsorptivity (body.scatOp x) α) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
          channelAbsorptivity (body.scatOp x) α) ≤ 2 * Real.pi / (α.ell : ℝ) := by
      intro α
      obtain ⟨⟨_, _, he_nl_int, he_nl_le⟩, ⟨_, _, ha_nl_int, ha_nl_le⟩⟩ := hpart2 α
      unfold budgetGen at he_nl_le ha_nl_le
      have he_int : IntegrableOn (fun x : ℝ => hankelSq α.ell x * channelEmissivity (body.scatOp x) α)
          (Ioi (0 : ℝ)) := by
        refine (he_nl_int.const_mul 2).mono'
          (((continuousOn_hankelSq α.ell).aemeasurable measurableSet_Ioi).mul
            (measurable_channelEmissivity body α).aemeasurable).aestronglyMeasurable ?_
        filter_upwards [hpart1 α, ae_restrict_mem measurableSet_Ioi] with x ⟨⟨he0, he1⟩, _⟩ hx
        have hhk := (hH.hankel_pos α.ell α.ell_pos x hx).le
        have hlin := half_le_one_sub_sqrt he0 he1
        rw [Real.norm_of_nonneg (mul_nonneg hhk he0)]
        nlinarith
      have ha_int : IntegrableOn (fun x : ℝ => hankelSq α.ell x * channelAbsorptivity (body.scatOp x) α)
          (Ioi (0 : ℝ)) := by
        refine (ha_nl_int.const_mul 2).mono'
          (((continuousOn_hankelSq α.ell).aemeasurable measurableSet_Ioi).mul
            (measurable_channelAbsorptivity body α).aemeasurable).aestronglyMeasurable ?_
        filter_upwards [hpart1 α, ae_restrict_mem measurableSet_Ioi] with x ⟨_, ⟨ha0, ha1⟩⟩ hx
        have hhk := (hH.hankel_pos α.ell α.ell_pos x hx).le
        have hlin := half_le_one_sub_sqrt ha0 ha1
        rw [Real.norm_of_nonneg (mul_nonneg hhk ha0)]
        nlinarith
      have he_le : (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * channelEmissivity (body.scatOp x) α) ≤
          2 * Real.pi / (α.ell : ℝ) := by
        calc _ ≤ ∫ x in Ioi (0 : ℝ), 2 * (hankelSq α.ell x *
                (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α))) := by
              refine integral_mono_ae he_int (he_nl_int.const_mul 2) ?_
              filter_upwards [hpart1 α, ae_restrict_mem measurableSet_Ioi] with x ⟨⟨he0, he1⟩, _⟩ hx
              have hhk := (hH.hankel_pos α.ell α.ell_pos x hx).le
              have hlin := half_le_one_sub_sqrt he0 he1
              nlinarith
          _ = 2 * ∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
                (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α)) := integral_const_mul _ _
          _ ≤ 2 * (Real.pi / (α.ell : ℝ)) := mul_le_mul_of_nonneg_left he_nl_le (by norm_num)
          _ = 2 * Real.pi / (α.ell : ℝ) := by ring
      have ha_le : (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * channelAbsorptivity (body.scatOp x) α) ≤
          2 * Real.pi / (α.ell : ℝ) := by
        calc _ ≤ ∫ x in Ioi (0 : ℝ), 2 * (hankelSq α.ell x *
                (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α))) := by
              refine integral_mono_ae ha_int (ha_nl_int.const_mul 2) ?_
              filter_upwards [hpart1 α, ae_restrict_mem measurableSet_Ioi] with x ⟨_, ⟨ha0, ha1⟩⟩ hx
              have hhk := (hH.hankel_pos α.ell α.ell_pos x hx).le
              have hlin := half_le_one_sub_sqrt ha0 ha1
              nlinarith
          _ = 2 * ∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
                (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α)) := integral_const_mul _ _
          _ ≤ 2 * (Real.pi / (α.ell : ℝ)) := mul_le_mul_of_nonneg_left ha_nl_le (by norm_num)
          _ = 2 * Real.pi / (α.ell : ℝ) := by ring
      exact ⟨he_int, he_le, ha_int, ha_le⟩
    exact ⟨hcontr, hpart2, hpart3, global_kirchhoff_identity hH hHN body⟩
  refine ⟨hAbstract, ?_, ?_⟩
  · intro body
    -- Construct PassiveBodyInput on B_{R+ε} for every ε > 0 from elliptic regularity (NO scat_from_reg)
    let pBody : ∀ ε : ℝ, 0 < ε → PassiveBodyInput :=
      fun ε hε => passiveBodyOfEllipticReg (body.enclosing ε hε) (body.enclosing_reg ε hε)
    -- At ε = R (scale factor 2), pull back contractivity & global Kirchhoff to B_R
    have h2R := hAbstract (pBody body.R body.R_pos)
    have hscale2 : (1 : ℝ) + body.R / body.R = 2 := by
      rw [div_self body.R_pos.ne']; norm_num
    have hcontr : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖body.scatOp x‖ ≤ 1 := by
      have h1 := ae_comp_mul_left_Ioi_t1 (by norm_num : (0 : ℝ) < 2) h2R.1
      filter_upwards [h1] with x hx
      have hsc : (pBody body.R body.R_pos).scatOp (2 * x) = body.scatOp x := by
        change (body.enclosing body.R body.R_pos).scatOp (2 * x) = body.scatOp x
        rw [body.enclosing_scat body.R body.R_pos (2 * x), hscale2]
        have : 2 * x / 2 = x := by ring
        rw [this]
      rwa [hsc] at hx
    have hkirch : HasGlobalKirchhoff
        (fun α x => channelEmissivity (body.scatOp x) α)
        (fun α x => channelAbsorptivity (body.scatOp x) α) := by
      have h1 := ae_comp_mul_left_Ioi_t1 (by norm_num : (0 : ℝ) < 2) h2R.2.2.2
      filter_upwards [h1] with x hx
      have hsc : (pBody body.R body.R_pos).scatOp (2 * x) = body.scatOp x := by
        change (body.enclosing body.R body.R_pos).scatOp (2 * x) = body.scatOp x
        rw [body.enclosing_scat body.R body.R_pos (2 * x), hscale2]
        have : 2 * x / 2 = x := by ring
        rw [this]
      simpa only [hsc] using hx
    have he_meas : ∀ α : MultipoleChannel,
        Measurable (fun x : ℝ => channelEmissivity (body.scatOp x) α) := by
      intro α
      have h := measurable_channelEmissivity (pBody body.R body.R_pos) α
      have heq : (fun x : ℝ => channelEmissivity (body.scatOp x) α) =
          (fun y : ℝ => channelEmissivity ((pBody body.R body.R_pos).scatOp y) α) ∘
            (fun x : ℝ => 2 * x) := by
        ext x
        change channelEmissivity (body.scatOp x) α =
          channelEmissivity ((body.enclosing body.R body.R_pos).scatOp (2 * x)) α
        rw [body.enclosing_scat body.R body.R_pos (2 * x), hscale2]
        have : 2 * x / 2 = x := by ring
        rw [this]
      rw [heq]
      exact h.comp (measurable_const_mul (2 : ℝ))
    have ha_meas : ∀ α : MultipoleChannel,
        Measurable (fun x : ℝ => channelAbsorptivity (body.scatOp x) α) := by
      intro α
      have h := measurable_channelAbsorptivity (pBody body.R body.R_pos) α
      have heq : (fun x : ℝ => channelAbsorptivity (body.scatOp x) α) =
          (fun y : ℝ => channelAbsorptivity ((pBody body.R body.R_pos).scatOp y) α) ∘
            (fun x : ℝ => 2 * x) := by
        ext x
        change channelAbsorptivity (body.scatOp x) α =
          channelAbsorptivity ((body.enclosing body.R body.R_pos).scatOp (2 * x)) α
        rw [body.enclosing_scat body.R body.R_pos (2 * x), hscale2]
        have : 2 * x / 2 = x := by ring
        rw [this]
      rw [heq]
      exact h.comp (measurable_const_mul (2 : ℝ))
    have hpart1 : ∀ α : MultipoleChannel,
        ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
          (0 ≤ channelEmissivity (body.scatOp x) α ∧ channelEmissivity (body.scatOp x) α ≤ 1) ∧
          (0 ≤ channelAbsorptivity (body.scatOp x) α ∧ channelAbsorptivity (body.scatOp x) α ≤ 1) := by
      intro α
      filter_upwards [hcontr] with x hx
      obtain ⟨_, _, he, ha⟩ := emissivity_absorptivity_bounds_of_contraction hx α
      exact ⟨he, ha⟩
    -- Change of variables from B_{R+ε} to B_R and ε ↓ 0 Fatou passage
    have hscale_pass : ∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (f : ℝ → ℝ),
        Measurable f →
        (∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x ∧ f x ≤ 1) →
        (∀ ε : ℝ, 0 < ε →
          IsFeasibleSpectrum ℓ (Real.pi / (ℓ : ℝ)) (fun y => f (y / (1 + ε / body.R)))) →
        IsFeasibleSpectrum ℓ (Real.pi / (ℓ : ℝ)) f := by
      intro ℓ hℓ f hf_meas hf_bds hfeps
      refine enlarged_sphere_fatou body.R body.R_pos f ℓ hℓ hf_meas hf_bds fun ε hε => ?_
      set c : ℝ := 1 + ε / body.R
      have hRpos : 0 < body.R := body.R_pos
      have hc : 0 < c := by positivity
      obtain ⟨_, _, hint_y, hle_y⟩ := hfeps ε hε
      have hnn_y : ∀ᵐ y : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
          0 ≤ hankelSq ℓ y * (1 - Real.sqrt (1 - f (y / c))) := by
        filter_upwards [(hfeps ε hε).2.1, ae_restrict_mem measurableSet_Ioi] with y ⟨h0, h1⟩ hy
        have hsq : Real.sqrt (1 - f (y / c)) ≤ 1 := by
          calc Real.sqrt (1 - f (y / c)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
            _ = 1 := Real.sqrt_one
        exact mul_nonneg (hH.hankel_pos ℓ hℓ y hy).le (by linarith)
      have hnn_x : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
          0 ≤ hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c := by
        filter_upwards [hf_bds, ae_restrict_mem measurableSet_Ioi] with x ⟨h0, h1⟩ hx
        have hsq : Real.sqrt (1 - f x) ≤ 1 := by
          calc Real.sqrt (1 - f x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
            _ = 1 := Real.sqrt_one
        exact mul_nonneg (mul_nonneg (hH.hankel_pos ℓ hℓ (c * x) (mul_pos hc hx)).le (by linarith)) hc.le
      have hmeas_g : Measurable (fun y : ℝ =>
          ENNReal.ofReal (hankelSq ℓ y * (1 - Real.sqrt (1 - f (y / c))))) := by
        have hhk_m : Measurable (hankelSq ℓ) := by
          -- hankelSq ℓ is continuous on Ioi 0, measurable via indicator or directly
          unfold hankelSq sphericalHankel1 reverseBesselPoly
          fun_prop
        exact (hhk_m.mul (measurable_const.sub
          (Real.continuous_sqrt.measurable.comp
            (measurable_const.sub (hf_meas.comp (measurable_id.div_const c)))))).ennreal_ofReal
      have hlint_eq : (∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c)) =
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (hankelSq ℓ y * (1 - Real.sqrt (1 - f (y / c)))) := by
        rw [setLIntegral_Ioi_comp_mul_left_t1 hc hmeas_g, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        have hdiv : c * x / c = x := mul_div_cancel_left₀ x hc.ne'
        rw [hdiv, ← ENNReal.ofReal_mul hc.le]
        congr 1; ring
      have hlint_le : (∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c)) ≤
          ENNReal.ofReal (Real.pi / (ℓ : ℝ)) := by
        rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_y hnn_y]
        exact ENNReal.ofReal_le_ofReal hle_y
      have hint_x : IntegrableOn (fun x : ℝ => hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c)
          (Ioi (0 : ℝ)) := by
        have haesm : AEStronglyMeasurable
            (fun x : ℝ => hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c)
            (volume.restrict (Ioi (0 : ℝ))) := by
          have hhk_c : ContinuousOn (fun x : ℝ => hankelSq ℓ (c * x)) (Ioi (0 : ℝ)) :=
            (continuousOn_hankelSq ℓ).comp (continuous_const.mul continuous_id).continuousOn
              fun x hx => mul_pos hc hx
          exact (((hhk_c.aemeasurable measurableSet_Ioi).mul
            (measurable_const.sub (Real.continuous_sqrt.measurable.comp
              (measurable_const.sub hf_meas))).aemeasurable).mul_const c).aestronglyMeasurable
        refine ⟨haesm, ?_⟩
        rw [HasFiniteIntegral]
        have hcongr : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
            ‖hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c‖ₑ =
              ENNReal.ofReal (hankelSq ℓ (c * x) * (1 - Real.sqrt (1 - f x)) * c) :=
          hnn_x.mono fun _ h => Real.eNorm_eq_ofReal h
        rw [lintegral_congr_ae hcongr]
        exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
      refine ⟨hint_x, ?_⟩
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ Real.pi / (ℓ : ℝ)),
        ofReal_integral_eq_lintegral_ofReal hint_x hnn_x]
      exact hlint_le
    have hpart2 : ∀ α : MultipoleChannel,
        IsFeasibleSpectrum α.ell (budgetGen α.ell α.pol)
          (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
        IsFeasibleSpectrum α.ell (budgetGen α.ell α.pol)
          (fun x : ℝ => channelAbsorptivity (body.scatOp x) α) := by
      intro α
      unfold budgetGen
      refine ⟨hscale_pass α.ell α.ell_pos _ (he_meas α) ((hpart1 α).mono fun _ h => h.1)
          fun ε hε => ?_,
        hscale_pass α.ell α.ell_pos _ (ha_meas α) ((hpart1 α).mono fun _ h => h.2)
          fun ε hε => ?_⟩
      · have h := ((hAbstract (pBody ε hε)).2.1 α).1
        simpa only [budgetGen, pBody, passiveBodyOfEllipticReg, body.enclosing_scat ε hε] using h
      · have h := ((hAbstract (pBody ε hε)).2.1 α).2
        simpa only [budgetGen, pBody, passiveBodyOfEllipticReg, body.enclosing_scat ε hε] using h
    have hpart3 : ∀ α : MultipoleChannel,
        IntegrableOn (fun x : ℝ => hankelSq α.ell x *
          channelEmissivity (body.scatOp x) α) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
          channelEmissivity (body.scatOp x) α) ≤ 2 * Real.pi / (α.ell : ℝ) ∧
        IntegrableOn (fun x : ℝ => hankelSq α.ell x *
          channelAbsorptivity (body.scatOp x) α) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
          channelAbsorptivity (body.scatOp x) α) ≤ 2 * Real.pi / (α.ell : ℝ) := by
      intro α
      obtain ⟨⟨_, _, he_nl_int, he_nl_le⟩, ⟨_, _, ha_nl_int, ha_nl_le⟩⟩ := hpart2 α
      unfold budgetGen at he_nl_le ha_nl_le
      have he_int : IntegrableOn (fun x : ℝ => hankelSq α.ell x * channelEmissivity (body.scatOp x) α)
          (Ioi (0 : ℝ)) := by
        refine (he_nl_int.const_mul 2).mono'
          (((continuousOn_hankelSq α.ell).aemeasurable measurableSet_Ioi).mul
            (he_meas α).aemeasurable).aestronglyMeasurable ?_
        filter_upwards [hpart1 α, ae_restrict_mem measurableSet_Ioi] with x ⟨⟨he0, he1⟩, _⟩ hx
        have hhk := (hH.hankel_pos α.ell α.ell_pos x hx).le
        have hlin := half_le_one_sub_sqrt he0 he1
        rw [Real.norm_of_nonneg (mul_nonneg hhk he0)]
        nlinarith
      have ha_int : IntegrableOn (fun x : ℝ => hankelSq α.ell x * channelAbsorptivity (body.scatOp x) α)
          (Ioi (0 : ℝ)) := by
        refine (ha_nl_int.const_mul 2).mono'
          (((continuousOn_hankelSq α.ell).aemeasurable measurableSet_Ioi).mul
            (ha_meas α).aemeasurable).aestronglyMeasurable ?_
        filter_upwards [hpart1 α, ae_restrict_mem measurableSet_Ioi] with x ⟨_, ⟨ha0, ha1⟩⟩ hx
        have hhk := (hH.hankel_pos α.ell α.ell_pos x hx).le
        have hlin := half_le_one_sub_sqrt ha0 ha1
        rw [Real.norm_of_nonneg (mul_nonneg hhk ha0)]
        nlinarith
      have he_le : (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * channelEmissivity (body.scatOp x) α) ≤
          2 * Real.pi / (α.ell : ℝ) := by
        calc _ ≤ ∫ x in Ioi (0 : ℝ), 2 * (hankelSq α.ell x *
                (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α))) := by
              refine integral_mono_ae he_int (he_nl_int.const_mul 2) ?_
              filter_upwards [hpart1 α, ae_restrict_mem measurableSet_Ioi] with x ⟨⟨he0, he1⟩, _⟩ hx
              have hhk := (hH.hankel_pos α.ell α.ell_pos x hx).le
              have hlin := half_le_one_sub_sqrt he0 he1
              nlinarith
          _ = 2 * ∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
                (1 - Real.sqrt (1 - channelEmissivity (body.scatOp x) α)) := integral_const_mul _ _
          _ ≤ 2 * (Real.pi / (α.ell : ℝ)) := mul_le_mul_of_nonneg_left he_nl_le (by norm_num)
          _ = 2 * Real.pi / (α.ell : ℝ) := by ring
      have ha_le : (∫ x in Ioi (0 : ℝ), hankelSq α.ell x * channelAbsorptivity (body.scatOp x) α) ≤
          2 * Real.pi / (α.ell : ℝ) := by
        calc _ ≤ ∫ x in Ioi (0 : ℝ), 2 * (hankelSq α.ell x *
                (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α))) := by
              refine integral_mono_ae ha_int (ha_nl_int.const_mul 2) ?_
              filter_upwards [hpart1 α, ae_restrict_mem measurableSet_Ioi] with x ⟨_, ⟨ha0, ha1⟩⟩ hx
              have hhk := (hH.hankel_pos α.ell α.ell_pos x hx).le
              have hlin := half_le_one_sub_sqrt ha0 ha1
              nlinarith
          _ = 2 * ∫ x in Ioi (0 : ℝ), hankelSq α.ell x *
                (1 - Real.sqrt (1 - channelAbsorptivity (body.scatOp x) α)) := integral_const_mul _ _
          _ ≤ 2 * (Real.pi / (α.ell : ℝ)) := mul_le_mul_of_nonneg_left ha_nl_le (by norm_num)
          _ = 2 * Real.pi / (α.ell : ℝ) := by ring
      exact ⟨he_int, he_le, ha_int, ha_le⟩
    exact ⟨hcontr, hpart2, hpart3, hkirch⟩
  · intro ℓ hℓ
    obtain ⟨hR0_all, hlim_nl, hlim_lin⟩ := resistive_shell_sharpness hH hHN ℓ hℓ
    refine ⟨fun R0 hR0 => ?_, hlim_nl, hlim_lin⟩
    obtain ⟨_, hint_nl, hint_lin⟩ := hR0_all R0 hR0
    refine ⟨resistiveShellBody R0 hR0, fun α hα x hx => ?_, hint_nl, hint_lin⟩
    have h := resistiveShellBody_emissivity_absorptivity R0 hR0 α hx
    simpa [hα] using h

end FiniteStefanBoltzmann
