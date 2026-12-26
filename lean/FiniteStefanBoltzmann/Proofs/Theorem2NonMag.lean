-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FiniteStefanBoltzmann.Defs
public import FiniteStefanBoltzmann.Proofs.Lemma1Hankel
public import FiniteStefanBoltzmann.Proofs.PlanckIntegrals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Proof of Theorem 2 (`thm:nonmag`): Exact Full-Wave Non-Magnetic TE Multipole Causal Law

This file proves both parts of Theorem 2 (`thm:nonmag`):
1. **Part (i) — Universal Non-Magnetic TE Bound `π / (2ℓ + 1)`**:
   From `NonMagneticBodyInput`, proves antisymmetric-part elimination, vacuum TE variational
   comparison, the pointwise low-frequency bound `j_α(s) ≤ s / (2ℓ + 1)` for all `s > 0`,
   exact `r ↑ 1` coupled-field convergence `‖j - j^{(r)}‖ → 0`, and (given the Theorem 1
   Herglotz bridge `hBridge`) `IsFeasibleSpectrum α.ell (budgetNonMag α.ell Polarization.TE)` for
   both `e_α` and `a_α`.
2. **Part (ii) — Exact Sharpness via the Uniform Non-Magnetic Ohmic Sphere**:
   Pure Mathlib + `HerglotzNevanlinnaInput` (zero Bessel axioms). Proves entireness, power-series
   recurrences, radial ODE integration by parts, strict positive-realness, holomorphicity on `ℂ_+`,
   continuity on `{Re s ≥ 0, s ≠ 0}`, conjugate symmetry, low- and high-frequency asymptotics,
   large-`|z|` sector asymptotics by induction on `ℓ`, uniform lower bound `Re Y_L(σ, -ix) ≥ c σ^{1/4}`
   on `(0, √σ]`, Herglotz exact sum rule `∫ |h_ℓ|^2 u_σ = π / (2(2ℓ + 1))`, individual integrability,
   and exact limit `∫ |h_ℓ|^2 (1 - √(1 - e_σ)) → π / (2ℓ + 1)` as `σ → ∞`.
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology
open Filter MeasureTheory Set

/-! ### Part I: Non-Magnetic TE Multipole Bound -/

section PartI

/-- Evaluation of the inner product against a standard basis vector `basisVec β` in `VSHSpace`. -/
lemma inner_basisVec_left (β : MultipoleChannel) (x : VSHSpace) :
    @inner ℂ VSHSpace _ (basisVec β) x = x β := by
  have hsum := lp.hasSum_inner (𝕜 := ℂ) (basisVec β) x
  have hsingle : HasSum (fun γ : MultipoleChannel => @inner ℂ ℂ _ ((basisVec β) γ) (x γ)) (x β) := by
    have hcongr : (fun γ : MultipoleChannel => @inner ℂ ℂ _ ((basisVec β) γ) (x γ)) =
        (fun γ : MultipoleChannel => if γ = β then x β else 0) := by
      funext γ
      unfold basisVec
      rw [lp.single_apply, Pi.single_apply]
      split_ifs with h
      · subst h; simp
      · simp
    rw [hcongr]
    exact hasSum_ite_eq β (x β)
  exact hsum.unique hsingle

/-- The norm of a standard basis vector `basisVec β` in `VSHSpace` is `1`. -/
lemma norm_basisVec (β : MultipoleChannel) : ‖basisVec β‖ = 1 := by
  unfold basisVec
  rw [lp.norm_single (by norm_num)]
  simp

/-- `HasSum` for the squared norm of a vector in `VSHSpace`. -/
lemma hasSum_norm_sq_vsh (x : VSHSpace) :
    HasSum (fun β : MultipoleChannel => ‖x β‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) x x
  have hre : HasSum (fun β : MultipoleChannel => (@inner ℂ ℂ _ (x β) (x β)).re)
      (@inner ℂ VSHSpace _ x x).re :=
    Complex.reCLM.hasSum h
  have hself : (@inner ℂ VSHSpace _ x x).re = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
    simp [sq]
  rw [hself] at hre
  refine hre.congr_fun fun β => ?_
  symm
  rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
  simp [sq]

/-- Antisymmetric-part elimination and vacuum Dirichlet variational principle proved from Monk
(2003) Thm. 3.31 curl IBP & weak interior vacuum Maxwell equation + Jackson §9.7 VSW energy
diagonalization on real `s > 0`. -/
theorem nonmag_vacuum_variational_bound (body : NonMagneticBodyInput)
    (α : MultipoleChannel) (hTE : α.pol = Polarization.TE)
    (s : ℝ) (hs : 0 < s) (u j : VSHSpace)
    (hreal : ∀ β : MultipoleChannel,
      (@inner ℂ VSHSpace _ (basisVec β) u).im = 0 ∧
      (@inner ℂ VSHSpace _ (basisVec β) j).im = 0)
    (hload : j - u = body.gammaL (s : ℂ) (j + u)) :
    vacuumTEAdmittance α.ell s * (@inner ℂ VSHSpace _ (basisVec α) j).re ^ 2 ≤
      (@inner ℂ VSHSpace _ u j).re := by
  let _ := body.instNormed
  let _ := body.instInner
  obtain ⟨E, curlE, Evac, curlEvac, Yvac, vMode, hPoynting, hWeakVac, hVSW, hYnn, hTE_eq⟩ :=
    body.maxwell_energy s hs u j hreal hload
  -- Step 1: Permittivity lower bound: epsEnergy s E ≥ ‖E‖^2
  have heps : ‖E‖ ^ 2 ≤ body.epsEnergy s E := body.eps_ge_norm_sq s hs E
  -- Step 2: Vacuum Dirichlet orthogonality: Q(E) = Q(Evac) + Q(E - Evac) ≥ Q(Evac)
  have hcurl_split : ‖curlE‖ ^ 2 =
      ‖curlEvac‖ ^ 2 +
      2 * @inner ℝ body.E_space body.instInner.toInner curlEvac (curlE - curlEvac) +
      ‖curlE - curlEvac‖ ^ 2 := by
    have heq : curlE = curlEvac + (curlE - curlEvac) := by abel
    conv_lhs => rw [heq]
    rw [norm_add_sq_real]
  have hE_split : ‖E‖ ^ 2 =
      ‖Evac‖ ^ 2 +
      2 * @inner ℝ body.E_space body.instInner.toInner Evac (E - Evac) +
      ‖E - Evac‖ ^ 2 := by
    have heq : E = Evac + (E - Evac) := by abel
    conv_lhs => rw [heq]
    rw [norm_add_sq_real]
  have hDirichlet : ‖curlEvac‖ ^ 2 + s ^ 2 * ‖Evac‖ ^ 2 ≤ ‖curlE‖ ^ 2 + s ^ 2 * ‖E‖ ^ 2 := by
    have horth : ‖curlE‖ ^ 2 + s ^ 2 * ‖E‖ ^ 2 =
        (‖curlEvac‖ ^ 2 + s ^ 2 * ‖Evac‖ ^ 2) +
        (‖curlE - curlEvac‖ ^ 2 + s ^ 2 * ‖E - Evac‖ ^ 2) := by
      linear_combination hcurl_split + s ^ 2 * hE_split + 2 * hWeakVac
    nlinarith [sq_nonneg ‖curlE - curlEvac‖, sq_nonneg ‖E - Evac‖, sq_nonneg s]
  -- Step 3: Drop all non-α modes from the interior vacuum VSW energy diagonalization
  have hSingle : s * vacuumTEAdmittance α.ell s * (@inner ℂ VSHSpace _ (basisVec α) j).re ^ 2 ≤
      ‖curlEvac‖ ^ 2 + s ^ 2 * ‖Evac‖ ^ 2 := by
    obtain ⟨hYα, hvα⟩ := hTE_eq α hTE
    rw [← hYα, ← hvα, ← hVSW.tsum_eq]
    exact hVSW.summable.le_tsum α fun β _ =>
      mul_nonneg (mul_nonneg hs.le (hYnn β)) (sq_nonneg (vMode β))
  have hs2_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
  have hmul : s * (vacuumTEAdmittance α.ell s * (@inner ℂ VSHSpace _ (basisVec α) j).re ^ 2) ≤
      s * (@inner ℂ VSHSpace _ u j).re := by
    have h1 : ‖curlE‖ ^ 2 + s ^ 2 * ‖E‖ ^ 2 ≤ ‖curlE‖ ^ 2 + s ^ 2 * body.epsEnergy s E := by
      nlinarith
    linarith
  exact le_of_mul_le_mul_left hmul hs

/-- Exact pointwise low-frequency bound `Re j_α(s) ≤ s / (2ℓ + 1)` for a non-magnetic TE
channel at every real `s > 0`. -/
theorem nonmag_real_coupled_bound (body : NonMagneticBodyInput)
    (α : MultipoleChannel) (hTE : α.pol = Polarization.TE)
    (s : ℝ) (hs : 0 < s) (u j : VSHSpace)
    (hreal : ∀ β : MultipoleChannel,
      (@inner ℂ VSHSpace _ (basisVec β) u).im = 0 ∧
      (@inner ℂ VSHSpace _ (basisVec β) j).im = 0)
    (hext : ∀ β : MultipoleChannel,
      @inner ℂ VSHSpace _ (basisVec β) u +
        exteriorImpedance β.ell (s : ℂ) * @inner ℂ VSHSpace _ (basisVec β) j =
        if β = α then (1 : ℂ) else 0)
    (hload : j - u = body.gammaL (s : ℂ) (j + u)) :
    (@inner ℂ VSHSpace _ (basisVec α) j).re ≤ (1 / (2 * (α.ell : ℝ) + 1)) * s := by
  set y_s : ℝ := (@inner ℂ VSHSpace _ (basisVec α) j).re
  have hvac := nonmag_vacuum_variational_bound body α hTE s hs u j hreal hload
  -- Define w = basisVec α - u ∈ VSHSpace, so w β = Z_β(s) * j β
  set w : VSHSpace := basisVec α - u
  have hw_coord : ∀ β : MultipoleChannel, w β = exteriorImpedance β.ell (s : ℂ) * j β := by
    intro β
    have hβ := hext β
    rw [inner_basisVec_left, inner_basisVec_left] at hβ
    have hsub : w β = (basisVec α) β - u β := rfl
    have hb : (basisVec α) β = if β = α then (1 : ℂ) else 0 := by
      unfold basisVec; rw [lp.single_apply, Pi.single_apply]
    rw [hsub, hb]
    linear_combination -hβ
  -- Re ⟨w, j⟩ = ∑'_β Z_β(s).re * ‖j β‖^2 ≥ Z_α(s).re * y_s^2
  have hwj_sum : HasSum (fun β : MultipoleChannel =>
      (exteriorImpedance β.ell (s : ℂ)).re * ‖j β‖ ^ 2) (@inner ℂ VSHSpace _ w j).re := by
    have h0 := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) w j)
    refine h0.congr_fun fun β => ?_
    rw [hw_coord β]
    set Zre : ℝ := (exteriorImpedance β.ell (s : ℂ)).re
    have hZim : (exteriorImpedance β.ell (s : ℂ)).im = 0 :=
      (exteriorImpedance_real_gt_one β.ell β.ell_pos s hs).2
    have hZeq : exteriorImpedance β.ell (s : ℂ) = (Zre : ℂ) :=
      Complex.ext rfl (by simp [hZim])
    rw [hZeq]
    simp only [Complex.reCLM_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hrew : j β * ((Zre : ℂ) * starRingEnd ℂ (j β)) =
        (Zre : ℂ) * (j β * starRingEnd ℂ (j β)) := by ring
    rw [hrew, Complex.re_ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hwj_ge : (exteriorImpedance α.ell (s : ℂ)).re * y_s ^ 2 ≤ (@inner ℂ VSHSpace _ w j).re := by
    have hsingle : (exteriorImpedance α.ell (s : ℂ)).re * ‖j α‖ ^ 2 ≤
        (@inner ℂ VSHSpace _ w j).re := by
      rw [← hwj_sum.tsum_eq]
      exact hwj_sum.summable.le_tsum α fun β _ =>
        mul_nonneg (by linarith [(exteriorImpedance_real_gt_one β.ell β.ell_pos s hs).1])
          (sq_nonneg _)
    have hy_le : y_s ^ 2 ≤ ‖j α‖ ^ 2 := by
      have hre_eq : y_s = (j α).re := by simp [y_s, inner_basisVec_left]
      rw [hre_eq, Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    have hZpos : 0 < (exteriorImpedance α.ell (s : ℂ)).re := by
      linarith [(exteriorImpedance_real_gt_one α.ell α.ell_pos s hs).1]
    nlinarith
  have hinner_split : y_s = (@inner ℂ VSHSpace _ u j).re + (@inner ℂ VSHSpace _ w j).re := by
    have h1 : @inner ℂ VSHSpace _ w j = @inner ℂ VSHSpace _ (basisVec α) j -
        @inner ℂ VSHSpace _ u j := inner_sub_left (basisVec α) u j
    have h2 := congrArg Complex.re h1
    simp only [Complex.sub_re] at h2
    linarith
  have hquad : (vacuumTEAdmittance α.ell s + (exteriorImpedance α.ell (s : ℂ)).re) * y_s ^ 2 ≤
      y_s := by
    nlinarith
  have hvac_lb : ((α.ell + 1 : ℕ) : ℝ) / s ≤ vacuumTEAdmittance α.ell s :=
    vacuumTEAdmittance_ge α.ell s hs
  have hZ_lb : (α.ell : ℝ) / s < (exteriorImpedance α.ell (s : ℂ)).re := by
    have hpr := chu_grosswald_exterior_pr α.ell α.ell_pos (s : ℂ) hs.le
      (Complex.ofReal_ne_zero.mpr hs.ne')
    have hdiv : ((α.ell : ℂ) / (s : ℂ)).re = (α.ell : ℝ) / s := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [Complex.sub_re, hdiv] at hpr
    linarith
  have hsum_lb : (2 * (α.ell : ℝ) + 1) / s ≤
      vacuumTEAdmittance α.ell s + (exteriorImpedance α.ell (s : ℂ)).re := by
    push_cast at hvac_lb
    have hadd : (2 * (α.ell : ℝ) + 1) / s = ((α.ell : ℝ) + 1) / s + (α.ell : ℝ) / s := by ring
    linarith
  have hquad2 : ((2 * (α.ell : ℝ) + 1) / s) * y_s ^ 2 ≤ y_s := by
    have hy2 : 0 ≤ y_s ^ 2 := sq_nonneg y_s
    nlinarith
  have h2l1 : 0 < 2 * (α.ell : ℝ) + 1 := by positivity
  by_cases hy : y_s ≤ 0
  · exact le_trans hy (by positivity)
  · push Not at hy
    have h1 : ((2 * (α.ell : ℝ) + 1) / s) * y_s ≤ 1 := by
      have : ((2 * (α.ell : ℝ) + 1) / s) * y_s * y_s ≤ 1 * y_s := by nlinarith
      exact le_of_mul_le_mul_right this hy
    rw [div_mul_eq_mul_div, div_le_one hs] at h1
    rw [one_div_mul_eq_div, le_div_iff₀' h2l1]
    exact h1

/-- Exact `r ↑ 1` coupled-field convergence `‖j - j^{(r)}‖ → 0` and `(⟪e_α, j^{(r)}⟫).re → (⟪e_α, j⟫).re`
at real `s > 0`. -/
theorem nonmag_coupled_field_tendsto (body : PassiveContractionData)
    (α : MultipoleChannel) (s : ℝ) (hs : 0 < s) (u j : VSHSpace)
    (hext : ∀ β : MultipoleChannel,
      @inner ℂ VSHSpace _ (basisVec β) u +
        exteriorImpedance β.ell (s : ℂ) * @inner ℂ VSHSpace _ (basisVec β) j =
        if β = α then (1 : ℂ) else 0)
    (hload : j - u = body.gammaL (s : ℂ) (j + u))
    (ur jr : ℝ → VSHSpace)
    (hreg : ∀ r : ℝ, 0 < r → r < 1 →
      (∀ β : MultipoleChannel,
        @inner ℂ VSHSpace _ (basisVec β) (ur r) +
          exteriorImpedance β.ell (s : ℂ) * @inner ℂ VSHSpace _ (basisVec β) (jr r) =
          if β = α then (1 : ℂ) else 0) ∧
      jr r - ur r = (r : ℂ) • body.gammaL (s : ℂ) (jr r + ur r)) :
    Tendsto (fun r : ℝ => (@inner ℂ VSHSpace _ (basisVec α) (jr r)).re)
      (𝓝[<] (1 : ℝ)) (𝓝 ((@inner ℂ VSHSpace _ (basisVec α) j).re)) := by
  have hnorm_bound : ∀ r : ℝ, 0 < r → r < 1 →
      ‖j - jr r‖ ^ 2 ≤ ((1 - r) / 2) * ‖j + u‖ ^ 2 := by
    intro r hr0 hr1
    obtain ⟨hext_r, hload_r⟩ := hreg r hr0 hr1
    set Δj : VSHSpace := j - jr r
    set Δu : VSHSpace := u - ur r
    -- Δu β = -Z_β(s) * Δj β
    have hΔu_coord : ∀ β : MultipoleChannel,
        Δu β = -exteriorImpedance β.ell (s : ℂ) * Δj β := by
      intro β
      have h1 := hext β
      have h2 := hext_r β
      rw [inner_basisVec_left, inner_basisVec_left] at h1 h2
      have hΔu_b : Δu β = u β - ur r β := rfl
      have hΔj_b : Δj β = j β - jr r β := rfl
      rw [hΔu_b, hΔj_b]
      linear_combination h1 - h2
    -- -Re ⟨Δu, Δj⟩ ≥ ‖Δj‖^2
    have hinner_neg : ‖Δj‖ ^ 2 ≤ -(@inner ℂ VSHSpace _ Δu Δj).re := by
      have hsum_inner : HasSum (fun β : MultipoleChannel =>
          (exteriorImpedance β.ell (s : ℂ)).re * ‖Δj β‖ ^ 2)
          (-(@inner ℂ VSHSpace _ Δu Δj).re) := by
        have h0 := (Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) Δu Δj)).neg
        refine h0.congr_fun fun β => ?_
        rw [hΔu_coord β]
        set Zre : ℝ := (exteriorImpedance β.ell (s : ℂ)).re
        have hZim : (exteriorImpedance β.ell (s : ℂ)).im = 0 :=
          (exteriorImpedance_real_gt_one β.ell β.ell_pos s hs).2
        have hZeq : exteriorImpedance β.ell (s : ℂ) = (Zre : ℂ) :=
          Complex.ext rfl (by simp [hZim])
        rw [hZeq]
        simp only [Complex.reCLM_apply, RCLike.inner_apply, map_mul, map_neg, Complex.conj_ofReal]
        have hrew : Δj β * (-(Zre : ℂ) * starRingEnd ℂ (Δj β)) =
            -((Zre : ℂ) * (Δj β * starRingEnd ℂ (Δj β))) := by ring
        rw [hrew, Complex.neg_re, neg_neg, Complex.re_ofReal_mul, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hsum_norm := hasSum_norm_sq_vsh Δj
      rw [← hsum_norm.tsum_eq, ← hsum_inner.tsum_eq]
      refine hsum_norm.summable.tsum_le_tsum (fun β => ?_) hsum_inner.summable
      have hZgt := (exteriorImpedance_real_gt_one β.ell β.ell_pos s hs).1
      nlinarith [sq_nonneg ‖Δj β‖]
    -- Δj - Δu = r • Γ_L(s)(Δj + Δu) + (1 - r) • Γ_L(s)(j + u)
    have hdiff_eq : Δj - Δu =
        (r : ℂ) • body.gammaL (s : ℂ) (Δj + Δu) +
        ((1 - r : ℝ) : ℂ) • body.gammaL (s : ℂ) (j + u) := by
      have h1 : Δj - Δu = (j - u) - (jr r - ur r) := by simp only [Δj, Δu]; abel
      have h2 : Δj + Δu = (j + u) - (jr r + ur r) := by simp only [Δj, Δu]; abel
      rw [h1, hload, hload_r, h2, map_sub, smul_sub, Complex.ofReal_sub, Complex.ofReal_one,
          sub_smul, one_smul]
      abel
    have hcontr : ‖body.gammaL (s : ℂ)‖ ≤ 1 := body.contraction (s : ℂ) (by simpa using hs)
    have hnorm_le : ‖Δj - Δu‖ ≤ r * ‖Δj + Δu‖ + (1 - r) * ‖j + u‖ := by
      rw [hdiff_eq]
      calc ‖(r : ℂ) • body.gammaL (s : ℂ) (Δj + Δu) +
              ((1 - r : ℝ) : ℂ) • body.gammaL (s : ℂ) (j + u)‖
          ≤ ‖(r : ℂ) • body.gammaL (s : ℂ) (Δj + Δu)‖ +
              ‖((1 - r : ℝ) : ℂ) • body.gammaL (s : ℂ) (j + u)‖ := norm_add_le _ _
        _ = r * ‖body.gammaL (s : ℂ) (Δj + Δu)‖ +
              (1 - r) * ‖body.gammaL (s : ℂ) (j + u)‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (by linarith)]
        _ ≤ r * (‖body.gammaL (s : ℂ)‖ * ‖Δj + Δu‖) +
              (1 - r) * (‖body.gammaL (s : ℂ)‖ * ‖j + u‖) := by
            gcongr
            · exact (body.gammaL (s : ℂ)).le_opNorm _
            · exact (body.gammaL (s : ℂ)).le_opNorm _
        _ ≤ r * ‖Δj + Δu‖ + (1 - r) * ‖j + u‖ := by
            have hA : ‖body.gammaL (s : ℂ)‖ * ‖Δj + Δu‖ ≤ ‖Δj + Δu‖ := by
              nlinarith [norm_nonneg (Δj + Δu)]
            have hB : ‖body.gammaL (s : ℂ)‖ * ‖j + u‖ ≤ ‖j + u‖ := by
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
    nlinarith [sq_nonneg ‖Δj‖, sq_nonneg ‖Δu‖]
  -- Squeeze |(⟪e_α, jr r⟫).re - (⟪e_α, j⟫).re| ≤ √(((1 - r)/2) * ‖j + u‖^2) → 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun r : ℝ => Real.sqrt (((1 - r) / 2) * ‖j + u‖ ^ 2))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => Real.sqrt (((1 - r) / 2) * ‖j + u‖ ^ 2)) :=
      Real.continuous_sqrt.comp (((continuous_const.sub continuous_id).div_const 2).mul continuous_const)
    have h := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa using h
  have hev1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), Real.sqrt (((1 - r) / 2) * ‖j + u‖ ^ 2) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  have hev2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hev1, hev2] with r hr_lt ⟨hr0, hr1⟩
  rw [Real.dist_eq]
  have h1 : |(@inner ℂ VSHSpace _ (basisVec α) (jr r)).re -
      (@inner ℂ VSHSpace _ (basisVec α) j).re| ≤ ‖j - jr r‖ := by
    have hsub : (@inner ℂ VSHSpace _ (basisVec α) (jr r)).re -
        (@inner ℂ VSHSpace _ (basisVec α) j).re =
        -(@inner ℂ VSHSpace _ (basisVec α) (j - jr r)).re := by
      rw [inner_sub_right, Complex.sub_re]; ring
    rw [hsub, abs_neg]
    calc |(@inner ℂ VSHSpace _ (basisVec α) (j - jr r)).re|
        ≤ ‖@inner ℂ VSHSpace _ (basisVec α) (j - jr r)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖basisVec α‖ * ‖j - jr r‖ := norm_inner_le_norm _ _
      _ = ‖j - jr r‖ := by rw [norm_basisVec, one_mul]
  have h2 : ‖j - jr r‖ ≤ Real.sqrt (((1 - r) / 2) * ‖j + u‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (j - jr r))]
    exact Real.sqrt_le_sqrt (hnorm_bound r hr0 hr1)
  linarith

/-- **Theorem 2, Part (i) (`thm:nonmag`)**: Universal non-magnetic TE multipole causal bound
`π / (2ℓ + 1)` for both emissivity and absorptivity, given the Theorem 1 Herglotz bridge. -/
theorem theorem_2_part1_nonmagnetic_te_bound
    (hBridge : ∀ (body : PassiveContractionData), HasEllipticRegBdry body →
      ∀ (α : MultipoleChannel) (C : ℝ),
      0 < C →
      (∀ s : ℝ, 0 < s →
        ∃ y_s : ℝ, y_s ≤ C * s ∧
          ∀ (ur jr : ℝ → VSHSpace),
            (∀ r : ℝ, 0 < r → r < 1 →
              (∀ β : MultipoleChannel,
                @inner ℂ VSHSpace _ (basisVec β) (ur r) +
                  exteriorImpedance β.ell (s : ℂ) * @inner ℂ VSHSpace _ (basisVec β) (jr r) =
                  if β = α then (1 : ℂ) else 0) ∧
              jr r - ur r = (r : ℂ) • body.gammaL (s : ℂ) (jr r + ur r)) →
            Tendsto (fun r : ℝ => (@inner ℂ VSHSpace _ (basisVec α) (jr r)).re)
              (𝓝[<] (1 : ℝ)) (𝓝 y_s)) →
      IsFeasibleSpectrum α.ell (Real.pi * C)
        (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
      IsFeasibleSpectrum α.ell (Real.pi * C)
        (fun x : ℝ => channelAbsorptivity (body.scatOp x) α)) :
    ∀ body : NonMagneticBodyInput,
      ∀ α : MultipoleChannel, α.pol = Polarization.TE →
        IsFeasibleSpectrum α.ell (budgetNonMag α.ell Polarization.TE)
          (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
        IsFeasibleSpectrum α.ell (budgetNonMag α.ell Polarization.TE)
          (fun x : ℝ => channelAbsorptivity (body.scatOp x) α) := by
  intro body α hTE
  set C : ℝ := 1 / (2 * (α.ell : ℝ) + 1)
  have hC : 0 < C := by positivity
  have hbudget : Real.pi * C = budgetNonMag α.ell Polarization.TE := by
    simp only [C, budgetNonMag]
    ring
  rw [← hbudget]
  refine hBridge body.toPassiveContractionData body.elliptic_reg_bdry α C hC ?_
  intro s hs
  obtain ⟨u, j, hreal, hext, hload⟩ := body.real_coupled_sol α hTE s hs
  refine ⟨(@inner ℂ VSHSpace _ (basisVec α) j).re,
    nonmag_real_coupled_bound body α hTE s hs u j hreal hext hload, ?_⟩
  intro ur jr hreg
  exact nonmag_coupled_field_tendsto body.toPassiveContractionData α s hs u j hext hload ur jr hreg

end PartI

/-! ### Part II: Exact Ohmic-Sphere Mie Sharpness (Pure Mathlib + `hHN`, Zero Bessel Axioms) -/

section PartII

/-- Integer denominator `2^k k! (2(ℓ+k)+1)!!` appearing in `besselISeries` and `besselIDerivSeries`. -/
private def besselDen (ℓ k : ℕ) : ℕ :=
  2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1)

private lemma doubleFactorial_pos' (m : ℕ) : 0 < Nat.doubleFactorial m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [Nat.doubleFactorial]
    | 1 => simp [Nat.doubleFactorial]
    | k + 2 =>
      rw [Nat.doubleFactorial_add_two]
      exact Nat.mul_pos (Nat.succ_pos _) (ih k (by omega))

private lemma le_doubleFactorial' (m : ℕ) : m ≤ Nat.doubleFactorial m := by
  match m with
  | 0 => simp [Nat.doubleFactorial]
  | 1 => simp [Nat.doubleFactorial]
  | k + 2 =>
    rw [Nat.doubleFactorial_add_two]
    exact Nat.le_mul_of_pos_right (k + 2) (doubleFactorial_pos' k)

private lemma besselDen_pos (ℓ k : ℕ) : 0 < besselDen ℓ k := by
  unfold besselDen
  exact Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.factorial_pos k)) (doubleFactorial_pos' _)

private lemma besselDen_ne_zero_complex (ℓ k : ℕ) : ((besselDen ℓ k : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (besselDen_pos ℓ k).ne'

private lemma besselDen_succ_k (ℓ k : ℕ) :
    besselDen ℓ (k + 1) = 2 * (k + 1) * besselDen (ℓ + 1) k := by
  unfold besselDen
  have h1 : 2 * (ℓ + (k + 1)) + 1 = 2 * (ℓ + 1 + k) + 1 := by omega
  rw [h1, pow_succ, Nat.factorial_succ]
  ring

private lemma besselDen_succ_ell (ℓ k : ℕ) :
    besselDen (ℓ + 1) k = (2 * (ℓ + k) + 3) * besselDen ℓ k := by
  unfold besselDen
  have h1 : 2 * (ℓ + 1 + k) + 1 = (2 * (ℓ + k) + 1) + 2 := by omega
  rw [h1, Nat.doubleFactorial_add_two]
  ring

private lemma besselDen_zero_ell (k : ℕ) :
    besselDen 0 k = Nat.factorial (2 * k + 1) := by
  unfold besselDen
  simp only [zero_add]
  induction k with
  | zero => decide
  | succ n ih =>
    have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [h1, Nat.doubleFactorial_add_two, Nat.factorial_succ (2 * n + 2),
        Nat.factorial_succ (2 * n + 1), Nat.factorial_succ n, pow_succ]
    calc 2 ^ n * 2 * ((n + 1) * n.factorial) * ((2 * n + 1 + 2) * (2 * n + 1).doubleFactorial)
        = (2 * n + 1 + 2) * (2 * n + 2) * (2 ^ n * n.factorial * (2 * n + 1).doubleFactorial) := by
          ring
      _ = (2 * n + 1 + 2) * (2 * n + 2) * (2 * n + 1).factorial := by rw [ih]
      _ = (2 * n + 1 + 1 + 1) * ((2 * n + 1 + 1) * (2 * n + 1).factorial) := by ring

private lemma norm_besselITerm_le (ℓ k : ℕ) (w : ℂ) :
    ‖w ^ k / ((besselDen ℓ k : ℕ) : ℂ)‖ ≤ ‖w‖ ^ k / (Nat.factorial k : ℝ) := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  refine div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg w) k) hfac_pos ?_
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have h3 : 1 ≤ Nat.doubleFactorial (2 * (ℓ + k) + 1) := doubleFactorial_pos' _
  have hnat : Nat.factorial k ≤ besselDen ℓ k := by
    unfold besselDen
    calc Nat.factorial k = 1 * Nat.factorial k * 1 := by ring
      _ ≤ 2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1) := by gcongr
  exact_mod_cast hnat

private lemma norm_besselIDerivTerm_le (ℓ k : ℕ) (w : ℂ) :
    ‖((ℓ + 2 * k + 1 : ℕ) : ℂ) * w ^ k / ((besselDen ℓ k : ℕ) : ℂ)‖ ≤
      ‖w‖ ^ k / (Nat.factorial k : ℝ) := by
  rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hden_pos : (0 : ℝ) < (besselDen ℓ k : ℝ) := by exact_mod_cast besselDen_pos ℓ k
  rw [div_le_div_iff₀ hden_pos hfac_pos]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have h2 : ℓ + 2 * k + 1 ≤ Nat.doubleFactorial (2 * (ℓ + k) + 1) :=
    le_trans (by omega) (le_doubleFactorial' (2 * (ℓ + k) + 1))
  have hnat : (ℓ + 2 * k + 1) * Nat.factorial k ≤ besselDen ℓ k := by
    unfold besselDen
    calc (ℓ + 2 * k + 1) * Nat.factorial k
        = 1 * Nat.factorial k * (ℓ + 2 * k + 1) := by ring
      _ ≤ 2 ^ k * Nat.factorial k * Nat.doubleFactorial (2 * (ℓ + k) + 1) := by gcongr
  have hreal : ((ℓ + 2 * k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) ≤ (besselDen ℓ k : ℝ) := by
    exact_mod_cast hnat
  calc ((ℓ + 2 * k + 1 : ℕ) : ℝ) * ‖w‖ ^ k * (Nat.factorial k : ℝ)
      = ‖w‖ ^ k * (((ℓ + 2 * k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) := by ring
    _ ≤ ‖w‖ ^ k * (besselDen ℓ k : ℝ) :=
      mul_le_mul_of_nonneg_left hreal (pow_nonneg (norm_nonneg w) k)

private lemma summable_besselISeries (ℓ : ℕ) (w : ℂ) :
    Summable (fun k : ℕ => w ^ k / ((besselDen ℓ k : ℕ) : ℂ)) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖w‖) (fun k => norm_besselITerm_le ℓ k w)

private lemma summable_besselIDerivSeries (ℓ : ℕ) (w : ℂ) :
    Summable (fun k : ℕ => ((ℓ + 2 * k + 1 : ℕ) : ℂ) * w ^ k / ((besselDen ℓ k : ℕ) : ℂ)) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖w‖)
    (fun k => norm_besselIDerivTerm_le ℓ k w)

/-- Exact first power-series identity:
`besselIDerivSeries ℓ w = (ℓ + 1) * besselISeries ℓ w + w * besselISeries (ℓ + 1) w`. -/
theorem besselIDerivSeries_eq (ℓ : ℕ) (w : ℂ) :
    besselIDerivSeries ℓ w =
      ((ℓ + 1 : ℕ) : ℂ) * besselISeries ℓ w + w * besselISeries (ℓ + 1) w := by
  change (∑' k : ℕ, ((ℓ + 2 * k + 1 : ℕ) : ℂ) * w ^ k / ((besselDen ℓ k : ℕ) : ℂ)) =
    ((ℓ + 1 : ℕ) : ℂ) * (∑' k : ℕ, w ^ k / ((besselDen ℓ k : ℕ) : ℂ)) +
    w * (∑' k : ℕ, w ^ k / ((besselDen (ℓ + 1) k : ℕ) : ℂ))
  have h1 : ((ℓ + 1 : ℕ) : ℂ) * (∑' k : ℕ, w ^ k / ((besselDen ℓ k : ℕ) : ℂ)) =
      ∑' k : ℕ, ((ℓ + 1 : ℕ) : ℂ) * w ^ k / ((besselDen ℓ k : ℕ) : ℂ) := by
    rw [← tsum_mul_left]
    congr 1; funext k; ring
  have h2 : w * (∑' k : ℕ, w ^ k / ((besselDen (ℓ + 1) k : ℕ) : ℂ)) =
      ∑' k : ℕ, ((2 * k : ℕ) : ℂ) * w ^ k / ((besselDen ℓ k : ℕ) : ℂ) := by
    rw [← tsum_mul_left]
    have hshift : (∑' k : ℕ, ((2 * k : ℕ) : ℂ) * w ^ k / ((besselDen ℓ k : ℕ) : ℂ)) =
        ((2 * 0 : ℕ) : ℂ) * w ^ 0 / ((besselDen ℓ 0 : ℕ) : ℂ) +
        ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℂ) * w ^ (k + 1) / ((besselDen ℓ (k + 1) : ℕ) : ℂ) := by
      have hsum : Summable (fun k : ℕ => ((2 * k : ℕ) : ℂ) * w ^ k / ((besselDen ℓ k : ℕ) : ℂ)) := by
        refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖w‖) (fun k => ?_)
        refine le_trans ?_ (norm_besselIDerivTerm_le ℓ k w)
        rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast,
            norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
        gcongr
        exact_mod_cast (by omega : 2 * k ≤ ℓ + 2 * k + 1)
      exact hsum.tsum_eq_zero_add
    rw [hshift]
    simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, zero_div, zero_add]
    congr 1; funext k
    rw [besselDen_succ_k ℓ k, Nat.cast_mul, pow_succ]
    have h2k : ((2 * (k + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : ((besselDen (ℓ + 1) k : ℕ) : ℂ) ≠ 0 := besselDen_ne_zero_complex (ℓ + 1) k
    field_simp [h2k, hd]
    push_cast; ring
  rw [h1, h2]
  have hs1 : Summable (fun k : ℕ => ((ℓ + 1 : ℕ) : ℂ) * w ^ k / ((besselDen ℓ k : ℕ) : ℂ)) := by
    have := (summable_besselISeries ℓ w).mul_left ((ℓ + 1 : ℕ) : ℂ)
    exact this.congr fun k => by ring
  have hs2 : Summable (fun k : ℕ => ((2 * k : ℕ) : ℂ) * w ^ k / ((besselDen ℓ k : ℕ) : ℂ)) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖w‖) (fun k => ?_)
    refine le_trans ?_ (norm_besselIDerivTerm_le ℓ k w)
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast,
        norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    gcongr
    exact_mod_cast (by omega : 2 * k ≤ ℓ + 2 * k + 1)
  rw [← hs1.tsum_add hs2]
  congr 1; funext k
  push_cast; ring

/-- Exact second power-series identity:
`besselIDerivSeries (ℓ + 1) w + (ℓ + 1) * besselISeries (ℓ + 1) w = besselISeries ℓ w`. -/
theorem besselIDerivSeries_succ_add (ℓ : ℕ) (w : ℂ) :
    besselIDerivSeries (ℓ + 1) w + ((ℓ + 1 : ℕ) : ℂ) * besselISeries (ℓ + 1) w =
      besselISeries ℓ w := by
  change (∑' k : ℕ, ((ℓ + 1 + 2 * k + 1 : ℕ) : ℂ) * w ^ k / ((besselDen (ℓ + 1) k : ℕ) : ℂ)) +
    ((ℓ + 1 : ℕ) : ℂ) * (∑' k : ℕ, w ^ k / ((besselDen (ℓ + 1) k : ℕ) : ℂ)) =
    ∑' k : ℕ, w ^ k / ((besselDen ℓ k : ℕ) : ℂ)
  have hmul : ((ℓ + 1 : ℕ) : ℂ) * (∑' k : ℕ, w ^ k / ((besselDen (ℓ + 1) k : ℕ) : ℂ)) =
      ∑' k : ℕ, ((ℓ + 1 : ℕ) : ℂ) * w ^ k / ((besselDen (ℓ + 1) k : ℕ) : ℂ) := by
    rw [← tsum_mul_left]
    congr 1; funext k; ring
  have hs1 := summable_besselIDerivSeries (ℓ + 1) w
  have hs2 : Summable (fun k : ℕ => ((ℓ + 1 : ℕ) : ℂ) * w ^ k / ((besselDen (ℓ + 1) k : ℕ) : ℂ)) :=
    ((summable_besselISeries (ℓ + 1) w).mul_left ((ℓ + 1 : ℕ) : ℂ)).congr fun k => by ring
  rw [hmul, ← hs1.tsum_add hs2]
  congr 1; funext k
  rw [besselDen_succ_ell ℓ k, Nat.cast_mul]
  have h1 : ((2 * (ℓ + k) + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((besselDen ℓ k : ℕ) : ℂ) ≠ 0 := besselDen_ne_zero_complex ℓ k
  field_simp [h1, h2]
  push_cast; ring

/-- Values at `w = 0`. -/
lemma besselISeries_zero (ℓ : ℕ) :
    besselISeries ℓ 0 = 1 / ((Nat.doubleFactorial (2 * ℓ + 1) : ℕ) : ℂ) := by
  unfold besselISeries
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

lemma besselISeries_zero_ne_zero (ℓ : ℕ) : besselISeries ℓ 0 ≠ 0 := by
  rw [besselISeries_zero]
  exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (doubleFactorial_pos' _).ne')

lemma besselIDerivSeries_zero (ℓ : ℕ) :
    besselIDerivSeries ℓ 0 =
      ((ℓ + 1 : ℕ) : ℂ) / ((Nat.doubleFactorial (2 * ℓ + 1) : ℕ) : ℂ) := by
  rw [besselIDerivSeries_eq, zero_mul, add_zero, besselISeries_zero]
  ring

/-- Complex derivative of `besselISeries ℓ`: `d/dw [besselISeries ℓ w] = (1/2) besselISeries (ℓ+1) w`. -/
theorem hasDerivAt_besselISeries (ℓ : ℕ) (w : ℂ) :
    HasDerivAt (besselISeries ℓ) ((1 / 2 : ℂ) * besselISeries (ℓ + 1) w) w := by
  let f : ℕ → ℂ → ℂ := fun k z => z ^ k / ((besselDen ℓ k : ℕ) : ℂ)
  let f' : ℕ → ℂ → ℂ := fun k z =>
    if k = 0 then 0 else ((k : ℕ) : ℂ) * z ^ (k - 1) / ((besselDen ℓ k : ℕ) : ℂ)
  set R : ℝ := ‖w‖ + 1
  have hR_pos : 0 < R := by positivity
  let u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else (1 / 2 : ℝ) * R ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)
  have hu_sum : Summable u := by
    have hshift : Summable (fun n : ℕ => u (n + 1)) := by
      have h := (Real.summable_pow_div_factorial R).mul_left (1 / 2 : ℝ)
      exact h.congr fun n => by simp [u]; ring
    exact (summable_nat_add_iff 1).mp hshift
  have hderiv : ∀ k : ℕ, ∀ z ∈ Metric.ball w 1, HasDerivAt (f k) (f' k z) z := by
    intro k z _
    cases k with
    | zero =>
      simp only [f, f', pow_zero, ↓reduceIte]
      exact hasDerivAt_const z _
    | succ m =>
      simp only [f, f', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact ((hasDerivAt_pow (m + 1) z).div_const _).congr_deriv (by push_cast; ring)
  have hbound : ∀ k : ℕ, ∀ z ∈ Metric.ball w 1, ‖f' k z‖ ≤ u k := by
    intro k z hz
    cases k with
    | zero => simp [f', u]
    | succ m =>
      simp only [f', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hzR : ‖z‖ ≤ R := by
        have hdist : ‖z - w‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have := norm_sub_norm_le z w
        linarith
      rw [besselDen_succ_k ℓ m, Nat.cast_mul, Nat.cast_mul]
      have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hd_ne : ((besselDen (ℓ + 1) m : ℕ) : ℂ) ≠ 0 := besselDen_ne_zero_complex (ℓ + 1) m
      have hsimp : ((m + 1 : ℕ) : ℂ) * z ^ m /
          (((2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * ((besselDen (ℓ + 1) m : ℕ) : ℂ)) =
          (1 / 2 : ℂ) * (z ^ m / ((besselDen (ℓ + 1) m : ℕ) : ℂ)) := by
        field_simp [hm_ne, hd_ne]
        push_cast; ring
      rw [hsimp, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      calc (1 / 2 : ℝ) * ‖z ^ m / ((besselDen (ℓ + 1) m : ℕ) : ℂ)‖
          ≤ (1 / 2 : ℝ) * (‖z‖ ^ m / (Nat.factorial m : ℝ)) :=
            mul_le_mul_of_nonneg_left (norm_besselITerm_le (ℓ + 1) m z) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (R ^ m / (Nat.factorial m : ℝ)) := by
            gcongr
        _ = (1 / 2 : ℝ) * R ^ m / (Nat.factorial m : ℝ) := by ring
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f') (u := u)
    (t := Metric.ball w 1) hu_sum Metric.isOpen_ball (convex_ball w 1).isPreconnected
    hderiv hbound (Metric.mem_ball_self zero_lt_one) (summable_besselISeries ℓ w)
    (Metric.mem_ball_self zero_lt_one)
  have hsum_f' : (∑' k : ℕ, f' k w) = (1 / 2 : ℂ) * besselISeries (ℓ + 1) w := by
    have hsf' : Summable (fun k : ℕ => f' k w) :=
      Summable.of_norm_bounded hu_sum (fun k => hbound k w (Metric.mem_ball_self zero_lt_one))
    rw [hsf'.tsum_eq_zero_add]
    simp only [f', ↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
    change (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * w ^ m / ((besselDen ℓ (m + 1) : ℕ) : ℂ)) =
      (1 / 2 : ℂ) * ∑' m : ℕ, w ^ m / ((besselDen (ℓ + 1) m : ℕ) : ℂ)
    rw [← tsum_mul_left]
    congr 1; funext m
    rw [besselDen_succ_k ℓ m, Nat.cast_mul, Nat.cast_mul]
    have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hd_ne : ((besselDen (ℓ + 1) m : ℕ) : ℂ) ≠ 0 := besselDen_ne_zero_complex (ℓ + 1) m
    field_simp [hm_ne, hd_ne]
    push_cast; ring
  rw [hsum_f'] at htsum_deriv
  exact htsum_deriv

theorem differentiable_besselISeries (ℓ : ℕ) : Differentiable ℂ (besselISeries ℓ) :=
  fun w => (hasDerivAt_besselISeries ℓ w).differentiableAt

theorem continuous_besselISeries (ℓ : ℕ) : Continuous (besselISeries ℓ) :=
  (differentiable_besselISeries ℓ).continuous

theorem differentiable_besselIDerivSeries (ℓ : ℕ) : Differentiable ℂ (besselIDerivSeries ℓ) := by
  have heq : besselIDerivSeries ℓ = fun w =>
      ((ℓ + 1 : ℕ) : ℂ) * besselISeries ℓ w + w * besselISeries (ℓ + 1) w :=
    funext (besselIDerivSeries_eq ℓ)
  rw [heq]
  exact ((differentiable_const _).mul (differentiable_besselISeries ℓ)).add
    (differentiable_id.mul (differentiable_besselISeries (ℓ + 1)))

theorem continuous_besselIDerivSeries (ℓ : ℕ) : Continuous (besselIDerivSeries ℓ) :=
  (differentiable_besselIDerivSeries ℓ).continuous

/-- Conjugate symmetry of `besselISeries` and `besselIDerivSeries`. -/
lemma besselISeries_conj (ℓ : ℕ) (w : ℂ) :
    besselISeries ℓ (star w) = star (besselISeries ℓ w) := by
  change (∑' k : ℕ, (star w) ^ k / ((besselDen ℓ k : ℕ) : ℂ)) =
    Complex.conjCLE (∑' k : ℕ, w ^ k / ((besselDen ℓ k : ℕ) : ℂ))
  rw [Complex.conjCLE.map_tsum]
  congr 1; funext k
  simp [map_div₀, map_pow]

lemma besselIDerivSeries_conj (ℓ : ℕ) (w : ℂ) :
    besselIDerivSeries ℓ (star w) = star (besselIDerivSeries ℓ w) := by
  rw [besselIDerivSeries_eq, besselIDerivSeries_eq, besselISeries_conj, besselISeries_conj]
  simp [star_add, star_mul', star_natCast]

/-! #### Radial ODE Integration by Parts & Strict Positive-Realness of `ohmicMieTEAdmittance` -/

/-- Auxiliary radial `L^2` energy integral `I_0(ℓ, w) = ∫_0^1 ‖r^{ℓ+1} besselISeries ℓ (w r^2)‖^2 dr`. -/
noncomputable def besselRadialL2 (ℓ : ℕ) (w : ℂ) : ℝ :=
  ∫ r in (0 : ℝ)..1, ‖((r : ℂ) ^ (ℓ + 1)) * besselISeries ℓ (w * (r : ℂ) ^ 2)‖ ^ 2

private lemma continuous_besselRadialL2 (ℓ : ℕ) : Continuous (besselRadialL2 ℓ) := by
  unfold besselRadialL2
  have hjoint : Continuous (fun p : ℂ × ℝ =>
      ‖((p.2 : ℂ) ^ (ℓ + 1)) * besselISeries ℓ (p.1 * (p.2 : ℂ) ^ 2)‖ ^ 2) := by
    refine (((Complex.continuous_ofReal.comp continuous_snd).pow (ℓ + 1)).mul
      ((continuous_besselISeries ℓ).comp
        (continuous_fst.mul ((Complex.continuous_ofReal.comp continuous_snd).pow 2)))).norm.pow 2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1

private lemma besselRadialL2_pos (ℓ : ℕ) (w : ℂ) : 0 < besselRadialL2 ℓ w := by
  unfold besselRadialL2
  let g : ℝ → ℝ := fun r => ‖((r : ℂ) ^ (ℓ + 1)) * besselISeries ℓ (w * (r : ℂ) ^ 2)‖ ^ 2
  have hg_cont : Continuous g :=
    ((Complex.continuous_ofReal.pow (ℓ + 1)).mul
      ((continuous_besselISeries ℓ).comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))).norm.pow 2
  -- Near r = 0, besselISeries ℓ (w r^2) ≠ 0 since besselISeries ℓ 0 ≠ 0
  have hcont_at0 : ContinuousAt (fun r : ℝ => besselISeries ℓ (w * (r : ℂ) ^ 2)) (0 : ℝ) :=
    ((continuous_besselISeries ℓ).comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))).continuousAt
  have hne0 : (fun r : ℝ => besselISeries ℓ (w * (r : ℂ) ^ 2)) (0 : ℝ) ≠ 0 := by
    simpa using besselISeries_zero_ne_zero ℓ
  have hev : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), besselISeries ℓ (w * (r : ℂ) ^ 2) ≠ 0 :=
    hcont_at0.eventually (isOpen_ne.mem_nhds hne0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_ne⟩ := hev
  set c : ℝ := min (δ / 2) (1 / 2)
  have hc_pos : 0 < c := lt_min (half_pos hδ) (by norm_num)
  have hc_le1 : c ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hc_lt_δ : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]
    calc c ≤ δ / 2 := min_le_left _ _
      _ < δ := half_lt_self hδ
  have hgc_pos : 0 < g c := by
    have h1 : ((c : ℂ) ^ (ℓ + 1)) * besselISeries ℓ (w * (c : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc_pos.ne')) (hδ_ne hc_lt_δ)
    exact sq_pos_of_pos (norm_pos_iff.mpr h1)
  exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hg_cont.continuousOn
    (fun r _ => sq_nonneg _) ⟨c, ⟨hc_pos.le, hc_le1⟩, hgc_pos⟩

/-- Radial integration-by-parts energy identity for `ℓ ≥ 1` and every `w : ℂ`:
`besselIDerivSeries ℓ w * star (besselISeries ℓ w) = A(w) + w * I_0(ℓ, w)` with `A(w) ≥ 0`. -/
private lemma bessel_radial_energy_identity (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (w : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧
      besselIDerivSeries ℓ w * star (besselISeries ℓ w) =
        (A : ℂ) + w * ((besselRadialL2 ℓ w : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  let u : ℝ → ℂ := fun r => (r : ℂ) ^ (m + 2) * besselISeries (m + 1) (w * (r : ℂ) ^ 2)
  let u' : ℝ → ℂ := fun r => (r : ℂ) ^ (m + 1) * besselIDerivSeries (m + 1) (w * (r : ℂ) ^ 2)
  let u'' : ℝ → ℂ := fun r =>
    (((m + 1) * (m + 2) : ℕ) : ℂ) * (r : ℂ) ^ m * besselISeries (m + 1) (w * (r : ℂ) ^ 2) +
    w * u r
  have hofReal : ∀ r : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) r := fun r =>
    Complex.ofRealCLM.hasDerivAt
  have hcomp_bessel : ∀ (n : ℕ) (r : ℝ),
      HasDerivAt (fun t : ℝ => besselISeries n (w * (t : ℂ) ^ 2))
        (w * (r : ℂ) * besselISeries (n + 1) (w * (r : ℂ) ^ 2)) r := by
    intro n r
    have hinner : HasDerivAt (fun t : ℝ => w * (t : ℂ) ^ 2) (w * (2 * (r : ℂ))) r := by
      have hsq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (r : ℂ)) r := by
        simpa using (hasDerivAt_pow 2 (r : ℂ)).comp_ofReal
      exact (hsq.const_mul w)
    have houter := (hasDerivAt_besselISeries n (w * (r : ℂ) ^ 2)).comp r hinner
    refine houter.congr_deriv ?_
    ring
  have hu_deriv : ∀ r : ℝ, HasDerivAt u (u' r) r := by
    intro r
    have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (m + 2))
        (((m + 2 : ℕ) : ℂ) * (r : ℂ) ^ (m + 1)) r := by
      simpa using (hasDerivAt_pow (m + 2) (r : ℂ)).comp_ofReal
    have hmul := hpow.mul (hcomp_bessel (m + 1) r)
    refine hmul.congr_deriv ?_
    simp only [u']
    rw [besselIDerivSeries_eq (m + 1) (w * (r : ℂ) ^ 2)]
    push_cast; ring
  have hu'_deriv : ∀ r : ℝ, HasDerivAt u' (u'' r) r := by
    intro r
    have hu'_eq : u' = fun t : ℝ =>
        (t : ℂ) ^ (m + 1) * (((m + 2 : ℕ) : ℂ) * besselISeries (m + 1) (w * (t : ℂ) ^ 2) +
          w * (t : ℂ) ^ 2 * besselISeries (m + 2) (w * (t : ℂ) ^ 2)) := by
      funext t; simp only [u', besselIDerivSeries_eq]
    rw [hu'_eq]
    have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (r : ℂ) ^ m) r := by
      simpa using (hasDerivAt_pow (m + 1) (r : ℂ)).comp_ofReal
    have h1 : HasDerivAt (fun t : ℝ => ((m + 2 : ℕ) : ℂ) * besselISeries (m + 1) (w * (t : ℂ) ^ 2))
        (((m + 2 : ℕ) : ℂ) * (w * (r : ℂ) * besselISeries (m + 2) (w * (r : ℂ) ^ 2))) r :=
      (hcomp_bessel (m + 1) r).const_mul _
    have hsq : HasDerivAt (fun t : ℝ => w * (t : ℂ) ^ 2) (w * (2 * (r : ℂ))) r := by
      have := (hasDerivAt_pow 2 (r : ℂ)).comp_ofReal
      exact (by simpa using this : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (r : ℂ)) r).const_mul w
    have h2 : HasDerivAt (fun t : ℝ => w * (t : ℂ) ^ 2 * besselISeries (m + 2) (w * (t : ℂ) ^ 2))
        (w * (2 * (r : ℂ)) * besselISeries (m + 2) (w * (r : ℂ) ^ 2) +
          w * (r : ℂ) ^ 2 * (w * (r : ℂ) * besselISeries (m + 3) (w * (r : ℂ) ^ 2))) r :=
      hsq.mul (hcomp_bessel (m + 2) r)
    have hmul := hpow.mul (h1.add h2)
    refine hmul.congr_deriv ?_
    -- Eliminate w r^2 besselISeries (m + 3) using the two recurrence identities:
    -- besselISeries (m+1) z = besselIDerivSeries (m+2) z + (m+2) besselISeries (m+2) z
    --   = (2m+5) besselISeries (m+2) z + z besselISeries (m+3) z
    have hrec : w * (r : ℂ) ^ 2 * besselISeries (m + 3) (w * (r : ℂ) ^ 2) =
        besselISeries (m + 1) (w * (r : ℂ) ^ 2) -
          (2 * (m : ℂ) + 5) * besselISeries (m + 2) (w * (r : ℂ) ^ 2) := by
      have ha := besselIDerivSeries_succ_add (m + 1) (w * (r : ℂ) ^ 2)
      have hb := besselIDerivSeries_eq (m + 2) (w * (r : ℂ) ^ 2)
      change besselIDerivSeries (m + 2) (w * (r : ℂ) ^ 2) +
          ((m + 2 : ℕ) : ℂ) * besselISeries (m + 2) (w * (r : ℂ) ^ 2) =
        besselISeries (m + 1) (w * (r : ℂ) ^ 2) at ha
      change besselIDerivSeries (m + 2) (w * (r : ℂ) ^ 2) =
        ((m + 3 : ℕ) : ℂ) * besselISeries (m + 2) (w * (r : ℂ) ^ 2) +
          w * (r : ℂ) ^ 2 * besselISeries (m + 3) (w * (r : ℂ) ^ 2) at hb
      push_cast at ha hb
      linear_combination ha - hb
    dsimp only [u'', u, Pi.add_apply]
    have hstep : w * (r : ℂ) ^ 2 * (w * (r : ℂ) * besselISeries (m + 3) (w * (r : ℂ) ^ 2)) =
        w * (r : ℂ) * (w * (r : ℂ) ^ 2 * besselISeries (m + 3) (w * (r : ℂ) ^ 2)) := by ring
    rw [hstep, hrec]
    push_cast; ring
  -- Differentiate F(r) = u'(r) * star (u(r))
  let F : ℝ → ℂ := fun r => u' r * star (u r)
  let aIntegrand : ℝ → ℝ := fun r =>
    (((m + 1) * (m + 2) : ℕ) : ℝ) * r ^ (2 * m + 2) *
      ‖besselISeries (m + 1) (w * (r : ℂ) ^ 2)‖ ^ 2 + ‖u' r‖ ^ 2
  let i0Integrand : ℝ → ℝ := fun r => ‖u r‖ ^ 2
  have hF_deriv : ∀ r : ℝ, HasDerivAt F
      ((aIntegrand r : ℂ) + w * (i0Integrand r : ℂ)) r := by
    intro r
    have hstar : HasDerivAt (fun t : ℝ => star (u t)) (star (u' r)) r := by
      have h1 : (fun t : ℝ => star (u t)) = fun t => Complex.conjCLE (u t) := rfl
      rw [h1]
      exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hu_deriv r)
    have hprod := (hu'_deriv r).mul hstar
    refine hprod.congr_deriv ?_
    have hzstar : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : u' r * star (u' r) = ((‖u' r‖ ^ 2 : ℝ) : ℂ) := hzstar (u' r)
    have h2 : u r * star (u r) = ((‖u r‖ ^ 2 : ℝ) : ℂ) := hzstar (u r)
    have h3 : (r : ℂ) ^ m * besselISeries (m + 1) (w * (r : ℂ) ^ 2) * star (u r) =
        ((r ^ (2 * m + 2) * ‖besselISeries (m + 1) (w * (r : ℂ) ^ 2)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [u, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
      have hpow : (r : ℂ) ^ m * (r : ℂ) ^ (m + 2) = ((r ^ (2 * m + 2) : ℝ) : ℂ) := by
        rw [← pow_add, show m + (m + 2) = 2 * m + 2 by omega]; push_cast; rfl
      calc (r : ℂ) ^ m * besselISeries (m + 1) (w * (r : ℂ) ^ 2) *
            ((r : ℂ) ^ (m + 2) * starRingEnd ℂ (besselISeries (m + 1) (w * (r : ℂ) ^ 2)))
          = ((r : ℂ) ^ m * (r : ℂ) ^ (m + 2)) *
            (besselISeries (m + 1) (w * (r : ℂ) ^ 2) *
              star (besselISeries (m + 1) (w * (r : ℂ) ^ 2))) := by
            simp only [Complex.star_def]; ring
        _ = ((r ^ (2 * m + 2) : ℝ) : ℂ) *
            ((‖besselISeries (m + 1) (w * (r : ℂ) ^ 2)‖ ^ 2 : ℝ) : ℂ) := by
            rw [hpow, hzstar]
        _ = _ := by push_cast; ring
    dsimp only [u'', aIntegrand, i0Integrand]
    rw [add_mul, mul_assoc ((((m + 1) * (m + 2) : ℕ) : ℂ)),
        mul_assoc ((((m + 1) * (m + 2) : ℕ) : ℂ)), h3, mul_assoc w, h2, h1]
    push_cast; ring
  have ha_cont : Continuous aIntegrand := by
    refine ((continuous_const.mul (continuous_pow (2 * m + 2))).mul
      (((continuous_besselISeries (m + 1)).comp
        (continuous_const.mul (Complex.continuous_ofReal.pow 2))).norm.pow 2)).add ?_
    exact ((Complex.continuous_ofReal.pow (m + 1)).mul
      ((continuous_besselIDerivSeries (m + 1)).comp
        (continuous_const.mul (Complex.continuous_ofReal.pow 2)))).norm.pow 2
  have hi0_cont : Continuous i0Integrand :=
    ((Complex.continuous_ofReal.pow (m + 2)).mul
      ((continuous_besselISeries (m + 1)).comp
        (continuous_const.mul (Complex.continuous_ofReal.pow 2)))).norm.pow 2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hF_deriv r)
    (((Complex.continuous_ofReal.comp ha_cont).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hi0_cont))).intervalIntegrable 0 1)
  have hF0 : F 0 = 0 := by simp [F, u, u']
  have hF1 : F 1 = besselIDerivSeries (m + 1) w * star (besselISeries (m + 1) w) := by
    simp [F, u, u']
  rw [hF1, hF0, sub_zero] at hFTC
  rw [intervalIntegral.integral_add
      (f := fun r => (aIntegrand r : ℂ)) (g := fun r => w * (i0Integrand r : ℂ))
      ((Complex.continuous_ofReal.comp ha_cont).intervalIntegrable 0 1)
      ((continuous_const.mul (Complex.continuous_ofReal.comp hi0_cont)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal] at hFTC
  refine ⟨∫ r in (0 : ℝ)..1, aIntegrand r, ?_, ?_⟩
  · exact intervalIntegral.integral_nonneg (by norm_num) (fun r hr => by
      dsimp only [aIntegrand]
      have hr0 : 0 ≤ r := hr.1
      positivity)
  · rw [← hFTC]
    rfl

/-- Strict positive-real lower bound on `ohmicMieTEAdmittance ℓ σ s` for all `ℓ ≥ 1`, `σ > 0`,
and `s ∈ {Re s ≥ 0, s ≠ 0}`, simultaneously proving `besselISeries ℓ (s^2 + σ s) ≠ 0`. -/
theorem ohmicMieTEAdmittance_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (σ : ℝ) (hσ : 0 < σ)
    (s : ℂ) (hs_re : 0 ≤ s.re) (hs0 : s ≠ 0) :
    besselISeries ℓ (s ^ 2 + (σ : ℂ) * s) ≠ 0 ∧
      σ * besselRadialL2 ℓ (s ^ 2 + (σ : ℂ) * s) /
        ‖besselISeries ℓ (s ^ 2 + (σ : ℂ) * s)‖ ^ 2 ≤
        (ohmicMieTEAdmittance ℓ σ s).re := by
  set w : ℂ := s ^ 2 + (σ : ℂ) * s
  obtain ⟨A, hA_nonneg, hid⟩ := bessel_radial_energy_identity ℓ hℓ w
  have hdiv_s : (besselIDerivSeries ℓ w / s) * star (besselISeries ℓ w) =
      (A : ℂ) * s⁻¹ + (s + (σ : ℂ)) * ((besselRadialL2 ℓ w : ℝ) : ℂ) := by
    have h1 := congrArg (fun z : ℂ => z / s) hid
    have hws : w / s = s + (σ : ℂ) := by
      simp only [w]; field_simp [hs0]
    calc (besselIDerivSeries ℓ w / s) * star (besselISeries ℓ w)
        = (besselIDerivSeries ℓ w * star (besselISeries ℓ w)) / s := by ring
      _ = ((A : ℂ) + w * ((besselRadialL2 ℓ w : ℝ) : ℂ)) / s := h1
      _ = (A : ℂ) * s⁻¹ + (w / s) * ((besselRadialL2 ℓ w : ℝ) : ℂ) := by ring
      _ = (A : ℂ) * s⁻¹ + (s + (σ : ℂ)) * ((besselRadialL2 ℓ w : ℝ) : ℂ) := by rw [hws]
  have hre : ((besselIDerivSeries ℓ w / s) * star (besselISeries ℓ w)).re =
      A * (s⁻¹).re + (s.re + σ) * besselRadialL2 ℓ w := by
    rw [hdiv_s, Complex.add_re, Complex.re_ofReal_mul, Complex.mul_re]
    simp
  have hs_inv_nonneg : 0 ≤ (s⁻¹).re := by
    rw [Complex.inv_re]
    exact div_nonneg hs_re (Complex.normSq_nonneg s)
  have hI0_pos : 0 < besselRadialL2 ℓ w := besselRadialL2_pos ℓ w
  have hre_ge : σ * besselRadialL2 ℓ w ≤
      ((besselIDerivSeries ℓ w / s) * star (besselISeries ℓ w)).re := by
    rw [hre]
    nlinarith
  have hI_ne : besselISeries ℓ w ≠ 0 := by
    intro h0
    rw [h0, star_zero, mul_zero, Complex.zero_re] at hre_ge
    nlinarith
  refine ⟨hI_ne, ?_⟩
  have hY_re : (ohmicMieTEAdmittance ℓ σ s).re =
      ((besselIDerivSeries ℓ w / s) * star (besselISeries ℓ w)).re /
        ‖besselISeries ℓ w‖ ^ 2 := by
    unfold ohmicMieTEAdmittance
    change (besselIDerivSeries ℓ w / (s * besselISeries ℓ w)).re = _
    have heq : besselIDerivSeries ℓ w / (s * besselISeries ℓ w) =
        (besselIDerivSeries ℓ w / s) * star (besselISeries ℓ w) /
          ((‖besselISeries ℓ w‖ ^ 2 : ℝ) : ℂ) := by
      have hnsq : ((‖besselISeries ℓ w‖ ^ 2 : ℝ) : ℂ) =
          besselISeries ℓ w * star (besselISeries ℓ w) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnsq]
      have hstar_ne : star (besselISeries ℓ w) ≠ 0 := star_ne_zero.mpr hI_ne
      field_simp [hs0, hI_ne, hstar_ne]
    rw [heq, Complex.div_ofReal_re]
  rw [hY_re]
  exact div_le_div_of_nonneg_right hre_ge (sq_nonneg _)

theorem ohmicMieTEAdmittance_re_pos (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (σ : ℝ) (hσ : 0 < σ)
    (s : ℂ) (hs_re : 0 ≤ s.re) (hs0 : s ≠ 0) :
    0 < (ohmicMieTEAdmittance ℓ σ s).re := by
  obtain ⟨hI_ne, hlb⟩ := ohmicMieTEAdmittance_lower_bound ℓ hℓ σ hσ s hs_re hs0
  have hpos : 0 < σ * besselRadialL2 ℓ (s ^ 2 + (σ : ℂ) * s) /
      ‖besselISeries ℓ (s ^ 2 + (σ : ℂ) * s)‖ ^ 2 :=
    div_pos (mul_pos hσ (besselRadialL2_pos ℓ _)) (sq_pos_of_pos (norm_pos_iff.mpr hI_ne))
  exact lt_of_lt_of_le hpos hlb

theorem ohmicMieTEAdmittance_differentiableOn (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (σ : ℝ) (hσ : 0 < σ) :
    DifferentiableOn ℂ (ohmicMieTEAdmittance ℓ σ) rightHalfPlane := by
  have hw : Differentiable ℂ (fun s : ℂ => s ^ 2 + (σ : ℂ) * s) :=
    (differentiable_pow 2).add ((differentiable_const _).mul differentiable_id)
  unfold ohmicMieTEAdmittance
  refine DifferentiableOn.div
    ((differentiable_besselIDerivSeries ℓ).comp hw).differentiableOn
    (differentiable_id.mul ((differentiable_besselISeries ℓ).comp hw)).differentiableOn ?_
  intro s hs
  have hs0 : s ≠ 0 := by intro h; simp [rightHalfPlane, h] at hs
  exact mul_ne_zero hs0 (ohmicMieTEAdmittance_lower_bound ℓ hℓ σ hσ s (le_of_lt hs) hs0).1

theorem ohmicMieTEAdmittance_continuousOn (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (σ : ℝ) (hσ : 0 < σ) :
    ContinuousOn (ohmicMieTEAdmittance ℓ σ) {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} := by
  have hw : Continuous (fun s : ℂ => s ^ 2 + (σ : ℂ) * s) :=
    (continuous_pow 2).add (continuous_const.mul continuous_id)
  unfold ohmicMieTEAdmittance
  refine ContinuousOn.div
    ((continuous_besselIDerivSeries ℓ).comp hw).continuousOn
    (continuous_id.mul ((continuous_besselISeries ℓ).comp hw)).continuousOn ?_
  intro s hs
  exact mul_ne_zero hs.2 (ohmicMieTEAdmittance_lower_bound ℓ hℓ σ hσ s hs.1 hs.2).1

theorem ohmicMieTEAdmittance_conj (ℓ : ℕ) (σ : ℝ) (s : ℂ) :
    ohmicMieTEAdmittance ℓ σ (star s) = star (ohmicMieTEAdmittance ℓ σ s) := by
  unfold ohmicMieTEAdmittance
  have hw : (star s) ^ 2 + (σ : ℂ) * star s = star (s ^ 2 + (σ : ℂ) * s) := by
    simp [star_add, star_mul', star_pow]
  rw [hw, besselIDerivSeries_conj, besselISeries_conj]
  simp [star_div₀, star_mul']

/-- Low-frequency limit: `s * ohmicMieTEAdmittance ℓ σ s → ℓ + 1` as `s → 0⁺`. -/
theorem ohmicMieTEAdmittance_low_freq (ℓ : ℕ) (σ : ℝ) :
    Tendsto (fun s : ℝ => (s : ℂ) * ohmicMieTEAdmittance ℓ σ (s : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (((ℓ + 1 : ℕ) : ℂ))) := by
  have hw_cont : Continuous (fun s : ℝ => (s : ℂ) ^ 2 + (σ : ℂ) * (s : ℂ)) :=
    (Complex.continuous_ofReal.pow 2).add (continuous_const.mul Complex.continuous_ofReal)
  have hrat_cont : ContinuousAt
      (fun s : ℝ => besselIDerivSeries ℓ ((s : ℂ) ^ 2 + (σ : ℂ) * (s : ℂ)) /
        besselISeries ℓ ((s : ℂ) ^ 2 + (σ : ℂ) * (s : ℂ))) 0 := by
    refine ContinuousAt.div ((continuous_besselIDerivSeries ℓ).comp hw_cont).continuousAt
      ((continuous_besselISeries ℓ).comp hw_cont).continuousAt ?_
    simpa using besselISeries_zero_ne_zero ℓ
  have hval : besselIDerivSeries ℓ (((0 : ℝ) : ℂ) ^ 2 + (σ : ℂ) * ((0 : ℝ) : ℂ)) /
      besselISeries ℓ (((0 : ℝ) : ℂ) ^ 2 + (σ : ℂ) * ((0 : ℝ) : ℂ)) = ((ℓ + 1 : ℕ) : ℂ) := by
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, besselIDerivSeries_zero, besselISeries_zero]
    have hd : ((Nat.doubleFactorial (2 * ℓ + 1) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (doubleFactorial_pos' _).ne'
    field_simp [hd]
  have hlim := hrat_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hs).ne'
  unfold ohmicMieTEAdmittance
  field_simp [hs0]

/-- Compact-ball uniform lower bound: for any `R ≥ 0`, there exists `c > 0` such that
`c * σ ≤ (ohmicMieTEAdmittance ℓ σ s).re` whenever `‖s^2 + σ s‖ ≤ R`. -/
private lemma ohmicMieTEAdmittance_compact_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (σ : ℝ) (s : ℂ), 0 < σ → 0 ≤ s.re → s ≠ 0 →
      ‖s ^ 2 + (σ : ℂ) * s‖ ≤ R → c * σ ≤ (ohmicMieTEAdmittance ℓ σ s).re := by
  have hne : (Metric.closedBall (0 : ℂ) R).Nonempty := ⟨0, by simp [hR]⟩
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨w0, _, hw0_min⟩ := hcomp.exists_isMinOn hne (continuous_besselRadialL2 ℓ).continuousOn
  obtain ⟨w1, _, hw1_max⟩ := hcomp.exists_isMaxOn hne
    (continuous_besselISeries ℓ).norm.continuousOn
  set c0 : ℝ := besselRadialL2 ℓ w0
  set M0 : ℝ := max (‖besselISeries ℓ w1‖) 1
  have hc0 : 0 < c0 := besselRadialL2_pos ℓ w0
  have hM0 : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c0 / M0 ^ 2, div_pos hc0 (sq_pos_of_pos hM0), ?_⟩
  intro σ s hσ hs_re hs0 hball
  have hw_mem : s ^ 2 + (σ : ℂ) * s ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hball
  obtain ⟨hI_ne, hlb⟩ := ohmicMieTEAdmittance_lower_bound ℓ hℓ σ hσ s hs_re hs0
  have hI0_ge : c0 ≤ besselRadialL2 ℓ (s ^ 2 + (σ : ℂ) * s) := hw0_min hw_mem
  have hI_le : ‖besselISeries ℓ (s ^ 2 + (σ : ℂ) * s)‖ ≤ M0 :=
    le_trans (hw1_max hw_mem) (le_max_left _ _)
  have hI_sq_pos : 0 < ‖besselISeries ℓ (s ^ 2 + (σ : ℂ) * s)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hI_ne)
  have hI_sq_le : ‖besselISeries ℓ (s ^ 2 + (σ : ℂ) * s)‖ ^ 2 ≤ M0 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hI_le 2
  calc (c0 / M0 ^ 2) * σ
      = σ * c0 / M0 ^ 2 := by ring
    _ ≤ σ * besselRadialL2 ℓ (s ^ 2 + (σ : ℂ) * s) / M0 ^ 2 := by gcongr
    _ ≤ σ * besselRadialL2 ℓ (s ^ 2 + (σ : ℂ) * s) /
          ‖besselISeries ℓ (s ^ 2 + (σ : ℂ) * s)‖ ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hσ.le (besselRadialL2_pos ℓ _).le) hI_sq_pos hI_sq_le
    _ ≤ (ohmicMieTEAdmittance ℓ σ s).re := hlb

/-! #### Large-`|z|` Sector Asymptotic via 3-Term Recurrence Induction on `ℓ` -/

private lemma besselISeries_zero_eq_sinh (z : ℂ) :
    z * besselISeries 0 (z ^ 2) = Complex.sinh z := by
  rw [Complex.sinh_eq_tsum]
  change z * (∑' k : ℕ, (z ^ 2) ^ k / ((besselDen 0 k : ℕ) : ℂ)) = _
  rw [← tsum_mul_left]
  congr 1; funext k
  rw [besselDen_zero_ell k, ← pow_mul, pow_succ]
  ring

private lemma besselIDerivSeries_zero_eq_cosh (z : ℂ) :
    besselIDerivSeries 0 (z ^ 2) = Complex.cosh z := by
  rw [Complex.cosh_eq_tsum]
  change (∑' k : ℕ, ((0 + 2 * k + 1 : ℕ) : ℂ) * (z ^ 2) ^ k / ((besselDen 0 k : ℕ) : ℂ)) = _
  congr 1; funext k
  rw [besselDen_zero_ell k, zero_add, Nat.factorial_succ, Nat.cast_mul, ← pow_mul]
  have h1 : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (Nat.factorial (2 * k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2]

/-- Uniform large-`|z|` asymptotic of `besselIDerivSeries ℓ (z^2) / (z * besselISeries ℓ (z^2)) → 1`
in the sector `{z | 0 < z.re ∧ |z.im| ≤ 3 * z.re}`, proved by induction on `ℓ`. -/
theorem bessel_ratio_large_z (ℓ : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ z : ℂ, 0 < z.re → |z.im| ≤ 3 * z.re → M ≤ ‖z‖ →
        besselISeries ℓ (z ^ 2) ≠ 0 ∧
        ‖besselIDerivSeries ℓ (z ^ 2) / (z * besselISeries ℓ (z ^ 2)) - 1‖ ≤ ε := by
  induction ℓ with
  | zero =>
    intro ε hε
    set M : ℝ := max 2 (2 * Real.log (4 / ε) + 2)
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine ⟨M, hM_pos, ?_⟩
    intro z hz_re hz_sec hz_norm
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz_re
    have hnorm_sq : ‖z‖ ^ 2 ≤ 10 * z.re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have him : z.im ^ 2 ≤ (3 * z.re) ^ 2 := by
        have := abs_le.mp hz_sec
        nlinarith
      nlinarith
    have hzre_ge : ‖z‖ / 4 ≤ z.re := by
      nlinarith [norm_nonneg z]
    have hexp_norm : ‖Complex.exp (-2 * z)‖ ≤ Real.exp (-‖z‖ / 2) := by
      rw [Complex.norm_exp]
      have hre : (-2 * z).re = -2 * z.re := by simp
      rw [hre]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp_le_half : ‖Complex.exp (-2 * z)‖ ≤ 1 / 2 := by
      have hz2 : 2 ≤ ‖z‖ := le_trans (le_max_left _ _) hz_norm
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
      exact le_trans hexp_norm (le_trans (Real.exp_le_exp.mpr (by linarith)) he1)
    have h1sub_ge : 1 / 2 ≤ ‖1 - Complex.exp (-2 * z)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (Complex.exp (-2 * z))
      simp only [norm_one] at this
      linarith
    have h1sub_ne : 1 - Complex.exp (-2 * z) ≠ 0 := by
      intro h; rw [h, norm_zero] at h1sub_ge; linarith
    have hsinh_eq : Complex.sinh z = Complex.exp z * (1 - Complex.exp (-2 * z)) / 2 := by
      unfold Complex.sinh
      have h1 : Complex.exp z * Complex.exp (-2 * z) = Complex.exp (-z) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [mul_sub, mul_one, h1]
    have hcosh_eq : Complex.cosh z = Complex.exp z * (1 + Complex.exp (-2 * z)) / 2 := by
      unfold Complex.cosh
      have h1 : Complex.exp z * Complex.exp (-2 * z) = Complex.exp (-z) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [mul_add, mul_one, h1]
    have hsinh_ne : Complex.sinh z ≠ 0 := by
      rw [hsinh_eq]
      exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero z) h1sub_ne) (by norm_num)
    have hI0_ne : besselISeries 0 (z ^ 2) ≠ 0 := by
      intro h0
      apply hsinh_ne
      rw [← besselISeries_zero_eq_sinh, h0, mul_zero]
    refine ⟨hI0_ne, ?_⟩
    have hrat : besselIDerivSeries 0 (z ^ 2) / (z * besselISeries 0 (z ^ 2)) - 1 =
        2 * Complex.exp (-2 * z) / (1 - Complex.exp (-2 * z)) := by
      rw [besselIDerivSeries_zero_eq_cosh, besselISeries_zero_eq_sinh, hcosh_eq, hsinh_eq]
      have hexp_ne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
      have h1 : Complex.exp z * (1 + Complex.exp (-2 * z)) / 2 /
          (Complex.exp z * (1 - Complex.exp (-2 * z)) / 2) =
          (1 + Complex.exp (-2 * z)) / (1 - Complex.exp (-2 * z)) := by
        field_simp [hexp_ne, h1sub_ne]
      rw [h1, div_sub_one h1sub_ne]
      congr 1; ring
    rw [hrat, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hlog : Real.exp (-‖z‖ / 2) ≤ ε / 4 := by
      have hM2 : 2 * Real.log (4 / ε) + 2 ≤ ‖z‖ := le_trans (le_max_right _ _) hz_norm
      have harg : -‖z‖ / 2 ≤ -Real.log (4 / ε) := by linarith
      calc Real.exp (-‖z‖ / 2)
          ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (4 / ε)))⁻¹ := Real.exp_neg _
        _ = (4 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε / 4 := by field_simp
    calc 2 * ‖Complex.exp (-2 * z)‖ / ‖1 - Complex.exp (-2 * z)‖
        ≤ 2 * Real.exp (-‖z‖ / 2) / (1 / 2) :=
          div_le_div₀ (by positivity) (by gcongr) (by norm_num) h1sub_ge
      _ = 4 * Real.exp (-‖z‖ / 2) := by ring
      _ ≤ 4 * (ε / 4) := by gcongr
      _ = ε := by ring
  | succ k ih =>
    intro ε hε
    set δ : ℝ := min (ε / 4) (1 / 4)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
    obtain ⟨M0, hM0_pos, hih⟩ := ih δ hδ
    set M : ℝ := max M0 (8 * ((k + 1 : ℕ) : ℝ) / δ)
    have hM_pos : 0 < M := lt_of_lt_of_le hM0_pos (le_max_left _ _)
    refine ⟨M, hM_pos, ?_⟩
    intro z hz_re hz_sec hz_norm
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz_re
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    obtain ⟨hIk_ne, hrat_k⟩ := hih z hz_re hz_sec (le_trans (le_max_left _ _) hz_norm)
    have hkz : ((k + 1 : ℕ) : ℝ) / ‖z‖ ≤ δ / 8 := by
      have h1 : 8 * ((k + 1 : ℕ) : ℝ) / δ ≤ ‖z‖ := le_trans (le_max_right _ _) hz_norm
      rw [div_le_iff₀ hz_pos]
      have h2 := (div_le_iff₀ hδ).mp h1
      linarith
    set q : ℂ := (besselIDerivSeries k (z ^ 2) / besselISeries k (z ^ 2) - ((k + 1 : ℕ) : ℂ)) / z
    have hq_close : ‖q - 1‖ ≤ δ + δ / 8 := by
      have hq_eq : q - 1 =
          (besselIDerivSeries k (z ^ 2) / (z * besselISeries k (z ^ 2)) - 1) -
          ((k + 1 : ℕ) : ℂ) / z := by
        simp only [q]; field_simp [hz0, hIk_ne]; ring
      rw [hq_eq]
      calc ‖(besselIDerivSeries k (z ^ 2) / (z * besselISeries k (z ^ 2)) - 1) -
              ((k + 1 : ℕ) : ℂ) / z‖
          ≤ ‖besselIDerivSeries k (z ^ 2) / (z * besselISeries k (z ^ 2)) - 1‖ +
              ‖((k + 1 : ℕ) : ℂ) / z‖ := norm_sub_le _ _
        _ ≤ δ + ((k + 1 : ℕ) : ℝ) / ‖z‖ := by
            rw [norm_div, Complex.norm_natCast]
            gcongr
        _ ≤ δ + δ / 8 := by linarith
    have hq_norm : 1 / 2 ≤ ‖q‖ := by
      have := norm_sub_norm_le (1 : ℂ) q
      rw [norm_one, norm_sub_rev] at this
      linarith
    have hq_ne : q ≠ 0 := by intro h; rw [h, norm_zero] at hq_norm; linarith
    -- Show besselISeries (k + 1) (z^2) ≠ 0 using first identity
    have hI1_eq : z ^ 2 * besselISeries (k + 1) (z ^ 2) = z * besselISeries k (z ^ 2) * q := by
      have h1 := besselIDerivSeries_eq k (z ^ 2)
      simp only [q]
      field_simp [hz0, hIk_ne]
      linear_combination -h1
    have hIsucc_ne : besselISeries (k + 1) (z ^ 2) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hI1_eq
      exact mul_ne_zero (mul_ne_zero hz0 hIk_ne) hq_ne hI1_eq.symm
    refine ⟨hIsucc_ne, ?_⟩
    -- Use second identity to express ratio for k + 1 in terms of q
    have hrat_succ : besselIDerivSeries (k + 1) (z ^ 2) / (z * besselISeries (k + 1) (z ^ 2)) - 1 =
        (1 - q) / q - ((k + 1 : ℕ) : ℂ) / z := by
      have h2 := besselIDerivSeries_succ_add k (z ^ 2)
      have hratio_I : besselISeries k (z ^ 2) / (z * besselISeries (k + 1) (z ^ 2)) = q⁻¹ := by
        rw [div_eq_iff (mul_ne_zero hz0 hIsucc_ne)]
        apply mul_left_cancel₀ hq_ne
        apply mul_left_cancel₀ hz0
        have hstep : z * (q * (q⁻¹ * (z * besselISeries (k + 1) (z ^ 2)))) =
            z ^ 2 * besselISeries (k + 1) (z ^ 2) := by
          rw [← mul_assoc q, mul_inv_cancel₀ hq_ne, one_mul]; ring
        rw [hstep, hI1_eq]; ring
      have h3 : besselIDerivSeries (k + 1) (z ^ 2) / (z * besselISeries (k + 1) (z ^ 2)) =
          besselISeries k (z ^ 2) / (z * besselISeries (k + 1) (z ^ 2)) - ((k + 1 : ℕ) : ℂ) / z := by
        field_simp [hz0, hIsucc_ne]
        linear_combination h2
      rw [h3, hratio_I]
      field_simp [hq_ne]; ring
    rw [hrat_succ]
    calc ‖(1 - q) / q - ((k + 1 : ℕ) : ℂ) / z‖
        ≤ ‖(1 - q) / q‖ + ‖((k + 1 : ℕ) : ℂ) / z‖ := norm_sub_le _ _
      _ = ‖q - 1‖ / ‖q‖ + ((k + 1 : ℕ) : ℝ) / ‖z‖ := by
          rw [norm_div (1 - q) q, norm_sub_rev, norm_div (((k + 1 : ℕ) : ℂ)) z, Complex.norm_natCast]
      _ ≤ (δ + δ / 8) / (1 / 2) + δ / 8 := by
          gcongr
      _ ≤ ε := by linarith

/-- High-frequency limit on the positive real axis: `ohmicMieTEAdmittance ℓ σ s → 1` as `s → +∞`. -/
theorem ohmicMieTEAdmittance_high_freq (ℓ : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun s : ℝ => ohmicMieTEAdmittance ℓ σ (s : ℂ)) atTop (𝓝 (1 : ℂ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM_pos, hM⟩ := bessel_ratio_large_z ℓ (min (ε / 3) (1 / 2))
    (lt_min (by positivity) (by norm_num))
  -- Also need √(1 + σ / s) - 1 ≤ ε / 3 for large s
  have hsqrt_lim : Tendsto (fun s : ℝ => Real.sqrt (1 + σ / s)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ => 1 + σ / s) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id) :
        Tendsto (fun s : ℝ => 1 + σ / s) atTop (𝓝 (1 + 0)))
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
  have hev_sqrt := (Metric.tendsto_atTop.mp hsqrt_lim) (ε / 3) (by positivity)
  obtain ⟨S1, hS1⟩ := hev_sqrt
  refine ⟨max (max M 1) S1, ?_⟩
  intro s hs
  have hs_ge_M : M ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs_ge_1 : 1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs_ge_S1 : S1 ≤ s := le_trans (le_max_right _ _) hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge_1
  set r : ℝ := Real.sqrt (s ^ 2 + σ * s)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_ge_s : s ≤ r := by
    rw [← Real.sqrt_sq hs_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hz_re : 0 < (r : ℂ).re := by simpa using hr_pos
  have hz_sec : |(r : ℂ).im| ≤ 3 * (r : ℂ).re := by simp [hr_pos.le]
  have hz_norm : M ≤ ‖(r : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    linarith
  obtain ⟨_, hrat⟩ := hM (r : ℂ) hz_re hz_sec hz_norm
  have hr_sq : (r : ℂ) ^ 2 = (s : ℂ) ^ 2 + (σ : ℂ) * (s : ℂ) := by
    have h1 : r ^ 2 = s ^ 2 + σ * s := Real.sq_sqrt (by positivity)
    exact_mod_cast h1
  have hY_eq : ohmicMieTEAdmittance ℓ σ (s : ℂ) =
      (besselIDerivSeries ℓ ((r : ℂ) ^ 2) / ((r : ℂ) * besselISeries ℓ ((r : ℂ) ^ 2))) *
      ((r / s : ℝ) : ℂ) := by
    unfold ohmicMieTEAdmittance
    rw [hr_sq]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    push_cast
    field_simp [hrC, hsC]
  have hrs_eq : r / s = Real.sqrt (1 + σ / s) := by
    calc r / s = Real.sqrt (s ^ 2 + σ * s) / Real.sqrt (s ^ 2) := by
          rw [Real.sqrt_sq hs_pos.le]
      _ = Real.sqrt ((s ^ 2 + σ * s) / s ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (1 + σ / s) := by congr 1; field_simp [hs_pos.ne']
  have hrs_close : |r / s - 1| < ε / 3 := by
    rw [hrs_eq]
    simpa [Real.dist_eq] using hS1 s hs_ge_S1
  have hrs_nonneg : 0 ≤ r / s := div_nonneg hr_pos.le hs_pos.le
  rw [dist_eq_norm, hY_eq]
  set A : ℂ := besselIDerivSeries ℓ ((r : ℂ) ^ 2) / ((r : ℂ) * besselISeries ℓ ((r : ℂ) ^ 2))
  have hA_close : ‖A - 1‖ ≤ min (ε / 3) (1 / 2) := hrat
  have hA_norm : ‖A‖ ≤ 3 / 2 := by
    have := norm_sub_norm_le A 1
    rw [norm_one] at this
    linarith [min_le_right (ε / 3) (1 / 2)]
  have hdecomp : A * ((r / s : ℝ) : ℂ) - 1 = A * (((r / s - 1 : ℝ) : ℂ)) + (A - 1) := by
    push_cast; ring
  rw [hdecomp]
  calc ‖A * (((r / s - 1 : ℝ) : ℂ)) + (A - 1)‖
      ≤ ‖A * (((r / s - 1 : ℝ) : ℂ))‖ + ‖A - 1‖ := norm_add_le _ _
    _ = ‖A‖ * |r / s - 1| + ‖A - 1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (3 / 2) * (ε / 3) + ε / 3 := by
        have h1 : ‖A‖ * |r / s - 1| ≤ (3 / 2) * (ε / 3) :=
          mul_le_mul hA_norm hrs_close.le (abs_nonneg _) (by norm_num)
        linarith [min_le_left (ε / 3) (1 / 2)]
    _ < ε := by linarith

/-- Uniform imaginary-axis lower bound on `(0, √σ]`:
there exists `c > 0` (depending only on `ℓ`) such that for all `σ ≥ 1` and `0 < x ≤ √σ`,
`c * √(√σ) ≤ (ohmicMieTEAdmittance ℓ σ (-i x)).re`. -/
private lemma ohmicMieTEAdmittance_imag_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (σ x : ℝ), 1 ≤ σ → 0 < x → x ≤ Real.sqrt σ →
      c * Real.sqrt (Real.sqrt σ) ≤ (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re := by
  obtain ⟨M, hM_pos, hM⟩ := bessel_ratio_large_z ℓ (1 / 4) (by norm_num)
  obtain ⟨cM, hcM_pos, hcM⟩ := ohmicMieTEAdmittance_compact_lower_bound ℓ hℓ (M ^ 2) (sq_nonneg M)
  refine ⟨min (1 / 4) cM, lt_min (by norm_num) hcM_pos, ?_⟩
  intro σ x hσ1 hx0 hx_le
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  set s : ℂ := -Complex.I * (x : ℂ)
  have hs_re : 0 ≤ s.re := by simp [s]
  have hs0 : s ≠ 0 := by
    simp only [s, ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
      false_or]
    exact hx0.ne'
  -- Explicit square root z = a - i b of w = s^2 + σ s = -x^2 - i σ x
  set R : ℝ := x * Real.sqrt (x ^ 2 + σ ^ 2)
  have hR_pos : 0 < R := mul_pos hx0 (Real.sqrt_pos.mpr (by positivity))
  have hR_sq : R ^ 2 = x ^ 4 + σ ^ 2 * x ^ 2 := by
    simp only [R, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + σ ^ 2)]; ring
  have hR_gt_x2 : x ^ 2 < R := by
    have h1 : (x ^ 2) ^ 2 < R ^ 2 := by rw [hR_sq]; nlinarith [mul_pos hσ_pos hx0]
    nlinarith [sq_nonneg x]
  set a : ℝ := Real.sqrt ((R - x ^ 2) / 2)
  set b : ℝ := Real.sqrt ((R + x ^ 2) / 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = (R - x ^ 2) / 2 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = (R + x ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have h2ab : 2 * a * b = σ * x := by
    have hprod_sq : (2 * a * b) ^ 2 = (σ * x) ^ 2 := by
      calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
        _ = 4 * ((R - x ^ 2) / 2) * ((R + x ^ 2) / 2) := by rw [ha_sq, hb_sq]
        _ = R ^ 2 - x ^ 4 := by ring
        _ = (σ * x) ^ 2 := by rw [hR_sq]; ring
    nlinarith [mul_pos ha_pos hb_pos, mul_pos hσ_pos hx0]
  set z : ℂ := (a : ℂ) - Complex.I * (b : ℂ)
  have hz_sq : z ^ 2 = s ^ 2 + (σ : ℂ) * s := by
    apply Complex.ext
    · simp only [z, s, sq, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_re, Complex.neg_re,
        Complex.neg_im, Complex.mul_im]
      nlinarith [ha_sq, hb_sq]
    · simp only [z, s, sq, Complex.mul_im, Complex.sub_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.mul_re]
      nlinarith [h2ab]
  have hz_norm_sq : ‖z‖ ^ 2 = R := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
    nlinarith [ha_sq, hb_sq]
  have hsqrt4_le : Real.sqrt (Real.sqrt σ) ≤ σ := by
    have h1 : Real.sqrt σ ≤ σ := by
      have : Real.sqrt σ ≤ Real.sqrt (σ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq hσ_pos.le] at this
    have h2 : Real.sqrt (Real.sqrt σ) ≤ Real.sqrt σ := by
      have hsq1 : 1 ≤ Real.sqrt σ := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hσ1
      have : Real.sqrt (Real.sqrt σ) ≤ Real.sqrt ((Real.sqrt σ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (Real.sqrt_nonneg σ)] at this
    linarith
  by_cases hcase : M ≤ ‖z‖
  · -- Large |z| regime: use sector asymptotic
    have hz_re : 0 < z.re := by simp [z, ha_pos]
    have hz_sec : |z.im| ≤ 3 * z.re := by
      have hzim : z.im = -b := by simp [z]
      have hzre : z.re = a := by simp [z]
      rw [hzim, hzre, abs_neg, abs_of_pos hb_pos]
      have hx2_le_σ : x ^ 2 ≤ σ := by
        have := pow_le_pow_left₀ hx0.le hx_le 2
        rwa [Real.sq_sqrt hσ_pos.le] at this
      have hR_ge : 5 * x ^ 2 ≤ 4 * R := by
        have h1 : (5 * x ^ 2) ^ 2 ≤ (4 * R) ^ 2 := by
          rw [mul_pow, mul_pow, hR_sq]
          have hσ2 : x ^ 2 ≤ σ ^ 2 := by nlinarith
          have hx4 : 0 ≤ x ^ 2 := sq_nonneg x
          nlinarith
        nlinarith [sq_nonneg x, hR_pos]
      have hb2_le : b ^ 2 ≤ (3 * a) ^ 2 := by nlinarith [ha_sq, hb_sq]
      nlinarith [ha_pos, hb_pos]
    obtain ⟨hI_ne, hrat⟩ := hM z hz_re hz_sec hcase
    set η : ℂ := besselIDerivSeries ℓ (z ^ 2) / (z * besselISeries ℓ (z ^ 2)) - 1
    have hη : ‖η‖ ≤ 1 / 4 := hrat
    have hY_eq : ohmicMieTEAdmittance ℓ σ s = (z / s) * (1 + η) := by
      unfold ohmicMieTEAdmittance
      rw [← hz_sq]
      have hz0 : z ≠ 0 := by intro h; simp [h] at hz_re
      simp only [η]
      field_simp [hs0, hz0, hI_ne]; ring
    have hzs : z / s = (((b / x : ℝ) : ℂ) + Complex.I * ((a / x : ℝ) : ℂ)) := by
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      simp only [z, s]
      field_simp [hx0.ne', hxC]
      apply Complex.ext <;> simp <;> field_simp [hx0.ne']
    have hzs_re : (z / s).re = b / x := by
      rw [hzs]; simp
    have hzs_norm : ‖z / s‖ ≤ 2 * (b / x) := by
      rw [norm_div]
      have hsnorm : ‖s‖ = x := by
        simp [s, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      rw [hsnorm]
      have hznorm : ‖z‖ ≤ 2 * b := by
        have hsq : ‖z‖ ^ 2 ≤ (2 * b) ^ 2 := by
          rw [hz_norm_sq]; linarith [ha_sq, hb_sq, sq_nonneg x]
        rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_sq (by linarith : 0 ≤ 2 * b)]
        exact Real.sqrt_le_sqrt hsq
      calc ‖z‖ / x ≤ (2 * b) / x := div_le_div_of_nonneg_right hznorm hx0.le
        _ = 2 * (b / x) := mul_div_assoc 2 b x
    have hY_re_ge : (1 / 2) * (b / x) ≤ (ohmicMieTEAdmittance ℓ σ s).re := by
      rw [hY_eq, mul_add, mul_one, Complex.add_re, hzs_re]
      have herr : |(z / s * η).re| ≤ (1 / 2) * (b / x) := by
        calc |(z / s * η).re|
            ≤ ‖z / s * η‖ := Complex.abs_re_le_norm _
          _ = ‖z / s‖ * ‖η‖ := norm_mul _ _
          _ ≤ (2 * (b / x)) * (1 / 4) :=
              mul_le_mul hzs_norm hη (norm_nonneg _) (by positivity)
          _ = (1 / 2) * (b / x) := by ring
      linarith [(abs_le.mp herr).1]
    have hbx_ge : Real.sqrt (Real.sqrt σ) / 2 ≤ b / x := by
      have hR_ge_σx : σ * x ≤ R := by
        have h1 : (σ * x) ^ 2 ≤ R ^ 2 := by
          rw [mul_pow, hR_sq]
          have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx0.le 4
          linarith
        rw [← Real.sqrt_sq (mul_pos hσ_pos hx0).le, ← Real.sqrt_sq hR_pos.le]
        exact Real.sqrt_le_sqrt h1
      have hb2_ge : σ * x / 2 ≤ b ^ 2 := by linarith [hb_sq, sq_nonneg x]
      have hbx_sq : Real.sqrt σ / 2 ≤ (b / x) ^ 2 := by
        rw [div_pow]
        have h1 : Real.sqrt σ / 2 ≤ σ / (2 * x) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have hmul : Real.sqrt σ * x ≤ Real.sqrt σ * Real.sqrt σ :=
            mul_le_mul_of_nonneg_left hx_le (Real.sqrt_nonneg σ)
          rw [Real.mul_self_sqrt hσ_pos.le] at hmul
          linarith
        have h2 : σ / (2 * x) ≤ b ^ 2 / x ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hx0)]
          calc σ * x ^ 2 = (σ * x / 2) * (2 * x) := by ring
            _ ≤ b ^ 2 * (2 * x) := mul_le_mul_of_nonneg_right hb2_ge (by positivity)
        linarith
      have h4 : (Real.sqrt (Real.sqrt σ) / 2) ^ 2 ≤ (b / x) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg σ)]
        linarith [Real.sqrt_nonneg σ]
      have h_lhs_nn : 0 ≤ Real.sqrt (Real.sqrt σ) / 2 :=
        div_nonneg (Real.sqrt_nonneg _) (by norm_num)
      have h_rhs_nn : 0 ≤ b / x := div_nonneg hb_pos.le hx0.le
      rw [← Real.sqrt_sq h_lhs_nn, ← Real.sqrt_sq h_rhs_nn]
      exact Real.sqrt_le_sqrt h4
    calc min (1 / 4) cM * Real.sqrt (Real.sqrt σ)
        ≤ (1 / 4) * Real.sqrt (Real.sqrt σ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ ≤ (1 / 2) * (b / x) := by linarith
      _ ≤ (ohmicMieTEAdmittance ℓ σ s).re := hY_re_ge
  · -- Compact regime ‖z‖ < M, so ‖s^2 + σ s‖ = ‖z‖^2 ≤ M^2
    push Not at hcase
    have hw_le : ‖s ^ 2 + (σ : ℂ) * s‖ ≤ M ^ 2 := by
      rw [← hz_sq, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg z) hcase.le 2
    have hcomp_lb := hcM σ s hσ_pos hs_re hs0 hw_le
    calc min (1 / 4) cM * Real.sqrt (Real.sqrt σ)
        ≤ cM * Real.sqrt (Real.sqrt σ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ cM * σ := mul_le_mul_of_nonneg_left hsqrt4_le hcM_pos.le
      _ ≤ (ohmicMieTEAdmittance ℓ σ s).re := hcomp_lb

/-! #### Herglotz Exact Sum Rule & `σ → ∞` Squeeze -/

/-- Pointwise elementary inequalities relating `eOhm`, `1 - √(1 - eOhm)`, and `u_σ`. -/
private lemma ohmic_pointwise_algebra {a b X : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let D := (a + b) ^ 2 + X ^ 2
    let e := 4 * b * a / D
    let u := a * (b + a) / D
    (0 ≤ e ∧ e ≤ 1) ∧
    (0 ≤ u ∧ u ≤ 1) ∧
    1 - Real.sqrt (1 - e) ≤ 2 * u ∧
    (2 / (1 + a / b)) * u ≤ 1 - Real.sqrt (1 - e) := by
  intro D e u
  have hD : 0 < D := by positivity
  have he0 : 0 ≤ e := div_nonneg (by positivity) hD.le
  have he1 : e ≤ 1 := by
    rw [div_le_one hD]
    dsimp only [D]; nlinarith [sq_nonneg (a - b), sq_nonneg X]
  have hu0 : 0 ≤ u := div_nonneg (by positivity) hD.le
  have hu1 : u ≤ 1 := by
    rw [div_le_one hD]
    dsimp only [D]; nlinarith [sq_nonneg X]
  have hupper : 1 - Real.sqrt (1 - e) ≤ 2 * u := by
    suffices h : 1 - 2 * u ≤ Real.sqrt (1 - e) by linarith
    by_cases hneg : 1 - 2 * u ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [← Real.sqrt_sq hneg.le]
      apply Real.sqrt_le_sqrt
      have h1 : 1 - 2 * u = (b ^ 2 - a ^ 2 + X ^ 2) / D := by
        simp only [u, D]; field_simp [hD.ne']; ring
      have h2 : 1 - e = ((b - a) ^ 2 + X ^ 2) / D := by
        simp only [e, D]; field_simp [hD.ne']; ring
      rw [h1, h2, div_pow, div_le_div_iff₀ (sq_pos_of_pos hD) hD]
      have hdiff : D * ((b - a) ^ 2 + X ^ 2) - (b ^ 2 - a ^ 2 + X ^ 2) ^ 2 = 4 * a ^ 2 * X ^ 2 := by
        simp only [D]; ring
      nlinarith [sq_nonneg (2 * a * X)]
  have hlower : (2 / (1 + a / b)) * u ≤ 1 - Real.sqrt (1 - e) := by
    have hhalf : e / 2 ≤ 1 - Real.sqrt (1 - e) := by
      have h1 : 0 ≤ 1 - e / 2 := by linarith
      have hsq : 1 - e ≤ (1 - e / 2) ^ 2 := by nlinarith [sq_nonneg e]
      have hrt : Real.sqrt (1 - e) ≤ 1 - e / 2 := by
        rw [← Real.sqrt_sq h1]
        exact Real.sqrt_le_sqrt hsq
      linarith
    have heq : (2 / (1 + a / b)) * u = e / 2 := by
      simp only [u, e]
      have hab : a + b ≠ 0 := by linarith
      have h1ab : 1 + a / b ≠ 0 := by positivity
      field_simp [hb.ne', hD.ne', hab, h1ab]
      ring
    linarith
  exact ⟨⟨he0, he1⟩, ⟨hu0, hu1⟩, hupper, hlower⟩

/-- Exact Herglotz integral identity for the uniform non-magnetic Ohmic sphere:
for every `ℓ ≥ 1` and `σ > 0`, letting `u_σ(x) = R_{ext,ℓ}(x) Re((Y_L(σ, -ix) + Z_ℓ(-ix))⁻¹)`,
we have `IntegrableOn (fun x => hankelSq ℓ x * u_σ x) (Ioi 0)` and
`∫ x in Ioi 0, hankelSq ℓ x * u_σ x = π / (2 (2ℓ + 1))`. -/
private lemma ohmic_herglotz_exact_integral (hHN : HerglotzNevanlinnaInput)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (σ : ℝ) (hσ : 0 < σ) :
    let uOhm (x : ℝ) : ℝ :=
      exteriorResistance ℓ x *
        ((ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ)) +
          exteriorImpedance ℓ (-Complex.I * (x : ℂ)))⁻¹).re
    IntegrableOn (fun x : ℝ => hankelSq ℓ x * uOhm x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * uOhm x) = Real.pi / (2 * (2 * (ℓ : ℝ) + 1)) := by
  intro uOhm
  let y : ℂ → ℂ := fun s => (ohmicMieTEAdmittance ℓ σ s + exteriorImpedance ℓ s)⁻¹
  let f : ℝ → ℝ := fun x => if 0 < x then (y (-Complex.I * (x : ℂ))).re else 0
  -- Strictly positive real part of denominator on {Re s ≥ 0, s ≠ 0}
  have hdenom_re_pos : ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 →
      0 < (ohmicMieTEAdmittance ℓ σ s + exteriorImpedance ℓ s).re := by
    intro s hs_re hs0
    have hY := ohmicMieTEAdmittance_re_pos ℓ hℓ σ hσ s hs_re hs0
    have hZpr := chu_grosswald_exterior_pr ℓ hℓ s hs_re hs0
    have hl_div : 0 ≤ ((ℓ : ℂ) / s).re := by
      have : ((ℓ : ℂ) / s).re = (ℓ : ℝ) * (s⁻¹).re := by
        rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      rw [this, Complex.inv_re]
      exact mul_nonneg (Nat.cast_nonneg ℓ) (div_nonneg hs_re (Complex.normSq_nonneg s))
    rw [Complex.sub_re] at hZpr
    rw [Complex.add_re]
    linarith
  have hdenom_ne : ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 →
      ohmicMieTEAdmittance ℓ σ s + exteriorImpedance ℓ s ≠ 0 := by
    intro s hs_re hs0 h0
    have := hdenom_re_pos s hs_re hs0
    rw [h0, Complex.zero_re] at this
    linarith
  have hy_re_pos : ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 → 0 < (y s).re := by
    intro s hs_re hs0
    simp only [y, Complex.inv_re]
    exact div_pos (hdenom_re_pos s hs_re hs0)
      (Complex.normSq_pos.mpr (hdenom_ne s hs_re hs0))
  -- Verify all hypotheses of hHN.rep
  have hy_diff : DifferentiableOn ℂ y rightHalfPlane := by
    refine DifferentiableOn.inv
      ((ohmicMieTEAdmittance_differentiableOn ℓ hℓ σ hσ).add
        (exteriorImpedance_differentiableOn ℓ hℓ)) ?_
    intro s hs
    have hs0 : s ≠ 0 := by intro h; simp [rightHalfPlane, h] at hs
    exact hdenom_ne s (le_of_lt hs) hs0
  have hy_pr : ∀ s : ℂ, 0 < s.re → 0 ≤ (y s).re := by
    intro s hs
    have hs0 : s ≠ 0 := by intro h; simp [h] at hs
    exact (hy_re_pos s hs.le hs0).le
  have hy_conj : ∀ s : ℂ, 0 < s.re → y (star s) = star (y s) := by
    intro s _
    simp only [y, ohmicMieTEAdmittance_conj, exteriorImpedance_conj, star_inv₀, star_add]
  have hy_cont : ContinuousOn y {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} := by
    refine ContinuousOn.inv₀
      ((ohmicMieTEAdmittance_continuousOn ℓ hℓ σ hσ).add
        (exteriorImpedance_continuousOn ℓ hℓ)) ?_
    intro s hs
    exact hdenom_ne s hs.1 hs.2
  have hf_meas : Measurable f := by
    have hcont_Ioi : ContinuousOn (fun x : ℝ => (y (-Complex.I * (x : ℂ))).re) (Ioi (0 : ℝ)) := by
      have hmap : ContinuousOn (fun x : ℝ => -Complex.I * (x : ℂ)) (Ioi (0 : ℝ)) :=
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
      have hmaps : MapsTo (fun x : ℝ => -Complex.I * (x : ℂ)) (Ioi (0 : ℝ))
          {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} := by
        intro x hx
        refine ⟨by simp, ?_⟩
        simp only [ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
          false_or]
        exact (Set.mem_Ioi.mp hx).ne'
      exact Complex.continuous_re.comp_continuousOn (hy_cont.comp hmap hmaps)
    refine measurable_of_isOpen fun U hU => ?_
    have hpre : f ⁻¹' U =
        (Ioi (0 : ℝ) ∩ (fun x : ℝ => (y (-Complex.I * (x : ℂ))).re) ⁻¹' U) ∪
        ((Ioi (0 : ℝ))ᶜ ∩ (fun _ : ℝ => (0 : ℝ)) ⁻¹' U) := by
      ext x
      by_cases hx : 0 < x
      · simp [f, hx]
      · simp [f, hx, not_lt.mp hx]
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · exact (hcont_Ioi.isOpen_inter_preimage isOpen_Ioi hU).measurableSet
    · exact measurableSet_Ioi.compl.inter (measurable_const hU.measurableSet)
  have hf_nonneg : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [f, Set.mem_Ioi.mp hx, ↓reduceIte]
    have hs0 : -Complex.I * (x : ℂ) ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
        false_or]
      exact (Set.mem_Ioi.mp hx).ne'
    exact (hy_re_pos _ (by simp) hs0).le
  have hf_bdry : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun t : ℝ => (y ((t : ℂ) - Complex.I * (x : ℂ))).re) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    simp only [f, hx_pos, ↓reduceIte]
    have hlim_s : Tendsto (fun t : ℝ => (t : ℂ) - Complex.I * (x : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝[{s : ℂ | 0 ≤ s.re ∧ s ≠ 0}] (-Complex.I * (x : ℂ))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun t : ℝ => (t : ℂ) - Complex.I * (x : ℂ)) :=
          Complex.continuous_ofReal.sub continuous_const
        simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine ⟨by simp [(Set.mem_Ioi.mp ht).le], ?_⟩
        intro h0
        have him := congrArg Complex.im h0
        simp at him
        linarith
    have hmem : -Complex.I * (x : ℂ) ∈ {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} := by
      refine ⟨by simp, ?_⟩
      simp only [ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
        false_or]
      exact hx_pos.ne'
    exact (Complex.continuous_re.tendsto _).comp ((hy_cont _ hmem).tendsto.comp hlim_s)
  obtain ⟨aInf, a0, νSing, haInf_nn, ha0_nn, haInf_lim, hνSing_eq, hrep⟩ :=
    hHN.rep y f hy_diff hy_pr hy_conj hf_meas hf_nonneg hf_bdry
  -- νSing = 0
  have hν0 : νSing = 0 := hνSing_eq ⟨hy_cont, fun x hx => by simp [f, hx]⟩
  -- aInf = 0 because 0 ≤ (y s).re ≤ 1 on real s > 0
  have haInf0 : aInf = 0 := by
    have hzero : Tendsto (fun s : ℝ => (y (s : ℂ)).re / s) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_inv_atTop_zero ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        exact div_nonneg (hy_pr (s : ℂ) (by simpa using hs)) hs.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        have hYpos := ohmicMieTEAdmittance_re_pos ℓ hℓ σ hσ (s : ℂ) (by simp [hs.le])
          (Complex.ofReal_ne_zero.mpr hs.ne')
        have hZgt1 := (exteriorImpedance_real_gt_one ℓ hℓ s hs).1
        have hre_gt1 : 1 < (ohmicMieTEAdmittance ℓ σ (s : ℂ) + exteriorImpedance ℓ (s : ℂ)).re := by
          rw [Complex.add_re]; linarith
        have hnorm_ge1 : 1 ≤ ‖ohmicMieTEAdmittance ℓ σ (s : ℂ) + exteriorImpedance ℓ (s : ℂ)‖ :=
          le_trans hre_gt1.le (Complex.re_le_norm _)
        have hy_le1 : (y (s : ℂ)).re ≤ 1 := by
          calc (y (s : ℂ)).re ≤ ‖y (s : ℂ)‖ := Complex.re_le_norm _
            _ = ‖ohmicMieTEAdmittance ℓ σ (s : ℂ) + exteriorImpedance ℓ (s : ℂ)‖⁻¹ := by
                simp [y]
            _ ≤ 1 := inv_le_one_of_one_le₀ hnorm_ge1
        calc (y (s : ℂ)).re / s ≤ 1 / s := div_le_div_of_nonneg_right hy_le1 hs.le
          _ = s⁻¹ := one_div s
    exact tendsto_nhds_unique haInf_lim hzero
  -- Low-frequency limit (y s).re / s → 1 / (2ℓ + 1) as s → 0⁺
  have hlow_y : Tendsto (fun s : ℝ => (y (s : ℂ)).re / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (2 * (ℓ : ℝ) + 1))) := by
    have hsum_lim : Tendsto
        (fun s : ℝ => (s : ℂ) * ohmicMieTEAdmittance ℓ σ (s : ℂ) +
          (s : ℂ) * exteriorImpedance ℓ (s : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (((ℓ + 1 : ℕ) : ℂ) + (ℓ : ℂ))) :=
      (ohmicMieTEAdmittance_low_freq ℓ σ).add (exteriorImpedance_low_freq ℓ hℓ)
    have h2l1_eq : (((ℓ + 1 : ℕ) : ℂ) + (ℓ : ℂ)) = ((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast; ring
    have h2l1_ne : ((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [h2l1_eq] at hsum_lim
    have hinv_lim := hsum_lim.inv₀ h2l1_ne
    have hre_lim := (Complex.continuous_re.tendsto _).comp hinv_lim
    have hval : (((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ)⁻¹).re = 1 / (2 * (ℓ : ℝ) + 1) := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hval] at hre_lim
    refine hre_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hs).ne'
    have heq : ((s : ℂ) * ohmicMieTEAdmittance ℓ σ (s : ℂ) +
        (s : ℂ) * exteriorImpedance ℓ (s : ℂ))⁻¹ = y (s : ℂ) / (s : ℂ) := by
      simp only [y]
      rw [← mul_add, mul_inv, div_eq_mul_inv, mul_comm]
    dsimp only [Function.comp_def]
    rw [heq, Complex.div_ofReal_re]
  -- Deduce a0 = 0
  have ha0 : a0 = 0 := by
    have hs_mul_y : Tendsto (fun s : ℝ => s * (y (s : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsq : Tendsto (fun s : ℝ => s ^ 2 * ((y (s : ℂ)).re / s))
          (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2 * (1 / (2 * (ℓ : ℝ) + 1)))) :=
        (((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds).mul hlow_y
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hsq
      refine hsq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
      field_simp [hs0]
    have ha0_le : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ), a0 ≤ s * (y (s : ℂ)).re := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_pos : 0 < s := Set.mem_Ioi.mp hs
      have hrepr := (hrep s hs_pos).2.2
      rw [haInf0, zero_mul, zero_add, hν0, Measure.restrict_zero, integral_zero_measure,
          mul_zero, add_zero] at hrepr
      have hint_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), (s / (s ^ 2 + x ^ 2)) * f x := by
        refine setIntegral_nonneg measurableSet_Ioi (fun x hx => ?_)
        have hx_pos : 0 < x := hx
        have hfx : 0 ≤ f x := by
          simp only [f, hx_pos, ↓reduceIte]
          exact (hy_re_pos _ (by simp) (by
            simp only [ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero,
              Complex.ofReal_eq_zero, false_or]
            exact hx_pos.ne')).le
        exact mul_nonneg (div_nonneg hs_pos.le (by positivity)) hfx
      have h1 : a0 / s ≤ (y (s : ℂ)).re := by
        rw [hrepr]
        have : 0 ≤ (2 / Real.pi) * ∫ x in Ioi (0 : ℝ), (s / (s ^ 2 + x ^ 2)) * f x :=
          mul_nonneg (by positivity) hint_nn
        linarith
      exact (div_le_iff₀' hs_pos).mp h1
    have hle0 : a0 ≤ 0 := ge_of_tendsto hs_mul_y ha0_le
    linarith
  -- Simplified representation for all s > 0:
  -- ∫ x in Ioi 0, (1 / (s^2 + x^2)) * f x = (π / 2) * ((y s).re / s)
  have hrep_div : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * f x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), (1 / (s ^ 2 + x ^ 2)) * f x) =
        (Real.pi / 2) * ((y (s : ℂ)).re / s) := by
    intro s hs_pos
    obtain ⟨hint, _, hrepr⟩ := hrep s hs_pos
    rw [haInf0, ha0, zero_mul, zero_div, zero_add, zero_add, hν0, Measure.restrict_zero,
        integral_zero_measure, mul_zero, add_zero] at hrepr
    have hfun_eq : (fun x : ℝ => (1 / (s ^ 2 + x ^ 2)) * f x) =
        fun x => s⁻¹ * ((s / (s ^ 2 + x ^ 2)) * f x) := by
      funext x; field_simp [hs_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [hfun_eq]; exact hint.const_mul s⁻¹
    · rw [hfun_eq, integral_const_mul, hrepr]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hs_pos.ne', hpi]
  -- Apply MCT along s_n = 1 / (n + 1) ↓ 0 to get ∫_0^∞ f(x) / x^2 = π / (2 (2ℓ + 1))
  let sn : ℕ → ℝ := fun n => 1 / ((n + 1 : ℕ) : ℝ)
  have hsn_pos : ∀ n : ℕ, 0 < sn n := fun n => by simp only [sn]; positivity
  have hsn_anti : Antitone sn := by
    intro m n hmn
    simp only [sn]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hsn_lim : Tendsto sn atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hsn_pos⟩
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [sn] using h1
  let g : ℕ → ℝ → ENNReal := fun n x =>
    ENNReal.ofReal ((1 / ((sn n) ^ 2 + x ^ 2)) * f x)
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n =>
    ((measurable_const.div (measurable_const.add (measurable_id.pow_const 2))).mul hf_meas).ennreal_ofReal
  have hg_mono : Monotone g := by
    intro m n hmn x
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : 0 < x
    · have hfx : 0 ≤ f x := by
        simp only [f, hx, ↓reduceIte]
        exact (hy_re_pos _ (by simp) (by
          simp only [ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero,
            Complex.ofReal_eq_zero, false_or]
          exact hx.ne')).le
      refine mul_le_mul_of_nonneg_right ?_ hfx
      have hsq : (sn n) ^ 2 ≤ (sn m) ^ 2 :=
        pow_le_pow_left₀ (hsn_pos n).le (hsn_anti hmn) 2
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · simp [f, hx]
  have hf_nn_all : ∀ x : ℝ, 0 ≤ f x := by
    intro x
    by_cases hx : 0 < x
    · simp only [f, hx, ↓reduceIte]
      exact (hy_re_pos _ (by simp) (by
        simp only [ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero,
          Complex.ofReal_eq_zero, false_or]
        exact hx.ne')).le
    · simp [f, hx]
  have hsup_pt : ∀ x ∈ Ioi (0 : ℝ), (⨆ n : ℕ, g n x) = ENNReal.ofReal (f x / x ^ 2) := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hlim_x : Tendsto (fun n : ℕ => g n x) atTop (𝓝 (ENNReal.ofReal (f x / x ^ 2))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun n : ℕ => (sn n) ^ 2 + x ^ 2) atTop (𝓝 (0 ^ 2 + x ^ 2)) :=
        ((hsn_lim.mono_right nhdsWithin_le_nhds).pow 2).add tendsto_const_nhds
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).div h1 (pow_ne_zero 2 hx_pos.ne')).mul_const (f x)
      simpa [div_eq_mul_inv, mul_comm] using h2
    exact tendsto_nhds_unique (tendsto_atTop_iSup (fun m n h => hg_mono h x)) hlim_x
  have hlint_eq : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x / x ^ 2)) =
      ENNReal.ofReal (Real.pi / (2 * (2 * (ℓ : ℝ) + 1))) := by
    have h1 : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x / x ^ 2)) =
        ∫⁻ x in Ioi (0 : ℝ), ⨆ n : ℕ, g n x :=
      setLIntegral_congr_fun measurableSet_Ioi (fun x hx => (hsup_pt x hx).symm)
    rw [h1, lintegral_iSup hg_meas hg_mono]
    have hterm : ∀ n : ℕ, (∫⁻ x in Ioi (0 : ℝ), g n x) =
        ENNReal.ofReal ((Real.pi / 2) * ((y (sn n : ℂ)).re / sn n)) := by
      intro n
      obtain ⟨hint_n, heq_n⟩ := hrep_div (sn n) (hsn_pos n)
      rw [← heq_n, ofReal_integral_eq_lintegral_ofReal hint_n]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      exact mul_nonneg (one_div_nonneg.mpr (by positivity)) (hf_nn_all x)
    simp_rw [hterm]
    have hmono_int : Monotone (fun n : ℕ =>
        ENNReal.ofReal ((Real.pi / 2) * ((y (sn n : ℂ)).re / sn n))) := by
      intro m n hmn
      dsimp only
      rw [← hterm m, ← hterm n]
      exact lintegral_mono (hg_mono hmn)
    have hlim_int : Tendsto
        (fun n : ℕ => ENNReal.ofReal ((Real.pi / 2) * ((y (sn n : ℂ)).re / sn n)))
        atTop (𝓝 (ENNReal.ofReal (Real.pi / (2 * (2 * (ℓ : ℝ) + 1))))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h := (hlow_y.comp hsn_lim).const_mul (Real.pi / 2)
      have hval : Real.pi / 2 * (1 / (2 * (ℓ : ℝ) + 1)) = Real.pi / (2 * (2 * (ℓ : ℝ) + 1)) := by
        have h2l1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
        field_simp [h2l1]
      rwa [hval] at h
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) hlim_int
  -- Identify hankelSq ℓ x * uOhm x = f x / x^2 on Ioi 0
  have heq_on : EqOn (fun x : ℝ => hankelSq ℓ x * uOhm x)
      (fun x : ℝ => f x / x ^ 2) (Ioi (0 : ℝ)) := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hh_pos : 0 < hankelSq ℓ x := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx_pos
    simp only [uOhm, f, y, hx_pos, ↓reduceIte, exteriorResistance]
    have h1 : hankelSq ℓ x * (x ^ 2 * hankelSq ℓ x)⁻¹ = (x ^ 2)⁻¹ := by
      field_simp [hx_pos.ne', hh_pos.ne']
    rw [← mul_assoc, h1, inv_mul_eq_div]
  have hint_f : IntegrableOn (fun x : ℝ => f x / x ^ 2) (Ioi (0 : ℝ)) := by
    refine ⟨(hf_meas.div (measurable_id.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (∫⁻ x in Ioi (0 : ℝ), ‖f x / x ^ 2‖ₑ) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x / x ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      rw [Real.eNorm_eq_ofReal (div_nonneg (hf_nn_all x) (sq_nonneg x))]
    rw [hnorm, hlint_eq]
    exact ENNReal.ofReal_lt_top
  have hval_f : (∫ x in Ioi (0 : ℝ), f x / x ^ 2) = Real.pi / (2 * (2 * (ℓ : ℝ) + 1)) := by
    have h1 : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), f x / x ^ 2) =
        ENNReal.ofReal (Real.pi / (2 * (2 * (ℓ : ℝ) + 1))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_f
        ((ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun x _ => div_nonneg (hf_nn_all x) (sq_nonneg x))),
        hlint_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun x _ => div_nonneg (hf_nn_all x) (sq_nonneg x))
      (by positivity)).mp h1
  refine ⟨hint_f.congr_fun heq_on.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq_on, hval_f]

/-- **Theorem 2, Part (ii) (`thm:nonmag`)**: Exact sharpness of the non-magnetic TE causal law
`π / (2ℓ + 1)` witnessed by the explicit uniform non-magnetic Ohmic sphere `ohmicMieTEAdmittance ℓ σ`
(pure Mathlib + `HerglotzNevanlinnaInput`, zero external Bessel inputs). -/
theorem theorem_2_part2_ohmic_sphere_sharpness
    (hHN : HerglotzNevanlinnaInput) :
    ∀ (ℓ : ℕ), 1 ≤ ℓ →
      let eOhm (σ x : ℝ) : ℝ :=
        4 * (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re * exteriorResistance ℓ x /
          ‖ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ)) +
            exteriorImpedance ℓ (-Complex.I * (x : ℂ))‖ ^ 2
      (∀ σ : ℝ, 0 < σ →
        (∀ x : ℝ, 0 < x → 0 ≤ eOhm σ x ∧ eOhm σ x ≤ 1) ∧
        IntegrableOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x))) (Ioi (0 : ℝ))) ∧
      Tendsto (fun σ : ℝ =>
        ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x)))
        atTop (𝓝 (Real.pi / (2 * (ℓ : ℝ) + 1))) := by
  intro ℓ hℓ eOhm
  let uOhm (σ x : ℝ) : ℝ :=
    exteriorResistance ℓ x *
      ((ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ)) +
        exteriorImpedance ℓ (-Complex.I * (x : ℂ)))⁻¹).re
  -- Helper unpacking ohmic_pointwise_algebra at any σ > 0, x > 0
  have hpt : ∀ (σ x : ℝ), 0 < σ → 0 < x →
      (0 ≤ eOhm σ x ∧ eOhm σ x ≤ 1) ∧
      (0 ≤ uOhm σ x ∧ uOhm σ x ≤ 1) ∧
      1 - Real.sqrt (1 - eOhm σ x) ≤ 2 * uOhm σ x ∧
      (2 / (1 + exteriorResistance ℓ x /
        (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re)) * uOhm σ x ≤
        1 - Real.sqrt (1 - eOhm σ x) := by
    intro σ x hσ hx
    have hs0 : -Complex.I * (x : ℂ) ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
        false_or]
      exact hx.ne'
    have hh_pos : 0 < hankelSq ℓ x := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx
    have ha : 0 < exteriorResistance ℓ x := inv_pos.mpr (mul_pos (sq_pos_of_pos hx) hh_pos)
    have hb : 0 < (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re :=
      ohmicMieTEAdmittance_re_pos ℓ hℓ σ hσ _ (by simp) hs0
    set Y := ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))
    set Z := exteriorImpedance ℓ (-Complex.I * (x : ℂ))
    have hZre : Z.re = exteriorResistance ℓ x := exteriorImpedance_imag_axis_re ℓ hℓ x hx
    have hnormSq : ‖Y + Z‖ ^ 2 = (exteriorResistance ℓ x + Y.re) ^ 2 + (Y + Z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, hZre]; ring
    have hu_eq : uOhm σ x = exteriorResistance ℓ x * (Y.re + exteriorResistance ℓ x) /
        ((exteriorResistance ℓ x + Y.re) ^ 2 + (Y + Z).im ^ 2) := by
      simp only [uOhm, Y, Z, Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.add_re, hZre,
        hnormSq]
      ring
    have he_eq : eOhm σ x = 4 * Y.re * exteriorResistance ℓ x /
        ((exteriorResistance ℓ x + Y.re) ^ 2 + (Y + Z).im ^ 2) := by
      simp only [eOhm, Y, Z, hnormSq]
    rw [he_eq, hu_eq]
    exact ohmic_pointwise_algebra ha hb
  -- Continuity of the integrand on Ioi 0 (for AEStronglyMeasurable)
  have hintegrand_cont : ∀ σ : ℝ, 0 < σ →
      ContinuousOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x))) (Ioi (0 : ℝ)) := by
    intro σ hσ
    have hmap : ContinuousOn (fun x : ℝ => -Complex.I * (x : ℂ)) (Ioi (0 : ℝ)) :=
      (continuous_const.mul Complex.continuous_ofReal).continuousOn
    have hmaps : MapsTo (fun x : ℝ => -Complex.I * (x : ℂ)) (Ioi (0 : ℝ))
        {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} := by
      intro x hx
      refine ⟨by simp, ?_⟩
      simp only [ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
        false_or]
      exact (Set.mem_Ioi.mp hx).ne'
    have hY_cont : ContinuousOn (fun x : ℝ => ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ)))
        (Ioi (0 : ℝ)) :=
      (ohmicMieTEAdmittance_continuousOn ℓ hℓ σ hσ).comp hmap hmaps
    have hZ_cont : ContinuousOn (fun x : ℝ => exteriorImpedance ℓ (-Complex.I * (x : ℂ)))
        (Ioi (0 : ℝ)) :=
      (exteriorImpedance_continuousOn ℓ hℓ).comp hmap hmaps
    have hR_cont : ContinuousOn (exteriorResistance ℓ) (Ioi (0 : ℝ)) := by
      unfold exteriorResistance
      refine ContinuousOn.inv₀ ((continuous_pow 2).continuousOn.mul (hankelSq_continuousOn ℓ)) ?_
      intro x hx
      exact mul_ne_zero (pow_ne_zero 2 (Set.mem_Ioi.mp hx).ne')
        ((lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx).ne'
    have he_cont : ContinuousOn (eOhm σ) (Ioi (0 : ℝ)) := by
      refine ContinuousOn.div
        ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hY_cont)).mul hR_cont)
        (((hY_cont.add hZ_cont).norm).pow 2) ?_
      intro x hx
      have hs0 : -Complex.I * (x : ℂ) ≠ 0 := (hmaps hx).2
      have hre_pos : 0 < (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ)) +
          exteriorImpedance ℓ (-Complex.I * (x : ℂ))).re := by
        rw [Complex.add_re, exteriorImpedance_imag_axis_re ℓ hℓ x hx]
        have hY := ohmicMieTEAdmittance_re_pos ℓ hℓ σ hσ _ (by simp) hs0
        have hh := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx
        have hR : 0 < exteriorResistance ℓ x := inv_pos.mpr (mul_pos (sq_pos_of_pos hx) hh)
        linarith
      have hne : ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ)) +
          exteriorImpedance ℓ (-Complex.I * (x : ℂ)) ≠ 0 := by
        intro h0; rw [h0, Complex.zero_re] at hre_pos; linarith
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    exact (hankelSq_continuousOn ℓ).mul
      (continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub he_cont)))
  -- Part (ii-a): pointwise bounds & integrability for every σ > 0
  have hpart_a : ∀ σ : ℝ, 0 < σ →
      (∀ x : ℝ, 0 < x → 0 ≤ eOhm σ x ∧ eOhm σ x ≤ 1) ∧
      IntegrableOn (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x))) (Ioi (0 : ℝ)) := by
    intro σ hσ
    refine ⟨fun x hx => (hpt σ x hσ hx).1, ?_⟩
    obtain ⟨hu_int, _⟩ := ohmic_herglotz_exact_integral hHN ℓ hℓ σ hσ
    refine (hu_int.const_mul 2).mono'
      ((hintegrand_cont σ hσ).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hx
    have hh_pos : 0 < hankelSq ℓ x := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx_pos
    obtain ⟨⟨he0, he1⟩, _, hup, _⟩ := hpt σ x hσ hx_pos
    have hnn : 0 ≤ 1 - Real.sqrt (1 - eOhm σ x) := by
      have : Real.sqrt (1 - eOhm σ x) ≤ 1 :=
        calc Real.sqrt (1 - eOhm σ x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hh_pos.le hnn)]
    have h1 := mul_le_mul_of_nonneg_left hup hh_pos.le
    linarith
  refine ⟨hpart_a, ?_⟩
  -- Part (ii-b): Squeeze ∫_0^∞ |h_ℓ|^2 (1 - √(1 - eOhm σ)) → π / (2ℓ + 1) as σ → ∞
  obtain ⟨c0, hc0_pos, hY_lb⟩ := ohmicMieTEAdmittance_imag_lower_bound ℓ hℓ
  set C_ℓ : ℝ := ∑ k ∈ Finset.range (ℓ + 1), rayleighCoeff ℓ k
  have hC_pos : 0 < C_ℓ := Finset.sum_pos (fun k _ => rayleighCoeff_pos ℓ k)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos ℓ)⟩
  have hhankel_le : ∀ x : ℝ, 1 ≤ x → hankelSq ℓ x ≤ C_ℓ * x ^ (-(2 : ℝ)) := by
    intro x hx1
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    rw [hankelSq_eq_sum ℓ hx_pos, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (rayleighCoeff_pos ℓ k).le
    have h1 : x ^ (-(2 * (k : ℤ) + 2)) = (x ^ (2 * k + 2))⁻¹ := by
      have : -(2 * (k : ℤ) + 2) = -((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_neg, zpow_natCast]
    have h2 : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
      rw [Real.rpow_neg hx_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, h2]
    exact inv_anti₀ (pow_pos hx_pos 2) (pow_le_pow_right₀ hx1 (by omega))
  -- Lower squeeze function
  let lb : ℝ → ℝ := fun σ =>
    (2 / (1 + c0⁻¹ / Real.sqrt (Real.sqrt σ))) *
      (Real.pi / (2 * (2 * (ℓ : ℝ) + 1)) - C_ℓ / Real.sqrt σ)
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
    calc b ≤ max 0 b := le_max_right 0 b
      _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hlb_lim : Tendsto lb atTop (𝓝 (Real.pi / (2 * (ℓ : ℝ) + 1))) := by
    have h1 : Tendsto (fun σ : ℝ => c0⁻¹ / Real.sqrt (Real.sqrt σ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt_atTop.comp hsqrt_atTop)
    have h2 : Tendsto (fun σ : ℝ => 2 / (1 + c0⁻¹ / Real.sqrt (Real.sqrt σ))) atTop (𝓝 (2 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add h1) (by norm_num)
    have h3 : Tendsto (fun σ : ℝ => C_ℓ / Real.sqrt σ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have h4 : Tendsto (fun σ : ℝ => Real.pi / (2 * (2 * (ℓ : ℝ) + 1)) - C_ℓ / Real.sqrt σ)
        atTop (𝓝 (Real.pi / (2 * (2 * (ℓ : ℝ) + 1)) - 0)) :=
      tendsto_const_nhds.sub h3
    have hprod := h2.mul h4
    have hval : 2 / (1 + 0) * (Real.pi / (2 * (2 * (ℓ : ℝ) + 1)) - 0) =
        Real.pi / (2 * (ℓ : ℝ) + 1) := by
      have h2l1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h2l1]; ring
    rwa [hval] at hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim tendsto_const_nhds ?_ ?_
  · -- Eventually lb σ ≤ ∫_0^∞ |h_ℓ|^2 (1 - √(1 - eOhm σ))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ1
    have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
    have hsqrt_ge1 : 1 ≤ Real.sqrt σ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hσ1
    have hsqrt_pos : 0 < Real.sqrt σ := lt_of_lt_of_le zero_lt_one hsqrt_ge1
    obtain ⟨hu_int, hu_val⟩ := ohmic_herglotz_exact_integral hHN ℓ hℓ σ hσ_pos
    have he_int := (hpart_a σ hσ_pos).2
    -- Split Ioi 0 = Ioc 0 (√σ) ∪ Ioi (√σ)
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) (Real.sqrt σ) ∪ Ioi (Real.sqrt σ) :=
      (Ioc_union_Ioi_eq_Ioi hsqrt_pos.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) (Real.sqrt σ)) (Ioi (Real.sqrt σ)) :=
      Ioc_disjoint_Ioi_same
    have hu_split : (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * uOhm σ x) =
        (∫ x in Ioc (0 : ℝ) (Real.sqrt σ), hankelSq ℓ x * uOhm σ x) +
        (∫ x in Ioi (Real.sqrt σ), hankelSq ℓ x * uOhm σ x) := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hu_int.mono_set Ioc_subset_Ioi_self)
        (hu_int.mono_set (Ioi_subset_Ioi hsqrt_pos.le))]
    -- Tail bound: ∫_{√σ}^∞ |h_ℓ|^2 u_σ ≤ C_ℓ / √σ
    have htail_le : (∫ x in Ioi (Real.sqrt σ), hankelSq ℓ x * uOhm σ x) ≤ C_ℓ / Real.sqrt σ := by
      have hrpow_int : IntegrableOn (fun x : ℝ => C_ℓ * x ^ (-(2 : ℝ))) (Ioi (Real.sqrt σ)) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hsqrt_pos).const_mul C_ℓ
      have hmono : (∫ x in Ioi (Real.sqrt σ), hankelSq ℓ x * uOhm σ x) ≤
          ∫ x in Ioi (Real.sqrt σ), C_ℓ * x ^ (-(2 : ℝ)) := by
        refine setIntegral_mono_on (hu_int.mono_set (Ioi_subset_Ioi hsqrt_pos.le)) hrpow_int
          measurableSet_Ioi fun x hx => ?_
        have hx_gt : Real.sqrt σ < x := hx
        have hx1 : 1 ≤ x := le_trans hsqrt_ge1 hx_gt.le
        have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
        have hh_pos : 0 < hankelSq ℓ x := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx0
        have hu1 : uOhm σ x ≤ 1 := (hpt σ x hσ_pos hx0).2.1.2
        calc hankelSq ℓ x * uOhm σ x
            ≤ hankelSq ℓ x * 1 := mul_le_mul_of_nonneg_left hu1 hh_pos.le
          _ = hankelSq ℓ x := mul_one _
          _ ≤ C_ℓ * x ^ (-(2 : ℝ)) := hhankel_le x hx1
      refine le_trans hmono ?_
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hsqrt_pos]
      have heval : -(Real.sqrt σ) ^ (-(2 : ℝ) + 1) / (-(2 : ℝ) + 1) = (Real.sqrt σ)⁻¹ := by
        norm_num
        rw [Real.rpow_neg_one]
      rw [heval, div_eq_mul_inv]
    have hmain_ge : Real.pi / (2 * (2 * (ℓ : ℝ) + 1)) - C_ℓ / Real.sqrt σ ≤
        ∫ x in Ioc (0 : ℝ) (Real.sqrt σ), hankelSq ℓ x * uOhm σ x := by
      linarith
    -- On (0, √σ], pointwise lower bound
    have hfactor_nn : 0 ≤ 2 / (1 + c0⁻¹ / Real.sqrt (Real.sqrt σ)) := by positivity
    have hloc_le : (2 / (1 + c0⁻¹ / Real.sqrt (Real.sqrt σ))) *
          (∫ x in Ioc (0 : ℝ) (Real.sqrt σ), hankelSq ℓ x * uOhm σ x) ≤
        ∫ x in Ioc (0 : ℝ) (Real.sqrt σ),
          hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hu_int.mono_set Ioc_subset_Ioi_self).const_mul _)
        (he_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun x hx => ?_
      have hx0 : 0 < x := hx.1
      have hx_le : x ≤ Real.sqrt σ := hx.2
      have hh_pos : 0 < hankelSq ℓ x := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx0
      obtain ⟨_, ⟨hu0, _⟩, _, hlow⟩ := hpt σ x hσ_pos hx0
      have hR_le1 : exteriorResistance ℓ x ≤ 1 := by
        unfold exteriorResistance
        exact inv_le_one_of_one_le₀ ((lemma_1_hankel_properties_proof ℓ hℓ).2.1 x hx0)
      have hY_ge := hY_lb σ x hσ1 hx0 hx_le
      have hY_pos : 0 < (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re :=
        lt_of_lt_of_le (mul_pos hc0_pos (Real.sqrt_pos.mpr hsqrt_pos)) hY_ge
      have hratio_le : exteriorResistance ℓ x /
          (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re ≤
          c0⁻¹ / Real.sqrt (Real.sqrt σ) := by
        have h1 : exteriorResistance ℓ x /
            (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re ≤
            1 / (c0 * Real.sqrt (Real.sqrt σ)) :=
          div_le_div₀ zero_le_one hR_le1 (mul_pos hc0_pos (Real.sqrt_pos.mpr hsqrt_pos)) hY_ge
        have h2 : 1 / (c0 * Real.sqrt (Real.sqrt σ)) = c0⁻¹ / Real.sqrt (Real.sqrt σ) := by
          field_simp [hc0_pos.ne', (Real.sqrt_pos.mpr hsqrt_pos).ne']
        linarith
      have hcoef_le : 2 / (1 + c0⁻¹ / Real.sqrt (Real.sqrt σ)) ≤
          2 / (1 + exteriorResistance ℓ x /
            (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re) := by
        have hden_pos : 0 < 1 + exteriorResistance ℓ x /
            (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re := by
          have : 0 ≤ exteriorResistance ℓ x /
              (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re :=
            div_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg x) hh_pos.le)) hY_pos.le
          linarith
        exact div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
      calc (2 / (1 + c0⁻¹ / Real.sqrt (Real.sqrt σ))) * (hankelSq ℓ x * uOhm σ x)
          = hankelSq ℓ x * ((2 / (1 + c0⁻¹ / Real.sqrt (Real.sqrt σ))) * uOhm σ x) := by ring
        _ ≤ hankelSq ℓ x * ((2 / (1 + exteriorResistance ℓ x /
              (ohmicMieTEAdmittance ℓ σ (-Complex.I * (x : ℂ))).re)) * uOhm σ x) := by
            gcongr
        _ ≤ hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x)) := by
            gcongr
    -- Integral over Ioc 0 (√σ) ≤ integral over Ioi 0 (nonnegative integrand)
    have hset_le : (∫ x in Ioc (0 : ℝ) (Real.sqrt σ),
          hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x))) ≤
        ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x)) := by
      refine setIntegral_mono_set he_int ?_ (ae_of_all _ fun _ hx => Ioc_subset_Ioi_self hx)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hh_pos : 0 < hankelSq ℓ x := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx0
      obtain ⟨⟨he0, he1⟩, _, _, _⟩ := hpt σ x hσ_pos hx0
      have hnn : 0 ≤ 1 - Real.sqrt (1 - eOhm σ x) := by
        have : Real.sqrt (1 - eOhm σ x) ≤ 1 :=
          calc Real.sqrt (1 - eOhm σ x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
            _ = 1 := Real.sqrt_one
        linarith
      exact mul_nonneg hh_pos.le hnn
    calc lb σ
        ≤ (2 / (1 + c0⁻¹ / Real.sqrt (Real.sqrt σ))) *
            (∫ x in Ioc (0 : ℝ) (Real.sqrt σ), hankelSq ℓ x * uOhm σ x) :=
          mul_le_mul_of_nonneg_left hmain_ge hfactor_nn
      _ ≤ ∫ x in Ioc (0 : ℝ) (Real.sqrt σ),
            hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x)) := hloc_le
      _ ≤ ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x)) := hset_le
  · -- Eventually ∫_0^∞ |h_ℓ|^2 (1 - √(1 - eOhm σ)) ≤ π / (2ℓ + 1)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    obtain ⟨hu_int, hu_val⟩ := ohmic_herglotz_exact_integral hHN ℓ hℓ σ hσ
    have he_int := (hpart_a σ hσ).2
    have hle : (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - eOhm σ x))) ≤
        ∫ x in Ioi (0 : ℝ), 2 * (hankelSq ℓ x * uOhm σ x) := by
      refine setIntegral_mono_on he_int (hu_int.const_mul 2) measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx
      have hh_pos : 0 < hankelSq ℓ x := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hx0
      have hup := (hpt σ x hσ hx0).2.2.1
      have := mul_le_mul_of_nonneg_left hup hh_pos.le
      linarith
    rw [integral_const_mul, hu_val] at hle
    have heq : 2 * (Real.pi / (2 * (2 * (ℓ : ℝ) + 1))) = Real.pi / (2 * (ℓ : ℝ) + 1) := by
      have h2l1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h2l1]
    linarith

end PartII

/-! ### Combined Theorem 2 (`thm:nonmag`) -/

/-- **Theorem 2 (`thm:nonmag`, Exact Full-Wave Non-Magnetic TE Multipole Causal Law)** — complete
proof combining Part (i) (given the Theorem 1 Herglotz bridge `hBridge`) and Part (ii) (pure
Mathlib + `HerglotzNevanlinnaInput`, zero external Bessel inputs). -/
theorem theorem_2_nonmagnetic_te_causal_law_proof
    (hHN : HerglotzNevanlinnaInput)
    (hBridge : ∀ (body : PassiveContractionData), HasEllipticRegBdry body →
      ∀ (α : MultipoleChannel) (C : ℝ),
      0 < C →
      (∀ s : ℝ, 0 < s →
        ∃ y_s : ℝ, y_s ≤ C * s ∧
          ∀ (ur jr : ℝ → VSHSpace),
            (∀ r : ℝ, 0 < r → r < 1 →
              (∀ β : MultipoleChannel,
                @inner ℂ VSHSpace _ (basisVec β) (ur r) +
                  exteriorImpedance β.ell (s : ℂ) * @inner ℂ VSHSpace _ (basisVec β) (jr r) =
                  if β = α then (1 : ℂ) else 0) ∧
              jr r - ur r = (r : ℂ) • body.gammaL (s : ℂ) (jr r + ur r)) →
            Tendsto (fun r : ℝ => (@inner ℂ VSHSpace _ (basisVec α) (jr r)).re)
              (𝓝[<] (1 : ℝ)) (𝓝 y_s)) →
      IsFeasibleSpectrum α.ell (Real.pi * C)
        (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
      IsFeasibleSpectrum α.ell (Real.pi * C)
        (fun x : ℝ => channelAbsorptivity (body.scatOp x) α)) :
    (∀ body : NonMagneticBodyInput,
      ∀ α : MultipoleChannel, α.pol = Polarization.TE →
        IsFeasibleSpectrum α.ell (budgetNonMag α.ell Polarization.TE)
          (fun x : ℝ => channelEmissivity (body.scatOp x) α) ∧
        IsFeasibleSpectrum α.ell (budgetNonMag α.ell Polarization.TE)
          (fun x : ℝ => channelAbsorptivity (body.scatOp x) α)) ∧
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
        atTop (𝓝 (Real.pi / (2 * (ℓ : ℝ) + 1)))) :=
  ⟨theorem_2_part1_nonmagnetic_te_bound hBridge, theorem_2_part2_ohmic_sphere_sharpness hHN⟩

end FiniteStefanBoltzmann
