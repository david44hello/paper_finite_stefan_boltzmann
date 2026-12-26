-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FiniteStefanBoltzmann.Defs
public import FiniteStefanBoltzmann.Proofs.Lemma1Hankel
public import FiniteStefanBoltzmann.Proofs.PlanckIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Watson's Inequality, Olver Airy Turning-Point Lemmas, and Theorem 3 Part (iv)

This file proves:
1. `watson_hankelSq` — unconditional proof of Watson's strict Bessel modulus inequality
   `|h_ℓ^{(1)}(x)|^2 < (x √(x^2 - (ℓ+1/2)^2))^{-1}` for `ℓ ≥ 1`, `x > ℓ + 1/2`, from `rayleighSum`.
2. `olver_upper_from_input` and `olver_lower_int_from_input` — turning-point log-slope and
   sub-caustic integral bounds derived from `OlverAiryInput` and `log_hankelSq_convex`.
3. `thm3_airy_limit` and `thm3_bddAbove` — Theorem 3 Part (iv) (exact macroscopic Airy-caustic
   recovery `C_Airy` for both `PsiGen` and `PsiNonMag`) and global boundedness `BddAbove`.
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology
open Filter MeasureTheory Set

/-! ### Section 0: Elementary Analytic Helpers -/

/-- For every `r > 0` and `x > 0`, `log x ≤ x ^ r / r`. -/
private lemma log_le_rpow_div {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    Real.log x ≤ x ^ r / r := by
  have h1 : Real.log (x ^ r) ≤ x ^ r - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx r)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hr]
  linarith

/-- For every `p > 0` and `q : ℝ`, `(log x)^q * x^(-p) → 0` as `x → ∞`. -/
private lemma tendsto_log_rpow_mul_rpow_neg {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    Tendsto (fun x : ℝ => (Real.log x) ^ q * x ^ (-p)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simpa using _root_.tendsto_rpow_neg_atTop hp
  · set r : ℝ := p / (2 * q)
    have hr : 0 < r := by positivity
    have hupper : Tendsto (fun x : ℝ => r ^ (-q) * x ^ (-(p / 2))) atTop (𝓝 0) := by
      simpa using (_root_.tendsto_rpow_neg_atTop (half_pos hp)).const_mul (r ^ (-q))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) q) (Real.rpow_nonneg (by linarith) _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hlog : Real.log x ≤ x ^ r / r := log_le_rpow_div hr hx0
      have hpow : (Real.log x) ^ q ≤ (x ^ r / r) ^ q :=
        Real.rpow_le_rpow (Real.log_nonneg hx) hlog hq
      rw [Real.div_rpow (Real.rpow_nonneg hx0.le r) hr.le, ← Real.rpow_mul hx0.le] at hpow
      have hrq : r * q = p / 2 := by simp only [r]; field_simp [hq_pos.ne']
      rw [hrq] at hpow
      calc (Real.log x) ^ q * x ^ (-p)
          ≤ (x ^ (p / 2) / r ^ q) * x ^ (-p) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx0.le _)
        _ = r ^ (-q) * (x ^ (p / 2) * x ^ (-p)) := by
            rw [Real.rpow_neg hr.le, div_eq_mul_inv]; ring
        _ = r ^ (-q) * x ^ (-(p / 2)) := by
            rw [← Real.rpow_add hx0]; congr 2; ring

/-- Secant-slope monotonicity for a convex function on `(0, ∞)`:
if `0 < x ≤ y ≤ x0 < x1`, then
`((f x0 - f x1) / (x1 - x0)) * (y - x) ≤ f x - f y`. -/
private lemma convexOn_neg_secant_ge {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi (0 : ℝ)) f)
    {x y x0 x1 : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyx0 : y ≤ x0) (hx0x1 : x0 < x1) :
    ((f x0 - f x1) / (x1 - x0)) * (y - x) ≤ f x - f y := by
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · simp
  have hx0 : 0 < x0 := lt_of_lt_of_le (lt_trans hx hxy_lt) hyx0
  have hx1 : 0 < x1 := lt_trans hx0 hx0x1
  have h1 : (f x0 - f x1) / (x1 - x0) ≤ (f x - f x0) / (x0 - x) := by
    have hx_lt_x0 : x < x0 := lt_of_lt_of_le hxy_lt hyx0
    have hden1 : 0 < x1 - x0 := sub_pos.mpr hx0x1
    have hden2 : 0 < x0 - x := sub_pos.mpr hx_lt_x0
    have hden3 : 0 < x1 - x := sub_pos.mpr (lt_trans hx_lt_x0 hx0x1)
    set c := (x1 - x0) / (x1 - x)
    set d := (x0 - x) / (x1 - x)
    have hc : 0 ≤ c := div_nonneg hden1.le hden3.le
    have hd : 0 ≤ d := div_nonneg hden2.le hden3.le
    have hcd : c + d = 1 := by simp only [c, d]; field_simp [hden3.ne']; ring
    have hcomb : c • x + d • x1 = x0 := by
      simp only [c, d, smul_eq_mul]; field_simp [hden3.ne']; ring
    have hconv := hf.2 hx hx1 hc hd hcd
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have hmul : (x1 - x) * f x0 ≤ (x1 - x0) * f x + (x0 - x) * f x1 := by
      have := mul_le_mul_of_nonneg_left hconv hden3.le
      simp only [c, d] at this
      have hrew : (x1 - x) * ((x1 - x0) / (x1 - x) * f x + (x0 - x) / (x1 - x) * f x1) =
          (x1 - x0) * f x + (x0 - x) * f x1 := by
        field_simp [hden3.ne']
      linarith
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith
  have h2 : (f x - f x0) / (x0 - x) ≤ (f x - f y) / (y - x) := by
    rcases eq_or_lt_of_le hyx0 with rfl | hy_lt_x0
    · exact le_rfl
    have hden1 : 0 < x0 - x := sub_pos.mpr (lt_trans hxy_lt hy_lt_x0)
    have hden2 : 0 < y - x := sub_pos.mpr hxy_lt
    set a := (x0 - y) / (x0 - x)
    set b := (y - x) / (x0 - x)
    have ha : 0 ≤ a := div_nonneg (sub_pos.mpr hy_lt_x0).le hden1.le
    have hb : 0 ≤ b := div_nonneg hden2.le hden1.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp [hden1.ne']; ring
    have hcomb : a • x + b • x0 = y := by
      simp only [a, b, smul_eq_mul]; field_simp [hden1.ne']; ring
    have hconv := hf.2 hx hx0 ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have hmul : (x0 - x) * f y ≤ (x0 - y) * f x + (y - x) * f x0 := by
      have := mul_le_mul_of_nonneg_left hconv hden1.le
      simp only [a, b] at this
      have hrew : (x0 - x) * ((x0 - y) / (x0 - x) * f x + (y - x) / (x0 - x) * f x0) =
          (x0 - y) * f x + (y - x) * f x0 := by
        field_simp [hden1.ne']
      linarith
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith
  have hle : (f x0 - f x1) / (x1 - x0) ≤ (f x - f y) / (y - x) := le_trans h1 h2
  exact (le_div_iff₀ (sub_pos.mpr hxy_lt)).mp hle

/-! ### Section 1: Unconditional Proof of Watson's Strict Bessel Modulus Inequality -/

/-- Rising-factorial binomial coefficient `c(p, k) = ∏_{j=0}^{k-1} (p + j) / (j + 1)`. -/
private noncomputable def negBinomCoeff (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((p + (k : ℝ)) / ((k : ℝ) + 1)) * negBinomCoeff p k

private lemma negBinomCoeff_shift (p : ℝ) (j : ℕ) :
    ((j : ℝ) + 1) * negBinomCoeff p (j + 1) = p * negBinomCoeff (p + 1) j := by
  induction j with
  | zero =>
    simp [negBinomCoeff]
  | succ k ih =>
    have h1 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [negBinomCoeff]
    calc (((k + 1 : ℕ) : ℝ) + 1) *
          ((p + ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) + 1) *
            ((p + (k : ℝ)) / ((k : ℝ) + 1) * negBinomCoeff p k))
        = ((p + 1 + (k : ℝ)) / ((k : ℝ) + 1)) * (((k : ℝ) + 1) * negBinomCoeff p (k + 1)) := by
          simp only [negBinomCoeff]
          push_cast
          field_simp [h1, h2]
          ring
      _ = ((p + 1 + (k : ℝ)) / ((k : ℝ) + 1)) * (p * negBinomCoeff (p + 1) k) := by rw [ih]
      _ = p * ((p + 1 + (k : ℝ)) / ((k : ℝ) + 1) * negBinomCoeff (p + 1) k) := by ring

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Strict finite-sum binomial bound: for every `N : ℕ`, `p > 0`, and `t ∈ (0, 1)`,
`∑_{k=0}^N c(p, k) t^k < (1 - t)^{-p}`. -/
private lemma sum_negBinomCoeff_lt_rpow (N : ℕ) :
    ∀ (p : ℝ), 0 < p → ∀ (t : ℝ), 0 < t → t < 1 →
      ∑ k ∈ Finset.range (N + 1), negBinomCoeff p k * t ^ k < (1 - t) ^ (-p) := by
  induction N with
  | zero =>
    intro p hp t ht ht1
    rw [Finset.sum_range_one, pow_zero, mul_one]
    simp only [negBinomCoeff]
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hlt : (1 - t) ^ p < 1 := Real.rpow_lt_one h1t.le (by linarith) hp
    rw [Real.rpow_neg h1t.le]
    exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos h1t p, hlt⟩
  | succ n ih =>
    intro p hp t ht ht1
    let g : ℝ → ℝ := fun s =>
      (1 - s) ^ (-p) - ∑ k ∈ Finset.range (n + 2), negBinomCoeff p k * s ^ k
    have hg0 : g 0 = 0 := by
      simp only [g, sub_zero, Real.one_rpow]
      rw [Finset.sum_range_succ']
      have hzero : ∑ k ∈ Finset.range (n + 1), negBinomCoeff p (k + 1) * (0 : ℝ) ^ (k + 1) = 0 := by
        apply Finset.sum_eq_zero; intro k _; simp
      rw [hzero, zero_add, pow_zero, mul_one, negBinomCoeff, sub_self]
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) (fun s hs => ?_)
        left; linarith [hs.2]
      · exact (continuous_finset_sum' (Finset.range (n + 2))
          (fun k x => negBinomCoeff p k * x ^ k)
          (fun k _ => continuous_const.mul (continuous_pow k))).continuousOn
    have hg_deriv : ∀ s ∈ Ioo 0 t, 0 < deriv g s := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hs1 : s < 1 := lt_trans hs.2 ht1
      have h1s : 0 < 1 - s := sub_pos.mpr hs1
      have hd1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (-p)) (p * (1 - s) ^ (-(p + 1))) s := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
        have hrpow := hsub.rpow_const (p := -p) (Or.inl h1s.ne')
        convert hrpow using 1
        have : -p - 1 = -(p + 1) := by ring
        rw [this]; ring
      have hd2 : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (n + 2), negBinomCoeff p k * x ^ k)
          (∑ j ∈ Finset.range (n + 1), p * negBinomCoeff (p + 1) j * s ^ j) s := by
        have hsum : HasDerivAt
            (fun x : ℝ => ∑ k ∈ Finset.range (n + 2), negBinomCoeff p k * x ^ k)
            (∑ k ∈ Finset.range (n + 2),
              negBinomCoeff p k * ((k : ℝ) * s ^ (k - 1))) s := by
          simpa using HasDerivAt.fun_sum (u := Finset.range (n + 2))
            (fun k _ => (hasDerivAt_pow k s).const_mul (negBinomCoeff p k))
        convert hsum using 1
        conv_rhs => rw [Finset.sum_range_succ']
        have h0 : negBinomCoeff p 0 * (((0 : ℕ) : ℝ) * s ^ (0 - 1)) = 0 := by simp
        rw [h0, add_zero]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Nat.add_sub_cancel]
        have hsh := negBinomCoeff_shift p j
        push_cast
        calc p * negBinomCoeff (p + 1) j * s ^ j
            = (((j : ℝ) + 1) * negBinomCoeff p (j + 1)) * s ^ j := by rw [← hsh]
          _ = negBinomCoeff p (j + 1) * (((j : ℝ) + 1) * s ^ j) := by ring
      have hd : HasDerivAt g (p * (1 - s) ^ (-(p + 1)) -
          ∑ j ∈ Finset.range (n + 1), p * negBinomCoeff (p + 1) j * s ^ j) s :=
        hd1.fun_sub hd2
      rw [hd.deriv]
      have hih := ih (p + 1) (by linarith) s hs0 hs1
      have hfac : p * (1 - s) ^ (-(p + 1)) -
          ∑ j ∈ Finset.range (n + 1), p * negBinomCoeff (p + 1) j * s ^ j =
          p * ((1 - s) ^ (-(p + 1)) -
            ∑ j ∈ Finset.range (n + 1), negBinomCoeff (p + 1) j * s ^ j) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hfac]
      exact mul_pos hp (sub_pos.mpr hih)
    have hmono : StrictMonoOn g (Icc 0 t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hg_cont ?_
      intro s hs
      rw [interior_Icc] at hs
      exact hg_deriv s hs
    have hgt : g 0 < g t := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
    rw [hg0] at hgt
    exact sub_pos.mp hgt

/-- Central binomial identity: `negBinomCoeff (1/2) k = (2k)! / (2^{2k} (k!)^2)`. -/
private lemma negBinomCoeff_half (k : ℕ) :
    negBinomCoeff (1 / 2 : ℝ) k =
      (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ (2 * k) * (Nat.factorial k : ℝ) ^ 2) := by
  induction k with
  | zero =>
    simp [negBinomCoeff]
  | succ m ih =>
    simp only [negBinomCoeff, ih]
    have ha : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [ha, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
        Nat.factorial_succ m, pow_add (2 : ℝ) (2 * m + 1) 1, pow_add (2 : ℝ) (2 * m) 1]
    have hne1 : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    have hne2 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hne3 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hne1, hne2, hne3]
    ring

/-- Factorial ratio bound: for `k ≤ ℓ`, `(ℓ + k)! / (ℓ - k)! ≤ (ℓ + 1/2)^{2k}`. -/
private lemma factorial_ratio_le_nu_pow (ℓ k : ℕ) (hk : k ≤ ℓ) :
    (Nat.factorial (ℓ + k) : ℝ) / (Nat.factorial (ℓ - k) : ℝ) ≤
      ((ℓ : ℝ) + 1 / 2) ^ (2 * k) := by
  induction k with
  | zero =>
    have h : (Nat.factorial ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
    simp [h]
  | succ m ih =>
    have hm : m ≤ ℓ := Nat.le_of_succ_le hk
    have hih := ih hm
    have hsub : ℓ - m = (ℓ - (m + 1)) + 1 := by omega
    have hadd : ℓ + (m + 1) = (ℓ + m) + 1 := by omega
    have hstep : (Nat.factorial (ℓ + (m + 1)) : ℝ) / (Nat.factorial (ℓ - (m + 1)) : ℝ) =
        (((ℓ : ℝ) + 1 / 2) ^ 2 - ((m : ℝ) + 1 / 2) ^ 2) *
          ((Nat.factorial (ℓ + m) : ℝ) / (Nat.factorial (ℓ - m) : ℝ)) := by
      rw [hadd, hsub, Nat.factorial_succ (ℓ + m), Nat.factorial_succ (ℓ - (m + 1))]
      have hne : (Nat.factorial (ℓ - (m + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((ℓ - (m + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hℓm : ((ℓ - (m + 1) + 1 : ℕ) : ℝ) = (ℓ : ℝ) - (m : ℝ) := by
        have hnat : ℓ - (m + 1) + 1 + m = ℓ := by omega
        have hcast : ((ℓ - (m + 1) + 1 : ℕ) : ℝ) + (m : ℝ) = (ℓ : ℝ) := by exact_mod_cast hnat
        linarith
      have hℓm_ne : (ℓ : ℝ) - (m : ℝ) ≠ 0 := by
        rw [← hℓm]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      push_cast at hℓm ⊢
      rw [hℓm]
      field_simp [hne, hℓm_ne]
      ring
    rw [hstep]
    have hfac_le : ((ℓ : ℝ) + 1 / 2) ^ 2 - ((m : ℝ) + 1 / 2) ^ 2 ≤ ((ℓ : ℝ) + 1 / 2) ^ 2 := by
      nlinarith
    have hfac_nonneg : 0 ≤ ((ℓ : ℝ) + 1 / 2) ^ 2 - ((m : ℝ) + 1 / 2) ^ 2 := by
      have hm_le : (m : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hm
      nlinarith
    have hratio_nonneg : 0 ≤ (Nat.factorial (ℓ + m) : ℝ) / (Nat.factorial (ℓ - m) : ℝ) := by
      positivity
    calc (((ℓ : ℝ) + 1 / 2) ^ 2 - ((m : ℝ) + 1 / 2) ^ 2) *
            ((Nat.factorial (ℓ + m) : ℝ) / (Nat.factorial (ℓ - m) : ℝ))
        ≤ ((ℓ : ℝ) + 1 / 2) ^ 2 * ((ℓ : ℝ) + 1 / 2) ^ (2 * m) :=
          mul_le_mul hfac_le hih hratio_nonneg (by positivity)
      _ = ((ℓ : ℝ) + 1 / 2) ^ (2 * (m + 1)) := by
          rw [← pow_add]; congr 1; omega

/-- **Watson's Strict Bessel Modulus Inequality** (unconditional, pure Mathlib):
For every `ℓ ≥ 1` and `x > ℓ + 1/2`, `|h_ℓ^{(1)}(x)|^2 < (x √(x^2 - (ℓ + 1/2)^2))^{-1}`. -/
theorem watson_hankelSq (ℓ : ℕ) (_hℓ : 1 ≤ ℓ) (x : ℝ) (hx : (ℓ : ℝ) + 1 / 2 < x) :
    hankelSq ℓ x < (x * Real.sqrt (x ^ 2 - ((ℓ : ℝ) + 1 / 2) ^ 2))⁻¹ := by
  set ν : ℝ := (ℓ : ℝ) + 1 / 2
  have hν : 0 < ν := by positivity
  have hx0 : 0 < x := lt_trans hν hx
  set u : ℝ := (ν / x) ^ 2
  have hu0 : 0 < u := by positivity
  have hνx_lt : ν / x < 1 := (div_lt_one hx0).mpr hx
  have hu1 : u < 1 := by
    have : (ν / x) ^ 2 < 1 ^ 2 := by nlinarith [div_pos hν hx0]
    simpa [u] using this
  have hray_le : rayleighSum ℓ x ≤ ∑ k ∈ Finset.range (ℓ + 1), negBinomCoeff (1 / 2 : ℝ) k * u ^ k := by
    unfold rayleighSum
    apply Finset.sum_le_sum
    intro k hk
    have hkl : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [negBinomCoeff_half k]
    have hfac := factorial_ratio_le_nu_pow ℓ k hkl
    have hu_pow : u ^ k = ν ^ (2 * k) * x ^ (-(2 * (k : ℤ))) := by
      simp only [u, div_pow, ← pow_mul, mul_comm 2 k]
      rw [div_eq_mul_inv, zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, mul_comm k 2]
    rw [hu_pow]
    have hrewrite :
        (((Nat.factorial (2 * k) * Nat.factorial (ℓ + k) : ℕ) : ℝ) /
          ((2 : ℝ) ^ (2 * k) * (Nat.factorial k : ℝ) ^ 2 * (Nat.factorial (ℓ - k) : ℝ))) *
          x ^ (-(2 * (k : ℤ))) =
        ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ (2 * k) * (Nat.factorial k : ℝ) ^ 2)) *
          ((Nat.factorial (ℓ + k) : ℝ) / (Nat.factorial (ℓ - k) : ℝ)) *
          x ^ (-(2 * (k : ℤ))) := by
      push_cast; ring
    rw [hrewrite, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hx0.le _)
    exact mul_le_mul_of_nonneg_left hfac (by positivity)
  have hbinom : ∑ k ∈ Finset.range (ℓ + 1), negBinomCoeff (1 / 2 : ℝ) k * u ^ k <
      (1 - u) ^ (-(1 / 2 : ℝ)) :=
    sum_negBinomCoeff_lt_rpow ℓ (1 / 2 : ℝ) (by norm_num) u hu0 hu1
  have hsub_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  have hrhs : (1 - u) ^ (-(1 / 2 : ℝ)) = x / Real.sqrt (x ^ 2 - ν ^ 2) := by
    have h1u : 1 - u = (x ^ 2 - ν ^ 2) / x ^ 2 := by
      simp only [u, div_pow]; field_simp [hx0.ne']
    rw [h1u, Real.rpow_neg (div_nonneg hsub_pos.le (sq_nonneg x)),
        ← Real.sqrt_eq_rpow, Real.sqrt_div hsub_pos.le, Real.sqrt_sq hx0.le, inv_div]
  have hx2h : x ^ 2 * hankelSq ℓ x < x / Real.sqrt (x ^ 2 - ν ^ 2) := by
    rw [x_sq_mul_hankelSq_eq_rayleighSum ℓ hx0, ← hrhs]
    exact lt_of_le_of_lt hray_le hbinom
  have hdiv : hankelSq ℓ x < (x / Real.sqrt (x ^ 2 - ν ^ 2)) / x ^ 2 := by
    have := div_lt_div_of_pos_right hx2h (sq_pos_of_pos hx0)
    rwa [mul_div_cancel_left₀ _ (sq_pos_of_pos hx0).ne'] at this
  refine lt_of_lt_of_eq hdiv ?_
  have hsqne : Real.sqrt (x ^ 2 - ν ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  field_simp [hx0.ne', hsqne]

/-! ### Section 2: Turning-Point Log-Slope & Sub-Caustic Integral Bounds from `OlverAiryInput` -/

/-- Airy turning-point shift `t_+(ε, ℓ) = ((1 + ε) / 4 * log (ℓ + 1/2))^{2/3}`. -/
noncomputable def airyTPlus (ε : ℝ) (ℓ : ℕ) : ℝ :=
  (((1 + ε) / 4) * Real.log ((ℓ : ℝ) + 1 / 2)) ^ (2 / 3 : ℝ)

/-- Airy turning-point upper cutoff `x_0(ε, ℓ) = ν - (ν / 2)^{1/3} t_+(ε, ℓ)`. -/
noncomputable def airyXPlus (ε : ℝ) (ℓ : ℕ) : ℝ :=
  let ν : ℝ := (ℓ : ℝ) + 1 / 2
  ν - (ν / 2) ^ (1 / 3 : ℝ) * airyTPlus ε ℓ

/-- Airy turning-point lower shift `t_-(ε, ℓ) = ((1 - ε) / 4 * log (ℓ + 1/2))^{2/3}`. -/
noncomputable def airyTMinus (ε : ℝ) (ℓ : ℕ) : ℝ :=
  (((1 - ε) / 4) * Real.log ((ℓ : ℝ) + 1 / 2)) ^ (2 / 3 : ℝ)

/-- Airy turning-point lower cutoff `x_-(ε, ℓ) = ν - (ν / 2)^{1/3} t_-(ε, ℓ)`. -/
noncomputable def airyXMinus (ε : ℝ) (ℓ : ℕ) : ℝ :=
  let ν : ℝ := (ℓ : ℝ) + 1 / 2
  ν - (ν / 2) ^ (1 / 3 : ℝ) * airyTMinus ε ℓ

/-- Elementary lower bound for the Airy log-difference: for `t ≥ 100`,
`(3 / 2) t^{1/2} ≤ log(1/3) + (1/2) log((t - 1) / t) + (4/3)(t^{3/2} - (t - 1)^{3/2})`. -/
private lemma airy_log_diff_step {t : ℝ} (ht : 100 ≤ t) :
    (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) ≤
      Real.log (1 / 3 : ℝ) + (1 / 2 : ℝ) * Real.log ((t - 1) / t) +
        ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ) - (4 / 3 : ℝ) * (t - 1) ^ (3 / 2 : ℝ)) := by
  set t1 : ℝ := t - 1
  have ht0 : 0 < t := by linarith
  have ht1_pos : 0 < t1 := by simp only [t1]; linarith
  have hexp_diff : 2 * t1 ^ (1 / 2 : ℝ) ≤
      (4 / 3 : ℝ) * t ^ (3 / 2 : ℝ) - (4 / 3 : ℝ) * t1 ^ (3 / 2 : ℝ) := by
    let φ : ℝ → ℝ := fun s => (4 / 3 : ℝ) * s ^ (3 / 2 : ℝ)
    have hcont : ContinuousOn φ (Icc t1 t) :=
      continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id (fun s hs => Or.inl (show s ≠ 0 by linarith [hs.1])))
    have hderiv : ∀ s ∈ Ioo t1 t, HasDerivAt φ (2 * s ^ (1 / 2 : ℝ)) s := by
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hd := (hasDerivAt_id' s).rpow_const (p := (3 / 2 : ℝ)) (Or.inl hs0.ne')
      convert hd.const_mul (4 / 3 : ℝ) using 1
      norm_num; ring
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope φ (fun s => 2 * s ^ (1 / 2 : ℝ))
      (by simp only [t1]; linarith : t1 < t) hcont hderiv
    have hsub : t - t1 = 1 := by simp only [t1]; ring
    rw [hsub, div_one] at hceq
    rw [← hceq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht1_pos.le hc.1.le (by norm_num)) (by norm_num)
  have ht1_ratio : (1 / 2 : ℝ) ≤ t1 / t := by
    rw [le_div_iff₀ ht0]; simp only [t1]; linarith
  have hlog_const : -(2 : ℝ) ≤ Real.log (1 / 3 : ℝ) + (1 / 2 : ℝ) * Real.log (t1 / t) := by
    have hlog13 : -(3 / 2 : ℝ) ≤ Real.log (1 / 3 : ℝ) := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num), Real.exp_neg]
      have hexp : Real.exp (3 / 2 : ℝ) ≥ 3 := by
        have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h1
        linarith
      calc (Real.exp (3 / 2 : ℝ))⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
        _ = 1 / 3 := by ring
    have hlog12 : -(1 : ℝ) ≤ Real.log (t1 / t) := by
      calc -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
            rw [← Real.exp_le_exp, Real.exp_log (by norm_num), Real.exp_neg]
            have h1 := Real.add_one_le_exp (1 : ℝ)
            calc (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
              _ = 1 / 2 := by ring
        _ ≤ Real.log (t1 / t) := Real.log_le_log (by norm_num) ht1_ratio
    linarith
  have ht1_sqrt : (7 / 8 : ℝ) * t ^ (1 / 2 : ℝ) ≤ t1 ^ (1 / 2 : ℝ) := by
    have h1 : (49 / 64 : ℝ) * t ≤ t1 := by simp only [t1]; linarith
    have hr := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [Real.mul_rpow (by norm_num) ht0.le] at hr
    have h49 : (49 / 64 : ℝ) ^ (1 / 2 : ℝ) = 7 / 8 := by
      rw [← Real.sqrt_eq_rpow]
      have : (49 / 64 : ℝ) = (7 / 8 : ℝ) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rwa [h49] at hr
  have ht_sqrt10 : (10 : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) ht (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h100 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
      rw [← Real.sqrt_eq_rpow]
      have : (100 : ℝ) = 10 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

/-- Turning-point lower bound on `(hankelSq ℓ x_0)^{-1}` and negative log-slope on `(0, x_0]`,
derived purely from `OlverAiryInput` and `log_hankelSq_convex`. -/
theorem olver_upper_from_input (hOlver : OlverAiryInput) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (L0 : ℕ) (C : ℝ), 1 ≤ L0 ∧ 0 < C ∧
      ∀ ℓ : ℕ, L0 ≤ ℓ →
        let ν : ℝ := (ℓ : ℝ) + 1 / 2
        let tP : ℝ := airyTPlus ε ℓ
        let x0 : ℝ := airyXPlus ε ℓ
        1 ≤ tP ∧ ν / 2 ≤ x0 ∧ x0 < ν ∧
        (hankelSq ℓ x0)⁻¹ ≤ C * ν ^ ((4 - ε) / 3 : ℝ) * tP ^ (1 / 2 : ℝ) ∧
        ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ x0 →
          ν ^ (-(1 / 3 : ℝ)) * tP ^ (1 / 2 : ℝ) * (y - x) ≤
            Real.log (hankelSq ℓ x) - Real.log (hankelSq ℓ y) := by
  obtain ⟨L1, C1, hL1, hC1, hpt⟩ := hOlver.olver_pointwise
  -- Asymptotic thresholds for ν = ℓ + 1/2
  have htP_top : Tendsto (fun x : ℝ => (((1 + ε) / 4) * Real.log x) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      (Real.tendsto_log_atTop.const_mul_atTop (by positivity))
  have htP_ratio : Tendsto
      (fun x : ℝ => (((1 + ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) * x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_log_rpow_mul_rpow_neg (p := 1 / 4) (q := 2 / 3) (by norm_num) (by norm_num)).const_mul
      (((1 + ε) / 4) ^ (2 / 3 : ℝ))
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.mul_rpow (by positivity) (Real.log_nonneg hx), mul_assoc]
  have h1 : ∀ᶠ x : ℝ in atTop, (100 : ℝ) ≤ (((1 + ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) :=
    htP_top.eventually (eventually_ge_atTop 100)
  have h2 : ∀ᶠ x : ℝ in atTop,
      (((1 + ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) * x ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    htP_ratio.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have h3 : ∀ᶠ x : ℝ in atTop, (100 : ℝ) ≤ x := eventually_ge_atTop 100
  have h4 : ∀ᶠ x : ℝ in atTop, C1 * (x ^ (-(1 / 24 : ℝ))) ≤ 1 / 4 := by
    have hl : Tendsto (fun x : ℝ => C1 * x ^ (-(1 / 24 : ℝ))) atTop (𝓝 0) := by
      simpa using (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 24)).const_mul C1
    exact hl.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have h5 : ∀ᶠ x : ℝ in atTop,
      C1 * ((((1 + ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) - 1) ^ (-(3 / 2 : ℝ)) ≤ 1 / 4 := by
    have hsub : Tendsto (fun x : ℝ => (((1 + ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using htP_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    have hl : Tendsto (fun x : ℝ => C1 * ((((1 + ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) - 1) ^ (-(3 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hsub).const_mul C1
    exact hl.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hall := (((h1.and h2).and h3).and h4).and h5
  rw [eventually_atTop] at hall
  obtain ⟨M, hM⟩ := hall
  refine ⟨max L1 (Nat.ceil M), 2 * (2 : ℝ) ^ (1 / 3 : ℝ), le_trans hL1 (le_max_left _ _),
    by positivity, ?_⟩
  intro ℓ hℓ
  have hℓ1 : L1 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  set ν : ℝ := (ℓ : ℝ) + 1 / 2 with hν_def
  have hνM : M ≤ ν := by
    have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hle : (Nat.ceil M : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hℓ)
    linarith [hν_def]
  obtain ⟨⟨⟨⟨ht100, htratio⟩, hν100⟩, hC1ν⟩, hC1t⟩ := hM ν hνM
  set tP : ℝ := airyTPlus ε ℓ with htP_def
  set x0 : ℝ := airyXPlus ε ℓ with hx0_def
  have hx0_eq : x0 = ν - (ν / 2) ^ (1 / 3 : ℝ) * tP := rfl
  have hν_pos : 0 < ν := by linarith
  have htP_ge100 : 100 ≤ tP := ht100
  have htP_ge1 : 1 ≤ tP := by linarith
  have htP_le_q : tP ≤ ν ^ (1 / 4 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right htratio (Real.rpow_nonneg hν_pos.le (1 / 4 : ℝ))
    rw [one_mul, mul_assoc, ← Real.rpow_add hν_pos, neg_add_cancel, Real.rpow_zero, mul_one] at h
    exact h
  have hν_shift_le : (ν / 2) ^ (1 / 3 : ℝ) * tP ≤ ν / 2 := by
    have h1 : (ν / 2) ^ (1 / 3 : ℝ) ≤ ν ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hprod : (ν / 2) ^ (1 / 3 : ℝ) * tP ≤ ν ^ (7 / 12 : ℝ) := by
      calc (ν / 2) ^ (1 / 3 : ℝ) * tP
          ≤ ν ^ (1 / 3 : ℝ) * ν ^ (1 / 4 : ℝ) :=
            mul_le_mul h1 htP_le_q (by positivity) (by positivity)
        _ = ν ^ (7 / 12 : ℝ) := by rw [← Real.rpow_add hν_pos]; norm_num
    have h712 : ν ^ (7 / 12 : ℝ) ≤ ν / 2 := by
      have h2pow : (2 : ℝ) ≤ ν ^ (5 / 12 : ℝ) := by
        have h12 : (2 : ℝ) ^ (12 : ℕ) ≤ ν ^ (5 : ℕ) := by
          have : (100 : ℝ) ^ (5 : ℕ) ≤ ν ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hν100 5
          linarith [show (2 : ℝ) ^ (12 : ℕ) ≤ (100 : ℝ) ^ (5 : ℕ) by norm_num]
        have hr := Real.rpow_le_rpow (by positivity) h12 (show (0 : ℝ) ≤ 1 / 12 by norm_num)
        rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_natCast ν 5,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hν_pos.le] at hr
        norm_num at hr
        exact hr
      have hmul : 2 * ν ^ (7 / 12 : ℝ) ≤ ν := by
        calc 2 * ν ^ (7 / 12 : ℝ)
            ≤ ν ^ (5 / 12 : ℝ) * ν ^ (7 / 12 : ℝ) :=
              mul_le_mul_of_nonneg_right h2pow (by positivity)
          _ = ν := by rw [← Real.rpow_add hν_pos]; norm_num
      linarith
    exact le_trans hprod h712
  have hx0_ge : ν / 2 ≤ x0 := by rw [hx0_eq]; linarith
  have hx0_lt : x0 < ν := by
    rw [hx0_eq]
    have : 0 < (ν / 2) ^ (1 / 3 : ℝ) * tP := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by linarith)
    linarith
  -- Error bound ≤ 1/2 at both tP and tP - 1
  have herr_le : ∀ t : ℝ, tP - 1 ≤ t → t ≤ tP →
      C1 * (t ^ (-(3 / 2 : ℝ)) + t ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) ≤ 1 / 2 := by
    intro t ht_lo ht_hi
    have ht_pos : 0 < t := by linarith
    have ht_sub_pos : 0 < tP - 1 := by linarith
    have ha : t ^ (-(3 / 2 : ℝ)) ≤ (tP - 1) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht_sub_pos ht_lo (by norm_num)
    have hb : t ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ)) ≤ ν ^ (-(1 / 24 : ℝ)) := by
      have htq : t ≤ ν ^ (1 / 4 : ℝ) := le_trans ht_hi htP_le_q
      have h52 : t ^ (5 / 2 : ℝ) ≤ ν ^ (5 / 8 : ℝ) := by
        calc t ^ (5 / 2 : ℝ)
            ≤ (ν ^ (1 / 4 : ℝ)) ^ (5 / 2 : ℝ) :=
              Real.rpow_le_rpow ht_pos.le htq (by norm_num)
          _ = ν ^ (5 / 8 : ℝ) := by rw [← Real.rpow_mul hν_pos.le]; norm_num
      calc t ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))
          ≤ ν ^ (5 / 8 : ℝ) * ν ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right h52 (by positivity)
        _ = ν ^ (-(1 / 24 : ℝ)) := by rw [← Real.rpow_add hν_pos]; norm_num
    have hmul1 : C1 * t ^ (-(3 / 2 : ℝ)) ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_left ha hC1.le) hC1t
    have hmul2 : C1 * (t ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_left hb hC1.le) hC1ν
    linarith
  -- Pointwise Olver at t = tP
  have hptP := hpt ℓ hℓ1 tP htP_ge1 htP_le_q
  have herrP : C1 * (tP ^ (-(3 / 2 : ℝ)) + tP ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) ≤ 1 / 2 :=
    herr_le tP (by linarith) le_rfl
  have hexpP : Real.exp ((4 / 3 : ℝ) * tP ^ (3 / 2 : ℝ)) = ν ^ ((1 + ε) / 3 : ℝ) := by
    have hlog_nonneg : 0 ≤ ((1 + ε) / 4) * Real.log ν :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have ht32 : tP ^ (3 / 2 : ℝ) = ((1 + ε) / 4) * Real.log ν := by
      have htPeq : tP = (((1 + ε) / 4) * Real.log ν) ^ (2 / 3 : ℝ) := rfl
      rw [htPeq, ← Real.rpow_mul hlog_nonneg]
      norm_num
    rw [ht32, Real.rpow_def_of_pos hν_pos]
    congr 1; ring
  set mainP : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
    tP ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * tP ^ (3 / 2 : ℝ))
  have hmainP_pos : 0 < mainP := by positivity
  have hhx0_lb : (1 / 2 : ℝ) * mainP ≤ hankelSq ℓ x0 := by
    have h1 : (1 / 2 : ℝ) * mainP ≤
        (1 - C1 * (tP ^ (-(3 / 2 : ℝ)) + tP ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ)))) * mainP :=
      mul_le_mul_of_nonneg_right (by linarith) hmainP_pos.le
    exact le_trans h1 hptP.1
  have hinv_x0 : (hankelSq ℓ x0)⁻¹ ≤ 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * ν ^ ((4 - ε) / 3 : ℝ) * tP ^ (1 / 2 : ℝ) := by
    have hle := inv_anti₀ (mul_pos (by norm_num) hmainP_pos) hhx0_lb
    refine le_trans hle (le_of_eq ?_)
    simp only [mainP, hexpP]
    rw [mul_inv, mul_inv, mul_inv, mul_inv]
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg hν_pos.le,
        ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ tP),
        ← Real.rpow_neg hν_pos.le]
    have hνpow : ν ^ (-(-(5 / 3 : ℝ))) * ν ^ (-((1 + ε) / 3 : ℝ)) = ν ^ ((4 - ε) / 3 : ℝ) := by
      rw [← Real.rpow_add hν_pos]; congr 1; ring
    have h2pow : (2 : ℝ) ^ (-(-(1 / 3 : ℝ))) = (2 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
    have htpow : tP ^ (-(-(1 / 2 : ℝ))) = tP ^ (1 / 2 : ℝ) := by norm_num
    rw [h2pow, htpow]
    calc (1 / 2 : ℝ)⁻¹ * ((2 : ℝ) ^ (1 / 3 : ℝ) * ν ^ (-(-(5 / 3 : ℝ))) * tP ^ (1 / 2 : ℝ) *
            ν ^ (-((1 + ε) / 3 : ℝ)))
        = 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * (ν ^ (-(-(5 / 3 : ℝ))) * ν ^ (-((1 + ε) / 3 : ℝ))) *
            tP ^ (1 / 2 : ℝ) := by ring
      _ = 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * ν ^ ((4 - ε) / 3 : ℝ) * tP ^ (1 / 2 : ℝ) := by rw [hνpow]
  -- Pointwise Olver at t = tP - 1 for the log-slope bound
  set t1 : ℝ := tP - 1
  set x1 : ℝ := ν - (ν / 2) ^ (1 / 3 : ℝ) * t1
  have ht1_ge1 : 1 ≤ t1 := by linarith
  have ht1_le_q : t1 ≤ ν ^ (1 / 4 : ℝ) := by linarith
  have hpt1 := hpt ℓ hℓ1 t1 ht1_ge1 ht1_le_q
  have herr1 : C1 * (t1 ^ (-(3 / 2 : ℝ)) + t1 ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) ≤ 1 / 2 :=
    herr_le t1 le_rfl (by linarith)
  set main1 : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
    t1 ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * t1 ^ (3 / 2 : ℝ))
  have hmain1_pos : 0 < main1 := by positivity
  have hhx1_ub : hankelSq ℓ x1 ≤ (3 / 2 : ℝ) * main1 := by
    have h1 : (1 + C1 * (t1 ^ (-(3 / 2 : ℝ)) + t1 ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ)))) * main1 ≤
        (3 / 2 : ℝ) * main1 :=
      mul_le_mul_of_nonneg_right (by linarith) hmain1_pos.le
    exact le_trans hpt1.2 h1
  -- Compare log(hankelSq ℓ x0) - log(hankelSq ℓ x1) with (3/2) * tP^(1/2)
  have hx1_sub : x1 - x0 = (ν / 2) ^ (1 / 3 : ℝ) := by
    rw [hx0_eq]; simp only [x1, t1]; ring
  have hlog_diff : (3 / 2 : ℝ) * tP ^ (1 / 2 : ℝ) ≤
      Real.log (hankelSq ℓ x0) - Real.log (hankelSq ℓ x1) := by
    have hx0_pos : 0 < x0 := by linarith
    have hx1_pos : 0 < x1 := by
      have : 0 < (ν / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      linarith [hx1_sub]
    have hℓ_pos : 1 ≤ ℓ := le_trans hL1 hℓ1
    have hh0_pos : 0 < hankelSq ℓ x0 := (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 x0 hx0_pos
    have hh1_pos : 0 < hankelSq ℓ x1 := (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 x1 hx1_pos
    have hlog0 : Real.log ((1 / 2 : ℝ) * mainP) ≤ Real.log (hankelSq ℓ x0) :=
      Real.log_le_log (by positivity) hhx0_lb
    have hlog1 : Real.log (hankelSq ℓ x1) ≤ Real.log ((3 / 2 : ℝ) * main1) :=
      Real.log_le_log hh1_pos hhx1_ub
    have hratio : Real.log ((1 / 2 : ℝ) * mainP) - Real.log ((3 / 2 : ℝ) * main1) =
        Real.log (1 / 3 : ℝ) + (1 / 2 : ℝ) * Real.log (t1 / tP) +
          ((4 / 3 : ℝ) * tP ^ (3 / 2 : ℝ) - (4 / 3 : ℝ) * t1 ^ (3 / 2 : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hdiv : ((1 / 2 : ℝ) * mainP) / ((3 / 2 : ℝ) * main1) =
          (1 / 3 : ℝ) * (t1 / tP) ^ (1 / 2 : ℝ) *
            Real.exp ((4 / 3 : ℝ) * tP ^ (3 / 2 : ℝ) - (4 / 3 : ℝ) * t1 ^ (3 / 2 : ℝ)) := by
        simp only [mainP, main1]
        rw [Real.exp_sub, Real.div_rpow (by linarith) (by linarith),
            Real.rpow_neg (by linarith : (0 : ℝ) ≤ tP),
            Real.rpow_neg (by linarith : (0 : ℝ) ≤ t1)]
        have hne2 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≠ 0 := by positivity
        have hneν : ν ^ (-(5 / 3 : ℝ)) ≠ 0 := by positivity
        have hnetP : tP ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        have hnet1 : t1 ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        have hnee : Real.exp ((4 / 3 : ℝ) * t1 ^ (3 / 2 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hne2, hneν, hnetP, hnet1, hnee]
      rw [hdiv, Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (by positivity),
          Real.log_rpow (by positivity), Real.log_exp]
    have hstep := airy_log_diff_step htP_ge100
    linarith
  have hslope : ν ^ (-(1 / 3 : ℝ)) * tP ^ (1 / 2 : ℝ) ≤
      (Real.log (hankelSq ℓ x0) - Real.log (hankelSq ℓ x1)) / (x1 - x0) := by
    rw [hx1_sub]
    have hden_pos : 0 < (ν / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    rw [le_div_iff₀ hden_pos]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hprod : ν ^ (-(1 / 3 : ℝ)) * (ν / 2) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.div_rpow hν_pos.le (by norm_num), mul_div_assoc',
          ← Real.rpow_add hν_pos, neg_add_cancel, Real.rpow_zero, one_div,
          Real.rpow_neg (by norm_num)]
    calc ν ^ (-(1 / 3 : ℝ)) * tP ^ (1 / 2 : ℝ) * (ν / 2) ^ (1 / 3 : ℝ)
        = (ν ^ (-(1 / 3 : ℝ)) * (ν / 2) ^ (1 / 3 : ℝ)) * tP ^ (1 / 2 : ℝ) := by ring
      _ = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * tP ^ (1 / 2 : ℝ) := by rw [hprod]
      _ ≤ (3 / 2 : ℝ) * tP ^ (1 / 2 : ℝ) := by
          have h2inv : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 3 / 2 := by
            have : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg (by norm_num)]
              exact inv_le_one_of_one_le₀ h2ge1
            linarith
          exact mul_le_mul_of_nonneg_right h2inv (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ tP) _)
      _ ≤ Real.log (hankelSq ℓ x0) - Real.log (hankelSq ℓ x1) := hlog_diff
  refine ⟨htP_ge1, hx0_ge, hx0_lt, hinv_x0, ?_⟩
  intro x y hx hxy hyx0
  have hx0_lt_x1 : x0 < x1 := by
    have : 0 < (ν / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    linarith
  have hconv := convexOn_neg_secant_ge (log_hankelSq_convex ℓ (le_trans hL1 hℓ1)) hx hxy hyx0 hx0_lt_x1
  exact le_trans (mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hxy)) hconv

/-- Exact FTC integral for the Airy exponential tail: for `tM ≥ 2`,
`∫_{tM/2}^{tM} 2 t^{1/2} exp((4/3) t^{3/2}) dt ≤ exp((4/3) tM^{3/2})`. -/
private lemma airy_exp_tail_integral {tM : ℝ} (htM : 2 ≤ tM) :
    IntervalIntegrable (fun t : ℝ => 2 * t ^ (1 / 2 : ℝ) * Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ)))
      volume (tM / 2) tM ∧
    (∫ t in (tM / 2)..tM, 2 * t ^ (1 / 2 : ℝ) * Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))) ≤
      Real.exp ((4 / 3 : ℝ) * tM ^ (3 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun t => 2 * t ^ (1 / 2 : ℝ) * Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))
  have hr1 : ContinuousOn (fun t : ℝ => t ^ (1 / 2 : ℝ)) (Icc (tM / 2) tM) :=
    ContinuousOn.rpow_const continuousOn_id (fun s hs => Or.inl (show s ≠ 0 by linarith [hs.1]))
  have hr2 : ContinuousOn (fun t : ℝ => t ^ (3 / 2 : ℝ)) (Icc (tM / 2) tM) :=
    ContinuousOn.rpow_const continuousOn_id (fun s hs => Or.inl (show s ≠ 0 by linarith [hs.1]))
  have hg_cont : ContinuousOn g (Icc (tM / 2) tM) :=
    (continuousOn_const.mul hr1).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hr2))
  have hg_int : IntervalIntegrable g volume (tM / 2) tM :=
    hg_cont.intervalIntegrable_of_Icc (by linarith)
  refine ⟨hg_int, ?_⟩
  have hftc : (∫ t in (tM / 2)..tM, g t) =
      Real.exp ((4 / 3 : ℝ) * tM ^ (3 / 2 : ℝ)) -
        Real.exp ((4 / 3 : ℝ) * (tM / 2) ^ (3 / 2 : ℝ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => Real.exp ((4 / 3 : ℝ) * s ^ (3 / 2 : ℝ))) (fun t ht => ?_) hg_int
    have ht_pos : 0 < t := by
      rw [Set.uIcc_of_le (by linarith : tM / 2 ≤ tM)] at ht
      linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => (4 / 3 : ℝ) * s ^ (3 / 2 : ℝ)) (2 * t ^ (1 / 2 : ℝ)) t := by
      have hd := (hasDerivAt_id' t).rpow_const (p := (3 / 2 : ℝ)) (Or.inl ht_pos.ne')
      convert hd.const_mul (4 / 3 : ℝ) using 1
      norm_num; ring
    have hd2 := hd1.exp
    convert hd2 using 1
    simp only [g]; ring
  rw [hftc]
  linarith [Real.exp_pos ((4 / 3 : ℝ) * (tM / 2) ^ (3 / 2 : ℝ))]

/-- Elementary power bound for the middle Airy sub-caustic piece `[1, tM/2]`. -/
private lemma airy_lower_piece2_step {f : ℝ → ℝ} {a ν ε tM K2 : ℝ}
    (hν_pos : 0 < ν) (hlogν_pos : 0 < Real.log ν) (h1e : 0 < 1 - ε) (hε0 : 0 < ε)
    (ha_pos : 0 < a) (hK2 : 0 ≤ K2) (htM_ge2 : 2 ≤ tM)
    (htM_32 : tM ^ (3 / 2 : ℝ) = ((1 - ε) / 4) * Real.log ν)
    (htM_le_log : tM ≤ (Real.log ν) ^ (2 / 3 : ℝ))
    (hlog2 : (Real.log ν) ^ (4 / 3 : ℝ) * ν ^ (-((1 - ε) / 6 : ℝ)) ≤ 1)
    (ha_nu : a * ν ^ (-(5 / 3 : ℝ)) ≤ ν ^ (-(4 / 3 : ℝ)))
    (hint : IntervalIntegrable f volume 1 (tM / 2))
    (hpt : ∀ t : ℝ, 1 ≤ t → t ≤ tM →
      f t ≤ K2 * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
        t ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))) :
    a * (∫ t in (1 : ℝ)..(tM / 2), f t) ≤
      K2 * ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) := by
  have h2_32 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
    have h8 : (4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have hr := Real.rpow_le_rpow (by norm_num) h8 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at hr
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
    rw [h4] at hr
    rw [Real.rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (by norm_num) (by norm_num at hr; exact hr)
  have hexp_half : Real.exp ((4 / 3 : ℝ) * (tM / 2) ^ (3 / 2 : ℝ)) ≤ ν ^ ((1 - ε) / 6 : ℝ) := by
    have hdiv : (tM / 2) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * tM ^ (3 / 2 : ℝ) := by
      rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv, Real.rpow_neg (by norm_num)]
      ring
    rw [hdiv]
    have harg : (4 / 3 : ℝ) * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * tM ^ (3 / 2 : ℝ)) ≤
        ((1 - ε) / 6 : ℝ) * Real.log ν := by
      rw [htM_32]
      have hpos : 0 ≤ (4 / 3 : ℝ) * (((1 - ε) / 4) * Real.log ν) := by positivity
      calc (4 / 3 : ℝ) * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (((1 - ε) / 4) * Real.log ν))
          = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * ((4 / 3 : ℝ) * (((1 - ε) / 4) * Real.log ν)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((4 / 3 : ℝ) * (((1 - ε) / 4) * Real.log ν)) :=
            mul_le_mul_of_nonneg_right h2_32 hpos
        _ = ((1 - ε) / 6 : ℝ) * Real.log ν := by ring
    rw [Real.rpow_def_of_pos hν_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hconst_ub : ∀ t ∈ Icc (1 : ℝ) (tM / 2),
      f t ≤ K2 * ν ^ (-(5 / 3 : ℝ)) * ν ^ ((1 - ε) / 6 : ℝ) := by
    intro t ht
    have h1 := hpt t ht.1 (by linarith [ht.2])
    have h2m : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
    have ht_inv : t ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith [ht.1])]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht.1 (by norm_num))
    have hexp_le : Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ)) ≤ ν ^ ((1 - ε) / 6 : ℝ) := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hexp_half
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by norm_num)) (by norm_num)
    have hprod1 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * t ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      calc (2 : ℝ) ^ (-(1 / 3 : ℝ)) * t ^ (-(1 / 2 : ℝ))
          ≤ 1 * 1 := mul_le_mul h2m ht_inv (Real.rpow_nonneg (by linarith [ht.1]) _) zero_le_one
        _ = 1 := one_mul 1
    calc f t
        ≤ (K2 * ν ^ (-(5 / 3 : ℝ))) *
            (((2 : ℝ) ^ (-(1 / 3 : ℝ)) * t ^ (-(1 / 2 : ℝ))) *
              Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))) := by linarith
      _ ≤ (K2 * ν ^ (-(5 / 3 : ℝ))) * (1 * ν ^ ((1 - ε) / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hprod1 hexp_le (Real.exp_pos _).le zero_le_one) (by positivity)
      _ = K2 * ν ^ (-(5 / 3 : ℝ)) * ν ^ ((1 - ε) / 6 : ℝ) := by ring
  have hint_le : (∫ t in (1 : ℝ)..(tM / 2), f t) ≤
      tM * (K2 * ν ^ (-(5 / 3 : ℝ)) * ν ^ ((1 - ε) / 6 : ℝ)) := by
    have h := intervalIntegral.integral_mono_on (by linarith : (1 : ℝ) ≤ tM / 2) hint
      intervalIntegrable_const hconst_ub
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact le_trans h (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hpow_cmp : tM * ν ^ (-(4 / 3 : ℝ)) * ν ^ ((1 - ε) / 6 : ℝ) ≤
      ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) := by
    rw [Real.rpow_neg hlogν_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlogν_pos _)]
    have hlog43 : tM * (Real.log ν) ^ (2 / 3 : ℝ) ≤ (Real.log ν) ^ (4 / 3 : ℝ) := by
      calc tM * (Real.log ν) ^ (2 / 3 : ℝ)
          ≤ (Real.log ν) ^ (2 / 3 : ℝ) * (Real.log ν) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right htM_le_log (by positivity)
        _ = (Real.log ν) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hlogν_pos]; norm_num
    have hνcomb : ν ^ (-(4 / 3 : ℝ)) * ν ^ ((1 - ε) / 6 : ℝ) =
        ν ^ (-((1 - ε) / 6 : ℝ)) * ν ^ (-(1 + ε / 3 : ℝ)) := by
      rw [← Real.rpow_add hν_pos, ← Real.rpow_add hν_pos]; congr 1; ring
    calc tM * ν ^ (-(4 / 3 : ℝ)) * ν ^ ((1 - ε) / 6 : ℝ) * (Real.log ν) ^ (2 / 3 : ℝ)
        = (tM * (Real.log ν) ^ (2 / 3 : ℝ)) * (ν ^ (-(4 / 3 : ℝ)) * ν ^ ((1 - ε) / 6 : ℝ)) := by ring
      _ ≤ (Real.log ν) ^ (4 / 3 : ℝ) * (ν ^ (-((1 - ε) / 6 : ℝ)) * ν ^ (-(1 + ε / 3 : ℝ))) := by
          rw [hνcomb]; exact mul_le_mul_of_nonneg_right hlog43 (by positivity)
      _ = ((Real.log ν) ^ (4 / 3 : ℝ) * ν ^ (-((1 - ε) / 6 : ℝ))) * ν ^ (-(1 + ε / 3 : ℝ)) := by ring
      _ ≤ 1 * ν ^ (-(1 + ε / 3 : ℝ)) := mul_le_mul_of_nonneg_right hlog2 (by positivity)
      _ = ν ^ (-(1 + ε / 3 : ℝ)) := one_mul _
  calc a * (∫ t in (1 : ℝ)..(tM / 2), f t)
      ≤ a * (tM * (K2 * ν ^ (-(5 / 3 : ℝ)) * ν ^ ((1 - ε) / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_le ha_pos.le
    _ = K2 * (tM * (a * ν ^ (-(5 / 3 : ℝ))) * ν ^ ((1 - ε) / 6 : ℝ)) := by ring
    _ ≤ K2 * (tM * ν ^ (-(4 / 3 : ℝ)) * ν ^ ((1 - ε) / 6 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hK2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_nu (by linarith)) (by positivity)
    _ ≤ K2 * (ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_cmp hK2
    _ = K2 * ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) := by ring

/-- Sub-caustic Airy integral bound on `[x_-(ε, ℓ), ν]`, derived purely from `OlverAiryInput`. -/
theorem olver_lower_int_from_input (hOlver : OlverAiryInput) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (L0 : ℕ) (C : ℝ), 1 ≤ L0 ∧ 0 < C ∧
      ∀ ℓ : ℕ, L0 ≤ ℓ →
        let ν : ℝ := (ℓ : ℝ) + 1 / 2
        let xM : ℝ := airyXMinus ε ℓ
        ν / 2 ≤ xM ∧ xM < ν ∧
        (∫ x in xM..ν, hankelSq ℓ x) ≤
          C * ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨L1, C1, hL1, hC1, htr⟩ := hOlver.olver_transition
  obtain ⟨L2, C2, hL2, hC2, hpt⟩ := hOlver.olver_pointwise
  have h1e : 0 < 1 - ε := by linarith
  have htM_top : Tendsto (fun x : ℝ => (((1 - ε) / 4) * Real.log x) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      (Real.tendsto_log_atTop.const_mul_atTop (by positivity))
  have htM_ratio : Tendsto
      (fun x : ℝ => (((1 - ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) * x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_log_rpow_mul_rpow_neg (p := 1 / 4) (q := 2 / 3) (by norm_num) (by norm_num)).const_mul
      (((1 - ε) / 4) ^ (2 / 3 : ℝ))
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.mul_rpow (by positivity) (Real.log_nonneg hx), mul_assoc]
  have h1 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ (((1 - ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) :=
    htM_top.eventually (eventually_ge_atTop 2)
  have h2 : ∀ᶠ x : ℝ in atTop,
      (((1 - ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) * x ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    htM_ratio.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have h3 : ∀ᶠ x : ℝ in atTop, (100 : ℝ) ≤ x := eventually_ge_atTop 100
  -- (log x)^(2/3) * x^(-(1-ε)/3) ≤ 1 and (log x)^(4/3) * x^(-(1-ε)/6) ≤ 1
  have h4 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (2 / 3 : ℝ) * x ^ (-((1 - ε) / 3 : ℝ)) ≤ 1 :=
    (tendsto_log_rpow_mul_rpow_neg (p := (1 - ε) / 3) (q := 2 / 3) (by positivity) (by norm_num)).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have h5 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (4 / 3 : ℝ) * x ^ (-((1 - ε) / 6 : ℝ)) ≤ 1 :=
    (tendsto_log_rpow_mul_rpow_neg (p := (1 - ε) / 6) (q := 4 / 3) (by positivity) (by norm_num)).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have hall := (((h1.and h2).and h3).and h4).and h5
  rw [eventually_atTop] at hall
  obtain ⟨M, hM⟩ := hall
  set K : ℝ := C1 + (1 + 2 * C2) * (1 + ((1 - ε) / 4) ^ (-(2 / 3 : ℝ)))
  refine ⟨max (max L1 L2) (Nat.ceil M), K,
    le_trans hL1 (le_trans (le_max_left _ _) (le_max_left _ _)), by positivity, ?_⟩
  intro ℓ hℓ
  have hℓ1 : L1 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ
  have hℓ2 : L2 ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ
  set ν : ℝ := (ℓ : ℝ) + 1 / 2 with hν_def
  have hνM : M ≤ ν := by
    have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hle : (Nat.ceil M : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hℓ)
    linarith [hν_def]
  obtain ⟨⟨⟨⟨ht2, htratio⟩, hν100⟩, hlog1⟩, hlog2⟩ := hM ν hνM
  have hν_pos : 0 < ν := by linarith
  have hlogν_pos : 0 < Real.log ν := Real.log_pos (by linarith)
  set tM : ℝ := airyTMinus ε ℓ with htM_def
  set xM : ℝ := airyXMinus ε ℓ with hxM_def
  set a : ℝ := (ν / 2) ^ (1 / 3 : ℝ) with ha_def
  have hxM_eq : xM = ν - a * tM := rfl
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have htM_ge2 : 2 ≤ tM := ht2
  have htM_le_q : tM ≤ ν ^ (1 / 4 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right htratio (Real.rpow_nonneg hν_pos.le (1 / 4 : ℝ))
    rw [one_mul, mul_assoc, ← Real.rpow_add hν_pos, neg_add_cancel, Real.rpow_zero, mul_one] at h
    exact h
  have hν_shift_le : a * tM ≤ ν / 2 := by
    have h1 : a ≤ ν ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hprod : a * tM ≤ ν ^ (7 / 12 : ℝ) := by
      calc a * tM
          ≤ ν ^ (1 / 3 : ℝ) * ν ^ (1 / 4 : ℝ) :=
            mul_le_mul h1 htM_le_q (by positivity) (by positivity)
        _ = ν ^ (7 / 12 : ℝ) := by rw [← Real.rpow_add hν_pos]; norm_num
    have h2pow : (2 : ℝ) ≤ ν ^ (5 / 12 : ℝ) := by
      have h12 : (2 : ℝ) ^ (12 : ℕ) ≤ ν ^ (5 : ℕ) := by
        have : (100 : ℝ) ^ (5 : ℕ) ≤ ν ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hν100 5
        linarith [show (2 : ℝ) ^ (12 : ℕ) ≤ (100 : ℝ) ^ (5 : ℕ) by norm_num]
      have hr := Real.rpow_le_rpow (by positivity) h12 (show (0 : ℝ) ≤ 1 / 12 by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_natCast ν 5,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hν_pos.le] at hr
      norm_num at hr
      exact hr
    have hmul : 2 * ν ^ (7 / 12 : ℝ) ≤ ν := by
      calc 2 * ν ^ (7 / 12 : ℝ)
          ≤ ν ^ (5 / 12 : ℝ) * ν ^ (7 / 12 : ℝ) :=
            mul_le_mul_of_nonneg_right h2pow (by positivity)
        _ = ν := by rw [← Real.rpow_add hν_pos]; norm_num
    linarith
  have hxM_ge : ν / 2 ≤ xM := by rw [hxM_eq]; linarith
  have hxM_lt : xM < ν := by
    rw [hxM_eq]
    have : 0 < a * tM := mul_pos ha_pos (by linarith)
    linarith
  refine ⟨hxM_ge, hxM_lt, ?_⟩
  -- Change of variables x = ν - a * t
  have hchg : (∫ x in xM..ν, hankelSq ℓ x) = a * ∫ t in (0 : ℝ)..tM, hankelSq ℓ (ν - a * t) := by
    have h1 := intervalIntegral.integral_comp_mul_left (f := fun u => hankelSq ℓ (ν - u)) (a := (0 : ℝ)) (b := tM) ha_pos.ne'
    have h2 := intervalIntegral.integral_comp_sub_left (f := hankelSq ℓ) (a := (0 : ℝ)) (b := a * tM) ν
    simp only [mul_zero, sub_zero, smul_eq_mul] at h1 h2
    rw [h2] at h1
    have hxMeq : ν - a * tM = xM := rfl
    rw [hxMeq] at h1
    have := congrArg (a * ·) h1
    simpa [mul_inv_cancel_left₀ ha_pos.ne'] using this.symm
  rw [hchg]
  -- Continuity of t ↦ hankelSq ℓ (ν - a * t) on [0, tM]
  have hcont_t : ContinuousOn (fun t : ℝ => hankelSq ℓ (ν - a * t)) (Icc 0 tM) := by
    refine (hankelSq_continuousOn ℓ).comp
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
    intro t ht
    change 0 < ν - a * t
    have : a * t ≤ a * tM := mul_le_mul_of_nonneg_left ht.2 ha_pos.le
    linarith
  have hint_01 : IntervalIntegrable (fun t : ℝ => hankelSq ℓ (ν - a * t)) volume 0 1 :=
    (hcont_t.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by norm_num)
  have hint_1h : IntervalIntegrable (fun t : ℝ => hankelSq ℓ (ν - a * t)) volume 1 (tM / 2) :=
    (hcont_t.mono (Icc_subset_Icc (by norm_num) (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hint_ht : IntervalIntegrable (fun t : ℝ => hankelSq ℓ (ν - a * t)) volume (tM / 2) tM :=
    (hcont_t.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hsplit : (∫ t in (0 : ℝ)..tM, hankelSq ℓ (ν - a * t)) =
      (∫ t in (0 : ℝ)..1, hankelSq ℓ (ν - a * t)) +
      (∫ t in (1 : ℝ)..(tM / 2), hankelSq ℓ (ν - a * t)) +
      (∫ t in (tM / 2)..tM, hankelSq ℓ (ν - a * t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_01.trans hint_1h) hint_ht,
        ← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1h]
  rw [hsplit]
  -- Upper bound on a * ν^(-5/3) ≤ ν^(-4/3)
  have ha_nu : a * ν ^ (-(5 / 3 : ℝ)) ≤ ν ^ (-(4 / 3 : ℝ)) := by
    have hle : a ≤ ν ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    calc a * ν ^ (-(5 / 3 : ℝ))
        ≤ ν ^ (1 / 3 : ℝ) * ν ^ (-(5 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ν ^ (-(4 / 3 : ℝ)) := by rw [← Real.rpow_add hν_pos]; norm_num
  -- Common pointwise upper bound on [1, tM]
  have hpt_ub : ∀ t : ℝ, 1 ≤ t → t ≤ tM →
      hankelSq ℓ (ν - a * t) ≤
        (1 + 2 * C2) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
          t ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ)) := by
    intro t ht1 ht2'
    have hp := (hpt ℓ hℓ2 t ht1 (le_trans ht2' htM_le_q)).2
    have ht_pos : 0 < t := by linarith
    have herr1 : t ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg ht_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht1 (by norm_num))
    have herr2 : t ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ)) ≤ 1 := by
      have h52 : t ^ (5 / 2 : ℝ) ≤ ν ^ (5 / 8 : ℝ) := by
        calc t ^ (5 / 2 : ℝ)
            ≤ (ν ^ (1 / 4 : ℝ)) ^ (5 / 2 : ℝ) :=
              Real.rpow_le_rpow ht_pos.le (le_trans ht2' htM_le_q) (by norm_num)
          _ = ν ^ (5 / 8 : ℝ) := by rw [← Real.rpow_mul hν_pos.le]; norm_num
      calc t ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))
          ≤ ν ^ (5 / 8 : ℝ) * ν ^ (-(2 / 3 : ℝ)) := mul_le_mul_of_nonneg_right h52 (by positivity)
        _ = ν ^ (-(1 / 24 : ℝ)) := by rw [← Real.rpow_add hν_pos]; norm_num
        _ ≤ 1 := by
            rw [Real.rpow_neg hν_pos.le]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
    have herr : 1 + C2 * (t ^ (-(3 / 2 : ℝ)) + t ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) ≤ 1 + 2 * C2 := by
      nlinarith
    have hmain_pos : 0 ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
        t ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ)) := by positivity
    calc hankelSq ℓ (ν - a * t)
        ≤ (1 + C2 * (t ^ (-(3 / 2 : ℝ)) + t ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ)))) *
            ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
              t ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))) := hp
      _ ≤ (1 + 2 * C2) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
            t ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right herr hmain_pos
      _ = _ := by ring
  -- Exponent identity: exp((4/3) tM^(3/2)) = ν^((1-ε)/3)
  have htM_32 : tM ^ (3 / 2 : ℝ) = ((1 - ε) / 4) * Real.log ν := by
    have htMeq : tM = (((1 - ε) / 4) * Real.log ν) ^ (2 / 3 : ℝ) := rfl
    rw [htMeq, ← Real.rpow_mul (by positivity)]
    norm_num
  have hexpM : Real.exp ((4 / 3 : ℝ) * tM ^ (3 / 2 : ℝ)) = ν ^ ((1 - ε) / 3 : ℝ) := by
    rw [htM_32, Real.rpow_def_of_pos hν_pos]
    congr 1; ring
  -- Interval 1: [0, 1]
  have hpiece1 : a * (∫ t in (0 : ℝ)..1, hankelSq ℓ (ν - a * t)) ≤
      C1 * ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) := by
    have hint_le : (∫ t in (0 : ℝ)..1, hankelSq ℓ (ν - a * t)) ≤ C1 * ν ^ (-(5 / 3 : ℝ)) := by
      have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_01
        intervalIntegrable_const (fun t ht => htr ℓ hℓ1 t ht.1 ht.2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h
      exact h
    have hpow_cmp : ν ^ (-(4 / 3 : ℝ)) ≤ ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) := by
      rw [Real.rpow_neg hlogν_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlogν_pos _)]
      have hmul := mul_le_mul_of_nonneg_right hlog1 (Real.rpow_nonneg hν_pos.le (-(1 + ε / 3 : ℝ)))
      rw [one_mul, mul_assoc, ← Real.rpow_add hν_pos] at hmul
      have hexp : -((1 - ε) / 3 : ℝ) + -(1 + ε / 3 : ℝ) = -(4 / 3 : ℝ) := by ring
      rw [hexp] at hmul
      linarith
    calc a * (∫ t in (0 : ℝ)..1, hankelSq ℓ (ν - a * t))
        ≤ a * (C1 * ν ^ (-(5 / 3 : ℝ))) := mul_le_mul_of_nonneg_left hint_le ha_pos.le
      _ = C1 * (a * ν ^ (-(5 / 3 : ℝ))) := by ring
      _ ≤ C1 * ν ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_left ha_nu hC1.le
      _ ≤ C1 * (ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_cmp hC1.le
      _ = C1 * ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) := by ring
  -- Interval 2: [1, tM / 2]
  have htM_le_log : tM ≤ (Real.log ν) ^ (2 / 3 : ℝ) := by
    have htMeq : tM = (((1 - ε) / 4) * Real.log ν) ^ (2 / 3 : ℝ) := rfl
    rw [htMeq]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    have h14 : (1 - ε) / 4 ≤ 1 := by linarith
    calc ((1 - ε) / 4) * Real.log ν ≤ 1 * Real.log ν :=
          mul_le_mul_of_nonneg_right h14 hlogν_pos.le
      _ = Real.log ν := one_mul _
  have hpiece2 : a * (∫ t in (1 : ℝ)..(tM / 2), hankelSq ℓ (ν - a * t)) ≤
      (1 + 2 * C2) * ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) :=
    airy_lower_piece2_step hν_pos hlogν_pos h1e hε0 ha_pos (by positivity) htM_ge2
      htM_32 htM_le_log hlog2 ha_nu hint_1h hpt_ub
  -- Interval 3: [tM / 2, tM] via FTC on exp((4/3) t^(3/2))
  have hpiece3 : a * (∫ t in (tM / 2)..tM, hankelSq ℓ (ν - a * t)) ≤
      (1 + 2 * C2) * ((1 - ε) / 4) ^ (-(2 / 3 : ℝ)) *
        ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) := by
    let g : ℝ → ℝ := fun t => 2 * t ^ (1 / 2 : ℝ) * Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))
    obtain ⟨hg_int, hg_exp_le⟩ := airy_exp_tail_integral htM_ge2
    have hg_le : (∫ t in (tM / 2)..tM, g t) ≤ ν ^ ((1 - ε) / 3 : ℝ) := by
      rw [← hexpM]; exact hg_exp_le
    have hpt3 : ∀ t ∈ Icc (tM / 2) tM,
        hankelSq ℓ (ν - a * t) ≤
          ((1 + 2 * C2) * ν ^ (-(5 / 3 : ℝ)) * tM⁻¹) * g t := by
      intro t ht
      have h1 := hpt_ub t (by linarith [ht.1]) ht.2
      have ht_pos : 0 < t := by linarith [ht.1]
      have h2m : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
      have ht_cmp : t ^ (-(1 / 2 : ℝ)) ≤ tM⁻¹ * (2 * t ^ (1 / 2 : ℝ)) := by
        have heq : t ^ (-(1 / 2 : ℝ)) = t⁻¹ * t ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; norm_num
        rw [heq]
        have hinv : t⁻¹ ≤ 2 * tM⁻¹ := by
          have h := inv_anti₀ (by linarith : 0 < tM / 2) ht.1
          rw [inv_div] at h
          linarith [show 2 / tM = 2 * tM⁻¹ by rw [div_eq_mul_inv]]
        calc t⁻¹ * t ^ (1 / 2 : ℝ) ≤ (2 * tM⁻¹) * t ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg ht_pos.le _)
          _ = tM⁻¹ * (2 * t ^ (1 / 2 : ℝ)) := by ring
      have hprod3 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * t ^ (-(1 / 2 : ℝ)) ≤ tM⁻¹ * (2 * t ^ (1 / 2 : ℝ)) := by
        calc (2 : ℝ) ^ (-(1 / 3 : ℝ)) * t ^ (-(1 / 2 : ℝ))
            ≤ 1 * (tM⁻¹ * (2 * t ^ (1 / 2 : ℝ))) :=
              mul_le_mul h2m ht_cmp (Real.rpow_nonneg ht_pos.le _) zero_le_one
          _ = tM⁻¹ * (2 * t ^ (1 / 2 : ℝ)) := one_mul _
      calc hankelSq ℓ (ν - a * t)
          ≤ ((1 + 2 * C2) * ν ^ (-(5 / 3 : ℝ))) *
              (((2 : ℝ) ^ (-(1 / 3 : ℝ)) * t ^ (-(1 / 2 : ℝ))) *
                Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))) := by linarith
        _ ≤ ((1 + 2 * C2) * ν ^ (-(5 / 3 : ℝ))) *
              ((tM⁻¹ * (2 * t ^ (1 / 2 : ℝ))) *
                Real.exp ((4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hprod3 (Real.exp_pos _).le) (by positivity)
        _ = ((1 + 2 * C2) * ν ^ (-(5 / 3 : ℝ)) * tM⁻¹) * g t := by simp only [g]; ring
    have hint3 : (∫ t in (tM / 2)..tM, hankelSq ℓ (ν - a * t)) ≤
        ((1 + 2 * C2) * ν ^ (-(5 / 3 : ℝ)) * tM⁻¹) * ν ^ ((1 - ε) / 3 : ℝ) := by
      have h := intervalIntegral.integral_mono_on (by linarith : tM / 2 ≤ tM) hint_ht
        (hg_int.const_mul _) hpt3
      rw [intervalIntegral.integral_const_mul] at h
      exact le_trans h (mul_le_mul_of_nonneg_left hg_le (by positivity))
    have htM_inv : tM⁻¹ = ((1 - ε) / 4) ^ (-(2 / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) := by
      have htMeq : tM = (((1 - ε) / 4) * Real.log ν) ^ (2 / 3 : ℝ) := rfl
      rw [htMeq, Real.mul_rpow (by positivity) hlogν_pos.le, mul_inv,
          Real.rpow_neg (by positivity), Real.rpow_neg hlogν_pos.le]
    have hνexp : ν ^ (-(4 / 3 : ℝ)) * ν ^ ((1 - ε) / 3 : ℝ) = ν ^ (-(1 + ε / 3 : ℝ)) := by
      rw [← Real.rpow_add hν_pos]; congr 1; ring
    calc a * (∫ t in (tM / 2)..tM, hankelSq ℓ (ν - a * t))
        ≤ a * (((1 + 2 * C2) * ν ^ (-(5 / 3 : ℝ)) * tM⁻¹) * ν ^ ((1 - ε) / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hint3 ha_pos.le
      _ = (1 + 2 * C2) * tM⁻¹ * ((a * ν ^ (-(5 / 3 : ℝ))) * ν ^ ((1 - ε) / 3 : ℝ)) := by ring
      _ ≤ (1 + 2 * C2) * tM⁻¹ * (ν ^ (-(4 / 3 : ℝ)) * ν ^ ((1 - ε) / 3 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right ha_nu (by positivity)
      _ = (1 + 2 * C2) * ((1 - ε) / 4) ^ (-(2 / 3 : ℝ)) *
            ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) := by
          rw [hνexp, htM_inv]; ring
  -- Sum the three pieces
  have hsum : a * ((∫ t in (0 : ℝ)..1, hankelSq ℓ (ν - a * t)) +
        (∫ t in (1 : ℝ)..(tM / 2), hankelSq ℓ (ν - a * t)) +
        (∫ t in (tM / 2)..tM, hankelSq ℓ (ν - a * t))) =
      a * (∫ t in (0 : ℝ)..1, hankelSq ℓ (ν - a * t)) +
      a * (∫ t in (1 : ℝ)..(tM / 2), hankelSq ℓ (ν - a * t)) +
      a * (∫ t in (tM / 2)..tM, hankelSq ℓ (ν - a * t)) := by ring
  rw [hsum]
  simp only [K]
  linarith

/-! ### Section 3: Channel Opt Bounds, Summability, and Tail Decay -/

/-- Elementary bound `e ≤ 3` using `1 - 1/6 ≤ exp(-1/6)` and `(6/5)^6 < 3`. -/
private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 6) h1
    rw [← Real.exp_neg, neg_neg] at hinv
    linarith [show (5 / 6 : ℝ)⁻¹ = 6 / 5 by norm_num]
  have hpow : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 6
  rw [← Real.exp_natCast_mul] at hpow
  have h6 : ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 := by norm_num
  rw [h6] at hpow
  linarith [show (6 / 5 : ℝ) ^ 6 ≤ 3 by norm_num]

/-- Elementary bound `(n + 1)^2 ≤ 4 * 2^n` for all `n : ℕ`. -/
private lemma sq_succ_le_four_mul_two_pow (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
  match n with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | k + 3 =>
    have ih := sq_succ_le_four_mul_two_pow (k + 2)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hstep : ((k + 3 + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((k + 2 + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    rw [pow_succ (2 : ℝ)]
    linarith

/-- Finite sum of `IntegrableOn` functions is `IntegrableOn`. -/
private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) (t : Set ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Finite sum of set integrals equals the set integral of the finite sum. -/
private lemma setIntegral_finset_sum' {ι : Type*} (s : Finset ι) (t : Set ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    (∑ i ∈ s, ∫ x in t, f i x) = ∫ x in t, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    have hsum_int : IntegrableOn (fun x => ∑ i ∈ s, f i x) t :=
      integrableOn_finset_sum' s t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [← integral_add (hf a (Finset.mem_insert_self a s)) hsum_int]
    congr 1; ext x; exact (Finset.sum_insert (f := fun i => f i x) ha).symm

/-- Zero spectrum is feasible for any `B ≥ 0`. -/
private lemma isFeasibleSpectrum_zero (ℓ : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    IsFeasibleSpectrum ℓ B (fun _ => 0) := by
  refine ⟨measurable_const, ?_, ?_, ?_⟩
  · exact Eventually.of_forall (fun _ => ⟨le_rfl, zero_le_one⟩)
  · simp
  · simpa using hB

/-- Pointwise quadratic inequality `e / 2 ≤ 1 - √(1 - e)` for `e ∈ [0, 1]`. -/
private lemma half_le_one_sub_sqrt {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    e / 2 ≤ 1 - Real.sqrt (1 - e) := by
  have h1 : Real.sqrt (1 - e) ≤ 1 - e / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith
  linarith

/-- Any feasible spectrum integrates against `planckWeight ξ` to at most `∫_{Ioi 0} w_ξ`. -/
private lemma channelOpt_set_bddAbove (ℓ : ℕ) {ξ B : ℝ} (hξ : 0 < ξ) :
    BddAbove {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
      IntegrableOn (fun x : ℝ => planckWeight ξ x * e x) (Ioi (0 : ℝ)) ∧
      val = ∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x} := by
  refine ⟨∫ x in Ioi (0 : ℝ), planckWeight ξ x, ?_⟩
  rintro _ ⟨e, hfeas, hint, rfl⟩
  refine setIntegral_mono_ae_restrict hint (planckWeight_integrableOn hξ) ?_
  filter_upwards [hfeas.2.1, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
  have hw := (planckWeight_pos hξ hxpos).le
  calc planckWeight ξ x * e x ≤ planckWeight ξ x * 1 := mul_le_mul_of_nonneg_left hx.2 hw
    _ = planckWeight ξ x := mul_one _

private lemma channelOpt_nonneg (ℓ : ℕ) {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 ≤ B) :
    0 ≤ channelOpt ℓ ξ B := by
  unfold channelOpt channelOptWeight
  refine le_csSup (channelOpt_set_bddAbove ℓ hξ) ?_
  exact ⟨fun _ => 0, isFeasibleSpectrum_zero ℓ hB, by simp, by simp⟩

private lemma channelOpt_le_integral_planckWeight (ℓ : ℕ) {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 ≤ B) :
    channelOpt ℓ ξ B ≤ ∫ x in Ioi (0 : ℝ), planckWeight ξ x := by
  unfold channelOpt channelOptWeight
  refine csSup_le ?_ ?_
  · exact ⟨0, fun _ => 0, isFeasibleSpectrum_zero ℓ hB, by simp, by simp⟩
  · rintro _ ⟨e, hfeas, hint, rfl⟩
    refine setIntegral_mono_ae_restrict hint (planckWeight_integrableOn hξ) ?_
    filter_upwards [hfeas.2.1, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
    calc planckWeight ξ x * e x ≤ planckWeight ξ x * 1 :=
          mul_le_mul_of_nonneg_left hx.2 (planckWeight_pos hξ hxpos).le
      _ = planckWeight ξ x := mul_one _

private lemma integral_planckWeight_le (ξ : ℝ) (hξ : 0 < ξ) :
    (∫ x in Ioi (0 : ℝ), planckWeight ξ x) ≤ 4 * ξ ^ 2 := by
  have ha : -(1 / (2 * ξ)) < 0 := neg_lt_zero.mpr (by positivity)
  have hdom : IntegrableOn (fun x : ℝ => 2 * ξ * Real.exp (-(1 / (2 * ξ)) * x)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul (2 * ξ)
  have hle : (∫ x in Ioi (0 : ℝ), planckWeight ξ x) ≤
      ∫ x in Ioi (0 : ℝ), 2 * ξ * Real.exp (-(1 / (2 * ξ)) * x) := by
    refine setIntegral_mono_on (planckWeight_integrableOn hξ) hdom measurableSet_Ioi (fun x hx => ?_)
    have h := planckWeight_le_two_mul_exp hξ hx
    have heq : -x / (2 * ξ) = -(1 / (2 * ξ)) * x := by ring
    rwa [heq] at h
  refine le_trans hle (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi ha 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hξ.ne']
  ring

private lemma channelOpt_mono_B (ℓ : ℕ) {ξ B1 B2 : ℝ} (hξ : 0 < ξ) (hB1 : 0 ≤ B1) (hB : B1 ≤ B2) :
    channelOpt ℓ ξ B1 ≤ channelOpt ℓ ξ B2 := by
  unfold channelOpt channelOptWeight
  refine csSup_le_csSup (channelOpt_set_bddAbove ℓ hξ)
    ⟨0, fun _ => 0, isFeasibleSpectrum_zero ℓ hB1, by simp, by simp⟩ ?_
  rintro val ⟨e, hfeas, hint, rfl⟩
  exact ⟨e, ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, le_trans hfeas.2.2.2 hB⟩, hint, rfl⟩

/-- Unified split upper bound on `channelOpt ℓ ξ B` at any split point `x0 > 0`:
if `w_ξ(x) / |h_ℓ(x)|^2 ≤ M` on `(0, x0]`, then `I_ℓ(ξ; B) ≤ 2 B M + ∫_{x0}^∞ w_ξ`. -/
private lemma channelOpt_le_split_of_ratio_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {ξ B x0 M : ℝ}
    (hξ : 0 < ξ) (hB : 0 ≤ B) (hx0 : 0 < x0) (hM : 0 ≤ M)
    (hratio : ∀ x ∈ Ioc (0 : ℝ) x0, planckWeight ξ x / hankelSq ℓ x ≤ M) :
    channelOpt ℓ ξ B ≤ 2 * B * M + ∫ x in Ioi x0, planckWeight ξ x := by
  unfold channelOpt channelOptWeight
  refine csSup_le
    ⟨0, fun _ => 0, isFeasibleSpectrum_zero ℓ hB, by simp, by simp⟩ ?_
  rintro _ ⟨e, hfeas, hint, rfl⟩
  have hunion : Ioi (0 : ℝ) = Ioc 0 x0 ∪ Ioi x0 := (Ioc_union_Ioi_eq_Ioi hx0.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) x0) (Ioi x0) := Ioc_disjoint_Ioi_same
  have hint1 : IntegrableOn (fun x => planckWeight ξ x * e x) (Ioc 0 x0) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun x => planckWeight ξ x * e x) (Ioi x0) :=
    hint.mono_set (Ioi_subset_Ioi hx0.le)
  have hsplit : (∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x) =
      (∫ x in Ioc 0 x0, planckWeight ξ x * e x) + (∫ x in Ioi x0, planckWeight ξ x * e x) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  rw [hsplit]
  have hpart1 : (∫ x in Ioc 0 x0, planckWeight ξ x * e x) ≤ 2 * B * M := by
    have hfeas_int : IntegrableOn
        (fun x => (2 * M) * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x)))) (Ioc 0 x0) :=
      (hfeas.2.2.1.mono_set Ioc_subset_Ioi_self).const_mul (2 * M)
    have hae_sub : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) x0)), 0 ≤ e x ∧ e x ≤ 1 :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hfeas.2.1
    have hle1 : (∫ x in Ioc 0 x0, planckWeight ξ x * e x) ≤
        ∫ x in Ioc 0 x0, (2 * M) * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
      refine setIntegral_mono_ae_restrict hint1 hfeas_int ?_
      filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioc] with x hxe hxmem
      have hh_pos : 0 < hankelSq ℓ x := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hxmem.1
      have hw_le : planckWeight ξ x ≤ M * hankelSq ℓ x :=
        (div_le_iff₀ hh_pos).mp (hratio x hxmem)
      have hsq := half_le_one_sub_sqrt hxe.1 hxe.2
      calc planckWeight ξ x * e x
          ≤ (M * hankelSq ℓ x) * e x := mul_le_mul_of_nonneg_right hw_le hxe.1
        _ = (2 * M) * (hankelSq ℓ x * (e x / 2)) := by ring
        _ ≤ (2 * M) * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hsq hh_pos.le
    have hnonneg_ae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) := by
      filter_upwards [hfeas.2.1, ae_restrict_mem measurableSet_Ioi] with x hxe hxpos
      have hh_pos := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x hxpos
      have hsq := half_le_one_sub_sqrt hxe.1 hxe.2
      exact mul_nonneg hh_pos.le (by linarith)
    have hmono_set : (∫ x in Ioc 0 x0, hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) ≤
        ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) :=
      setIntegral_mono_set hfeas.2.2.1 hnonneg_ae (Eventually.of_forall Ioc_subset_Ioi_self)
    calc (∫ x in Ioc 0 x0, planckWeight ξ x * e x)
        ≤ (2 * M) * ∫ x in Ioc 0 x0, hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) := by
          rwa [integral_const_mul] at hle1
      _ ≤ (2 * M) * ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) :=
          mul_le_mul_of_nonneg_left hmono_set (by positivity)
      _ ≤ (2 * M) * B := mul_le_mul_of_nonneg_left hfeas.2.2.2 (by positivity)
      _ = 2 * B * M := by ring
  have hpart2 : (∫ x in Ioi x0, planckWeight ξ x * e x) ≤ ∫ x in Ioi x0, planckWeight ξ x := by
    have hae_sub : ∀ᵐ x ∂(volume.restrict (Ioi x0)), 0 ≤ e x ∧ e x ≤ 1 :=
      ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx0.le) hfeas.2.1
    refine setIntegral_mono_ae_restrict hint2 ((planckWeight_integrableOn hξ).mono_set (Ioi_subset_Ioi hx0.le)) ?_
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioi] with x hxe hxmem
    have hxpos : 0 < x := lt_trans hx0 hxmem
    calc planckWeight ξ x * e x ≤ planckWeight ξ x * 1 :=
          mul_le_mul_of_nonneg_left hxe.2 (planckWeight_pos hξ hxpos).le
      _ = planckWeight ξ x := mul_one _
  linarith

/-- Standard split bound `I_ℓ(ξ; B) ≤ 2 B ξ / |h_ℓ(x0)|^2 + ∫_{x0}^∞ w_ξ`. -/
private lemma channelOpt_le_split (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {ξ B x0 : ℝ}
    (hξ : 0 < ξ) (hB : 0 ≤ B) (hx0 : 0 < x0) :
    channelOpt ℓ ξ B ≤ 2 * B * ξ / hankelSq ℓ x0 + ∫ x in Ioi x0, planckWeight ξ x := by
  have hh0 : 0 < hankelSq ℓ x0 := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 x0 hx0
  have h := channelOpt_le_split_of_ratio_le ℓ hℓ hξ hB hx0 (div_nonneg hξ.le hh0.le) (fun x hx => ?_)
  · simpa [mul_div_assoc] using h
  · have hwx : planckWeight ξ x ≤ ξ := planckWeight_le_xi hξ hx.1
    have hanti := (lemma_1_hankel_properties_proof ℓ hℓ).2.2.2.1
    have hge : hankelSq ℓ x0 ≤ hankelSq ℓ x := by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact le_rfl
      · exact (hanti hx.1 hx0 hlt).le
    exact div_le_div₀ hξ.le hwx hh0 hge

/-- Elementary double-factorial lower bound: for all `ℓ ≥ 1`,
`(ℓ : ℝ)^ℓ ≤ 2^ℓ * (2ℓ - 1)!!`. -/
private lemma pow_le_two_pow_mul_doubleFactorial (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (ℓ : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  clear hℓ
  induction m with
  | zero =>
    norm_num [Nat.doubleFactorial]
  | succ k ih =>
    set n : ℕ := k + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hstep1 : ((n + 1 : ℕ) : ℝ) ^ (n + 1) ≤ 3 * ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ n := by
      have hratio : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n ≤ 3 := by
        have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
          have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 := by
            push_cast; field_simp [hn_pos.ne']; ring
          rw [heq]
          exact Real.add_one_le_exp (1 / (n : ℝ))
        have hpow : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) h1 n
        rw [← Real.exp_natCast_mul] at hpow
        have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
        rw [hmul] at hpow
        exact le_trans hpow exp_one_le_three
      have hmul := mul_le_mul_of_nonneg_right hratio (pow_nonneg hn_pos.le n)
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hn_pos.ne')] at hmul
      calc ((n + 1 : ℕ) : ℝ) ^ (n + 1)
          = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ n := by rw [pow_succ']
        _ ≤ ((n + 1 : ℕ) : ℝ) * (3 * (n : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = 3 * ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ n := by ring
    have hdf : 2 * (n + 1) - 1 = (2 * n - 1) + 2 := by omega
    have h3le : 3 * ((n + 1 : ℕ) : ℝ) ≤ 2 * (2 * (n : ℝ) + 1) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      push_cast; linarith
    have hcast : ((2 * n - 1 : ℕ) : ℝ) + 2 = 2 * (n : ℝ) + 1 := by
      have hnat : (2 * n - 1) + 2 = 2 * n + 1 := by omega
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at this; exact this
    calc ((n + 1 : ℕ) : ℝ) ^ (n + 1)
        ≤ 3 * ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ n := hstep1
      _ ≤ 3 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * (Nat.doubleFactorial (2 * n - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (2 * (2 * (n : ℝ) + 1)) * ((2 : ℝ) ^ n * (Nat.doubleFactorial (2 * n - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right h3le (by positivity)
      _ = (2 : ℝ) ^ (n + 1) * (Nat.doubleFactorial (2 * (n + 1) - 1) : ℝ) := by
          rw [hdf, Nat.doubleFactorial_add_two, pow_succ]
          push_cast
          rw [hcast]
          ring

/-- Exponential lower bound on `|h_ℓ(ℓ/4)|^2`: `(16 * 4^ℓ) / ℓ^2 ≤ hankelSq ℓ (ℓ / 4)`. -/
private lemma hankelSq_quarter_ge (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    16 * (4 : ℝ) ^ ℓ / (ℓ : ℝ) ^ 2 ≤ hankelSq ℓ ((ℓ : ℝ) / 4) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hlead := hankelSq_ge_leading ℓ hℓ ((ℓ : ℝ) / 4) (by positivity)
  refine le_trans ?_ hlead
  have hdf := pow_le_two_pow_mul_doubleFactorial ℓ hℓ
  have hsq : ((ℓ : ℝ) ^ ℓ) ^ 2 ≤ ((2 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdf 2
  have hzpow : ((ℓ : ℝ) / 4) ^ (-(2 * (ℓ : ℤ) + 2)) =
      (4 : ℝ) ^ (2 * ℓ + 2) / (ℓ : ℝ) ^ (2 * ℓ + 2) := by
    have heq : -(2 * (ℓ : ℤ) + 2) = -((2 * ℓ + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [heq, zpow_neg, zpow_natCast, div_pow, inv_div]
  rw [hzpow]
  rw [div_le_iff₀ (sq_pos_of_pos hℓpos)]
  have h4pow : (4 : ℝ) ^ (2 * ℓ + 2) = 16 * (4 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ) ^ 2 := by
    have h2sq : ((2 : ℝ) ^ ℓ) ^ 2 = (4 : ℝ) ^ ℓ := by
      rw [← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num
    rw [h2sq]
    calc (4 : ℝ) ^ (2 * ℓ + 2) = (4 : ℝ) ^ 2 * (4 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ = 16 * (4 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ := by norm_num
  have hℓpow : (ℓ : ℝ) ^ (2 * ℓ + 2) = ((ℓ : ℝ) ^ ℓ) ^ 2 * (ℓ : ℝ) ^ 2 := by
    rw [pow_add, ← pow_mul, mul_comm ℓ 2]
  rw [h4pow, hℓpow]
  have hne1 : ((ℓ : ℝ) ^ ℓ) ^ 2 ≠ 0 := by positivity
  have hne2 : (ℓ : ℝ) ^ 2 ≠ 0 := by positivity
  have hfrac : ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 *
      (16 * (4 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ) ^ 2 / (((ℓ : ℝ) ^ ℓ) ^ 2 * (ℓ : ℝ) ^ 2))) * (ℓ : ℝ) ^ 2 =
      16 * (4 : ℝ) ^ ℓ * (((2 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ)) ^ 2 / ((ℓ : ℝ) ^ ℓ) ^ 2) := by
    field_simp [hne1, hne2]
  rw [hfrac]
  have hge1 : 1 ≤ ((2 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ)) ^ 2 / ((ℓ : ℝ) ^ ℓ) ^ 2 :=
    (one_le_div (by positivity)).mpr hsq
  calc 16 * (4 : ℝ) ^ ℓ = 16 * (4 : ℝ) ^ ℓ * 1 := (mul_one _).symm
    _ ≤ 16 * (4 : ℝ) ^ ℓ * (((2 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ)) ^ 2 / ((ℓ : ℝ) ^ ℓ) ^ 2) :=
        mul_le_mul_of_nonneg_left hge1 (by positivity)

/-- Explicit exponential upper bound on `I_ℓ(ξ; π/ℓ)` for all `ℓ ≥ 1, ξ > 0`. -/
private lemma channelOpt_exp_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {ξ : ℝ} (hξ : 0 < ξ) :
    channelOpt ℓ ξ (Real.pi / (ℓ : ℝ)) ≤
      (Real.pi / 8) * ξ * (ℓ : ℝ) * (1 / 4 : ℝ) ^ ℓ +
        4 * ξ ^ 2 * Real.exp (-(ℓ : ℝ) / (8 * ξ)) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hsplit := channelOpt_le_split ℓ hℓ hξ (B := Real.pi / (ℓ : ℝ)) (by positivity)
    (show (0 : ℝ) < (ℓ : ℝ) / 4 by positivity)
  have htail := (planckWeight_tail_bound hξ ((ℓ : ℝ) / 4) (by positivity)).2
  have hexp_eq : -((ℓ : ℝ) / 4) / (2 * ξ) = -(ℓ : ℝ) / (8 * ξ) := by ring
  rw [hexp_eq] at htail
  have hh := hankelSq_quarter_ge ℓ hℓ
  have hfirst : 2 * (Real.pi / (ℓ : ℝ)) * ξ / hankelSq ℓ ((ℓ : ℝ) / 4) ≤
      (Real.pi / 8) * ξ * (ℓ : ℝ) * (1 / 4 : ℝ) ^ ℓ := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (Real.pi / (ℓ : ℝ)) * ξ)
      (by positivity : 0 < 16 * (4 : ℝ) ^ ℓ / (ℓ : ℝ) ^ 2) hh
    refine le_trans hdiv (le_of_eq ?_)
    rw [one_div, inv_pow]
    have h4ne : (4 : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp [hℓpos.ne', h4ne]
    ring
  linarith

/-- Summability of the `PsiGen` multipole series for every `ξ > 0`. -/
private lemma summable_psiGen_terms {ξ : ℝ} (hξ : 0 < ξ) :
    Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TM) +
         channelOpt (n + 1) ξ (budgetGen (n + 1) Polarization.TE))) := by
  have hsum1 : Summable (fun n : ℕ => (2 * Real.pi) * ξ * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (n + 1)) := by
    have hbase : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hbase.mul_left (4 * (2 * Real.pi * ξ)))
    have hpow2 : (((n + 1 : ℕ) : ℝ) ^ 2) * (1 / 4 : ℝ) ^ (n + 1) ≤ 4 * (1 / 2 : ℝ) ^ n := by
      have h1 : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (2 : ℝ) ^ n := sq_succ_le_four_mul_two_pow n
      have h4eq : (1 / 4 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by
        rw [pow_succ', ← mul_pow]; norm_num
      rw [h4eq]
      have hcancel : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc (((n + 1 : ℕ) : ℝ) ^ 2) * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n))
          ≤ (4 * (2 : ℝ) ^ n) * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by ring
        _ = (1 / 2 : ℝ) ^ n := by rw [hcancel, one_mul]
        _ ≤ 4 * (1 / 2 : ℝ) ^ n := by linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
    calc 2 * Real.pi * ξ * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (n + 1)
        = (2 * Real.pi * ξ) * ((((n + 1 : ℕ) : ℝ) ^ 2) * (1 / 4 : ℝ) ^ (n + 1)) := by ring
      _ ≤ (2 * Real.pi * ξ) * (4 * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = 4 * (2 * Real.pi * ξ) * (1 / 2 : ℝ) ^ n := by ring
  have hsum2 : Summable (fun n : ℕ =>
      (24 * ξ ^ 2) * ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) / (8 * ξ))) := by
    have hr : Real.exp (-(1 / (16 * ξ))) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    have hgeom : Summable (fun n : ℕ => (Real.exp (-(1 / (16 * ξ)))) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hr
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hgeom.mul_left (24 * ξ ^ 2 * (16 * ξ)))
    set x : ℝ := ((n + 1 : ℕ) : ℝ)
    have hx_exp : x * Real.exp (-x / (16 * ξ)) ≤ 16 * ξ := by
      have h1 : x / (16 * ξ) ≤ Real.exp (x / (16 * ξ)) := by
        linarith [Real.add_one_le_exp (x / (16 * ξ))]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x / (16 * ξ))).le
      have hcancel : Real.exp (x / (16 * ξ)) * Real.exp (-x / (16 * ξ)) = 1 := by
        rw [← Real.exp_add]; have : x / (16 * ξ) + -x / (16 * ξ) = 0 := by ring
        rw [this, Real.exp_zero]
      rw [hcancel] at hmul
      have h16 : 0 < 16 * ξ := by positivity
      calc x * Real.exp (-x / (16 * ξ))
          = (16 * ξ) * (x / (16 * ξ) * Real.exp (-x / (16 * ξ))) := by field_simp [h16.ne']
        _ ≤ (16 * ξ) * 1 := mul_le_mul_of_nonneg_left hmul h16.le
        _ = 16 * ξ := mul_one _
    have hpow : Real.exp (-x / (16 * ξ)) ≤ (Real.exp (-(1 / (16 * ξ)))) ^ n := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hnle : (n : ℝ) ≤ x := by simp only [x]; push_cast; linarith
      have : (n : ℝ) * -(1 / (16 * ξ)) = -(n : ℝ) / (16 * ξ) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsplit : Real.exp (-x / (8 * ξ)) = Real.exp (-x / (16 * ξ)) * Real.exp (-x / (16 * ξ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc 24 * ξ ^ 2 * x * (Real.exp (-x / (16 * ξ)) * Real.exp (-x / (16 * ξ)))
        = (24 * ξ ^ 2) * ((x * Real.exp (-x / (16 * ξ))) * Real.exp (-x / (16 * ξ))) := by ring
      _ ≤ (24 * ξ ^ 2) * ((16 * ξ) * (Real.exp (-(1 / (16 * ξ)))) ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hx_exp hpow (Real.exp_pos _).le (by positivity)
      _ = 24 * ξ ^ 2 * (16 * ξ) * (Real.exp (-(1 / (16 * ξ)))) ^ n := by ring
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hsum1.add hsum2)
  · have hc := channelOpt_nonneg (n + 1) hξ (B := Real.pi / ((n + 1 : ℕ) : ℝ)) (by positivity)
    simp only [budgetGen]
    exact mul_nonneg (by positivity) (by linarith)
  · have hbound := channelOpt_exp_bound (n + 1) (Nat.succ_pos n) hξ
    have hdeg : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≤ 3 * ((n + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    have hc_nonneg := channelOpt_nonneg (n + 1) hξ (by positivity : 0 ≤ Real.pi / ((n + 1 : ℕ) : ℝ))
    simp only [budgetGen]
    calc (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ)) +
             channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ)))
        ≤ (3 * ((n + 1 : ℕ) : ℝ)) *
            (2 * ((Real.pi / 8) * ξ * ((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) +
              4 * ξ ^ 2 * Real.exp (-((n + 1 : ℕ) : ℝ) / (8 * ξ)))) := by
          refine mul_le_mul hdeg (by linarith) (by linarith) (by positivity)
      _ ≤ 2 * Real.pi * ξ * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (n + 1) +
            24 * ξ ^ 2 * ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) / (8 * ξ)) := by
          have hpi : 0 ≤ Real.pi * ξ * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (n + 1) := by positivity
          linarith

/-- Summability of the `PsiNonMag` multipole series and ordering `PsiNonMag ξ ≤ PsiGen ξ`. -/
private lemma summable_psiNonMag_terms {ξ : ℝ} (hξ : 0 < ξ) :
    Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TM) +
         channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TE))) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_psiGen_terms hξ)
  · have h1 := channelOpt_nonneg (n + 1) hξ (B := Real.pi / ((n + 1 : ℕ) : ℝ)) (by positivity)
    have h2 := channelOpt_nonneg (n + 1) hξ (B := Real.pi / (2 * ((n + 1 : ℕ) : ℝ) + 1)) (by positivity)
    simp only [budgetNonMag]
    exact mul_nonneg (by positivity) (add_nonneg h1 h2)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [budgetNonMag, budgetGen]
    refine add_le_add le_rfl (channelOpt_mono_B (n + 1) hξ (by positivity) ?_)
    refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
    push_cast; linarith

private lemma PsiNonMag_le_PsiGen {ξ : ℝ} (hξ : 0 < ξ) :
    PsiNonMag ξ ≤ PsiGen ξ := by
  unfold PsiNonMag PsiGen
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (summable_psiNonMag_terms hξ).tsum_le_tsum (fun n => ?_) (summable_psiGen_terms hξ)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [budgetNonMag, budgetGen]
  refine add_le_add le_rfl (channelOpt_mono_B (n + 1) hξ (by positivity) ?_)
  refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
  push_cast; linarith

/-- Explicit high-mode tail bound: for `ξ ≥ 100` and `L_hi = ⌈32 ξ log ξ⌉`,
`∑_{n : n + 1 > L_hi} (2(n+1) + 1) I_{n+1}(ξ; π/(n+1)) ≤ (16 π + 24576) * ξ^2`. -/
private lemma psiGen_high_tail_bound {ξ : ℝ} (hξ : 100 ≤ ξ) :
    let Lhi : ℕ := Nat.ceil (32 * ξ * Real.log ξ)
    (∑' n : ℕ, if Lhi < n + 1 then
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ))
    else 0) ≤ (16 * Real.pi + 24576) * ξ ^ 2 := by
  intro Lhi
  have hξ0 : 0 < ξ := by linarith
  have hlogξ : 0 < Real.log ξ := Real.log_pos (by linarith)
  have hLhi_ge : 32 * ξ * Real.log ξ ≤ (Lhi : ℝ) := Nat.le_ceil _
  -- Term 1 summable bound: 2 * π * ξ * (1/2)^n
  have hgeom1 : Summable (fun n : ℕ => (8 * Real.pi * ξ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  -- Term 2 summable bound: 384 * ξ^3 * ξ^(-2) * exp(-n / (32 * ξ))
  set q : ℝ := Real.exp (-(1 / (32 * ξ)))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hgeom2 : Summable (fun n : ℕ => (384 * ξ) * q ^ n) :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left _
  have hterm_le : ∀ n : ℕ,
      (if Lhi < n + 1 then
        (2 * ((n + 1 : ℕ) : ℝ) + 1) * channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ))
      else 0) ≤ (8 * Real.pi * ξ) * (1 / 2 : ℝ) ^ n + (384 * ξ) * q ^ n := by
    intro n
    split_ifs with hn
    · have hbd := channelOpt_exp_bound (n + 1) (Nat.succ_pos n) hξ0
      have hdeg : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≤ 3 * ((n + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith
      have h1 : (3 * ((n + 1 : ℕ) : ℝ)) * ((Real.pi / 8) * ξ * ((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) ≤
          (8 * Real.pi * ξ) * (1 / 2 : ℝ) ^ n := by
        have hsq : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (2 : ℝ) ^ n := sq_succ_le_four_mul_two_pow n
        have h4eq : (1 / 4 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by
          rw [pow_succ', ← mul_pow]; norm_num
        have hcancel : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        rw [h4eq]
        calc (3 * ((n + 1 : ℕ) : ℝ)) * ((Real.pi / 8) * ξ * ((n + 1 : ℕ) : ℝ) *
              ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n)))
            = (3 * Real.pi * ξ / 32) * ((((n + 1 : ℕ) : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n)) := by ring
          _ ≤ (3 * Real.pi * ξ / 32) * ((4 * (2 : ℝ) ^ n) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (by positivity)) (by positivity)
          _ = (3 * Real.pi * ξ / 8) * (((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n) := by ring
          _ = (3 * Real.pi * ξ / 8) * (1 / 2 : ℝ) ^ n := by rw [hcancel, one_mul]
          _ ≤ (8 * Real.pi * ξ) * (1 / 2 : ℝ) ^ n := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith [mul_pos Real.pi_pos hξ0]
      have h2 : (3 * ((n + 1 : ℕ) : ℝ)) * (4 * ξ ^ 2 * Real.exp (-((n + 1 : ℕ) : ℝ) / (8 * ξ))) ≤
          (384 * ξ) * q ^ n := by
        set x : ℝ := ((n + 1 : ℕ) : ℝ)
        have hsplit : Real.exp (-x / (8 * ξ)) =
            Real.exp (-x / (32 * ξ)) * Real.exp (-x / (32 * ξ)) * Real.exp (-x / (16 * ξ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hx_exp : x * Real.exp (-x / (32 * ξ)) ≤ 32 * ξ := by
          have h1' : x / (32 * ξ) ≤ Real.exp (x / (32 * ξ)) := by
            linarith [Real.add_one_le_exp (x / (32 * ξ))]
          have hmul := mul_le_mul_of_nonneg_right h1' (Real.exp_pos (-x / (32 * ξ))).le
          have hcancel : Real.exp (x / (32 * ξ)) * Real.exp (-x / (32 * ξ)) = 1 := by
            rw [← Real.exp_add]; have : x / (32 * ξ) + -x / (32 * ξ) = 0 := by ring
            rw [this, Real.exp_zero]
          rw [hcancel] at hmul
          have h32 : 0 < 32 * ξ := by positivity
          calc x * Real.exp (-x / (32 * ξ))
              = (32 * ξ) * (x / (32 * ξ) * Real.exp (-x / (32 * ξ))) := by field_simp [h32.ne']
            _ ≤ (32 * ξ) * 1 := mul_le_mul_of_nonneg_left hmul h32.le
            _ = 32 * ξ := mul_one _
        have hq_bound : Real.exp (-x / (32 * ξ)) ≤ q ^ n := by
          simp only [q]; rw [← Real.exp_natCast_mul]
          refine Real.exp_le_exp.mpr ?_
          have hnle : (n : ℝ) ≤ x := by simp only [x]; push_cast; linarith
          have : (n : ℝ) * -(1 / (32 * ξ)) = -(n : ℝ) / (32 * ξ) := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have htail_exp : Real.exp (-x / (16 * ξ)) ≤ ξ ^ (-(2 : ℝ)) := by
          have hxge : 32 * ξ * Real.log ξ ≤ x := by
            have : (Lhi : ℝ) ≤ x := by simp only [x]; exact_mod_cast hn.le
            linarith
          have hdiv : -(x / (16 * ξ)) ≤ -(2 * Real.log ξ) := by
            have h16 : 0 < 16 * ξ := by positivity
            have : 2 * Real.log ξ ≤ x / (16 * ξ) := by
              rw [le_div_iff₀ h16]; linarith
            linarith
          rw [Real.rpow_def_of_pos hξ0]
          refine Real.exp_le_exp.mpr ?_
          have : -x / (16 * ξ) = -(x / (16 * ξ)) := by ring
          rw [this]; linarith
        rw [hsplit]
        have hξ2 : ξ ^ 2 * ξ ^ (-(2 : ℝ)) = 1 := by
          rw [← Real.rpow_natCast ξ 2, ← Real.rpow_add hξ0]; norm_num
        calc (3 * x) * (4 * ξ ^ 2 * (Real.exp (-x / (32 * ξ)) * Real.exp (-x / (32 * ξ)) * Real.exp (-x / (16 * ξ))))
            = (12 * ξ ^ 2) * ((x * Real.exp (-x / (32 * ξ))) * Real.exp (-x / (32 * ξ)) * Real.exp (-x / (16 * ξ))) := by ring
          _ ≤ (12 * ξ ^ 2) * ((32 * ξ) * q ^ n * ξ ^ (-(2 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hA := mul_le_mul hx_exp hq_bound (Real.exp_pos _).le (by positivity)
              exact mul_le_mul hA htail_exp (Real.exp_pos _).le (by positivity)
          _ = 384 * ξ * (ξ ^ 2 * ξ ^ (-(2 : ℝ))) * q ^ n := by ring
          _ = (384 * ξ) * q ^ n := by rw [hξ2, mul_one]
      have hc0 := channelOpt_nonneg (n + 1) hξ0 (by positivity : 0 ≤ Real.pi / ((n + 1 : ℕ) : ℝ))
      calc (2 * ((n + 1 : ℕ) : ℝ) + 1) * channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ))
          ≤ (3 * ((n + 1 : ℕ) : ℝ)) *
              ((Real.pi / 8) * ξ * ((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) +
                4 * ξ ^ 2 * Real.exp (-((n + 1 : ℕ) : ℝ) / (8 * ξ))) :=
            mul_le_mul hdeg hbd hc0 (by positivity)
        _ ≤ (8 * Real.pi * ξ) * (1 / 2 : ℝ) ^ n + (384 * ξ) * q ^ n := by linarith
    · positivity
  have hsum_lhs : Summable (fun n : ℕ => if Lhi < n + 1 then
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ)) else 0) :=
    Summable.of_nonneg_of_le (fun n => by
      split_ifs
      · exact mul_nonneg (by positivity) (channelOpt_nonneg (n + 1) hξ0 (by positivity))
      · exact le_rfl) hterm_le (hgeom1.add hgeom2)
  have htsum := hsum_lhs.tsum_le_tsum hterm_le (hgeom1.add hgeom2)
  rw [Summable.tsum_add hgeom1 hgeom2, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      tsum_geometric_of_lt_one hq_pos.le hq_lt] at htsum
  -- Bound (1 - q)⁻¹ ≤ 64 * ξ
  have h1q : (1 - q)⁻¹ ≤ 64 * ξ := by
    set u : ℝ := 1 / (32 * ξ)
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 := by simp only [u]; rw [div_le_one (by positivity)]; linarith
    have hq_le : q ≤ 1 - u / 2 := by
      have hexp2 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hexp2
      have halg : (1 + u)⁻¹ ≤ 1 - u / 2 := by
        rw [inv_le_iff_one_le_mul₀' (by positivity)]
        nlinarith
      exact le_trans hinv halg
    have h1q_ge : u / 2 ≤ 1 - q := by linarith
    have hinv := inv_anti₀ (by positivity : 0 < u / 2) h1q_ge
    refine le_trans hinv (le_of_eq ?_)
    simp only [u]; field_simp [hξ0.ne']; ring
  have hterm1_val : 8 * Real.pi * ξ * (1 - (1 / 2 : ℝ))⁻¹ ≤ 16 * Real.pi * ξ ^ 2 := by
    have hhalf : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [hhalf]
    have hξle : ξ ≤ ξ ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]
  have hterm2_val : 384 * ξ * (1 - q)⁻¹ ≤ 24576 * ξ ^ 2 := by
    calc 384 * ξ * (1 - q)⁻¹ ≤ 384 * ξ * (64 * ξ) := mul_le_mul_of_nonneg_left h1q (by positivity)
      _ = 24576 * ξ ^ 2 := by ring
  linarith

/-! ### Section 4: Exact Upper Bound on `PsiGen` -/

/-- Log-slope bound for the Planck weight: `log w_ξ(x) - log w_ξ(x0) ≤ (x0 - x) / ξ`
for `0 < x ≤ x0`. -/
private lemma planckWeight_log_diff_le {ξ x x0 : ℝ} (hξ : 0 < ξ) (hx : 0 < x) (hxx0 : x ≤ x0) :
    Real.log (planckWeight ξ x) - Real.log (planckWeight ξ x0) ≤ (x0 - x) / ξ := by
  have hx0 : 0 < x0 := lt_of_lt_of_le hx hxx0
  -- Show u ↦ u * exp(u) / (exp(u) - 1) is strictly increasing on (0, ∞)
  have hmono : MonotoneOn (fun u : ℝ => u * Real.exp u / (Real.exp u - 1)) (Ioi (0 : ℝ)) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_).monotoneOn
    · refine ContinuousOn.div (continuousOn_id.mul Real.continuous_exp.continuousOn)
        (Real.continuous_exp.continuousOn.sub continuousOn_const) (fun u hu => ?_)
      exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu).ne'
    · intro u hu
      rw [interior_Ioi] at hu
      have hu0 : 0 < u := hu
      have hsub_ne : Real.exp u - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu0).ne'
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.exp t) (1 * Real.exp u + u * Real.exp u) u :=
        (hasDerivAt_id' u).mul (Real.hasDerivAt_exp u)
      have hd2 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp u) u :=
        (Real.hasDerivAt_exp u).sub_const 1
      have hd := hd1.fun_div hd2 hsub_ne
      rw [hd.deriv]
      refine div_pos ?_ (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu0)) 2)
      have hgt : u + 1 < Real.exp u := Real.add_one_lt_exp hu0.ne'
      have hexp : 0 < Real.exp u := Real.exp_pos u
      have hfac : (1 * Real.exp u + u * Real.exp u) * (Real.exp u - 1) - u * Real.exp u * Real.exp u =
          Real.exp u * (Real.exp u - u - 1) := by ring
      rw [hfac]
      exact mul_pos hexp (by linarith)
  have hle := hmono (div_pos hx hξ) (div_pos hx0 hξ) (div_le_div_of_nonneg_right hxx0 hξ.le)
  -- Multiply both sides by ξ > 0 to get exp(x/ξ) * w_ξ(x) ≤ exp(x0/ξ) * w_ξ(x0)
  have hmul : Real.exp (x / ξ) * planckWeight ξ x ≤ Real.exp (x0 / ξ) * planckWeight ξ x0 := by
    have h1 : Real.exp (x / ξ) * planckWeight ξ x = ξ * ((x / ξ) * Real.exp (x / ξ) / (Real.exp (x / ξ) - 1)) := by
      unfold planckWeight; field_simp [hξ.ne']
    have h2 : Real.exp (x0 / ξ) * planckWeight ξ x0 = ξ * ((x0 / ξ) * Real.exp (x0 / ξ) / (Real.exp (x0 / ξ) - 1)) := by
      unfold planckWeight; field_simp [hξ.ne']
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hle hξ.le
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (planckWeight_pos hξ hx)) hmul
  rw [Real.log_mul (Real.exp_pos _).ne' (planckWeight_pos hξ hx).ne',
      Real.log_mul (Real.exp_pos _).ne' (planckWeight_pos hξ hx0).ne',
      Real.log_exp, Real.log_exp] at hlog
  have hsub : x0 / ξ - x / ξ = (x0 - x) / ξ := by ring
  linarith

/-- Inversion bound for `airyXPlus ε ℓ < x`: for large `ℓ ≥ L0(ε)`,
`airyXPlus ε ℓ < x` implies `1 ≤ x` and
`(ℓ + 1)^2 ≤ x^2 + (1 - ε)^(-1/3) (1 + ε)^(4/3) 2^(-2/3) x^(4/3) (log x)^(2/3) + C_err * x`. -/
private lemma airyXPlus_inv_bound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (L0 : ℕ) (Cerr : ℝ), 4 ≤ L0 ∧ 0 < Cerr ∧
      ∀ (ℓ : ℕ) (x : ℝ), L0 ≤ ℓ → airyXPlus ε ℓ < x →
        1 ≤ x ∧
        (((ℓ : ℝ) + 1) ^ 2) ≤
          x ^ 2 + (1 - ε) ^ (-(1 / 3 : ℝ)) * (1 + ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) *
            x ^ (4 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) + Cerr * x := by
  have h1e : 0 < 1 - ε := by linarith
  -- Eventually for ν: (ν/2)^(1/3) * tP(ν) ≤ ε * ν, and log(1/(1-ε)) ≤ ε * log(ν/2)
  have hshift_tend : Tendsto
      (fun y : ℝ => (y / 2) ^ (1 / 3 : ℝ) * (((1 + ε) / 4) * Real.log y) ^ (2 / 3 : ℝ) * y ^ (-(1 : ℝ)))
      atTop (𝓝 0) := by
    have h := (tendsto_log_rpow_mul_rpow_neg (p := 2 / 3) (q := 2 / 3) (by norm_num) (by norm_num)).const_mul
      ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ((1 + ε) / 4) ^ (2 / 3 : ℝ))
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    rw [Real.div_rpow hy0.le (by norm_num), Real.mul_rpow (by positivity) (Real.log_nonneg hy),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hy_comb : y ^ (1 / 3 : ℝ) * y ^ (-(1 : ℝ)) = y ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hy0]; norm_num
    calc ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ * ((1 + ε) / 4) ^ (2 / 3 : ℝ) * (Real.log y ^ (2 / 3 : ℝ) * y ^ (-(2 / 3 : ℝ)))
        = ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ * ((1 + ε) / 4) ^ (2 / 3 : ℝ) * Real.log y ^ (2 / 3 : ℝ) *
            (y ^ (1 / 3 : ℝ) * y ^ (-(1 : ℝ))) := by rw [hy_comb]; ring
      _ = y ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (1 / 3 : ℝ) * (((1 + ε) / 4) ^ (2 / 3 : ℝ) * Real.log y ^ (2 / 3 : ℝ)) *
            y ^ (-(1 : ℝ)) := by ring
  have h1 : ∀ᶠ y : ℝ in atTop,
      (y / 2) ^ (1 / 3 : ℝ) * (((1 + ε) / 4) * Real.log y) ^ (2 / 3 : ℝ) * y ^ (-(1 : ℝ)) ≤ ε :=
    hshift_tend.eventually (eventually_le_nhds hε0)
  have h2 : ∀ᶠ y : ℝ in atTop, Real.log (1 / (1 - ε)) ≤ ε * Real.log (y / 2) := by
    have htop : Tendsto (fun y : ℝ => ε * Real.log (y / 2)) atTop atTop :=
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul_atTop hε0
    exact htop.eventually (eventually_ge_atTop _)
  have h3 : ∀ᶠ y : ℝ in atTop, (10 : ℝ) ≤ y := eventually_ge_atTop 10
  have hall := (h1.and h2).and h3
  rw [eventually_atTop] at hall
  obtain ⟨M, hM⟩ := hall
  set α : ℝ := (1 - ε) ^ (-(1 / 3 : ℝ)) * (1 + ε) ^ (4 / 3 : ℝ)
  set K : ℝ := α * (2 : ℝ) ^ (-(5 / 3 : ℝ))
  -- For x ≥ 1, (1/2 + K x^(1/3) (log x)^(2/3))^2 + x ≤ (2 + 16 K^2 + K) * x
  set Cerr : ℝ := 2 + K + 16 * K ^ 2
  refine ⟨max 4 (Nat.ceil M), Cerr, le_max_left _ _, by positivity, ?_⟩
  intro ℓ x hℓ hx
  set ν : ℝ := (ℓ : ℝ) + 1 / 2 with hν_def
  have hνM : M ≤ ν := by
    have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hle : (Nat.ceil M : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hℓ)
    linarith [hν_def]
  obtain ⟨⟨hshift, hlog_eps⟩, hν10⟩ := hM ν hνM
  have hν_pos : 0 < ν := by linarith
  have hshift_le : (ν / 2) ^ (1 / 3 : ℝ) * airyTPlus ε ℓ ≤ ε * ν := by
    have h := mul_le_mul_of_nonneg_right hshift hν_pos.le
    have hmul : ν ^ (-(1 : ℝ)) * ν = 1 := by
      rw [Real.rpow_neg_one]; exact inv_mul_cancel₀ hν_pos.ne'
    have heq : (ν / 2) ^ (1 / 3 : ℝ) * airyTPlus ε ℓ * ν ^ (-(1 : ℝ)) * ν =
        (ν / 2) ^ (1 / 3 : ℝ) * airyTPlus ε ℓ := by
      rw [mul_assoc, hmul, mul_one]
    have hshift' : (ν / 2) ^ (1 / 3 : ℝ) * airyTPlus ε ℓ * ν ^ (-(1 : ℝ)) ≤ ε := hshift
    linarith [mul_le_mul_of_nonneg_right hshift' hν_pos.le]
  have hx_ge_half : ν / 2 ≤ x := by
    have hx' : ν - (ν / 2) ^ (1 / 3 : ℝ) * airyTPlus ε ℓ < x := hx
    nlinarith
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  refine ⟨hx1, ?_⟩
  -- ν < x / (1 - ε)
  have hν_lt : ν < x / (1 - ε) := by
    have hx' : ν - (ν / 2) ^ (1 / 3 : ℝ) * airyTPlus ε ℓ < x := hx
    rw [lt_div_iff₀ h1e]
    linarith
  -- log ν ≤ (1 + ε) * log x
  have hlogν_le : Real.log ν ≤ (1 + ε) * Real.log x := by
    have h1' : Real.log ν ≤ Real.log (x / (1 - ε)) := Real.log_le_log hν_pos hν_lt.le
    rw [Real.log_div hx_pos.ne' h1e.ne'] at h1'
    have hdiv_eq : -Real.log (1 - ε) = Real.log (1 / (1 - ε)) := by
      rw [Real.log_div one_ne_zero h1e.ne', Real.log_one, zero_sub]
    have hlogx_ge : Real.log (ν / 2) ≤ Real.log x := Real.log_le_log (by positivity) hx_ge_half
    linarith [mul_le_mul_of_nonneg_left hlogx_ge hε0.le]
  -- Bound (ν / 2)^(1/3) * airyTPlus ε ℓ ≤ K * x^(1/3) * (log x)^(2/3)
  have hΔ_le : (ν / 2) ^ (1 / 3 : ℝ) * airyTPlus ε ℓ ≤ K * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) := by
    have h1' : (ν / 2) ^ (1 / 3 : ℝ) ≤ (1 - ε) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * x ^ (1 / 3 : ℝ) := by
      have hle : ν / 2 ≤ (x / (1 - ε)) / 2 := by linarith
      have hr := Real.rpow_le_rpow (by positivity) hle (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      refine le_trans hr (le_of_eq ?_)
      rw [Real.div_rpow (by positivity) (by norm_num), Real.div_rpow hx_pos.le h1e.le,
          Real.rpow_neg h1e.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have h2' : airyTPlus ε ℓ ≤ (1 + ε) ^ (4 / 3 : ℝ) * (4 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log x) ^ (2 / 3 : ℝ) := by
      have harg : ((1 + ε) / 4) * Real.log ν ≤ ((1 + ε) ^ 2 / 4) * Real.log x := by
        have := mul_le_mul_of_nonneg_left hlogν_le (show (0 : ℝ) ≤ (1 + ε) / 4 by positivity)
        linarith [show ((1 + ε) / 4) * ((1 + ε) * Real.log x) = ((1 + ε) ^ 2 / 4) * Real.log x by ring]
      have harg_nn : 0 ≤ ((1 + ε) / 4) * Real.log ν :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
      have hr := Real.rpow_le_rpow harg_nn harg (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      refine le_trans hr (le_of_eq ?_)
      have h1e_pow : ((1 + ε) ^ 2) ^ (2 / 3 : ℝ) = (1 + ε) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (1 + ε) 2, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + ε)]
        norm_num
      rw [Real.mul_rpow (by positivity) (Real.log_nonneg hx1),
          Real.div_rpow (by positivity) (by norm_num), h1e_pow,
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    have h2pow : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (4 : ℝ) ^ (-(2 / 3 : ℝ)) = (2 : ℝ) ^ (-(5 / 3 : ℝ)) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      norm_num
    have hlogν_nn : 0 ≤ ((1 + ε) / 4) * Real.log ν :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have htP_nn : 0 ≤ airyTPlus ε ℓ := Real.rpow_nonneg hlogν_nn _
    calc (ν / 2) ^ (1 / 3 : ℝ) * airyTPlus ε ℓ
        ≤ ((1 - ε) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * x ^ (1 / 3 : ℝ)) *
            ((1 + ε) ^ (4 / 3 : ℝ) * (4 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log x) ^ (2 / 3 : ℝ)) :=
          mul_le_mul h1' h2' htP_nn (by positivity)
      _ = α * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * (4 : ℝ) ^ (-(2 / 3 : ℝ))) *
            x ^ (1 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) := by simp only [α]; ring
      _ = K * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) := by rw [h2pow]
  -- Now (ℓ + 1) = ν + 1/2 < x + 1/2 + Δ
  set Δ : ℝ := K * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ)
  have hΔ_nonneg : 0 ≤ Δ := mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hℓ1_le : (ℓ : ℝ) + 1 ≤ x + Δ + 1 / 2 := by
    have hx' : ν - (ν / 2) ^ (1 / 3 : ℝ) * airyTPlus ε ℓ < x := hx
    linarith [hν_def]
  have hsq : ((ℓ : ℝ) + 1) ^ 2 ≤ (x + Δ + 1 / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hℓ1_le 2
  -- Bound Δ ≤ K * x and Δ^2 ≤ 16 * K^2 * x using log x ≤ x and log x ≤ 4 x^(1/4)
  have hΔ_le_x : Δ ≤ K * x := by
    have hlogx : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    have hpow : (Real.log x) ^ (2 / 3 : ℝ) ≤ x ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (Real.log_nonneg hx1) hlogx (by norm_num)
    calc Δ = K * (x ^ (1 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ)) := by simp only [Δ]; ring
      _ ≤ K * (x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = K * x := by rw [← Real.rpow_add hx_pos]; norm_num
  have hΔ2_le_x : Δ ^ 2 ≤ 16 * K ^ 2 * x := by
    have hlog4 : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
      have h := log_le_rpow_div (r := 1 / 4) (by norm_num) hx_pos
      linarith [show x ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * x ^ (1 / 4 : ℝ) by ring]
    have hpow : (Real.log x) ^ (4 / 3 : ℝ) ≤ 16 * x ^ (1 / 3 : ℝ) := by
      have hr := Real.rpow_le_rpow (Real.log_nonneg hx1) hlog4 (show (0 : ℝ) ≤ 4 / 3 by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx_pos.le] at hr
      have h4pow : (4 : ℝ) ^ (4 / 3 : ℝ) ≤ 16 := by
        have h : (4 : ℝ) ^ (4 / 3 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        norm_num at h; exact h
      norm_num at hr
      calc (Real.log x) ^ (4 / 3 : ℝ) ≤ (4 : ℝ) ^ (4 / 3 : ℝ) * x ^ (1 / 3 : ℝ) := hr
        _ ≤ 16 * x ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right h4pow (by positivity)
    have hsq_eq : Δ ^ 2 = K ^ 2 * (x ^ (2 / 3 : ℝ) * (Real.log x) ^ (4 / 3 : ℝ)) := by
      simp only [Δ, mul_pow]
      rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 2, ← Real.rpow_natCast ((Real.log x) ^ (2 / 3 : ℝ)) 2,
          ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul (Real.log_nonneg hx1)]
      norm_num; ring
    rw [hsq_eq]
    calc K ^ 2 * (x ^ (2 / 3 : ℝ) * (Real.log x) ^ (4 / 3 : ℝ))
        ≤ K ^ 2 * (x ^ (2 / 3 : ℝ) * (16 * x ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = 16 * K ^ 2 * (x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) := by ring
      _ = 16 * K ^ 2 * x := by rw [← Real.rpow_add hx_pos]; norm_num
  have h2xΔ : 2 * x * Δ = α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) := by
    have h2eq : 2 * (2 : ℝ) ^ (-(5 / 3 : ℝ)) = (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hxeq : x * x ^ (1 / 3 : ℝ) = x ^ (4 / 3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; norm_num
    simp only [Δ, K]
    calc 2 * x * (α * (2 : ℝ) ^ (-(5 / 3 : ℝ)) * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ))
        = α * (2 * (2 : ℝ) ^ (-(5 / 3 : ℝ))) * (x * x ^ (1 / 3 : ℝ)) * (Real.log x) ^ (2 / 3 : ℝ) := by ring
      _ = α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) := by rw [h2eq, hxeq]
  have hexp : (x + Δ + 1 / 2) ^ 2 = x ^ 2 + 2 * x * Δ + (Δ ^ 2 + Δ + x + 1 / 4) := by ring
  rw [hexp, h2xΔ] at hsq
  simp only [α, Cerr] at hsq ⊢
  linarith

/-- Subadditivity `(a + b)^{2/3} ≤ a^{2/3} + b^{2/3}` for `a, b ≥ 0`. -/
private lemma rpow_two_thirds_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (2 / 3 : ℝ) ≤ a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ) := by
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb0
  · simp
  have hab : 0 < a + b := add_pos ha0 hb0
  have h1 : (a / (a + b)) ≤ (a / (a + b)) ^ (2 / 3 : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos ha0 hab) ((div_le_one hab).mpr (by linarith))
        (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  have h2 : (b / (a + b)) ≤ (b / (a + b)) ^ (2 / 3 : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hb0 hab) ((div_le_one hab).mpr (by linarith))
        (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  have hsum : 1 ≤ (a / (a + b)) ^ (2 / 3 : ℝ) + (b / (a + b)) ^ (2 / 3 : ℝ) := by
    have : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
    linarith
  rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
      one_le_div (Real.rpow_pos_of_pos hab _)] at hsum
  exact hsum

/-- `∫_{Ioi 0} x * planckWeight ξ x dx ≤ (4 + π^4 / 15) * ξ^3`. -/
private lemma integral_x_mul_planckWeight_le {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (fun x : ℝ => x * planckWeight ξ x) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), x * planckWeight ξ x) ≤ (4 + Real.pi ^ 4 / 15) * ξ ^ 3 := by
  have hdom_int : IntegrableOn (fun x : ℝ => ξ * planckWeight ξ x + ξ⁻¹ * (x ^ 2 * planckWeight ξ x))
      (Ioi (0 : ℝ)) :=
    ((planckWeight_integrableOn hξ).const_mul ξ).add
      ((integrableOn_planckWeight_mul_sq ξ hξ).const_mul ξ⁻¹)
  have hcont : ContinuousOn (fun x : ℝ => x * planckWeight ξ x) (Ioi (0 : ℝ)) :=
    continuousOn_id.mul (planckWeight_continuousOn hξ)
  have hle_pt : ∀ x ∈ Ioi (0 : ℝ),
      x * planckWeight ξ x ≤ ξ * planckWeight ξ x + ξ⁻¹ * (x ^ 2 * planckWeight ξ x) := by
    intro x hx
    have hw := (planckWeight_pos hξ hx).le
    have hxle : x ≤ ξ + ξ⁻¹ * x ^ 2 := by
      have : 0 ≤ (x - ξ) ^ 2 := sq_nonneg _
      have hmul : ξ * x ≤ ξ ^ 2 + x ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul hξ.le
      have h1 : ξ * x / ξ = x := mul_div_cancel_left₀ x hξ.ne'
      have h2 : (ξ ^ 2 + x ^ 2) / ξ = ξ + ξ⁻¹ * x ^ 2 := by field_simp [hξ.ne']
      linarith
    calc x * planckWeight ξ x ≤ (ξ + ξ⁻¹ * x ^ 2) * planckWeight ξ x :=
          mul_le_mul_of_nonneg_right hxle hw
      _ = ξ * planckWeight ξ x + ξ⁻¹ * (x ^ 2 * planckWeight ξ x) := by ring
  have hint : IntegrableOn (fun x : ℝ => x * planckWeight ξ x) (Ioi (0 : ℝ)) := by
    refine hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hx) (planckWeight_pos hξ hx).le)]
    exact hle_pt x hx
  refine ⟨hint, ?_⟩
  have hmono := setIntegral_mono_on hint hdom_int measurableSet_Ioi hle_pt
  rw [integral_add ((planckWeight_integrableOn hξ).const_mul ξ)
        ((integrableOn_planckWeight_mul_sq ξ hξ).const_mul ξ⁻¹),
      integral_const_mul, integral_const_mul, integral_planckWeight_mul_sq ξ hξ] at hmono
  have h1 := integral_planckWeight_le ξ hξ
  have h2 : ξ⁻¹ * (Real.pi ^ 4 / 15 * ξ ^ 4) = (Real.pi ^ 4 / 15) * ξ ^ 3 := by
    field_simp [hξ.ne']
  rw [h2] at hmono
  nlinarith

/-- Sum-of-odd-integers identity: `∑_{ℓ ∈ Icc a b} (2ℓ + 1) ≤ (b + 1)^2`. -/
private lemma sum_two_mul_add_one_le (a b : ℕ) :
    (∑ ℓ ∈ Finset.Icc a b, (2 * (ℓ : ℝ) + 1)) ≤ ((b : ℝ) + 1) ^ 2 := by
  have hsub : Finset.Icc a b ⊆ Finset.range (b + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  have hle : (∑ ℓ ∈ Finset.Icc a b, (2 * (ℓ : ℝ) + 1)) ≤
      ∑ ℓ ∈ Finset.range (b + 1), (2 * (ℓ : ℝ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
  refine le_trans hle (le_of_eq ?_)
  clear hsub hle
  induction b with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

/-- Penalty sum bound for the upper Airy-caustic estimate. -/
private lemma psiGen_penalty_sum_bound {ε C_olv ξ : ℝ} {L0 Lhi : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hC_olv : 0 < C_olv) (hL0 : 1 ≤ L0)
    (hξ100 : 100 ≤ ξ) (hLhi_le : (Lhi : ℝ) ≤ 33 * ξ * Real.log ξ)
    (hlog34 : Real.log (34 * ξ * Real.log ξ) ≤ 2 * Real.log ξ) :
    (∑ ℓ ∈ Finset.Icc L0 Lhi,
      (2 * (ℓ : ℝ) + 1) * (2 * (Real.pi / (ℓ : ℝ)) *
        (ξ * (C_olv * ((ℓ : ℝ) + 1 / 2) ^ ((4 - ε) / 3 : ℝ) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ))))) ≤
      (6 * Real.pi) * C_olv * (34 : ℝ) ^ ((7 - ε) / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
        ξ ^ ((10 - ε) / 3 : ℝ) * (Real.log ξ) ^ ((8 - ε) / 3 : ℝ) := by
  have hξ0 : 0 < ξ := by linarith
  have hlogξ_ge1 : 1 ≤ Real.log ξ := by
    have : Real.exp 1 ≤ ξ := by linarith [exp_one_le_three]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hlogξ0 : 0 < Real.log ξ := by linarith
  have hcard : ((Finset.Icc L0 Lhi).card : ℝ) ≤ 34 * ξ * Real.log ξ := by
    have h1 : (Finset.Icc L0 Lhi).card ≤ Lhi := by rw [Nat.card_Icc]; omega
    exact le_trans (Nat.cast_le.mpr h1) (by nlinarith)
  have heach : ∀ ℓ ∈ Finset.Icc L0 Lhi,
      (2 * (ℓ : ℝ) + 1) * (2 * (Real.pi / (ℓ : ℝ)) *
        (ξ * (C_olv * ((ℓ : ℝ) + 1 / 2) ^ ((4 - ε) / 3 : ℝ) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ)))) ≤
      (6 * Real.pi) * C_olv * ξ * (34 * ξ * Real.log ξ) ^ ((4 - ε) / 3 : ℝ) *
        (2 * Real.log ξ) ^ (1 / 3 : ℝ) := by
    intro ℓ hℓmem
    have hℓ_ge : L0 ≤ ℓ := (Finset.mem_Icc.mp hℓmem).1
    have hℓ_le : ℓ ≤ Lhi := (Finset.mem_Icc.mp hℓmem).2
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans hL0 hℓ_ge
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have hpref : (2 * (ℓ : ℝ) + 1) * (2 * (Real.pi / (ℓ : ℝ))) ≤ 6 * Real.pi := by
      have : (2 * (ℓ : ℝ) + 1) * (2 * (Real.pi / (ℓ : ℝ))) = (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ) * (2 * Real.pi) := by
        field_simp [hℓpos.ne']
      rw [this]
      have hdiv : (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ) ≤ 3 := (div_le_iff₀ hℓpos).mpr (by linarith)
      nlinarith [Real.pi_pos]
    have hν_le : (ℓ : ℝ) + 1 / 2 ≤ 34 * ξ * Real.log ξ := by
      have hℓ_cast : (ℓ : ℝ) ≤ (Lhi : ℝ) := Nat.cast_le.mpr hℓ_le
      nlinarith
    have hν_rpow : ((ℓ : ℝ) + 1 / 2) ^ ((4 - ε) / 3 : ℝ) ≤ (34 * ξ * Real.log ξ) ^ ((4 - ε) / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hν_le (by linarith)
    have htP_rpow : (airyTPlus ε ℓ) ^ (1 / 2 : ℝ) ≤ (2 * Real.log ξ) ^ (1 / 3 : ℝ) := by
      unfold airyTPlus
      have hlog_nonneg : 0 ≤ ((1 + ε) / 4) * Real.log ((ℓ : ℝ) + 1 / 2) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
      rw [← Real.rpow_mul hlog_nonneg]
      norm_num
      refine Real.rpow_le_rpow hlog_nonneg ?_ (by norm_num)
      have h1 : ((1 + ε) / 4) * Real.log ((ℓ : ℝ) + 1 / 2) ≤ Real.log ((ℓ : ℝ) + 1 / 2) := by
        have : (1 + ε) / 4 ≤ 1 := by linarith
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (ℓ : ℝ) + 1 / 2 by linarith)]
      have h2 : Real.log ((ℓ : ℝ) + 1 / 2) ≤ Real.log (34 * ξ * Real.log ξ) :=
        Real.log_le_log (by positivity) hν_le
      linarith
    have htP_nn : 0 ≤ (airyTPlus ε ℓ) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) _) _
    have hA : C_olv * ((ℓ : ℝ) + 1 / 2) ^ ((4 - ε) / 3 : ℝ) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ) ≤
        C_olv * (34 * ξ * Real.log ξ) ^ ((4 - ε) / 3 : ℝ) * (2 * Real.log ξ) ^ (1 / 3 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hν_rpow hC_olv.le) htP_rpow htP_nn (by positivity)
    have hB := mul_le_mul_of_nonneg_left hA hξ0.le
    calc (2 * (ℓ : ℝ) + 1) * (2 * (Real.pi / (ℓ : ℝ)) *
            (ξ * (C_olv * ((ℓ : ℝ) + 1 / 2) ^ ((4 - ε) / 3 : ℝ) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ))))
        = ((2 * (ℓ : ℝ) + 1) * (2 * (Real.pi / (ℓ : ℝ)))) *
            (ξ * (C_olv * ((ℓ : ℝ) + 1 / 2) ^ ((4 - ε) / 3 : ℝ) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ))) := by ring
      _ ≤ (6 * Real.pi) *
            (ξ * (C_olv * (34 * ξ * Real.log ξ) ^ ((4 - ε) / 3 : ℝ) * (2 * Real.log ξ) ^ (1 / 3 : ℝ))) :=
          mul_le_mul hpref hB (mul_nonneg hξ0.le (mul_nonneg (by positivity) htP_nn)) (by positivity)
      _ = (6 * Real.pi) * C_olv * ξ * (34 * ξ * Real.log ξ) ^ ((4 - ε) / 3 : ℝ) *
            (2 * Real.log ξ) ^ (1 / 3 : ℝ) := by ring
  have hsum_le := Finset.sum_le_card_nsmul (Finset.Icc L0 Lhi) _ _ heach
  rw [nsmul_eq_mul] at hsum_le
  refine le_trans hsum_le ?_
  have h1 := mul_le_mul_of_nonneg_right hcard (by positivity :
    0 ≤ (6 * Real.pi) * C_olv * ξ * (34 * ξ * Real.log ξ) ^ ((4 - ε) / 3 : ℝ) * (2 * Real.log ξ) ^ (1 / 3 : ℝ))
  refine le_trans h1 (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 34 * ξ) hlogξ0.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 34) hξ0.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hlogξ0.le]
  have h34 : (34 : ℝ) * (34 : ℝ) ^ ((4 - ε) / 3 : ℝ) = (34 : ℝ) ^ ((7 - ε) / 3 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (34 : ℝ)]
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hξp : ξ * ξ * ξ ^ ((4 - ε) / 3 : ℝ) = ξ ^ ((10 - ε) / 3 : ℝ) := by
    have : ξ * ξ = ξ ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [this, ← Real.rpow_add hξ0]; congr 1; ring
  have hlogp : Real.log ξ * (Real.log ξ) ^ ((4 - ε) / 3 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ) =
      (Real.log ξ) ^ ((8 - ε) / 3 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (Real.log ξ)]
    rw [← Real.rpow_add hlogξ0, ← Real.rpow_add hlogξ0]; congr 1; ring
  calc 34 * ξ * Real.log ξ *
        (6 * Real.pi * C_olv * ξ *
          ((34 : ℝ) ^ ((4 - ε) / 3 : ℝ) * ξ ^ ((4 - ε) / 3 : ℝ) * (Real.log ξ) ^ ((4 - ε) / 3 : ℝ)) *
          ((2 : ℝ) ^ (1 / 3 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ)))
      = 6 * Real.pi * C_olv * (34 * (34 : ℝ) ^ ((4 - ε) / 3 : ℝ)) * (2 : ℝ) ^ (1 / 3 : ℝ) *
          (ξ * ξ * ξ ^ ((4 - ε) / 3 : ℝ)) *
          (Real.log ξ * (Real.log ξ) ^ ((4 - ε) / 3 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ)) := by ring
    _ = 6 * Real.pi * C_olv * (34 : ℝ) ^ ((7 - ε) / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
          ξ ^ ((10 - ε) / 3 : ℝ) * (Real.log ξ) ^ ((8 - ε) / 3 : ℝ) := by rw [h34, hξp, hlogp]

/-- Main Airy-caustic integral sum bound for the upper estimate via finite sum-integral swap. -/
private lemma psiGen_main_airy_sum_bound {ε C_err ξ : ℝ} {L0 Lhi : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hC_err : 0 < C_err) (hξ100 : 100 ≤ ξ)
    (hx0_pos : ∀ ℓ : ℕ, L0 ≤ ℓ → 0 < airyXPlus ε ℓ)
    (hinv : ∀ (ℓ : ℕ) (x : ℝ), L0 ≤ ℓ → airyXPlus ε ℓ < x →
      1 ≤ x ∧
      (((ℓ : ℝ) + 1) ^ 2) ≤
        x ^ 2 + (1 - ε) ^ (-(1 / 3 : ℝ)) * (1 + ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) *
          x ^ (4 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) + C_err * x) :
    let α : ℝ := (1 - ε) ^ (-(1 / 3 : ℝ)) * (1 + ε) ^ (4 / 3 : ℝ)
    (∑ ℓ ∈ Finset.Icc L0 Lhi,
      (2 * (ℓ : ℝ) + 1) * ∫ x in Ioi (airyXPlus ε ℓ), planckWeight ξ x) ≤
    (Real.pi ^ 4 / 15) * ξ ^ 4 +
    α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) *
      ξ ^ (10 / 3 : ℝ) * (Real.log ξ) ^ (2 / 3 : ℝ) +
    α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.pi ^ 4 / 15) * ξ ^ (10 / 3 : ℝ) +
    C_err * (4 + Real.pi ^ 4 / 15) * ξ ^ 3 := by
  intro α
  have hξ0 : 0 < ξ := by linarith
  have hlogξ0 : 0 < Real.log ξ := Real.log_pos (by linarith)
  have hterm_eq : ∀ ℓ ∈ Finset.Icc L0 Lhi,
      (2 * (ℓ : ℝ) + 1) * (∫ x in Ioi (airyXPlus ε ℓ), planckWeight ξ x) =
      ∫ x in Ioi (0 : ℝ), (if airyXPlus ε ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x := by
    intro ℓ hℓmem
    have hpos := hx0_pos ℓ (Finset.mem_Icc.mp hℓmem).1
    have hinter : Ioi (0 : ℝ) ∩ Ioi (airyXPlus ε ℓ) = Ioi (airyXPlus ε ℓ) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi]
      exact ⟨fun h => h.2, fun h => ⟨lt_trans hpos h, h⟩⟩
    rw [← integral_const_mul, ← hinter, ← setIntegral_indicator measurableSet_Ioi]
    congr 1; ext x
    simp only [Set.indicator, Set.mem_Ioi]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm_eq]
  have hint_each : ∀ ℓ ∈ Finset.Icc L0 Lhi,
      IntegrableOn (fun x => (if airyXPlus ε ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x)
        (Ioi (0 : ℝ)) := by
    intro ℓ _
    have hdom := (planckWeight_integrableOn hξ0).const_mul (2 * (ℓ : ℝ) + 1)
    have hmeas : Measurable (fun x : ℝ => if airyXPlus ε ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    refine hdom.mono' (hmeas.aestronglyMeasurable.mul
      ((planckWeight_continuousOn hξ0).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> positivity) (planckWeight_pos hξ0 hx).le)]
    split_ifs
    · exact le_rfl
    · rw [zero_mul]; exact mul_nonneg (by positivity) (planckWeight_pos hξ0 hx).le
  rw [setIntegral_finset_sum' _ _ _ hint_each]
  let U : ℝ → ℝ := fun x =>
    x ^ 2 * planckWeight ξ x +
    (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) * (x ^ (4 / 3 : ℝ) * planckWeight ξ x) +
    (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ))) * (x ^ 2 * planckWeight ξ x) +
    C_err * (x * planckWeight ξ x)
  have hU_int : IntegrableOn U (Ioi (0 : ℝ)) :=
    (((integrableOn_planckWeight_mul_sq ξ hξ0).add
      ((integrableOn_planckWeight_mul_rpow ξ hξ0).const_mul _)).add
      ((integrableOn_planckWeight_mul_sq ξ hξ0).const_mul _)).add
      ((integral_x_mul_planckWeight_le hξ0).1.const_mul _)
  have hpt_U : ∀ x ∈ Ioi (0 : ℝ),
      (∑ ℓ ∈ Finset.Icc L0 Lhi, (if airyXPlus ε ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x) ≤
        U x := by
    intro x hx
    rw [← Finset.sum_mul]
    have hw : 0 ≤ planckWeight ξ x := (planckWeight_pos hξ0 hx).le
    set S : Finset ℕ := (Finset.Icc L0 Lhi).filter (fun ℓ => airyXPlus ε ℓ < x)
    have hsum_eq : (∑ ℓ ∈ Finset.Icc L0 Lhi, if airyXPlus ε ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) =
        ∑ ℓ ∈ S, (2 * (ℓ : ℝ) + 1) := (Finset.sum_filter _ _).symm
    rw [hsum_eq]
    by_cases hSne : S.Nonempty
    · set K : ℕ := S.max' hSne
      have hKmem : K ∈ S := Finset.max'_mem S hSne
      have hK_ge : L0 ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hKmem).1).1
      have hK_lt : airyXPlus ε K < x := (Finset.mem_filter.mp hKmem).2
      have hS_sub : S ⊆ Finset.Icc L0 K := by
        intro ℓ hℓ
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1, Finset.le_max' S ℓ hℓ⟩
      have hS_le : (∑ ℓ ∈ S, (2 * (ℓ : ℝ) + 1)) ≤ ((K : ℝ) + 1) ^ 2 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity))
          (sum_two_mul_add_one_le L0 K)
      obtain ⟨hx1, hKsq⟩ := hinv K x hK_ge hK_lt
      have hx0' : 0 < x := hx
      have hlog_split : (Real.log x) ^ (2 / 3 : ℝ) ≤ (Real.log ξ) ^ (2 / 3 : ℝ) + (x / ξ) ^ (2 / 3 : ℝ) := by
        have hx_eq : Real.log x = Real.log ξ + Real.log (x / ξ) := by
          rw [Real.log_div hx0'.ne' hξ0.ne']; ring
        have hlog_le : Real.log x ≤ Real.log ξ + x / ξ := by
          have h1 : Real.log (x / ξ) ≤ x / ξ := by linarith [Real.log_le_sub_one_of_pos (div_pos hx0' hξ0)]
          linarith
        have hr := Real.rpow_le_rpow (Real.log_nonneg hx1) hlog_le (show (0 : ℝ) ≤ 2 / 3 by norm_num)
        exact le_trans hr (rpow_two_thirds_add_le hlogξ0.le (by positivity))
      have hpow_comb : x ^ (4 / 3 : ℝ) * (x / ξ) ^ (2 / 3 : ℝ) = ξ ^ (-(2 / 3 : ℝ)) * x ^ 2 := by
        rw [Real.div_rpow hx0'.le hξ0.le, div_eq_mul_inv (x ^ (2 / 3 : ℝ)), ← Real.rpow_neg hξ0.le]
        calc x ^ (4 / 3 : ℝ) * (x ^ (2 / 3 : ℝ) * ξ ^ (-(2 / 3 : ℝ)))
            = ξ ^ (-(2 / 3 : ℝ)) * (x ^ (4 / 3 : ℝ) * x ^ (2 / 3 : ℝ)) := by ring
          _ = ξ ^ (-(2 / 3 : ℝ)) * x ^ 2 := by rw [← Real.rpow_add hx0']; norm_num
      have hS_bound : (∑ ℓ ∈ S, (2 * (ℓ : ℝ) + 1)) ≤
          x ^ 2 + (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) +
            (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ))) * x ^ 2 + C_err * x := by
        have h1 := le_trans hS_le hKsq
        have hα_nn : 0 ≤ α := mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
        have h2 : α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) ≤
            α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) * ((Real.log ξ) ^ (2 / 3 : ℝ) + (x / ξ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_split (by positivity)
        have h3 : α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) * ((Real.log ξ) ^ (2 / 3 : ℝ) + (x / ξ) ^ (2 / 3 : ℝ)) =
            (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) +
              (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ))) * x ^ 2 := by
          calc α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) * ((Real.log ξ) ^ (2 / 3 : ℝ) + (x / ξ) ^ (2 / 3 : ℝ))
              = (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) +
                  α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (x ^ (4 / 3 : ℝ) * (x / ξ) ^ (2 / 3 : ℝ)) := by ring
            _ = (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) +
                  (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ))) * x ^ 2 := by rw [hpow_comb]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right hS_bound hw
      simpa only [U, add_mul, mul_assoc] using hmul
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty, zero_mul]
      dsimp only [U]
      have hx0' : 0 < x := hx
      have hα_nn : 0 ≤ α := mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
      positivity
  have hint_sum : IntegrableOn (fun x => ∑ ℓ ∈ Finset.Icc L0 Lhi,
      (if airyXPlus ε ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x) (Ioi (0 : ℝ)) :=
    integrableOn_finset_sum' _ _ _ hint_each
  have hmono := setIntegral_mono_on hint_sum hU_int measurableSet_Ioi hpt_U
  refine le_trans hmono ?_
  have h1 := integrableOn_planckWeight_mul_sq ξ hξ0
  have h2 := (integrableOn_planckWeight_mul_rpow ξ hξ0).const_mul (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ))
  have h3 := (integrableOn_planckWeight_mul_sq ξ hξ0).const_mul (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)))
  have h4 := (integral_x_mul_planckWeight_le hξ0).1.const_mul C_err
  have h12 : IntegrableOn (fun x => x ^ 2 * planckWeight ξ x +
      (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) * (x ^ (4 / 3 : ℝ) * planckWeight ξ x)) (Ioi (0 : ℝ)) :=
    h1.add h2
  have h123 : IntegrableOn (fun x => x ^ 2 * planckWeight ξ x +
      (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) * (x ^ (4 / 3 : ℝ) * planckWeight ξ x) +
      (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ))) * (x ^ 2 * planckWeight ξ x)) (Ioi (0 : ℝ)) :=
    h12.add h3
  dsimp only [U]
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_planckWeight_mul_sq ξ hξ0, integral_planckWeight_mul_rpow ξ hξ0]
  have hx_int := (integral_x_mul_planckWeight_le hξ0).2
  have hξ_pow : ξ ^ (-(2 / 3 : ℝ)) * ξ ^ 4 = ξ ^ (10 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ξ 4, ← Real.rpow_add hξ0]; norm_num
  have hterm3 : α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) * (Real.pi ^ 4 / 15 * ξ ^ 4) =
      α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.pi ^ 4 / 15) * ξ ^ (10 / 3 : ℝ) := by
    calc α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) * (Real.pi ^ 4 / 15 * ξ ^ 4)
        = α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.pi ^ 4 / 15) * (ξ ^ (-(2 / 3 : ℝ)) * ξ ^ 4) := by ring
      _ = α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.pi ^ 4 / 15) * ξ ^ (10 / 3 : ℝ) := by rw [hξ_pow]
  rw [hterm3]
  have hterm4 : C_err * ∫ x in Ioi (0 : ℝ), x * planckWeight ξ x ≤
      C_err * (4 + Real.pi ^ 4 / 15) * ξ ^ 3 := by
    have := mul_le_mul_of_nonneg_left hx_int hC_err.le
    linarith
  linarith

/-- Exact upper bound on `PsiGen ξ` at arbitrary `ε ∈ (0, 1/4)`. -/
private lemma psiGen_upper_eps (hOlver : OlverAiryInput) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ᶠ ξ : ℝ in atTop,
      (PsiGen ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) ≤
        (1 - ε) ^ (-(1 / 3 : ℝ)) * (1 + ε) ^ (4 / 3 : ℝ) * CAiry + ε := by
  obtain ⟨L_olv, C_olv, hL_olv, hC_olv, holv⟩ := olver_upper_from_input hOlver ε hε0 hε1
  obtain ⟨L_inv, C_err, hL_inv, hC_err, hinv⟩ := airyXPlus_inv_bound ε hε0 hε1
  set L0 : ℕ := max L_olv L_inv
  set α : ℝ := (1 - ε) ^ (-(1 / 3 : ℝ)) * (1 + ε) ^ (4 / 3 : ℝ)
  -- Error terms divided by ξ^(-2/3) * (log ξ)^(2/3) all tend to 0 as ξ → ∞
  set C_low : ℝ := (15 / Real.pi ^ 4) * ((L0 : ℝ) ^ 2 * 4 + (16 * Real.pi + 24576))
  set C_lin : ℝ := (15 / Real.pi ^ 4) * C_err * (4 + Real.pi ^ 4 / 15)
  set C_log : ℝ := α * (2 : ℝ) ^ (-(2 / 3 : ℝ))
  set C_pen : ℝ := (15 / Real.pi ^ 4) * (6 * Real.pi) * C_olv * (34 : ℝ) ^ ((7 - ε) / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)
  have hlim_low : Tendsto (fun ξ : ℝ => C_low * ξ ^ (-(4 / 3 : ℝ)) * (Real.log ξ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun ξ : ℝ => C_low * ξ ^ (-(4 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 3)).const_mul C_low
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with ξ hξ
      have hlog : 1 ≤ Real.log ξ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hξ
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [Real.exp_pos 1]) _))
        (Real.rpow_nonneg (by linarith) _)
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with ξ hξ
      have hlog : 1 ≤ Real.log ξ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hξ
      have h1 : (Real.log ξ) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog (by norm_num))
      calc C_low * ξ ^ (-(4 / 3 : ℝ)) * (Real.log ξ) ^ (-(2 / 3 : ℝ))
          ≤ C_low * ξ ^ (-(4 / 3 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [Real.exp_pos 1]) _))
        _ = C_low * ξ ^ (-(4 / 3 : ℝ)) := mul_one _
  have hlim_lin : Tendsto (fun ξ : ℝ => C_lin * ξ ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul C_lin
  have hlim_log : Tendsto (fun ξ : ℝ => C_log * (Real.log ξ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    have h := ((_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp Real.tendsto_log_atTop).const_mul C_log
    simpa using h
  have hlim_pen : Tendsto (fun ξ : ℝ => C_pen * ((Real.log ξ) ^ (2 : ℝ) * ξ ^ (-(ε / 3 : ℝ)))) atTop (𝓝 0) := by
    have h := (tendsto_log_rpow_mul_rpow_neg (p := ε / 3) (q := 2) (by positivity) (by norm_num)).const_mul C_pen
    simpa using h
  have hsum_lim : Tendsto (fun ξ : ℝ =>
      C_low * ξ ^ (-(4 / 3 : ℝ)) * (Real.log ξ) ^ (-(2 / 3 : ℝ)) +
      C_lin * ξ ^ (-(1 / 3 : ℝ)) +
      C_log * (Real.log ξ) ^ (-(2 / 3 : ℝ)) +
      C_pen * ((Real.log ξ) ^ (2 : ℝ) * ξ ^ (-(ε / 3 : ℝ)))) atTop (𝓝 0) := by
    simpa using ((hlim_low.add hlim_lin).add hlim_log).add hlim_pen
  have hev_err := hsum_lim.eventually (eventually_le_nhds hε0)
  have hev_ξ : ∀ᶠ ξ : ℝ in atTop,
      100 ≤ ξ ∧ 34 * Real.log ξ ≤ ξ ^ 2 ∧ Real.log (34 * ξ * Real.log ξ) ≤ 2 * Real.log ξ := by
    have hA : ∀ᶠ ξ : ℝ in atTop, (100 : ℝ) ≤ ξ := eventually_ge_atTop 100
    have hB : ∀ᶠ ξ : ℝ in atTop, (34 : ℝ) * (Real.log ξ * ξ ^ (-(2 : ℝ))) ≤ 1 := by
      have hl : Tendsto (fun ξ : ℝ => (34 : ℝ) * ((Real.log ξ) ^ (1 : ℝ) * ξ ^ (-(2 : ℝ)))) atTop (𝓝 0) := by
        simpa using (tendsto_log_rpow_mul_rpow_neg (p := 2) (q := 1) (by norm_num) (by norm_num)).const_mul 34
      have h := hl.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [h] with ξ hξ'
      simpa using hξ'
    have hC : ∀ᶠ ξ : ℝ in atTop, 34 * Real.log ξ ≤ ξ := by
      have hl : Tendsto (fun ξ : ℝ => (34 : ℝ) * ((Real.log ξ) ^ (1 : ℝ) * ξ ^ (-(1 : ℝ)))) atTop (𝓝 0) := by
        simpa using (tendsto_log_rpow_mul_rpow_neg (p := 1) (q := 1) (by norm_num) (by norm_num)).const_mul 34
      filter_upwards [hl.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)), eventually_gt_atTop (0 : ℝ)]
        with ξ hξ' hξ0
      rw [Real.rpow_one, Real.rpow_neg_one] at hξ'
      have hmul := mul_le_mul_of_nonneg_right hξ' hξ0.le
      have hlhs : 34 * (Real.log ξ * ξ⁻¹) * ξ = 34 * Real.log ξ := by field_simp [hξ0.ne']
      linarith
    filter_upwards [hA, hB, hC] with ξ h100 hB' hC'
    have hξ0 : 0 < ξ := by linarith
    have hlogξ0 : 0 < Real.log ξ := Real.log_pos (by linarith)
    refine ⟨h100, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right hB' (sq_nonneg ξ)
      have hξ2 : ξ ^ (-(2 : ℝ)) * ξ ^ 2 = 1 := by
        rw [← Real.rpow_natCast ξ 2, ← Real.rpow_add hξ0]; norm_num
      have hlhs : 34 * (Real.log ξ * ξ ^ (-(2 : ℝ))) * ξ ^ 2 = 34 * Real.log ξ := by
        calc 34 * (Real.log ξ * ξ ^ (-(2 : ℝ))) * ξ ^ 2
            = 34 * Real.log ξ * (ξ ^ (-(2 : ℝ)) * ξ ^ 2) := by ring
          _ = 34 * Real.log ξ := by rw [hξ2, mul_one]
      linarith
    · have hle : 34 * ξ * Real.log ξ ≤ ξ ^ 2 := by nlinarith
      have hlog := Real.log_le_log (by positivity : 0 < 34 * ξ * Real.log ξ) hle
      rw [Real.log_pow] at hlog
      simpa using hlog
  filter_upwards [hev_err, hev_ξ] with ξ herr_le ⟨hξ100, h34_sq, hlog34⟩
  have hξ0 : 0 < ξ := by linarith
  have hlogξ_ge1 : 1 ≤ Real.log ξ := by
    have : Real.exp 1 ≤ ξ := by linarith [exp_one_le_three]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) this
  have hlogξ0 : 0 < Real.log ξ := by linarith
  set Lhi : ℕ := Nat.ceil (32 * ξ * Real.log ξ)
  -- Rewrite PsiGen ξ = (15 / (π^4 * ξ^4)) * ∑' n, (2(n+1)+1) * channelOpt (n+1) ξ (π/(n+1))
  have hsum_single : Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ))) := by
    have h := (summable_psiGen_terms hξ0).mul_left (1 / 2 : ℝ)
    refine h.congr fun n => ?_
    simp only [budgetGen]; ring
  have hPsi_eq : PsiGen ξ = (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) * channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ)) := by
    unfold PsiGen budgetGen
    have hcongr : (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ)) +
         channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ)))) =
        2 * ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ)) := by
      rw [← tsum_mul_left]
      congr 1; ext n; ring
    rw [hcongr]; ring
  -- Split ∑' n into n+1 < L0, L0 ≤ n+1 ≤ Lhi, and Lhi < n+1
  set f : ℕ → ℝ := fun n =>
    (2 * ((n + 1 : ℕ) : ℝ) + 1) * channelOpt (n + 1) ξ (Real.pi / ((n + 1 : ℕ) : ℝ))
  have hsplit_sum : (∑' n : ℕ, f n) =
      (∑ n ∈ Finset.range Lhi, f n) + (∑' n : ℕ, if Lhi < n + 1 then f n else 0) := by
    have h1 := hsum_single.sum_add_tsum_nat_add Lhi
    rw [← h1]
    congr 1
    -- Identify ∑' k, f (k + Lhi) with ∑' n, if Lhi < n + 1 then f n else 0
    have hshift : (∑' n : ℕ, if Lhi < n + 1 then f n else 0) =
        (∑ n ∈ Finset.range Lhi, if Lhi < n + 1 then f n else 0) +
          ∑' k : ℕ, if Lhi < (k + Lhi) + 1 then f (k + Lhi) else 0 := by
      have hs : Summable (fun n : ℕ => if Lhi < n + 1 then f n else 0) :=
        Summable.of_nonneg_of_le (fun n => by
          split_ifs
          · exact mul_nonneg (by positivity) (channelOpt_nonneg (n + 1) hξ0 (by positivity))
          · exact le_rfl) (fun n => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (by positivity) (channelOpt_nonneg (n + 1) hξ0 (by positivity))) hsum_single
      exact (hs.sum_add_tsum_nat_add Lhi).symm
    rw [hshift]
    have hzero : (∑ n ∈ Finset.range Lhi, if Lhi < n + 1 then f n else 0) = 0 := by
      apply Finset.sum_eq_zero; intro n hn
      have : ¬ (Lhi < n + 1) := by have := Finset.mem_range.mp hn; omega
      simp [this]
    rw [hzero, zero_add]
    congr 1; ext k
    have : Lhi < k + Lhi + 1 := by omega
    simp [this]
  -- Further split Finset.range Lhi (ℓ = n + 1 ∈ Icc 1 Lhi) into ℓ < L0 and L0 ≤ ℓ ≤ Lhi
  have hfin_eq : (∑ n ∈ Finset.range Lhi, f n) =
      ∑ ℓ ∈ Finset.Icc 1 Lhi, (2 * (ℓ : ℝ) + 1) * channelOpt ℓ ξ (Real.pi / (ℓ : ℝ)) := by
    refine Finset.sum_bij (fun n _ => n + 1) (fun n hn => ?_) (fun _ _ _ _ h => by omega)
      (fun ℓ hℓ => ⟨ℓ - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hℓ; omega),
        by have := Finset.mem_Icc.mp hℓ; omega⟩) (fun _ _ => rfl)
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos n, Finset.mem_range.mp hn⟩
  have hfin_split : (∑ ℓ ∈ Finset.Icc 1 Lhi, (2 * (ℓ : ℝ) + 1) * channelOpt ℓ ξ (Real.pi / (ℓ : ℝ))) ≤
      (∑ ℓ ∈ Finset.Icc 1 (L0 - 1), (2 * (ℓ : ℝ) + 1) * channelOpt ℓ ξ (Real.pi / (ℓ : ℝ))) +
      (∑ ℓ ∈ Finset.Icc L0 Lhi, (2 * (ℓ : ℝ) + 1) * channelOpt ℓ ξ (Real.pi / (ℓ : ℝ))) := by
    rw [← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) (fun ℓ _ _ => ?_)
      · rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
        have h := Finset.mem_Icc.mp hℓ
        by_cases hlt : ℓ < L0
        · left; omega
        · right; omega
      · exact mul_nonneg (by positivity) (channelOpt_nonneg ℓ hξ0 (by positivity))
    · rw [Finset.disjoint_left]
      intro ℓ h1 h2
      have := Finset.mem_Icc.mp h1
      have := Finset.mem_Icc.mp h2
      omega
  -- Bound 1: Low modes ℓ < L0
  have hlow_bound : (∑ ℓ ∈ Finset.Icc 1 (L0 - 1), (2 * (ℓ : ℝ) + 1) * channelOpt ℓ ξ (Real.pi / (ℓ : ℝ))) ≤
      (L0 : ℝ) ^ 2 * 4 * ξ ^ 2 := by
    have h1 : ∀ ℓ ∈ Finset.Icc 1 (L0 - 1),
        (2 * (ℓ : ℝ) + 1) * channelOpt ℓ ξ (Real.pi / (ℓ : ℝ)) ≤ (2 * (ℓ : ℝ) + 1) * (4 * ξ ^ 2) := by
      intro ℓ _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (channelOpt_le_integral_planckWeight ℓ hξ0 (by positivity))
        (integral_planckWeight_le ξ hξ0)
    calc (∑ ℓ ∈ Finset.Icc 1 (L0 - 1), (2 * (ℓ : ℝ) + 1) * channelOpt ℓ ξ (Real.pi / (ℓ : ℝ)))
        ≤ ∑ ℓ ∈ Finset.Icc 1 (L0 - 1), (2 * (ℓ : ℝ) + 1) * (4 * ξ ^ 2) := Finset.sum_le_sum h1
      _ = (∑ ℓ ∈ Finset.Icc 1 (L0 - 1), (2 * (ℓ : ℝ) + 1)) * (4 * ξ ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (((L0 - 1 : ℕ) : ℝ) + 1) ^ 2 * (4 * ξ ^ 2) :=
          mul_le_mul_of_nonneg_right (sum_two_mul_add_one_le 1 (L0 - 1)) (by positivity)
      _ = (L0 : ℝ) ^ 2 * 4 * ξ ^ 2 := by
          have hL0_pos : 1 ≤ L0 := le_trans (by omega : 1 ≤ 4) (le_trans hL_inv (le_max_right _ _))
          have hcast : ((L0 - 1 : ℕ) : ℝ) + 1 = (L0 : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hL0_pos
          rw [hcast]; ring
  -- Bound 2: High tail Lhi < n + 1
  have hhigh_bound : (∑' n : ℕ, if Lhi < n + 1 then f n else 0) ≤ (16 * Real.pi + 24576) * ξ ^ 2 :=
    psiGen_high_tail_bound hξ100
  -- Bound 3: Bulk modes L0 ≤ ℓ ≤ Lhi
  have hbulk_each : ∀ ℓ ∈ Finset.Icc L0 Lhi,
      channelOpt ℓ ξ (Real.pi / (ℓ : ℝ)) ≤
        2 * (Real.pi / (ℓ : ℝ)) * (ξ * (C_olv * ((ℓ : ℝ) + 1 / 2) ^ ((4 - ε) / 3 : ℝ) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ))) +
        ∫ x in Ioi (airyXPlus ε ℓ), planckWeight ξ x := by
    intro ℓ hℓmem
    have hℓ_ge : L0 ≤ ℓ := (Finset.mem_Icc.mp hℓmem).1
    have hℓ_le : ℓ ≤ Lhi := (Finset.mem_Icc.mp hℓmem).2
    have hℓ_pos : 1 ≤ ℓ := le_trans hL_olv (le_trans (le_max_left _ _) hℓ_ge)
    obtain ⟨htP1, hx0_ge, _hx0_lt, hinv_x0, hlog_slope⟩ := holv ℓ (le_trans (le_max_left _ _) hℓ_ge)
    set ν : ℝ := (ℓ : ℝ) + 1 / 2 with hν_def
    have hν_pos : 0 < ν := by positivity
    have hx0_pos : 0 < airyXPlus ε ℓ := by linarith
    -- Check ν ≤ 34 * ξ * log ξ ≤ ξ^3, so ξ⁻¹ ≤ ν^(-1/3) * tP^(1/2)
    have hν_le_34 : ν ≤ 34 * ξ * Real.log ξ := by
      have hLhi_lt : (Lhi : ℝ) < 32 * ξ * Real.log ξ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hℓ_cast : (ℓ : ℝ) ≤ (Lhi : ℝ) := Nat.cast_le.mpr hℓ_le
      nlinarith
    have hν_le_cube : ν ≤ ξ ^ 3 := by nlinarith
    have hslope_ge : ξ⁻¹ ≤ ν ^ (-(1 / 3 : ℝ)) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ) := by
      have h1 : ξ⁻¹ ≤ ν ^ (-(1 / 3 : ℝ)) := by
        have hr := Real.rpow_le_rpow hν_pos.le hν_le_cube (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rw [← Real.rpow_natCast ξ 3, ← Real.rpow_mul hξ0.le] at hr
        norm_num at hr
        rw [Real.rpow_neg hν_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hν_pos _) hr
      have ht1 : 1 ≤ (airyTPlus ε ℓ) ^ (1 / 2 : ℝ) := Real.one_le_rpow htP1 (by norm_num)
      calc ξ⁻¹ = ξ⁻¹ * 1 := (mul_one _).symm
        _ ≤ ν ^ (-(1 / 3 : ℝ)) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ) :=
            mul_le_mul h1 ht1 zero_le_one (by positivity)
    -- Therefore w_ξ(x) / hankelSq ℓ x ≤ w_ξ(x0) / hankelSq ℓ x0 on (0, x0]
    have hratio : ∀ x ∈ Ioc (0 : ℝ) (airyXPlus ε ℓ),
        planckWeight ξ x / hankelSq ℓ x ≤ planckWeight ξ (airyXPlus ε ℓ) / hankelSq ℓ (airyXPlus ε ℓ) := by
      intro x hxmem
      have hwx := planckWeight_pos hξ0 hxmem.1
      have hwx0 := planckWeight_pos hξ0 hx0_pos
      have hhx := (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 x hxmem.1
      have hhx0 := (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 (airyXPlus ε ℓ) hx0_pos
      have hwlog := planckWeight_log_diff_le hξ0 hxmem.1 hxmem.2
      have hhlog := hlog_slope x (airyXPlus ε ℓ) hxmem.1 hxmem.2 le_rfl
      have hsub_nonneg : 0 ≤ airyXPlus ε ℓ - x := sub_nonneg.mpr hxmem.2
      have hcmp : (airyXPlus ε ℓ - x) / ξ ≤
          ν ^ (-(1 / 3 : ℝ)) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ) * (airyXPlus ε ℓ - x) := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right hslope_ge hsub_nonneg
      have hlog_ineq : Real.log (planckWeight ξ x / hankelSq ℓ x) ≤
          Real.log (planckWeight ξ (airyXPlus ε ℓ) / hankelSq ℓ (airyXPlus ε ℓ)) := by
        rw [Real.log_div hwx.ne' hhx.ne', Real.log_div hwx0.ne' hhx0.ne']
        linarith
      exact (Real.log_le_log_iff (div_pos hwx hhx) (div_pos hwx0 hhx0)).mp hlog_ineq
    have hhx0 := (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 (airyXPlus ε ℓ) hx0_pos
    have hsp := channelOpt_le_split_of_ratio_le ℓ hℓ_pos hξ0 (B := Real.pi / (ℓ : ℝ)) (by positivity) hx0_pos
      (div_nonneg (planckWeight_pos hξ0 hx0_pos).le hhx0.le) hratio
    have hboundM : planckWeight ξ (airyXPlus ε ℓ) / hankelSq ℓ (airyXPlus ε ℓ) ≤
        ξ * (C_olv * ν ^ ((4 - ε) / 3 : ℝ) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (planckWeight_le_xi hξ0 hx0_pos) hinv_x0 (inv_nonneg.mpr hhx0.le) hξ0.le
    calc channelOpt ℓ ξ (Real.pi / (ℓ : ℝ))
        ≤ 2 * (Real.pi / (ℓ : ℝ)) * (planckWeight ξ (airyXPlus ε ℓ) / hankelSq ℓ (airyXPlus ε ℓ)) +
            ∫ x in Ioi (airyXPlus ε ℓ), planckWeight ξ x := hsp
      _ ≤ 2 * (Real.pi / (ℓ : ℝ)) * (ξ * (C_olv * ν ^ ((4 - ε) / 3 : ℝ) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ))) +
            ∫ x in Ioi (airyXPlus ε ℓ), planckWeight ξ x := by
          linarith [mul_le_mul_of_nonneg_left hboundM (by positivity : 0 ≤ 2 * (Real.pi / (ℓ : ℝ)))]
  -- Split bulk sum into penalty sum + Airy main integral sum
  have hbulk_sum : (∑ ℓ ∈ Finset.Icc L0 Lhi, (2 * (ℓ : ℝ) + 1) * channelOpt ℓ ξ (Real.pi / (ℓ : ℝ))) ≤
      (∑ ℓ ∈ Finset.Icc L0 Lhi,
        (2 * (ℓ : ℝ) + 1) * (2 * (Real.pi / (ℓ : ℝ)) *
          (ξ * (C_olv * ((ℓ : ℝ) + 1 / 2) ^ ((4 - ε) / 3 : ℝ) * (airyTPlus ε ℓ) ^ (1 / 2 : ℝ))))) +
      (∑ ℓ ∈ Finset.Icc L0 Lhi, (2 * (ℓ : ℝ) + 1) * ∫ x in Ioi (airyXPlus ε ℓ), planckWeight ξ x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun ℓ hℓmem => ?_)
    have h := mul_le_mul_of_nonneg_left (hbulk_each ℓ hℓmem) (by positivity : 0 ≤ 2 * (ℓ : ℝ) + 1)
    linarith
  have hL01 : 1 ≤ L0 := le_trans (by omega : 1 ≤ 4) (le_trans hL_inv (le_max_right _ _))
  have hLhi_le33 : (Lhi : ℝ) ≤ 33 * ξ * Real.log ξ := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * ξ * Real.log ξ by positivity)
    nlinarith
  have hpen_bound := psiGen_penalty_sum_bound hε0 hε1 hC_olv hL01 hξ100 hLhi_le33 hlog34
  have hmain_bound := psiGen_main_airy_sum_bound (L0 := L0) (Lhi := Lhi) hε0 hε1 hC_err hξ100
    (fun ℓ hℓ => by
      obtain ⟨_, hx0_ge, _, _, _⟩ := holv ℓ (le_trans (le_max_left _ _) hℓ)
      linarith [show (0 : ℝ) < (ℓ : ℝ) + 1 / 2 by positivity])
    (fun ℓ x hℓ hx => hinv ℓ x (le_trans (le_max_right _ _) hℓ) hx)
  -- Assemble PsiGen ξ - 1 and divide by ξ^(-2/3) * (log ξ)^(2/3)
  have hden_pos : 0 < ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hpref_pos : 0 < 15 / (Real.pi ^ 4 * ξ ^ 4) := by positivity
  have htotal : (∑' n : ℕ, f n) ≤
      ((L0 : ℝ) ^ 2 * 4 + (16 * Real.pi + 24576)) * ξ ^ 2 +
      (6 * Real.pi) * C_olv * (34 : ℝ) ^ ((7 - ε) / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
        ξ ^ ((10 - ε) / 3 : ℝ) * (Real.log ξ) ^ ((8 - ε) / 3 : ℝ) +
      (Real.pi ^ 4 / 15) * ξ ^ 4 +
      α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) *
        ξ ^ (10 / 3 : ℝ) * (Real.log ξ) ^ (2 / 3 : ℝ) +
      α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.pi ^ 4 / 15) * ξ ^ (10 / 3 : ℝ) +
      C_err * (4 + Real.pi ^ 4 / 15) * ξ ^ 3 := by
    rw [hsplit_sum, hfin_eq]
    linarith
  have hPsi_le := mul_le_mul_of_nonneg_left htotal hpref_pos.le
  rw [← hPsi_eq] at hPsi_le
  -- Simplify each term multiplied by 15 / (π^4 * ξ^4)
  have hpi4 : Real.pi ^ 4 ≠ 0 := by positivity
  have hξ4 : ξ ^ 4 ≠ 0 := by positivity
  have hterm_one : (15 / (Real.pi ^ 4 * ξ ^ 4)) * ((Real.pi ^ 4 / 15) * ξ ^ 4) = 1 := by
    field_simp [hpi4, hξ4]
  have hterm_airy : (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) *
        ξ ^ (10 / 3 : ℝ) * (Real.log ξ) ^ (2 / 3 : ℝ)) =
      α * CAiry * (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
    unfold CAiry
    have hξr : ξ ^ (10 / 3 : ℝ) / ξ ^ 4 = ξ ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast ξ 4, ← Real.rpow_neg hξ0.le, ← Real.rpow_add hξ0]
      norm_num
    calc (15 / (Real.pi ^ 4 * ξ ^ 4)) *
          (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) *
            ξ ^ (10 / 3 : ℝ) * (Real.log ξ) ^ (2 / 3 : ℝ))
        = α * ((15 / Real.pi ^ 4) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ)) *
            ((ξ ^ (10 / 3 : ℝ) / ξ ^ 4) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by ring
      _ = α * ((15 / Real.pi ^ 4) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ)) *
            (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by rw [hξr]
  have hterm_low : (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      (((L0 : ℝ) ^ 2 * 4 + (16 * Real.pi + 24576)) * ξ ^ 2) =
      (C_low * ξ ^ (-(4 / 3 : ℝ)) * (Real.log ξ) ^ (-(2 / 3 : ℝ))) *
        (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
    have hξr : ξ ^ (-(4 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) = (ξ ^ 2)⁻¹ := by
      rw [← Real.rpow_add hξ0, show -(4 / 3 : ℝ) + -(2 / 3 : ℝ) = -(2 : ℝ) by norm_num,
          Real.rpow_neg hξ0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hlr : (Real.log ξ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hlogξ0, neg_add_cancel, Real.rpow_zero]
    simp only [C_low]
    calc (15 / (Real.pi ^ 4 * ξ ^ 4)) * (((L0 : ℝ) ^ 2 * 4 + (16 * Real.pi + 24576)) * ξ ^ 2)
        = (15 / Real.pi ^ 4) * ((L0 : ℝ) ^ 2 * 4 + (16 * Real.pi + 24576)) * (ξ ^ 2)⁻¹ := by
          field_simp [hpi4, hξ4]
      _ = (15 / Real.pi ^ 4) * ((L0 : ℝ) ^ 2 * 4 + (16 * Real.pi + 24576)) *
            (ξ ^ (-(4 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ))) *
            ((Real.log ξ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by rw [hξr, hlr, mul_one]
      _ = _ := by ring
  have hterm_lin : (15 / (Real.pi ^ 4 * ξ ^ 4)) * (C_err * (4 + Real.pi ^ 4 / 15) * ξ ^ 3) ≤
      (C_lin * ξ ^ (-(1 / 3 : ℝ))) * (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
    have hξr : ξ ^ (-(1 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) = ξ⁻¹ := by
      rw [← Real.rpow_add hξ0, show -(1 / 3 : ℝ) + -(2 / 3 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hlog1 : 1 ≤ (Real.log ξ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hlogξ_ge1 (by norm_num)
    simp only [C_lin]
    calc (15 / (Real.pi ^ 4 * ξ ^ 4)) * (C_err * (4 + Real.pi ^ 4 / 15) * ξ ^ 3)
        = (15 / Real.pi ^ 4 * C_err * (4 + Real.pi ^ 4 / 15) * ξ⁻¹) * 1 := by
          field_simp [hpi4, hξ4]
      _ ≤ (15 / Real.pi ^ 4 * C_err * (4 + Real.pi ^ 4 / 15) * ξ⁻¹) * (Real.log ξ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ = (15 / Real.pi ^ 4 * C_err * (4 + Real.pi ^ 4 / 15) * (ξ ^ (-(1 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)))) *
            (Real.log ξ) ^ (2 / 3 : ℝ) := by rw [hξr]
      _ = _ := by ring
  have hterm_log : (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.pi ^ 4 / 15) * ξ ^ (10 / 3 : ℝ)) =
      (C_log * (Real.log ξ) ^ (-(2 / 3 : ℝ))) * (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
    have hξr : ξ ^ (10 / 3 : ℝ) / ξ ^ 4 = ξ ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast ξ 4, ← Real.rpow_neg hξ0.le, ← Real.rpow_add hξ0]; norm_num
    have hlr : (Real.log ξ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hlogξ0, neg_add_cancel, Real.rpow_zero]
    simp only [C_log]
    calc (15 / (Real.pi ^ 4 * ξ ^ 4)) * (α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.pi ^ 4 / 15) * ξ ^ (10 / 3 : ℝ))
        = α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (ξ ^ (10 / 3 : ℝ) / ξ ^ 4) * 1 := by field_simp [hpi4, hξ4]
      _ = α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) *
            ((Real.log ξ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by rw [hξr, hlr]
      _ = _ := by ring
  have hterm_pen : (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      ((6 * Real.pi) * C_olv * (34 : ℝ) ^ ((7 - ε) / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
        ξ ^ ((10 - ε) / 3 : ℝ) * (Real.log ξ) ^ ((8 - ε) / 3 : ℝ)) ≤
      (C_pen * ((Real.log ξ) ^ (2 : ℝ) * ξ ^ (-(ε / 3 : ℝ)))) *
        (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
    have hξr : ξ ^ ((10 - ε) / 3 : ℝ) / ξ ^ 4 = ξ ^ (-(ε / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast ξ 4, ← Real.rpow_neg hξ0.le,
          ← Real.rpow_add hξ0, ← Real.rpow_add hξ0]; congr 1; ring
    have hlog_le : (Real.log ξ) ^ ((8 - ε) / 3 : ℝ) ≤ (Real.log ξ) ^ (2 : ℝ) * (Real.log ξ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hlogξ0]
      exact Real.rpow_le_rpow_of_exponent_le hlogξ_ge1 (by linarith)
    simp only [C_pen]
    calc (15 / (Real.pi ^ 4 * ξ ^ 4)) *
          (6 * Real.pi * C_olv * (34 : ℝ) ^ ((7 - ε) / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
            ξ ^ ((10 - ε) / 3 : ℝ) * (Real.log ξ) ^ ((8 - ε) / 3 : ℝ))
        = (15 / Real.pi ^ 4 * (6 * Real.pi) * C_olv * (34 : ℝ) ^ ((7 - ε) / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) *
            (ξ ^ ((10 - ε) / 3 : ℝ) / ξ ^ 4) * (Real.log ξ) ^ ((8 - ε) / 3 : ℝ) := by ring
      _ ≤ (15 / Real.pi ^ 4 * (6 * Real.pi) * C_olv * (34 : ℝ) ^ ((7 - ε) / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) *
            (ξ ^ (-(ε / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ))) *
            ((Real.log ξ) ^ (2 : ℝ) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
          rw [hξr]
          exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = _ := by ring
  have herr_mul := mul_le_mul_of_nonneg_right herr_le hden_pos.le
  linarith

/-! ### Section 5: Exact Lower Bound on `PsiNonMag` -/

/-- Exact Watson integral bound above the turning point: for every `ℓ ≥ 1` and `x_hi > ν = ℓ + 1/2`,
`∫_ν^{x_hi} |h_ℓ^{(1)}(x)|^2 dx ≤ π / (2ν) - 1 / x_hi`. -/
private lemma integral_hankelSq_watson_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {x_hi : ℝ}
    (hx_hi : (ℓ : ℝ) + 1 / 2 < x_hi) :
    (∫ x in ((ℓ : ℝ) + 1 / 2)..x_hi, hankelSq ℓ x) ≤
      Real.pi / (2 * ((ℓ : ℝ) + 1 / 2)) - 1 / x_hi := by
  set ν : ℝ := (ℓ : ℝ) + 1 / 2
  have hν_pos : 0 < ν := by positivity
  have hx_hi_pos : 0 < x_hi := lt_trans hν_pos hx_hi
  let G : ℝ → ℝ := fun x => ν⁻¹ * Real.arccos (ν / x)
  -- Step 1: For any δ ∈ (0, x_hi - ν), ∫_{ν+δ}^{x_hi} hankelSq ℓ x ≤ G x_hi
  have hsub_bound : ∀ δ : ℝ, 0 < δ → δ < x_hi - ν →
      (∫ x in (ν + δ)..x_hi, hankelSq ℓ x) ≤ G x_hi := by
    intro δ hδ0 hδ1
    set a : ℝ := ν + δ
    have ha_gt : ν < a := by simp only [a]; linarith
    have ha_lt : a < x_hi := by simp only [a]; linarith
    have ha_pos : 0 < a := lt_trans hν_pos ha_gt
    have hcont_h : ContinuousOn (hankelSq ℓ) (Icc a x_hi) :=
      (hankelSq_continuousOn ℓ).mono (fun x hx => lt_of_lt_of_le ha_pos hx.1)
    let g : ℝ → ℝ := fun x => (x * Real.sqrt (x ^ 2 - ν ^ 2))⁻¹
    have hcont_g : ContinuousOn g (Icc a x_hi) := by
      refine ContinuousOn.inv₀ ?_ (fun x hx => ?_)
      · exact continuousOn_id.mul
          (Real.continuous_sqrt.comp_continuousOn
            ((continuousOn_id.pow 2).sub continuousOn_const))
      · have hx_gt : ν < x := lt_of_lt_of_le ha_gt hx.1
        have hx0 : 0 < x := lt_trans hν_pos hx_gt
        have hsq : 0 < x ^ 2 - ν ^ 2 := by nlinarith
        exact mul_ne_zero hx0.ne' (Real.sqrt_pos.mpr hsq).ne'
    have hmono := intervalIntegral.integral_mono_on ha_lt.le
      (hcont_h.intervalIntegrable_of_Icc (μ := volume) ha_lt.le)
      (hcont_g.intervalIntegrable_of_Icc (μ := volume) ha_lt.le)
      (fun x hx => (watson_hankelSq ℓ hℓ x (lt_of_lt_of_le ha_gt hx.1)).le)
    have hftc : (∫ x in a..x_hi, g x) = G x_hi - G a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun x hx => ?_)
        (hcont_g.intervalIntegrable_of_Icc ha_lt.le)
      rw [Set.uIcc_of_le ha_lt.le] at hx
      have hx_gt : ν < x := lt_of_lt_of_le ha_gt hx.1
      have hx0 : 0 < x := lt_trans hν_pos hx_gt
      have hdiv_pos : 0 < ν / x := div_pos hν_pos hx0
      have hdiv_lt : ν / x < 1 := (div_lt_one hx0).mpr hx_gt
      have hd_div : HasDerivAt (fun t : ℝ => ν / t) (-ν / x ^ 2) x := by
        have h := (hasDerivAt_const x ν).fun_div (hasDerivAt_id' x) hx0.ne'
        convert h using 1; ring
      have hd_acos : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (ν / x) ^ 2))) (ν / x) :=
        Real.hasDerivAt_arccos (by linarith) hdiv_lt.ne
      have hd_comp : HasDerivAt (fun t : ℝ => Real.arccos (ν / t))
          (-(1 / Real.sqrt (1 - (ν / x) ^ 2)) * (-ν / x ^ 2)) x :=
        hd_acos.comp x hd_div
      have hdG := hd_comp.const_mul ν⁻¹
      convert hdG using 1
      have hsub_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
      have hsq_eq : Real.sqrt (1 - (ν / x) ^ 2) = Real.sqrt (x ^ 2 - ν ^ 2) / x := by
        have h1 : 1 - (ν / x) ^ 2 = (x ^ 2 - ν ^ 2) / x ^ 2 := by
          rw [div_pow]; field_simp [hx0.ne']
        rw [h1, Real.sqrt_div hsub_pos.le, Real.sqrt_sq hx0.le]
      rw [hsq_eq, one_div, inv_div]
      have hsq_ne : Real.sqrt (x ^ 2 - ν ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
      simp only [g]
      field_simp [hν_pos.ne', hx0.ne', hsq_ne]
    have hGa_nn : 0 ≤ G a := mul_nonneg (inv_nonneg.mpr hν_pos.le) (Real.arccos_nonneg _)
    linarith
  -- Step 2: Remove the δ-cutoff using continuity / monotonicity on [ν, ν + δ]
  have hle_G : (∫ x in ν..x_hi, hankelSq ℓ x) ≤ G x_hi := by
    refine le_of_forall_pos_le_add (fun η hη => ?_)
    have hM_pos : 0 < hankelSq ℓ ν + 1 :=
      add_pos_of_nonneg_of_pos ((lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 ν hν_pos).le one_pos
    set δ : ℝ := min ((x_hi - ν) / 2) (η / (hankelSq ℓ ν + 1))
    have hδ0 : 0 < δ := lt_min (by linarith) (div_pos hη hM_pos)
    have hδ1 : δ < x_hi - ν := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hcont_full : ContinuousOn (hankelSq ℓ) (Icc ν x_hi) :=
      (hankelSq_continuousOn ℓ).mono (fun x hx => lt_of_lt_of_le hν_pos hx.1)
    have hint1 : IntervalIntegrable (hankelSq ℓ) volume ν (ν + δ) :=
      (hcont_full.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hint2 : IntervalIntegrable (hankelSq ℓ) volume (ν + δ) x_hi :=
      (hcont_full.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpart1 : (∫ x in ν..(ν + δ), hankelSq ℓ x) ≤ δ * hankelSq ℓ ν := by
      have h := intervalIntegral.integral_mono_on (by linarith : ν ≤ ν + δ) hint1
        intervalIntegrable_const (fun x hx => by
          rcases eq_or_lt_of_le hx.1 with rfl | hlt
          · exact le_rfl
          · exact ((lemma_1_hankel_properties_proof ℓ hℓ).2.2.2.1 hν_pos (lt_trans hν_pos hlt) hlt).le)
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h
      exact h
    have hpart2 : (∫ x in (ν + δ)..x_hi, hankelSq ℓ x) ≤ G x_hi := hsub_bound δ hδ0 hδ1
    have hδM : δ * hankelSq ℓ ν ≤ η := by
      have hle : δ ≤ η / (hankelSq ℓ ν + 1) := min_le_right _ _
      have hh0 : 0 ≤ hankelSq ℓ ν := ((lemma_1_hankel_properties_proof ℓ hℓ).2.2.1 ν hν_pos).le
      calc δ * hankelSq ℓ ν ≤ (η / (hankelSq ℓ ν + 1)) * (hankelSq ℓ ν + 1) :=
            mul_le_mul hle (by linarith) hh0 (div_nonneg hη.le hM_pos.le)
        _ = η := div_mul_cancel₀ η hM_pos.ne'
    linarith
  -- Step 3: Bound G x_hi = ν⁻¹ * arccos(ν / x_hi) ≤ π / (2ν) - 1 / x_hi
  refine le_trans hle_G ?_
  set y : ℝ := ν / x_hi
  have hy0 : 0 ≤ y := div_nonneg hν_pos.le hx_hi_pos.le
  have hy1 : y ≤ 1 := (div_le_one hx_hi_pos).mpr hx_hi.le
  have hy_le_asin : y ≤ Real.arcsin y := by
    have hsin_le := Real.sin_le (Real.arcsin_nonneg.mpr hy0)
    rwa [Real.sin_arcsin (by linarith) hy1] at hsin_le
  have hacos_le : Real.arccos y ≤ Real.pi / 2 - y := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hacos_le (inv_nonneg.mpr hν_pos.le)
  refine le_trans hmul (le_of_eq ?_)
  simp only [y]
  field_simp [hν_pos.ne', hx_hi_pos.ne']

/-- Feasibility and lower bound on `channelOpt` via an indicator test spectrum on `(a, b]`. -/
private lemma channelOpt_ge_intervalIntegral (ℓ : ℕ) (_hℓ : 1 ≤ ℓ) {ξ B a b : ℝ}
    (hξ : 0 < ξ) (ha : 0 < a) (hab : a ≤ b)
    (hbudget : (∫ x in a..b, hankelSq ℓ x) ≤ B) :
    (∫ x in a..b, planckWeight ξ x) ≤ channelOpt ℓ ξ B := by
  let e : ℝ → ℝ := (Ioc a b).indicator (fun _ => (1 : ℝ))
  have he_meas : Measurable e := measurable_const.indicator measurableSet_Ioc
  have he_range : ∀ x : ℝ, 0 ≤ e x ∧ e x ≤ 1 := by
    intro x; simp only [e, Set.indicator]; split_ifs <;> norm_num
  have hsqrt_eq : ∀ x : ℝ, 1 - Real.sqrt (1 - e x) = e x := by
    intro x; simp only [e, Set.indicator]; split_ifs <;> norm_num
  have hinter : Ioi (0 : ℝ) ∩ Ioc a b = Ioc a b := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun h => h.2, fun h => ⟨lt_trans ha h.1, h⟩⟩
  have hh_int_Ioc : IntegrableOn (hankelSq ℓ) (Ioc a b) :=
    ((hankelSq_continuousOn ℓ).mono (fun x (hx : x ∈ Icc a b) => lt_of_lt_of_le ha hx.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmeas_Ioc : MeasurableSet (Ioc a b) := measurableSet_Ioc
  have hh_int_Ioi : IntegrableOn (fun x => hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) (Ioi (0 : ℝ)) := by
    have hfun : (fun x => hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) = (Ioc a b).indicator (hankelSq ℓ) := by
      ext x; rw [hsqrt_eq]; simp only [e, Set.indicator]; split_ifs <;> ring
    rw [hfun, integrableOn_indicator_iff hmeas_Ioc.nullMeasurableSet, Set.inter_comm, hinter]
    exact hh_int_Ioc
  have hh_eq : (∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) =
      ∫ x in a..b, hankelSq ℓ x := by
    have hfun : (fun x => hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) = (Ioc a b).indicator (hankelSq ℓ) := by
      ext x; rw [hsqrt_eq]; simp only [e, Set.indicator]; split_ifs <;> ring
    rw [hfun, setIntegral_indicator hmeas_Ioc, hinter, intervalIntegral.integral_of_le hab]
  have hw_int_Ioc : IntegrableOn (planckWeight ξ) (Ioc a b) :=
    (planckWeight_integrableOn hξ).mono_set (fun x hx => lt_trans ha hx.1)
  have hw_int_Ioi : IntegrableOn (fun x => planckWeight ξ x * e x) (Ioi (0 : ℝ)) := by
    have hfun : (fun x => planckWeight ξ x * e x) = (Ioc a b).indicator (planckWeight ξ) := by
      ext x; simp only [e, Set.indicator]; split_ifs <;> ring
    rw [hfun, integrableOn_indicator_iff hmeas_Ioc.nullMeasurableSet, Set.inter_comm, hinter]
    exact hw_int_Ioc
  have hw_eq : (∫ x in Ioi (0 : ℝ), planckWeight ξ x * e x) = ∫ x in a..b, planckWeight ξ x := by
    have hfun : (fun x => planckWeight ξ x * e x) = (Ioc a b).indicator (planckWeight ξ) := by
      ext x; simp only [e, Set.indicator]; split_ifs <;> ring
    rw [hfun, setIntegral_indicator hmeas_Ioc, hinter, intervalIntegral.integral_of_le hab]
  have hfeas : IsFeasibleSpectrum ℓ B e :=
    ⟨he_meas, Eventually.of_forall he_range, hh_int_Ioi, by rwa [hh_eq]⟩
  unfold channelOpt channelOptWeight
  refine le_csSup (channelOpt_set_bddAbove ℓ hξ) ?_
  exact ⟨e, hfeas, hw_int_Ioi, hw_eq.symm⟩

/-- Exponential tail bound on `∫_{x_cut}^∞ x^2 w_ξ(x) dx ≤ 512 ξ^4 exp(-x_cut / (4ξ))`. -/
private lemma planckWeight_sq_tail_bound {ξ x_cut : ℝ} (hξ : 0 < ξ) (hx : 0 < x_cut) :
    (∫ x in Ioi x_cut, x ^ 2 * planckWeight ξ x) ≤ 512 * ξ ^ 4 * Real.exp (-x_cut / (4 * ξ)) := by
  have hsub : Ioi x_cut ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hx.le
  have hint : IntegrableOn (fun x : ℝ => x ^ 2 * planckWeight ξ x) (Ioi x_cut) :=
    (integrableOn_planckWeight_mul_sq ξ hξ).mono_set hsub
  have ha : -(1 / (4 * ξ)) < 0 := neg_lt_zero.mpr (by positivity)
  have hdom : IntegrableOn (fun x : ℝ => 128 * ξ ^ 3 * Real.exp (-(1 / (4 * ξ)) * x)) (Ioi x_cut) :=
    (integrableOn_exp_mul_Ioi ha x_cut).const_mul (128 * ξ ^ 3)
  have hle : (∫ x in Ioi x_cut, x ^ 2 * planckWeight ξ x) ≤
      ∫ x in Ioi x_cut, 128 * ξ ^ 3 * Real.exp (-(1 / (4 * ξ)) * x) := by
    refine setIntegral_mono_on hint hdom measurableSet_Ioi (fun x hxmem => ?_)
    have hx0 : 0 < x := lt_trans hx hxmem
    have hw := planckWeight_le_two_mul_exp hξ hx0
    have hsplit : Real.exp (-x / (2 * ξ)) = Real.exp (-x / (4 * ξ)) * Real.exp (-x / (4 * ξ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hu_bound : x ^ 2 * Real.exp (-x / (4 * ξ)) ≤ 64 * ξ ^ 2 := by
      set u : ℝ := x / (4 * ξ)
      have hu0 : 0 < u := by positivity
      have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      have hsq : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have hexp2 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp2] at hsq
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-u)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      have h4 : u ^ 2 * Real.exp (-u) ≤ 4 := by linarith [show (u / 2) ^ 2 * Real.exp (-u) = (u ^ 2 * Real.exp (-u)) / 4 by ring]
      have hneg : -x / (4 * ξ) = -u := by simp only [u]; ring
      rw [hneg]
      have h16 : (4 * ξ) ^ 2 * (u ^ 2 * Real.exp (-u)) = x ^ 2 * Real.exp (-u) := by
        simp only [u]; field_simp [hξ.ne']
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (4 * ξ) ^ 2)
      linarith
    have harg : -(1 / (4 * ξ)) * x = -x / (4 * ξ) := by ring
    rw [harg]
    calc x ^ 2 * planckWeight ξ x
        ≤ x ^ 2 * (2 * ξ * Real.exp (-x / (2 * ξ))) := mul_le_mul_of_nonneg_left hw (sq_nonneg x)
      _ = 2 * ξ * (x ^ 2 * Real.exp (-x / (4 * ξ))) * Real.exp (-x / (4 * ξ)) := by rw [hsplit]; ring
      _ ≤ 2 * ξ * (64 * ξ ^ 2) * Real.exp (-x / (4 * ξ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hu_bound (by positivity)
      _ = 128 * ξ ^ 3 * Real.exp (-x / (4 * ξ)) := by ring
  refine le_trans hle (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi ha x_cut]
  have harg : -(1 / (4 * ξ)) * x_cut = -x_cut / (4 * ξ) := by ring
  rw [harg]
  field_simp [hξ.ne']; ring

/-- Exact identity `∑_{ℓ ∈ Icc 1 K} (2ℓ + 1) = (K + 1)^2 - 1`. -/
private lemma sum_Icc_one_two_mul_add_one (K : ℕ) :
    (∑ ℓ ∈ Finset.Icc 1 K, (2 * (ℓ : ℝ) + 1)) = ((K : ℝ) + 1) ^ 2 - 1 := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    push_cast; ring

/-- Pointwise lower bound on the channel-counting sum `∑_{ℓ ∈ Icc 1 Lmax, a ℓ ≤ x} (2ℓ + 1)`. -/
private lemma airy_lower_count_pointwise {ε x_hi_cut : ℝ} {L1 Lmax : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hL1 : 1 ≤ L1) (h2x : 2 * x_hi_cut ≤ (Lmax : ℝ))
    (ha_lt : ∀ ℓ : ℕ, L1 ≤ ℓ → airyXMinus ε ℓ < (ℓ : ℝ) + 1 / 2) :
    let a : ℕ → ℝ := fun ℓ => if ℓ < L1 then (ℓ : ℝ) + 1 / 2 else airyXMinus ε ℓ
    let x_lo : ℝ := 2 * (L1 : ℝ) + 2
    (∀ x ∈ Ioc (0 : ℝ) x_hi_cut,
      x ^ 2 - 2 * x - 1 ≤ ∑ ℓ ∈ Finset.Icc 1 Lmax, if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0) ∧
    (∀ x ∈ Icc x_lo x_hi_cut,
      x ^ 2 - 2 * x - 1 +
        (1 - ε) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) ≤
      ∑ ℓ ∈ Finset.Icc 1 Lmax, if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0) := by
  intro a x_lo
  have h1e : 0 < 1 - ε := by linarith
  have ha_le_nu : ∀ ℓ : ℕ, a ℓ ≤ (ℓ : ℝ) + 1 / 2 := by
    intro ℓ; simp only [a]
    split_ifs with h
    · exact le_rfl
    · exact (ha_lt ℓ (not_lt.mp h)).le
  constructor
  · intro x hx
    by_cases hx32 : x < 3 / 2
    · have hneg : x ^ 2 - 2 * x - 1 ≤ 0 := by nlinarith [hx.1]
      have hnn : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 Lmax, if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0 :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
      linarith
    · push Not at hx32
      set K : ℕ := Nat.floor (x - 1 / 2)
      have hK_le_x : (K : ℝ) ≤ x - 1 / 2 := Nat.floor_le (by linarith)
      have hK_gt : x - 1 / 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hK_le_Lmax : K ≤ Lmax := by
        have : (K : ℝ) ≤ (Lmax : ℝ) := by linarith [hx.2]
        exact_mod_cast this
      have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 Lmax := Finset.Icc_subset_Icc_right hK_le_Lmax
      have hsum_ge : (∑ ℓ ∈ Finset.Icc 1 K, (2 * (ℓ : ℝ) + 1)) ≤
          ∑ ℓ ∈ Finset.Icc 1 Lmax, if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0 := by
        calc (∑ ℓ ∈ Finset.Icc 1 K, (2 * (ℓ : ℝ) + 1))
            = ∑ ℓ ∈ Finset.Icc 1 K, if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0 := by
              refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
              have hℓK : (ℓ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hℓ).2
              have hle : a ℓ ≤ x := le_trans (ha_le_nu ℓ) (by linarith)
              simp [hle]
          _ ≤ ∑ ℓ ∈ Finset.Icc 1 Lmax, if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> positivity)
      rw [sum_Icc_one_two_mul_add_one K] at hsum_ge
      have hsq : (x - 1 / 2) ^ 2 - 1 ≤ ((K : ℝ) + 1) ^ 2 - 1 := by nlinarith
      nlinarith
  · intro x hx
    have hx_ge4 : 4 ≤ x := by
      have hL1_ge : (1 : ℝ) ≤ (L1 : ℝ) := Nat.one_le_cast.mpr hL1
      linarith [hx.1]
    have hx0 : 0 < x := by linarith
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    set Δ : ℝ := (x / 2) ^ (1 / 3 : ℝ) * (((1 - ε) / 4) * Real.log x) ^ (2 / 3 : ℝ)
    have hΔ_nn : 0 ≤ Δ := by positivity
    -- Bound Δ ≤ x / 2
    have hΔ_le : Δ ≤ x / 2 := by
      have h1 : (x / 2) ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 : (((1 - ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) * x ^ (2 / 3 : ℝ) := by
        have harg : ((1 - ε) / 4) * Real.log x ≤ (1 / 4 : ℝ) * x := by
          have hlog : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
          have h14 : (1 - ε) / 4 ≤ 1 / 4 := by linarith
          calc ((1 - ε) / 4) * Real.log x ≤ (1 / 4 : ℝ) * Real.log x :=
                mul_le_mul_of_nonneg_right h14 hlogx_nn
            _ ≤ (1 / 4 : ℝ) * x := mul_le_mul_of_nonneg_left hlog (by norm_num)
        have hr := Real.rpow_le_rpow (by positivity) harg (show (0 : ℝ) ≤ 2 / 3 by norm_num)
        rw [Real.mul_rpow (by norm_num) hx0.le] at hr
        have h14pow : (1 / 4 : ℝ) ^ (2 / 3 : ℝ) ≤ 1 / 2 := by
          have h2le : (2 : ℝ) ≤ (4 : ℝ) ^ (2 / 3 : ℝ) := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [h4, ← Real.rpow_mul (by norm_num)]
            have : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            conv_lhs => rw [this]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [one_div, Real.inv_rpow (by norm_num), one_div]
          exact inv_anti₀ (by norm_num) h2le
        calc (((1 - ε) / 4) * Real.log x) ^ (2 / 3 : ℝ)
            ≤ (1 / 4 : ℝ) ^ (2 / 3 : ℝ) * x ^ (2 / 3 : ℝ) := hr
          _ ≤ (1 / 2 : ℝ) * x ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right h14pow (by positivity)
      calc Δ ≤ x ^ (1 / 3 : ℝ) * ((1 / 2 : ℝ) * x ^ (2 / 3 : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) * (x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ)) := by ring
        _ = x / 2 := by rw [← Real.rpow_add hx0]; norm_num; ring
    set K : ℕ := Nat.floor (x + Δ - 1 / 2)
    have hK_le : (K : ℝ) ≤ x + Δ - 1 / 2 := Nat.floor_le (by linarith)
    have hK_gt : x + Δ - 1 / 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hK_le_Lmax : K ≤ Lmax := by
      have : (K : ℝ) ≤ (Lmax : ℝ) := by linarith [hx.2]
      exact_mod_cast this
    have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 Lmax := Finset.Icc_subset_Icc_right hK_le_Lmax
    have hsum_ge : (∑ ℓ ∈ Finset.Icc 1 K, (2 * (ℓ : ℝ) + 1)) ≤
        ∑ ℓ ∈ Finset.Icc 1 Lmax, if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0 := by
      calc (∑ ℓ ∈ Finset.Icc 1 K, (2 * (ℓ : ℝ) + 1))
          = ∑ ℓ ∈ Finset.Icc 1 K, if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0 := by
            refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
            have hℓK : (ℓ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hℓ).2
            have hle : a ℓ ≤ x := by
              by_cases hnu : (ℓ : ℝ) + 1 / 2 ≤ x
              · exact le_trans (ha_le_nu ℓ) hnu
              · push Not at hnu
                -- Since (ℓ : ℝ) + 1/2 > x ≥ 2 L1 + 2, we must have L1 ≤ ℓ
                have hL1_le : L1 ≤ ℓ := by
                  have hlt : (L1 : ℝ) < (ℓ : ℝ) := by linarith [hx.1]
                  exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
                have ha_eq : a ℓ = airyXMinus ε ℓ := by simp [a, not_lt.mpr hL1_le]
                rw [ha_eq]
                dsimp only [airyXMinus, airyTMinus]
                set ν : ℝ := (ℓ : ℝ) + 1 / 2 with hν_def
                have hΔ_mono : Δ ≤ (ν / 2) ^ (1 / 3 : ℝ) * (((1 - ε) / 4) * Real.log ν) ^ (2 / 3 : ℝ) := by
                  have h1 : (x / 2) ^ (1 / 3 : ℝ) ≤ (ν / 2) ^ (1 / 3 : ℝ) :=
                    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
                  have h2 : (((1 - ε) / 4) * Real.log x) ^ (2 / 3 : ℝ) ≤
                      (((1 - ε) / 4) * Real.log ν) ^ (2 / 3 : ℝ) :=
                    Real.rpow_le_rpow (by positivity)
                      (mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hnu.le) (by positivity)) (by norm_num)
                  exact mul_le_mul h1 h2 (by positivity) (by positivity)
                linarith [hν_def]
            simp [hle]
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 Lmax, if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> positivity)
    rw [sum_Icc_one_two_mul_add_one K] at hsum_ge
    have h2xΔ : 2 * x * Δ =
        (1 - ε) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) := by
      simp only [Δ]
      rw [Real.div_rpow hx0.le (by norm_num),
          Real.mul_rpow (by positivity) hlogx_nn,
          Real.div_rpow h1e.le (by norm_num)]
      have h2eq : (2 : ℝ) / (2 : ℝ) ^ (1 / 3 : ℝ) / (4 : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4, ← Real.rpow_mul (by norm_num), div_eq_mul_inv, div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        nth_rw 1 [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        norm_num
      have hxeq : x * x ^ (1 / 3 : ℝ) = x ^ (4 / 3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one x]
        rw [← Real.rpow_add hx0]; norm_num
      calc 2 * x * (x ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (1 / 3 : ℝ) *
              ((1 - ε) ^ (2 / 3 : ℝ) / (4 : ℝ) ^ (2 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ)))
          = (1 - ε) ^ (2 / 3 : ℝ) * (2 / (2 : ℝ) ^ (1 / 3 : ℝ) / (4 : ℝ) ^ (2 / 3 : ℝ)) *
              (x * x ^ (1 / 3 : ℝ)) * (Real.log x) ^ (2 / 3 : ℝ) := by ring
        _ = (1 - ε) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) := by
            rw [h2eq, hxeq]
    have hsq : (x + Δ - 1 / 2) ^ 2 - 1 ≤ ((K : ℝ) + 1) ^ 2 - 1 := by nlinarith
    have hquad : x ^ 2 - 2 * x - 1 + 2 * x * Δ ≤ (x + Δ - 1 / 2) ^ 2 - 1 := by
      have : (x + Δ - 1 / 2) ^ 2 - 1 - (x ^ 2 - 2 * x - 1 + 2 * x * Δ) = Δ ^ 2 + (x - Δ) + 1 / 4 := by ring
      nlinarith
    linarith

/-- Lower bound on the main finite sum-integral in `psiNonMag_lower_eps`. -/
private lemma psiNonMag_lower_integral_bound {ε ξ x_hi x_hi_cut : ℝ} {L1 Lmax : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hξ100 : 100 ≤ ξ)
    (hL1 : 1 ≤ L1) (h2x : 2 * x_hi_cut ≤ (Lmax : ℝ)) (hx_cut_le : x_hi_cut ≤ x_hi)
    (hx_lo_le : 2 * (L1 : ℝ) + 2 ≤ x_hi_cut) (hx_cut_ge1 : 1 ≤ x_hi_cut)
    (hlog_lo : (1 - ε) * Real.log ξ ≤ Real.log (2 * (L1 : ℝ) + 2))
    (ha_pos : ∀ ℓ ∈ Finset.Icc 1 Lmax, 0 < (if ℓ < L1 then (ℓ : ℝ) + 1 / 2 else airyXMinus ε ℓ))
    (ha_le_hi : ∀ ℓ ∈ Finset.Icc 1 Lmax, (if ℓ < L1 then (ℓ : ℝ) + 1 / 2 else airyXMinus ε ℓ) ≤ x_hi)
    (ha_lt : ∀ ℓ : ℕ, L1 ≤ ℓ → airyXMinus ε ℓ < (ℓ : ℝ) + 1 / 2) :
    let a : ℕ → ℝ := fun ℓ => if ℓ < L1 then (ℓ : ℝ) + 1 / 2 else airyXMinus ε ℓ
    let x_lo : ℝ := 2 * (L1 : ℝ) + 2
    (Real.pi ^ 4 / 15) * ξ ^ 4 - 512 * ξ ^ 4 * Real.exp (-x_hi_cut / (4 * ξ)) -
      2 * (4 + Real.pi ^ 4 / 15) * ξ ^ 3 - 4 * ξ ^ 2 +
      (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) *
        (Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) * ξ ^ (10 / 3 : ℝ) -
          ξ * x_lo ^ (7 / 3 : ℝ) - 512 * ξ ^ 4 * Real.exp (-x_hi_cut / (4 * ξ))) ≤
    ∑ ℓ ∈ Finset.Icc 1 Lmax, (2 * (ℓ : ℝ) + 1) * ∫ x in (a ℓ)..x_hi, planckWeight ξ x := by
  intro a x_lo
  have hξ0 : 0 < ξ := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have hlogξ0 : 0 < Real.log ξ := Real.log_pos (by linarith)
  have hx_lo_pos : 0 < x_lo := by simp only [x_lo]; positivity
  have hx_cut_pos : 0 < x_hi_cut := lt_of_lt_of_le hx_lo_pos hx_lo_le
  have hx_hi_pos : 0 < x_hi := lt_of_lt_of_le hx_cut_pos hx_cut_le
  -- Step 1: Rewrite sum of interval integrals as integral over Ioc 0 x_hi
  have hterm_eq : ∀ ℓ ∈ Finset.Icc 1 Lmax,
      (2 * (ℓ : ℝ) + 1) * (∫ x in (a ℓ)..x_hi, planckWeight ξ x) =
      ∫ x in Ioc 0 x_hi, (if a ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x := by
    intro ℓ hℓmem
    have hpos := ha_pos ℓ hℓmem
    have hle := ha_le_hi ℓ hℓmem
    have hinter : Ioc (0 : ℝ) x_hi ∩ Ioc (a ℓ) x_hi = Ioc (a ℓ) x_hi := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc]
      exact ⟨fun h => h.2, fun h => ⟨⟨lt_trans hpos h.1, h.2⟩, h⟩⟩
    rw [intervalIntegral.integral_of_le hle, ← integral_const_mul, ← hinter,
        ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    by_cases hlt : a ℓ < x <;> simp [Set.indicator, Set.mem_Ioc, hlt, hx.2]
  rw [Finset.sum_congr rfl hterm_eq]
  have hint_each : ∀ ℓ ∈ Finset.Icc 1 Lmax,
      IntegrableOn (fun x => (if a ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x)
        (Ioc 0 x_hi) := by
    intro ℓ _
    have hdom : IntegrableOn (fun x => (2 * (ℓ : ℝ) + 1) * planckWeight ξ x) (Ioc 0 x_hi) :=
      ((planckWeight_integrableOn hξ0).mono_set Ioc_subset_Ioi_self).const_mul (2 * (ℓ : ℝ) + 1)
    have hmeas : Measurable (fun x : ℝ => if a ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    refine hdom.mono' (hmeas.aestronglyMeasurable.mul
      (((planckWeight_continuousOn hξ0).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> positivity) (planckWeight_pos hξ0 hx.1).le)]
    split_ifs
    · exact le_rfl
    · rw [zero_mul]; exact mul_nonneg (by positivity) (planckWeight_pos hξ0 hx.1).le
  rw [setIntegral_finset_sum' _ _ _ hint_each]
  -- Step 2: Shrink domain from Ioc 0 x_hi to Ioc 0 x_hi_cut
  have hsum_int_hi : IntegrableOn (fun x => ∑ ℓ ∈ Finset.Icc 1 Lmax,
      (if a ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x) (Ioc 0 x_hi) :=
    integrableOn_finset_sum' _ _ _ hint_each
  have hshrink : (∫ x in Ioc 0 x_hi_cut, ∑ ℓ ∈ Finset.Icc 1 Lmax,
        (if a ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x) ≤
      ∫ x in Ioc 0 x_hi, ∑ ℓ ∈ Finset.Icc 1 Lmax,
        (if a ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x := by
    refine setIntegral_mono_set hsum_int_hi ?_ (Eventually.of_forall (Ioc_subset_Ioc_right hx_cut_le))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Finset.sum_nonneg (fun ℓ _ => mul_nonneg (by split_ifs <;> positivity) (planckWeight_pos hξ0 hx.1).le)
  refine le_trans ?_ hshrink
  -- Note: a ℓ < x agrees a.e. with a ℓ ≤ x (differs at finitely many points a ℓ!)
  -- Even simpler: replace `a ℓ < x` with `a ℓ ≤ x` by a.e. equality on Ioc 0 x_hi_cut!
  have hae_lt_eq_le : (∫ x in Ioc 0 x_hi_cut, ∑ ℓ ∈ Finset.Icc 1 Lmax,
        (if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x) =
      ∫ x in Ioc 0 x_hi_cut, ∑ ℓ ∈ Finset.Icc 1 Lmax,
        (if a ℓ < x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hfin : (Finset.image a (Finset.Icc 1 Lmax) : Set ℝ).Countable := (Finset.countable_toSet _)
    have hnull : volume (Finset.image a (Finset.Icc 1 Lmax) : Set ℝ) = 0 := hfin.measure_zero volume
    have hae : ∀ᵐ x : ℝ, x ∉ (Finset.image a (Finset.Icc 1 Lmax) : Set ℝ) :=
      compl_mem_ae_iff.mpr (by simpa using hnull)
    filter_upwards [hae] with x hx _
    refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
    have hne : a ℓ ≠ x := by
      intro heq
      apply hx
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ℓ, hℓ, heq⟩)
    have hiff : a ℓ ≤ x ↔ a ℓ < x := ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
    simp [hiff]
  rw [← hae_lt_eq_le]
  -- Step 3: Pointwise lower bound on Ioc 0 x_hi_cut
  set β : ℝ := (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)
  let L : ℝ → ℝ := fun x =>
    (x ^ 2 * planckWeight ξ x - 2 * (x * planckWeight ξ x) - planckWeight ξ x) +
      (Icc x_lo x_hi_cut).indicator (fun t => β * (t ^ (4 / 3 : ℝ) * planckWeight ξ t)) x
  have hL_int : IntegrableOn L (Ioc 0 x_hi_cut) := by
    have h1 : IntegrableOn (fun x => x ^ 2 * planckWeight ξ x) (Ioc 0 x_hi_cut) :=
      (integrableOn_planckWeight_mul_sq ξ hξ0).mono_set Ioc_subset_Ioi_self
    have h2 : IntegrableOn (fun x => 2 * (x * planckWeight ξ x)) (Ioc 0 x_hi_cut) :=
      ((integral_x_mul_planckWeight_le hξ0).1.mono_set Ioc_subset_Ioi_self).const_mul 2
    have h3 : IntegrableOn (planckWeight ξ) (Ioc 0 x_hi_cut) :=
      (planckWeight_integrableOn hξ0).mono_set Ioc_subset_Ioi_self
    have hmeas_Icc : MeasurableSet (Icc x_lo x_hi_cut) := measurableSet_Icc
    have h4 : IntegrableOn ((Icc x_lo x_hi_cut).indicator (fun t => β * (t ^ (4 / 3 : ℝ) * planckWeight ξ t)))
        (Ioc 0 x_hi_cut) := by
      rw [integrableOn_indicator_iff hmeas_Icc.nullMeasurableSet]
      exact ((integrableOn_planckWeight_mul_rpow ξ hξ0).mono_set
        (Set.inter_subset_right.trans Ioc_subset_Ioi_self)).const_mul β
    exact ((h1.sub h2).sub h3).add h4
  have hsum_int_cut : IntegrableOn (fun x => ∑ ℓ ∈ Finset.Icc 1 Lmax,
      (if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x) (Ioc 0 x_hi_cut) := by
    refine IntegrableOn.congr_fun_ae (hsum_int_hi.mono_set (Ioc_subset_Ioc_right hx_cut_le)) ?_
    have hnull : volume (Finset.image a (Finset.Icc 1 Lmax) : Set ℝ) = 0 :=
      (Finset.countable_toSet _).measure_zero volume
    have hae : ∀ᵐ x : ℝ, x ∉ (Finset.image a (Finset.Icc 1 Lmax) : Set ℝ) :=
      compl_mem_ae_iff.mpr (by simpa using hnull)
    filter_upwards [ae_restrict_of_ae hae] with x hx
    refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
    have hne : a ℓ ≠ x := fun heq => hx (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ℓ, hℓ, heq⟩))
    have hiff : a ℓ < x ↔ a ℓ ≤ x := ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩
    simp [hiff]
  obtain ⟨hpt1, hpt2⟩ := airy_lower_count_pointwise hε0 hε1 hL1 h2x ha_lt
  have hpt_L : ∀ x ∈ Ioc (0 : ℝ) x_hi_cut,
      L x ≤ ∑ ℓ ∈ Finset.Icc 1 Lmax, (if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x := by
    intro x hx
    rw [← Finset.sum_mul]
    have hw : 0 ≤ planckWeight ξ x := (planckWeight_pos hξ0 hx.1).le
    dsimp only [L]
    by_cases hxmem : x ∈ Icc x_lo x_hi_cut
    · rw [Set.indicator_of_mem hxmem]
      have h2 := hpt2 x hxmem
      have hlog_ge : (1 - ε) * Real.log ξ ≤ Real.log x :=
        le_trans hlog_lo (Real.log_le_log hx_lo_pos hxmem.1)
      have hlog_rpow : (1 - ε) ^ (2 / 3 : ℝ) * (Real.log ξ) ^ (2 / 3 : ℝ) ≤ (Real.log x) ^ (2 / 3 : ℝ) := by
        rw [← Real.mul_rpow h1e.le hlogξ0.le]
        exact Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num)
      have hβ_le : β * x ^ (4 / 3 : ℝ) ≤
          (1 - ε) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) := by
        have h1e43 : (1 - ε) ^ (4 / 3 : ℝ) = (1 - ε) ^ (2 / 3 : ℝ) * (1 - ε) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add h1e]; norm_num
        simp only [β, h1e43]
        have hx0' : 0 < x := hx.1
        calc (1 - ε) ^ (2 / 3 : ℝ) * (1 - ε) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) *
              (Real.log ξ) ^ (2 / 3 : ℝ) * x ^ (4 / 3 : ℝ)
            = ((1 - ε) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ)) *
                ((1 - ε) ^ (2 / 3 : ℝ) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by ring
          _ ≤ ((1 - ε) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * x ^ (4 / 3 : ℝ)) *
                (Real.log x) ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_rpow (by positivity)
      have htot : (x ^ 2 - 2 * x - 1 + β * x ^ (4 / 3 : ℝ)) * planckWeight ξ x ≤
          (∑ ℓ ∈ Finset.Icc 1 Lmax, if a ℓ ≤ x then (2 * (ℓ : ℝ) + 1) else 0) * planckWeight ξ x :=
        mul_le_mul_of_nonneg_right (by linarith) hw
      linarith
    · rw [Set.indicator_of_notMem hxmem, add_zero]
      have h1 := hpt1 x hx
      have htot := mul_le_mul_of_nonneg_right h1 hw
      linarith
  have hmono := setIntegral_mono_on hL_int hsum_int_cut measurableSet_Ioc hpt_L
  refine le_trans ?_ hmono
  -- Step 4: Evaluate ∫_{Ioc 0 x_hi_cut} L
  have h1i : IntegrableOn (fun x => x ^ 2 * planckWeight ξ x) (Ioc 0 x_hi_cut) :=
    (integrableOn_planckWeight_mul_sq ξ hξ0).mono_set Ioc_subset_Ioi_self
  have h2i : IntegrableOn (fun x => 2 * (x * planckWeight ξ x)) (Ioc 0 x_hi_cut) :=
    ((integral_x_mul_planckWeight_le hξ0).1.mono_set Ioc_subset_Ioi_self).const_mul 2
  have h3i : IntegrableOn (planckWeight ξ) (Ioc 0 x_hi_cut) :=
    (planckWeight_integrableOn hξ0).mono_set Ioc_subset_Ioi_self
  have h12i : IntegrableOn (fun x => x ^ 2 * planckWeight ξ x - 2 * (x * planckWeight ξ x)) (Ioc 0 x_hi_cut) :=
    h1i.sub h2i
  have h123i : IntegrableOn (fun x => x ^ 2 * planckWeight ξ x - 2 * (x * planckWeight ξ x) - planckWeight ξ x)
      (Ioc 0 x_hi_cut) := h12i.sub h3i
  have hmeas_Icc' : MeasurableSet (Icc x_lo x_hi_cut) := measurableSet_Icc
  have h4i : IntegrableOn ((Icc x_lo x_hi_cut).indicator (fun t => β * (t ^ (4 / 3 : ℝ) * planckWeight ξ t)))
      (Ioc 0 x_hi_cut) := by
    rw [integrableOn_indicator_iff hmeas_Icc'.nullMeasurableSet]
    exact ((integrableOn_planckWeight_mul_rpow ξ hξ0).mono_set
      (Set.inter_subset_right.trans Ioc_subset_Ioi_self)).const_mul β
  dsimp only [L]
  rw [integral_add h123i h4i, integral_sub h12i h3i, integral_sub h1i h2i, integral_const_mul]
  -- Bound each of the 4 integrals:
  -- (a) ∫_{Ioc 0 x_hi_cut} x^2 w_ξ = ∫_{Ioi 0} - ∫_{Ioi x_hi_cut}
  have hA : (Real.pi ^ 4 / 15) * ξ ^ 4 - 512 * ξ ^ 4 * Real.exp (-x_hi_cut / (4 * ξ)) ≤
      ∫ x in Ioc 0 x_hi_cut, x ^ 2 * planckWeight ξ x := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 x_hi_cut ∪ Ioi x_hi_cut := (Ioc_union_Ioi_eq_Ioi hx_cut_pos.le).symm
    have hsplit : (∫ x in Ioi (0 : ℝ), x ^ 2 * planckWeight ξ x) =
        (∫ x in Ioc 0 x_hi_cut, x ^ 2 * planckWeight ξ x) +
        (∫ x in Ioi x_hi_cut, x ^ 2 * planckWeight ξ x) := by
      rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1i
        ((integrableOn_planckWeight_mul_sq ξ hξ0).mono_set (Ioi_subset_Ioi hx_cut_pos.le))]
    rw [integral_planckWeight_mul_sq ξ hξ0] at hsplit
    have htail := planckWeight_sq_tail_bound hξ0 hx_cut_pos
    linarith
  -- (b) ∫_{Ioc 0 x_hi_cut} x w_ξ ≤ (4 + π^4/15) ξ^3
  have hB : (∫ x in Ioc 0 x_hi_cut, x * planckWeight ξ x) ≤ (4 + Real.pi ^ 4 / 15) * ξ ^ 3 := by
    have hmono' : (∫ x in Ioc 0 x_hi_cut, x * planckWeight ξ x) ≤
        ∫ x in Ioi (0 : ℝ), x * planckWeight ξ x :=
      setIntegral_mono_set (integral_x_mul_planckWeight_le hξ0).1
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact mul_nonneg (le_of_lt hx) (planckWeight_pos hξ0 hx).le)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    exact le_trans hmono' (integral_x_mul_planckWeight_le hξ0).2
  -- (c) ∫_{Ioc 0 x_hi_cut} w_ξ ≤ 4 ξ^2
  have hC : (∫ x in Ioc 0 x_hi_cut, planckWeight ξ x) ≤ 4 * ξ ^ 2 := by
    have hmono' : (∫ x in Ioc 0 x_hi_cut, planckWeight ξ x) ≤
        ∫ x in Ioi (0 : ℝ), planckWeight ξ x :=
      setIntegral_mono_set (planckWeight_integrableOn hξ0)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact (planckWeight_pos hξ0 hx).le)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    exact le_trans hmono' (integral_planckWeight_le ξ hξ0)
  -- (d) ∫_{Ioc 0 x_hi_cut} (Icc x_lo x_hi_cut).indicator (β * x^(4/3) w_ξ)
  have hD : β * (Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) * ξ ^ (10 / 3 : ℝ) -
        ξ * x_lo ^ (7 / 3 : ℝ) - 512 * ξ ^ 4 * Real.exp (-x_hi_cut / (4 * ξ))) ≤
      ∫ x in Ioc 0 x_hi_cut, (Icc x_lo x_hi_cut).indicator (fun t => β * (t ^ (4 / 3 : ℝ) * planckWeight ξ t)) x := by
    have hinter : Ioc (0 : ℝ) x_hi_cut ∩ Icc x_lo x_hi_cut = Icc x_lo x_hi_cut := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun h => h.2, fun h => ⟨⟨lt_of_lt_of_le hx_lo_pos h.1, h.2⟩, h⟩⟩
    rw [setIntegral_indicator measurableSet_Icc, hinter, integral_const_mul]
    have hβ_nn : 0 ≤ β := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hβ_nn
    -- ∫_{Icc x_lo x_hi_cut} = ∫_{Ioc x_lo x_hi_cut} = ∫_{Ioi 0} - ∫_{Ioc 0 x_lo} - ∫_{Ioi x_hi_cut}
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hint_all := integrableOn_planckWeight_mul_rpow ξ hξ0
    have hsp1 : (∫ x in Ioi (0 : ℝ), x ^ (4 / 3 : ℝ) * planckWeight ξ x) =
        (∫ x in Ioc 0 x_hi_cut, x ^ (4 / 3 : ℝ) * planckWeight ξ x) +
        (∫ x in Ioi x_hi_cut, x ^ (4 / 3 : ℝ) * planckWeight ξ x) := by
      rw [← Ioc_union_Ioi_eq_Ioi hx_cut_pos.le,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hx_cut_pos.le))]
    have hsp2 : (∫ x in Ioc 0 x_hi_cut, x ^ (4 / 3 : ℝ) * planckWeight ξ x) =
        (∫ x in Ioc 0 x_lo, x ^ (4 / 3 : ℝ) * planckWeight ξ x) +
        (∫ x in Ioc x_lo x_hi_cut, x ^ (4 / 3 : ℝ) * planckWeight ξ x) := by
      rw [← Ioc_union_Ioc_eq_Ioc hx_lo_pos.le hx_lo_le,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint_all.mono_set Ioc_subset_Ioi_self)
            (hint_all.mono_set (fun x hx => lt_trans hx_lo_pos hx.1))]
    rw [integral_planckWeight_mul_rpow ξ hξ0] at hsp1
    have hlo_bound : (∫ x in Ioc 0 x_lo, x ^ (4 / 3 : ℝ) * planckWeight ξ x) ≤ ξ * x_lo ^ (7 / 3 : ℝ) := by
      have hdom : IntegrableOn (fun _ : ℝ => ξ * x_lo ^ (4 / 3 : ℝ)) (Ioc 0 x_lo) :=
        integrableOn_const (by simp)
      have hle' : (∫ x in Ioc 0 x_lo, x ^ (4 / 3 : ℝ) * planckWeight ξ x) ≤
          ∫ _ in Ioc 0 x_lo, ξ * x_lo ^ (4 / 3 : ℝ) := by
        refine setIntegral_mono_on (hint_all.mono_set Ioc_subset_Ioi_self) hdom measurableSet_Ioc (fun x hx => ?_)
        have h1 : x ^ (4 / 3 : ℝ) ≤ x_lo ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow hx.1.le hx.2 (by norm_num)
        have h2 : planckWeight ξ x ≤ ξ := planckWeight_le_xi hξ0 hx.1
        calc x ^ (4 / 3 : ℝ) * planckWeight ξ x ≤ x_lo ^ (4 / 3 : ℝ) * ξ :=
              mul_le_mul h1 h2 (planckWeight_pos hξ0 hx.1).le (by positivity)
          _ = ξ * x_lo ^ (4 / 3 : ℝ) := mul_comm _ _
      refine le_trans hle' (le_of_eq ?_)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), sub_zero]
      have hpow : x_lo * x_lo ^ (4 / 3 : ℝ) = x_lo ^ (7 / 3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one x_lo]; rw [← Real.rpow_add hx_lo_pos]; norm_num
      calc x_lo * (ξ * x_lo ^ (4 / 3 : ℝ)) = ξ * (x_lo * x_lo ^ (4 / 3 : ℝ)) := by ring
        _ = ξ * x_lo ^ (7 / 3 : ℝ) := by rw [hpow]
    have hhi_bound : (∫ x in Ioi x_hi_cut, x ^ (4 / 3 : ℝ) * planckWeight ξ x) ≤
        512 * ξ ^ 4 * Real.exp (-x_hi_cut / (4 * ξ)) := by
      have hle' : (∫ x in Ioi x_hi_cut, x ^ (4 / 3 : ℝ) * planckWeight ξ x) ≤
          ∫ x in Ioi x_hi_cut, x ^ 2 * planckWeight ξ x := by
        refine setIntegral_mono_on (hint_all.mono_set (Ioi_subset_Ioi hx_cut_pos.le))
          ((integrableOn_planckWeight_mul_sq ξ hξ0).mono_set (Ioi_subset_Ioi hx_cut_pos.le))
          measurableSet_Ioi (fun x hx => ?_)
        have hx1 : 1 ≤ x := le_trans hx_cut_ge1 hx.le
        have hr : x ^ (4 / 3 : ℝ) ≤ x ^ 2 := by
          rw [← Real.rpow_natCast x 2]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        exact mul_le_mul_of_nonneg_right hr (planckWeight_pos hξ0 (lt_trans hx_cut_pos hx)).le
      exact le_trans hle' (planckWeight_sq_tail_bound hξ0 hx_cut_pos)
    linarith
  linarith

/-- Feasibility of the indicator test spectra for all `ℓ ∈ Icc 1 Lmax` under `B_TE ℓ = π/(2ℓ+1)`. -/
private lemma psiNonMag_lower_feasibility {ε C0 ξ : ℝ} {L0 L1 Lmax : ℕ}
    (hε0 : 0 < ε) (hC0 : 0 < C0) (hξ100 : 100 ≤ ξ)
    (hL0_le : (L0 : ℝ) + 4 ≤ ξ / (Real.log ξ) ^ 2)
    (hL1_ge_L0 : L0 ≤ L1) (hL1_ge_div : ξ / (Real.log ξ) ^ 2 ≤ (L1 : ℝ))
    (hLmax_lt : (Lmax : ℝ) < 16 * ξ * Real.log ξ + 1)
    (hbud : 64 * C0 * ((Real.log ξ) ^ (3 + 2 * ε / 3 : ℝ) * ξ ^ (-(ε / 3 : ℝ))) ≤ 1)
    (holv : ∀ ℓ : ℕ, L0 ≤ ℓ →
      let ν : ℝ := (ℓ : ℝ) + 1 / 2
      let xM : ℝ := airyXMinus ε ℓ
      ν / 2 ≤ xM ∧ xM < ν ∧
      (∫ x in xM..ν, hankelSq ℓ x) ≤
        C0 * ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ))) :
    let x_hi : ℝ := 64 * ξ * Real.log ξ
    let a : ℕ → ℝ := fun ℓ => if ℓ < L1 then (ℓ : ℝ) + 1 / 2 else airyXMinus ε ℓ
    ∀ ℓ ∈ Finset.Icc 1 Lmax,
      0 < a ℓ ∧ a ℓ ≤ x_hi ∧
      (∫ x in (a ℓ)..x_hi, planckWeight ξ x) ≤ channelOpt ℓ ξ (Real.pi / (2 * (ℓ : ℝ) + 1)) := by
  intro x_hi a ℓ hℓmem
  have hξ0 : 0 < ξ := by linarith
  have hlogξ_ge1 : 1 ≤ Real.log ξ := by
    have : Real.exp 1 ≤ ξ := by linarith [exp_one_le_three]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hlogξ0 : 0 < Real.log ξ := by linarith
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓmem).1
  have hℓmax : ℓ ≤ Lmax := (Finset.mem_Icc.mp hℓmem).2
  set ν : ℝ := (ℓ : ℝ) + 1 / 2
  have hν_pos : 0 < ν := by positivity
  have hν_lt_hi : ν < x_hi := by
    have hℓ_cast : (ℓ : ℝ) ≤ (Lmax : ℝ) := Nat.cast_le.mpr hℓmax
    simp only [ν, x_hi]; nlinarith
  have hwatson := integral_hankelSq_watson_bound ℓ hℓ1 hν_lt_hi
  have h2ν : 2 * ν = 2 * (ℓ : ℝ) + 1 := by simp only [ν]; ring
  by_cases hlt : ℓ < L1
  · have ha_eq : a ℓ = ν := by simp [a, hlt, ν]
    rw [ha_eq]
    refine ⟨hν_pos, hν_lt_hi.le, channelOpt_ge_intervalIntegral ℓ hℓ1 hξ0 hν_pos hν_lt_hi.le ?_⟩
    rw [h2ν] at hwatson
    linarith [show (0 : ℝ) < 1 / x_hi by positivity]
  · have hge : L1 ≤ ℓ := not_lt.mp hlt
    have ha_eq : a ℓ = airyXMinus ε ℓ := by simp [a, hlt]
    rw [ha_eq]
    obtain ⟨hxM_ge, hxM_lt, hint_sub⟩ := holv ℓ (le_trans hL1_ge_L0 hge)
    have hxM_pos : 0 < airyXMinus ε ℓ := by linarith
    refine ⟨hxM_pos, le_trans hxM_lt.le hν_lt_hi.le,
      channelOpt_ge_intervalIntegral ℓ hℓ1 hξ0 hxM_pos (le_trans hxM_lt.le hν_lt_hi.le) ?_⟩
    have hcont : ContinuousOn (hankelSq ℓ) (Icc (airyXMinus ε ℓ) x_hi) :=
      (hankelSq_continuousOn ℓ).mono (fun x hx => lt_of_lt_of_le hxM_pos hx.1)
    have hi1 : IntervalIntegrable (hankelSq ℓ) volume (airyXMinus ε ℓ) ν :=
      (hcont.mono (Icc_subset_Icc_right hν_lt_hi.le)).intervalIntegrable_of_Icc hxM_lt.le
    have hi2 : IntervalIntegrable (hankelSq ℓ) volume ν x_hi :=
      (hcont.mono (Icc_subset_Icc_left hxM_lt.le)).intervalIntegrable_of_Icc hν_lt_hi.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hν_ge_div : ξ / (Real.log ξ) ^ 2 ≤ ν := by
      have hℓ_cast : (L1 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hge
      simp only [ν]; linarith
    have hν_ge4 : 4 ≤ ν := by linarith [show (0 : ℝ) ≤ (L0 : ℝ) by positivity]
    have hlogν_ge1 : 1 ≤ Real.log ν := by
      have : Real.exp 1 ≤ ν := by linarith [exp_one_le_three]
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    have hlogν_inv : (Real.log ν) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlogν_ge1 (by norm_num))
    have hν_pow : ν ^ (-(1 + ε / 3 : ℝ)) ≤
        ξ ^ (-(1 + ε / 3 : ℝ)) * (Real.log ξ) ^ (2 + 2 * ε / 3 : ℝ) := by
      have hr := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ξ / (Real.log ξ) ^ 2) hν_ge_div
        (show -(1 + ε / 3 : ℝ) ≤ 0 by linarith)
      refine le_trans hr (le_of_eq ?_)
      rw [Real.div_rpow hξ0.le (sq_nonneg _), div_eq_mul_inv,
          ← Real.rpow_natCast (Real.log ξ) 2, ← Real.rpow_mul hlogξ0.le,
          ← Real.rpow_neg hlogξ0.le]
      congr 2; ring
    have hsub_le_inv : C0 * ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) ≤ 1 / x_hi := by
      have h1 : C0 * ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ)) ≤
          C0 * (ξ ^ (-(1 + ε / 3 : ℝ)) * (Real.log ξ) ^ (2 + 2 * ε / 3 : ℝ)) := by
        calc C0 * ν ^ (-(1 + ε / 3 : ℝ)) * (Real.log ν) ^ (-(2 / 3 : ℝ))
            ≤ C0 * ν ^ (-(1 + ε / 3 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hlogν_inv (by positivity)
          _ = C0 * ν ^ (-(1 + ε / 3 : ℝ)) := mul_one _
          _ ≤ C0 * (ξ ^ (-(1 + ε / 3 : ℝ)) * (Real.log ξ) ^ (2 + 2 * ε / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hν_pow hC0.le
      refine le_trans h1 ?_
      rw [le_div_iff₀ (by positivity : 0 < x_hi)]
      have hξ_comb : ξ ^ (-(1 + ε / 3 : ℝ)) * ξ = ξ ^ (-(ε / 3 : ℝ)) := by
        nth_rw 2 [← Real.rpow_one ξ]
        rw [← Real.rpow_add hξ0]; congr 1; ring
      have hlog_comb : (Real.log ξ) ^ (2 + 2 * ε / 3 : ℝ) * Real.log ξ =
          (Real.log ξ) ^ (3 + 2 * ε / 3 : ℝ) := by
        nth_rw 2 [← Real.rpow_one (Real.log ξ)]
        rw [← Real.rpow_add hlogξ0]; congr 1; ring
      have hrew : C0 * (ξ ^ (-(1 + ε / 3 : ℝ)) * (Real.log ξ) ^ (2 + 2 * ε / 3 : ℝ)) * x_hi =
          64 * C0 * ((Real.log ξ) ^ (3 + 2 * ε / 3 : ℝ) * ξ ^ (-(ε / 3 : ℝ))) := by
        simp only [x_hi]
        calc C0 * (ξ ^ (-(1 + ε / 3 : ℝ)) * (Real.log ξ) ^ (2 + 2 * ε / 3 : ℝ)) * (64 * ξ * Real.log ξ)
            = 64 * C0 * (((Real.log ξ) ^ (2 + 2 * ε / 3 : ℝ) * Real.log ξ) *
                (ξ ^ (-(1 + ε / 3 : ℝ)) * ξ)) := by ring
          _ = 64 * C0 * ((Real.log ξ) ^ (3 + 2 * ε / 3 : ℝ) * ξ ^ (-(ε / 3 : ℝ))) := by
              rw [hξ_comb, hlog_comb]
      rw [hrew]
      exact hbud
    rw [h2ν] at hwatson
    linarith

/-- Algebraic assembly step for `psiNonMag_lower_eps`. -/
private lemma psiNonMag_lower_algebra {ε ξ x_lo psi : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hξ100 : 100 ≤ ξ)
    (hx_lo_nn : 0 ≤ x_lo) (hx_lo_le4 : x_lo ≤ 4 * (ξ / (Real.log ξ) ^ 2))
    (herr : ((15 / Real.pi ^ 4) * (512 + 2 * (4 + Real.pi ^ 4 / 15) + 4)) * ξ ^ (-(1 / 3 : ℝ)) +
      ((15 / Real.pi ^ 4) * (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (4 : ℝ) ^ (7 / 3 : ℝ)) *
        (Real.log ξ) ^ (-(14 / 3 : ℝ)) +
      ((15 / Real.pi ^ 4) * (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 512) * ξ ^ (-(4 / 3 : ℝ)) ≤ ε)
    (hPsi_lb : (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      ((Real.pi ^ 4 / 15) * ξ ^ 4 - 512 * ξ ^ 4 * ξ ^ (-(2 : ℝ)) -
        2 * (4 + Real.pi ^ 4 / 15) * ξ ^ 3 - 4 * ξ ^ 2 +
        (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) *
          (Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) * ξ ^ (10 / 3 : ℝ) -
            ξ * x_lo ^ (7 / 3 : ℝ) - 512 * ξ ^ 4 * ξ ^ (-(2 : ℝ)))) ≤ psi) :
    (1 - ε) ^ (4 / 3 : ℝ) * CAiry - ε ≤
      (psi - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
  have hξ0 : 0 < ξ := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have hlogξ_ge1 : 1 ≤ Real.log ξ := by
    have : Real.exp 1 ≤ ξ := by linarith [exp_one_le_three]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hlogξ0 : 0 < Real.log ξ := by linarith
  have hden_pos : 0 < ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hpref_pos : 0 < 15 / (Real.pi ^ 4 * ξ ^ 4) := by positivity
  have hpi4 : Real.pi ^ 4 ≠ 0 := by positivity
  have hξ4 : ξ ^ 4 ≠ 0 := by positivity
  have hlog1 : 1 ≤ (Real.log ξ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hlogξ_ge1 (by norm_num)
  set K_err1 : ℝ := (15 / Real.pi ^ 4) * (512 + 2 * (4 + Real.pi ^ 4 / 15) + 4)
  set K_err2 : ℝ := (15 / Real.pi ^ 4) * (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (4 : ℝ) ^ (7 / 3 : ℝ)
  set K_err3 : ℝ := (15 / Real.pi ^ 4) * (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 512
  have hterm_one : (15 / (Real.pi ^ 4 * ξ ^ 4)) * ((Real.pi ^ 4 / 15) * ξ ^ 4) = 1 := by
    field_simp [hpi4, hξ4]
  have hterm_airy : (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      ((1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) *
        (Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) * ξ ^ (10 / 3 : ℝ))) =
      (1 - ε) ^ (4 / 3 : ℝ) * CAiry * (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
    unfold CAiry
    have hξr : ξ ^ (10 / 3 : ℝ) / ξ ^ 4 = ξ ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast ξ 4, ← Real.rpow_neg hξ0.le, ← Real.rpow_add hξ0]; norm_num
    calc (15 / (Real.pi ^ 4 * ξ ^ 4)) *
          ((1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) *
            (Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ) * ξ ^ (10 / 3 : ℝ)))
        = (1 - ε) ^ (4 / 3 : ℝ) *
            ((15 / Real.pi ^ 4) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (10 / 3 : ℝ) * realZeta (10 / 3 : ℝ)) *
            ((ξ ^ (10 / 3 : ℝ) / ξ ^ 4) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by ring
      _ = _ := by rw [hξr]
  have herr1_bound : (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      (512 * ξ ^ 4 * ξ ^ (-(2 : ℝ)) + 2 * (4 + Real.pi ^ 4 / 15) * ξ ^ 3 + 4 * ξ ^ 2) ≤
      (K_err1 * ξ ^ (-(1 / 3 : ℝ))) * (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
    have hξ2_eq : 512 * ξ ^ 4 * ξ ^ (-(2 : ℝ)) = 512 * ξ ^ 2 := by
      have h1 : ξ ^ 4 * ξ ^ (-(2 : ℝ)) = ξ ^ 2 := by
        rw [← Real.rpow_natCast ξ 4, ← Real.rpow_add hξ0,
            show ((4 : ℕ) : ℝ) + -(2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [mul_assoc, h1]
    rw [hξ2_eq]
    have hξ2_le : ξ ^ 2 ≤ ξ ^ 3 := by nlinarith
    have hsum_le : 512 * ξ ^ 2 + 2 * (4 + Real.pi ^ 4 / 15) * ξ ^ 3 + 4 * ξ ^ 2 ≤
        (512 + 2 * (4 + Real.pi ^ 4 / 15) + 4) * ξ ^ 3 := by nlinarith
    have hξr : ξ ^ (-(1 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) = ξ⁻¹ := by
      rw [← Real.rpow_add hξ0, show -(1 / 3 : ℝ) + -(2 / 3 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
    simp only [K_err1]
    calc (15 / (Real.pi ^ 4 * ξ ^ 4)) * (512 * ξ ^ 2 + 2 * (4 + Real.pi ^ 4 / 15) * ξ ^ 3 + 4 * ξ ^ 2)
        ≤ (15 / (Real.pi ^ 4 * ξ ^ 4)) * ((512 + 2 * (4 + Real.pi ^ 4 / 15) + 4) * ξ ^ 3) :=
          mul_le_mul_of_nonneg_left hsum_le hpref_pos.le
      _ = (15 / Real.pi ^ 4 * (512 + 2 * (4 + Real.pi ^ 4 / 15) + 4) * ξ⁻¹) * 1 := by
          field_simp [hpi4, hξ4]
      _ ≤ (15 / Real.pi ^ 4 * (512 + 2 * (4 + Real.pi ^ 4 / 15) + 4) * ξ⁻¹) * (Real.log ξ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ = (15 / Real.pi ^ 4 * (512 + 2 * (4 + Real.pi ^ 4 / 15) + 4) *
            (ξ ^ (-(1 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)))) * (Real.log ξ) ^ (2 / 3 : ℝ) := by rw [hξr]
      _ = _ := by ring
  have herr2_bound : (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      ((1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) *
        (ξ * x_lo ^ (7 / 3 : ℝ))) ≤
      (K_err2 * (Real.log ξ) ^ (-(14 / 3 : ℝ))) * (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
    have hxlo_pow : x_lo ^ (7 / 3 : ℝ) ≤
        (4 : ℝ) ^ (7 / 3 : ℝ) * ξ ^ (7 / 3 : ℝ) * (Real.log ξ) ^ (-(14 / 3 : ℝ)) := by
      have hr := Real.rpow_le_rpow hx_lo_nn hx_lo_le4 (show (0 : ℝ) ≤ 7 / 3 by norm_num)
      refine le_trans hr (le_of_eq ?_)
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.div_rpow hξ0.le (sq_nonneg _),
          ← Real.rpow_natCast (Real.log ξ) 2, ← Real.rpow_mul hlogξ0.le,
          div_eq_mul_inv (ξ ^ (7 / 3 : ℝ)), ← Real.rpow_neg hlogξ0.le]
      norm_num; ring
    have hξr : ξ * ξ ^ (7 / 3 : ℝ) / ξ ^ 4 = ξ ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast ξ 4, ← Real.rpow_neg hξ0.le]
      nth_rw 1 [← Real.rpow_one ξ]
      rw [← Real.rpow_add hξ0, ← Real.rpow_add hξ0]; norm_num
    simp only [K_err2]
    calc (15 / (Real.pi ^ 4 * ξ ^ 4)) *
          ((1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) *
            (ξ * x_lo ^ (7 / 3 : ℝ)))
        ≤ (15 / (Real.pi ^ 4 * ξ ^ 4)) *
          ((1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) *
            (ξ * ((4 : ℝ) ^ (7 / 3 : ℝ) * ξ ^ (7 / 3 : ℝ) * (Real.log ξ) ^ (-(14 / 3 : ℝ))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxlo_pow hξ0.le) (by positivity)) hpref_pos.le
      _ = (15 / Real.pi ^ 4 * (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (4 : ℝ) ^ (7 / 3 : ℝ)) *
            (Real.log ξ) ^ (-(14 / 3 : ℝ)) * ((ξ * ξ ^ (7 / 3 : ℝ) / ξ ^ 4) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by ring
      _ = _ := by rw [hξr]
  have herr3_bound : (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      ((1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) *
        (512 * ξ ^ 4 * ξ ^ (-(2 : ℝ)))) ≤
      (K_err3 * ξ ^ (-(4 / 3 : ℝ))) * (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
    have hξr : ξ ^ (-(4 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) = ξ ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hξ0]; norm_num
    simp only [K_err3]
    refine le_of_eq ?_
    calc (15 / (Real.pi ^ 4 * ξ ^ 4)) *
          ((1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) *
            (512 * ξ ^ 4 * ξ ^ (-(2 : ℝ))))
        = (15 / Real.pi ^ 4 * (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 512) *
            ξ ^ (-(2 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) := by field_simp [hpi4, hξ4]
      _ = _ := by rw [← hξr]; ring
  have herr_mul := mul_le_mul_of_nonneg_right herr hden_pos.le
  linarith

/-- Exact lower bound on `PsiNonMag ξ` at arbitrary `ε ∈ (0, 1/4)`. -/
private lemma psiNonMag_lower_eps (hOlver : OlverAiryInput) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ᶠ ξ : ℝ in atTop,
      (1 - ε) ^ (4 / 3 : ℝ) * CAiry - ε ≤
        (PsiNonMag ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨L0, C0, hL0, hC0, holv⟩ := olver_lower_int_from_input hOlver ε hε0 hε1
  have h1e : 0 < 1 - ε := by linarith
  -- Asymptotic thresholds for ξ
  have hev1 : ∀ᶠ ξ : ℝ in atTop,
      100 ≤ ξ ∧ (L0 : ℝ) + 4 ≤ ξ / (Real.log ξ) ^ 2 ∧
      2 * Real.log (Real.log ξ) ≤ ε * Real.log ξ := by
    have hA : ∀ᶠ ξ : ℝ in atTop, (100 : ℝ) ≤ ξ := eventually_ge_atTop 100
    have hB : ∀ᶠ ξ : ℝ in atTop, (L0 : ℝ) + 4 ≤ ξ / (Real.log ξ) ^ 2 := by
      have h0 : Tendsto (fun ξ : ℝ => ((L0 : ℝ) + 4) * ((Real.log ξ) ^ (2 : ℝ) * ξ ^ (-(1 : ℝ)))) atTop (𝓝 0) := by
        simpa using (tendsto_log_rpow_mul_rpow_neg (p := 1) (q := 2) (by norm_num) (by norm_num)).const_mul ((L0 : ℝ) + 4)
      filter_upwards [h0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
        eventually_ge_atTop (10 : ℝ)] with ξ hle h10
      have hξ0 : 0 < ξ := by linarith
      have hlog0 : 0 < Real.log ξ := Real.log_pos (by linarith)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_neg_one] at hle
      rw [le_div_iff₀ (sq_pos_of_pos hlog0)]
      have hmul := mul_le_mul_of_nonneg_right hle hξ0.le
      have hlhs : ((L0 : ℝ) + 4) * ((Real.log ξ) ^ 2 * ξ⁻¹) * ξ = ((L0 : ℝ) + 4) * (Real.log ξ) ^ 2 := by
        field_simp [hξ0.ne']
      linarith
    have hC : ∀ᶠ ξ : ℝ in atTop, 2 * Real.log (Real.log ξ) ≤ ε * Real.log ξ := by
      have h0 : Tendsto (fun y : ℝ => 2 * (Real.log y) ^ (1 : ℝ) * y ^ (-(1 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_assoc] using (tendsto_log_rpow_mul_rpow_neg (p := 1) (q := 1) (by norm_num) (by norm_num)).const_mul 2
      have hcomp := (h0.comp Real.tendsto_log_atTop).eventually (eventually_le_nhds hε0)
      filter_upwards [hcomp, eventually_ge_atTop (10 : ℝ)] with ξ hle h10
      have hlog0 : 0 < Real.log ξ := Real.log_pos (by linarith)
      simp only [Function.comp_def, Real.rpow_one, Real.rpow_neg_one] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hlog0.le
      have hlhs : 2 * Real.log (Real.log ξ) * (Real.log ξ)⁻¹ * Real.log ξ = 2 * Real.log (Real.log ξ) := by
        field_simp [hlog0.ne']
      linarith
    filter_upwards [hA, hB, hC] with ξ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- Budget margin: 64 * C0 * ξ^(-ε/3) * (log ξ)^(3 + 2ε/3) ≤ 1
  have hev_budget : ∀ᶠ ξ : ℝ in atTop,
      64 * C0 * ((Real.log ξ) ^ (3 + 2 * ε / 3 : ℝ) * ξ ^ (-(ε / 3 : ℝ))) ≤ 1 := by
    have h0 : Tendsto (fun ξ : ℝ => 64 * C0 * ((Real.log ξ) ^ (3 + 2 * ε / 3 : ℝ) * ξ ^ (-(ε / 3 : ℝ))))
        atTop (𝓝 0) := by
      simpa using (tendsto_log_rpow_mul_rpow_neg (p := ε / 3) (q := 3 + 2 * ε / 3)
        (by positivity) (by positivity)).const_mul (64 * C0)
    exact h0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  -- Total error terms divided by ξ^(-2/3) * (log ξ)^(2/3) tend to 0
  set K_err1 : ℝ := (15 / Real.pi ^ 4) * (512 + 2 * (4 + Real.pi ^ 4 / 15) + 4)
  set K_err2 : ℝ := (15 / Real.pi ^ 4) * (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (4 : ℝ) ^ (7 / 3 : ℝ)
  set K_err3 : ℝ := (15 / Real.pi ^ 4) * (1 - ε) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 512
  have hev_err : ∀ᶠ ξ : ℝ in atTop,
      K_err1 * ξ ^ (-(1 / 3 : ℝ)) + K_err2 * (Real.log ξ) ^ (-(14 / 3 : ℝ)) +
        K_err3 * ξ ^ (-(4 / 3 : ℝ)) ≤ ε := by
    have h1 : Tendsto (fun ξ : ℝ => K_err1 * ξ ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K_err1
    have h2 : Tendsto (fun ξ : ℝ => K_err2 * (Real.log ξ) ^ (-(14 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using ((_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 14 / 3)).comp
        Real.tendsto_log_atTop).const_mul K_err2
    have h3 : Tendsto (fun ξ : ℝ => K_err3 * ξ ^ (-(4 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 3)).const_mul K_err3
    have hsum : Tendsto (fun ξ : ℝ =>
        K_err1 * ξ ^ (-(1 / 3 : ℝ)) + K_err2 * (Real.log ξ) ^ (-(14 / 3 : ℝ)) +
          K_err3 * ξ ^ (-(4 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using (h1.add h2).add h3
    exact hsum.eventually (eventually_le_nhds hε0)
  filter_upwards [hev1, hev_budget, hev_err] with ξ ⟨hξ100, hL0_le, hloglog⟩ hbud herr
  have hξ0 : 0 < ξ := by linarith
  have hlogξ_ge1 : 1 ≤ Real.log ξ := by
    have : Real.exp 1 ≤ ξ := by linarith [exp_one_le_three]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hlogξ0 : 0 < Real.log ξ := by linarith
  set Lmax : ℕ := Nat.ceil (16 * ξ * Real.log ξ)
  set x_hi : ℝ := 64 * ξ * Real.log ξ
  set x_hi_cut : ℝ := 8 * ξ * Real.log ξ
  set L1 : ℕ := max L0 (Nat.ceil (ξ / (Real.log ξ) ^ 2))
  set x_lo : ℝ := 2 * (L1 : ℝ) + 2
  let a : ℕ → ℝ := fun ℓ => if ℓ < L1 then (ℓ : ℝ) + 1 / 2 else airyXMinus ε ℓ
  -- Basic inequalities on L1, Lmax, x_lo, x_hi_cut, x_hi
  have hL1_ge_L0 : L0 ≤ L1 := le_max_left _ _
  have hL1_ge1 : 1 ≤ L1 := le_trans hL0 hL1_ge_L0
  have hL1_ge_div : ξ / (Real.log ξ) ^ 2 ≤ (L1 : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hL1_le_div1 : (L1 : ℝ) ≤ ξ / (Real.log ξ) ^ 2 + 1 := by
    have hle : L0 ≤ Nat.ceil (ξ / (Real.log ξ) ^ 2) := by
      rw [← Nat.cast_le (α := ℝ)]
      exact le_trans (by linarith) (Nat.le_ceil _)
    have heq : (L1 : ℝ) = ((Nat.ceil (ξ / (Real.log ξ) ^ 2) : ℕ) : ℝ) := by
      simp only [L1, max_eq_right hle]
    rw [heq]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hx_lo_ge : ξ / (Real.log ξ) ^ 2 ≤ x_lo := by simp only [x_lo]; linarith
  have hx_lo_le4 : x_lo ≤ 4 * (ξ / (Real.log ξ) ^ 2) := by
    have hge4 : (4 : ℝ) ≤ ξ / (Real.log ξ) ^ 2 := by linarith [show (0 : ℝ) ≤ (L0 : ℝ) by positivity]
    simp only [x_lo]; linarith
  have hx_lo_le_cut : x_lo ≤ x_hi_cut := by
    have hdiv_le : ξ / (Real.log ξ) ^ 2 ≤ ξ := div_le_self hξ0.le (by nlinarith)
    have : 4 * (ξ / (Real.log ξ) ^ 2) ≤ 4 * ξ := by linarith
    have : 4 * ξ ≤ 8 * ξ * Real.log ξ := by nlinarith
    linarith
  have h2x_cut : 2 * x_hi_cut ≤ (Lmax : ℝ) := by
    have h := Nat.le_ceil (16 * ξ * Real.log ξ)
    simp only [x_hi_cut, Lmax]; linarith
  have hLmax_lt : (Lmax : ℝ) < 16 * ξ * Real.log ξ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlog_lo : (1 - ε) * Real.log ξ ≤ Real.log x_lo := by
    have h1 := Real.log_le_log (by positivity) hx_lo_ge
    rw [Real.log_div hξ0.ne' (pow_ne_zero 2 hlogξ0.ne'), Real.log_pow] at h1
    push_cast at h1; linarith
  -- Feasibility of indicator on [a ℓ, x_hi] for every ℓ ∈ Icc 1 Lmax under budget B_TE ℓ = π/(2ℓ+1)
  have hfeas_each := psiNonMag_lower_feasibility hε0 hC0 hξ100 hL0_le hL1_ge_L0 hL1_ge_div hLmax_lt hbud holv
  -- Lower bound PsiNonMag ξ by finite sum over Icc 1 Lmax
  have hPsi_ge : (15 / (Real.pi ^ 4 * ξ ^ 4)) *
      (∑ ℓ ∈ Finset.Icc 1 Lmax, (2 * (ℓ : ℝ) + 1) * ∫ x in (a ℓ)..x_hi, planckWeight ξ x) ≤
      PsiNonMag ξ := by
    unfold PsiNonMag
    have hsum := summable_psiNonMag_terms hξ0
    have hterm_ge : ∀ n ∈ Finset.range Lmax,
        2 * ((2 * ((n + 1 : ℕ) : ℝ) + 1) * ∫ x in (a (n + 1))..x_hi, planckWeight ξ x) ≤
        (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TM) +
           channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TE)) := by
      intro n hn
      have hmem : n + 1 ∈ Finset.Icc 1 Lmax := Finset.mem_Icc.mpr ⟨Nat.succ_pos n, Finset.mem_range.mp hn⟩
      have hTE := (hfeas_each (n + 1) hmem).2.2
      have hTM : channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TE) ≤
          channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TM) := by
        simp only [budgetNonMag]
        refine channelOpt_mono_B (n + 1) hξ0 (by positivity) ?_
        refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
        push_cast; linarith
      simp only [budgetNonMag] at hTM ⊢
      have hdeg : 0 ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      nlinarith
    have hsum_le : (∑ n ∈ Finset.range Lmax,
        (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TM) +
           channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TE))) ≤
        ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TM) +
           channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TE)) :=
      hsum.sum_le_tsum (Finset.range Lmax) (fun n _ => by
        have h1 := channelOpt_nonneg (n + 1) hξ0 (B := budgetNonMag (n + 1) Polarization.TM)
          (by unfold budgetNonMag; positivity)
        have h2 := channelOpt_nonneg (n + 1) hξ0 (B := budgetNonMag (n + 1) Polarization.TE)
          (by unfold budgetNonMag; positivity)
        exact mul_nonneg (by positivity) (add_nonneg h1 h2))
    have hbij : (∑ ℓ ∈ Finset.Icc 1 Lmax, (2 * (ℓ : ℝ) + 1) * ∫ x in (a ℓ)..x_hi, planckWeight ξ x) =
        ∑ n ∈ Finset.range Lmax, (2 * ((n + 1 : ℕ) : ℝ) + 1) * ∫ x in (a (n + 1))..x_hi, planckWeight ξ x := by
      symm
      refine Finset.sum_bij (fun n _ => n + 1) (fun n hn => Finset.mem_Icc.mpr ⟨Nat.succ_pos n, Finset.mem_range.mp hn⟩)
        (fun _ _ _ _ h => by omega)
        (fun ℓ hℓ => ⟨ℓ - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hℓ; omega),
          by have := Finset.mem_Icc.mp hℓ; omega⟩) (fun _ _ => rfl)
    have h2sum : 2 * (∑ ℓ ∈ Finset.Icc 1 Lmax, (2 * (ℓ : ℝ) + 1) * ∫ x in (a ℓ)..x_hi, planckWeight ξ x) ≤
        ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TM) +
           channelOpt (n + 1) ξ (budgetNonMag (n + 1) Polarization.TE)) := by
      rw [hbij, Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum hterm_ge) hsum_le
    have hmul := mul_le_mul_of_nonneg_left h2sum (by positivity : 0 ≤ 15 / (2 * Real.pi ^ 4 * ξ ^ 4))
    refine le_trans (le_of_eq ?_) hmul
    ring
  -- Apply psiNonMag_lower_integral_bound
  have hint_lb := psiNonMag_lower_integral_bound hε0 hε1 hξ100 hL1_ge1 h2x_cut
    (by simp only [x_hi_cut]; nlinarith) hx_lo_le_cut
    (by simp only [x_hi_cut]; nlinarith) hlog_lo
    (fun ℓ hℓ => (hfeas_each ℓ hℓ).1) (fun ℓ hℓ => (hfeas_each ℓ hℓ).2.1)
    (fun ℓ hℓ => (holv ℓ (le_trans hL1_ge_L0 hℓ)).2.1)
  have hpref_pos : 0 < 15 / (Real.pi ^ 4 * ξ ^ 4) := by positivity
  have hPsi_lb := le_trans (mul_le_mul_of_nonneg_left hint_lb hpref_pos.le) hPsi_ge
  have hexp_cut : Real.exp (-x_hi_cut / (4 * ξ)) = ξ ^ (-(2 : ℝ)) := by
    have harg : -x_hi_cut / (4 * ξ) = -(2 : ℝ) * Real.log ξ := by
      simp only [x_hi_cut]; field_simp [hξ0.ne']; ring
    rw [harg, Real.rpow_def_of_pos hξ0]
    congr 1; ring
  rw [hexp_cut] at hPsi_lb
  exact psiNonMag_lower_algebra hε0 hε1 hξ100 (by positivity) hx_lo_le4 herr hPsi_lb

/-! ### Section 6: Theorem 3 Part (iv) and Global Boundedness (`BddAbove`) -/

/-- **Theorem 3 Part (iv) (`thm:psi`, Exact Macroscopic Airy-Caustic Recovery)**:
Assuming only `hOlver : OlverAiryInput`, both `PsiGen` and `PsiNonMag` satisfy
`(Ψ(ξ) - 1) / (ξ^{-2/3} (ln ξ)^{2/3}) → C_Airy` as `ξ → ∞`. -/
theorem thm3_airy_limit (hOlver : OlverAiryInput) :
    Tendsto (fun ξ : ℝ => (PsiGen ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 CAiry) ∧
    Tendsto (fun ξ : ℝ => (PsiNonMag ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 CAiry) := by
  -- Helper: show both ratios lie in (CAiry - η, CAiry + η) eventually for every η > 0
  have hboth : ∀ η : ℝ, 0 < η →
      ∀ᶠ ξ : ℝ in atTop,
        CAiry - η < (PsiNonMag ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) ∧
        (PsiGen ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) < CAiry + η := by
    intro η hη
    -- Continuity of upper and lower prefactors at ε = 0
    have hup_lim : Tendsto
        (fun ε : ℝ => (1 - ε) ^ (-(1 / 3 : ℝ)) * (1 + ε) ^ (4 / 3 : ℝ) * CAiry + ε)
        (𝓝[>] (0 : ℝ)) (𝓝 CAiry) := by
      have hcont : ContinuousAt
          (fun ε : ℝ => (1 - ε) ^ (-(1 / 3 : ℝ)) * (1 + ε) ^ (4 / 3 : ℝ) * CAiry + ε) 0 := by
        have h1 : ContinuousAt (fun ε : ℝ => (1 - ε) ^ (-(1 / 3 : ℝ))) 0 :=
          (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
        have h2 : ContinuousAt (fun ε : ℝ => (1 + ε) ^ (4 / 3 : ℝ)) 0 :=
          (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
        exact ((h1.mul h2).mul continuousAt_const).add continuousAt_id
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hlo_lim : Tendsto
        (fun ε : ℝ => (1 - ε) ^ (4 / 3 : ℝ) * CAiry - ε)
        (𝓝[>] (0 : ℝ)) (𝓝 CAiry) := by
      have hcont : ContinuousAt (fun ε : ℝ => (1 - ε) ^ (4 / 3 : ℝ) * CAiry - ε) 0 := by
        have h1 : ContinuousAt (fun ε : ℝ => (1 - ε) ^ (4 / 3 : ℝ)) 0 :=
          (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
        exact (h1.mul continuousAt_const).sub continuousAt_id
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hev_eps : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ε < 1 / 4 ∧
        (1 - ε) ^ (-(1 / 3 : ℝ)) * (1 + ε) ^ (4 / 3 : ℝ) * CAiry + ε < CAiry + η ∧
        CAiry - η < (1 - ε) ^ (4 / 3 : ℝ) * CAiry - ε := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
        hup_lim.eventually (gt_mem_nhds (by linarith : CAiry < CAiry + η)),
        hlo_lim.eventually (lt_mem_nhds (by linarith : CAiry - η < CAiry))] with ε h1 h2 h3 h4
      exact ⟨h1, h2.2, h3, h4⟩
    obtain ⟨ε, hε0, hε1, hup_lt, hlo_gt⟩ := hev_eps.exists
    filter_upwards [psiGen_upper_eps hOlver ε hε0 hε1, psiNonMag_lower_eps hOlver ε hε0 hε1] with ξ hup hlo
    exact ⟨lt_of_lt_of_le hlo_gt hlo, lt_of_le_of_lt hup hup_lt⟩
  constructor
  · rw [Metric.tendsto_atTop]
    intro η hη
    have hev : ∀ᶠ ξ : ℝ in atTop,
        dist ((PsiGen ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ))) CAiry < η := by
      filter_upwards [hboth η hη, eventually_ge_atTop (10 : ℝ)] with ξ ⟨hlo, hup⟩ h10
      have hξ0 : 0 < ξ := by linarith
      have hlog0 : 0 < Real.log ξ := Real.log_pos (by linarith)
      have hden_pos : 0 < ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) := by positivity
      have hord : (PsiNonMag ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) ≤
          (PsiGen ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) :=
        div_le_div_of_nonneg_right (sub_le_sub_right (PsiNonMag_le_PsiGen hξ0) 1) hden_pos.le
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [eventually_atTop] at hev
    exact hev
  · rw [Metric.tendsto_atTop]
    intro η hη
    have hev : ∀ᶠ ξ : ℝ in atTop,
        dist ((PsiNonMag ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ))) CAiry < η := by
      filter_upwards [hboth η hη, eventually_ge_atTop (10 : ℝ)] with ξ ⟨hlo, hup⟩ h10
      have hξ0 : 0 < ξ := by linarith
      have hlog0 : 0 < Real.log ξ := Real.log_pos (by linarith)
      have hden_pos : 0 < ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) := by positivity
      have hord : (PsiNonMag ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) ≤
          (PsiGen ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) :=
        div_le_div_of_nonneg_right (sub_le_sub_right (PsiNonMag_le_PsiGen hξ0) 1) hden_pos.le
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [eventually_atTop] at hev
    exact hev

/-- Helper: a continuous function on `(0, ∞)` with finite limits at `0⁺` and `+∞` is bounded above. -/
private lemma bddAbove_of_continuousOn_Ioi {f : ℝ → ℝ} {L0 Linf : ℝ}
    (hCont : ContinuousOn f (Ioi (0 : ℝ)))
    (hZero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L0))
    (hInf : Tendsto f atTop (𝓝 Linf)) :
    BddAbove (f '' Ioi (0 : ℝ)) := by
  have ha_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x ≤ L0 + 1 :=
    hZero.eventually (eventually_le_nhds (by linarith : L0 < L0 + 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ha_ev
  obtain ⟨δ, hδ, hδ_le⟩ := ha_ev
  set a : ℝ := δ / 2 with ha_def
  have ha_pos : 0 < a := half_pos hδ
  have hsmall : ∀ x : ℝ, 0 < x → x < a → f x ≤ L0 + 1 := by
    intro x hx hxa
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx]
      linarith [ha_def, half_lt_self hδ]
    exact hδ_le hdist hx
  have hb_ev : ∀ᶠ x in atTop, f x ≤ Linf + 1 :=
    hInf.eventually (eventually_le_nhds (by linarith : Linf < Linf + 1))
  rw [eventually_atTop] at hb_ev
  obtain ⟨B, hB⟩ := hb_ev
  set b : ℝ := max B a
  have hab : a ≤ b := le_max_right B a
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha_pos hx.1
  have hcomp : IsCompact (f '' Icc a b) := isCompact_Icc.image_of_continuousOn (hCont.mono hsub)
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  refine ⟨max (max (L0 + 1) (Linf + 1)) M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases h1 : x < a
  · exact le_trans (hsmall x hx h1) (le_trans (le_max_left _ _) (le_max_left _ _))
  · by_cases h2 : b < x
    · exact le_trans (hB x (le_trans (le_max_left B a) h2.le))
        (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans (hM ⟨x, ⟨not_lt.mp h1, not_lt.mp h2⟩, rfl⟩) (le_max_right _ _)

/-- **Theorem 3 Global Boundedness (`BddAbove` of `PsiGen` and `PsiNonMag` on `(0, ∞)`)**:
Follows from continuity on `(0, ∞)`, `Ψ(0⁺) = 0`, and `Ψ(∞) = 1` (implied by `thm3_airy_limit`). -/
theorem thm3_bddAbove
    (hContGen : ContinuousOn PsiGen (Ioi (0 : ℝ)))
    (hContNM : ContinuousOn PsiNonMag (Ioi (0 : ℝ)))
    (hZeroGen : Tendsto PsiGen (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hZeroNM : Tendsto PsiNonMag (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hOlver : OlverAiryInput) :
    BddAbove (PsiGen '' Ioi (0 : ℝ)) ∧ BddAbove (PsiNonMag '' Ioi (0 : ℝ)) := by
  obtain ⟨hAiryGen, hAiryNM⟩ := thm3_airy_limit hOlver
  have hscale : Tendsto (fun ξ : ℝ => ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_log_rpow_mul_rpow_neg (p := 2 / 3) (q := 2 / 3) (by norm_num) (by norm_num)
    refine h.congr (fun ξ => mul_comm _ _)
  have hInf_of_airy : ∀ (Ψ : ℝ → ℝ),
      Tendsto (fun ξ : ℝ => (Ψ ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ))) atTop (𝓝 CAiry) →
      Tendsto Ψ atTop (𝓝 1) := by
    intro Ψ hAiry
    have hprod : Tendsto (fun ξ : ℝ =>
        1 + ((Ψ ξ - 1) / (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ))) *
          (ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hAiry.mul hscale)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with ξ h10
    have hξ0 : 0 < ξ := by linarith
    have hlog0 : 0 < Real.log ξ := Real.log_pos (by linarith)
    have hden_ne : ξ ^ (-(2 / 3 : ℝ)) * (Real.log ξ) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hden_ne]; ring
  exact ⟨bddAbove_of_continuousOn_Ioi hContGen hZeroGen (hInf_of_airy PsiGen hAiryGen),
         bddAbove_of_continuousOn_Ioi hContNM hZeroNM (hInf_of_airy PsiNonMag hAiryNM)⟩

end FiniteStefanBoltzmann
