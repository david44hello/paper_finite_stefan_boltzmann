-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FiniteStefanBoltzmann.Defs
public import FiniteStefanBoltzmann.Proofs.Lemma1Hankel
public import FiniteStefanBoltzmann.Proofs.PlanckIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-!
# Proof of Theorem 5 (`thm:twobody`, Nonequilibrium Radiative Exchange and Two-Body Far-Field Ceiling)

Complete proof of all parts of Theorem 5 from `OlverAiryInput`:
- Part (i-a): Equilibrium vanishing, Herglotz--Chu and unified Purcell bath ceilings,
  entropy production, and reverse-ordering bound.
- Part (i-b): Linear-response radiative conductance `HasDerivAt`, Herglotz--Chu ceiling,
  large-`ξ` limit `Ψ_G → 1`, and exact small-`ξ` `M_6` slopes (including unified `PsiGUnifDual`).
- Part (i-c): All-`ξ` unified Purcell conductance ceiling under `Π / 2 ≤ 2π`.
- Part (ii-a): Two-body far-field finiteness, summability, and Cauchy--Schwarz / Minkowski bound.
- Part (ii-b): Floor-cutoff admissibility and uniform macroscopic recovery `1 + O(ξ_min^{-1/3} (ln ξ_min)^{1/3})`.
- Part (ii-c): Subwavelength co-resonant ceilings (`M_4'`, cold-receiver `M_3`, and non-magnetic `(2+√3)/6`).
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology ENNReal
open Filter MeasureTheory Set

/-! ### Section 1: Channel Enumeration, Optimization Bounds, and Kernel Helpers -/

private instance instFintypePolarization : Fintype Polarization where
  elems := {Polarization.TM, Polarization.TE}
  complete p := by cases p <;> simp

private lemma budget_pos {B : ℕ → Polarization → ℝ}
    (hB : B = budgetGen ∨ B = budgetNonMag) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : Polarization) :
    0 < B ℓ p := by
  rcases hB with rfl | rfl
  · unfold budgetGen; positivity
  · cases p <;> simp only [budgetNonMag] <;> positivity

private lemma budget_le_pi_div {B : ℕ → Polarization → ℝ}
    (hB : B = budgetGen ∨ B = budgetNonMag) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : Polarization) :
    B ℓ p ≤ Real.pi / (ℓ : ℝ) := by
  rcases hB with rfl | rfl
  · exact le_refl _
  · cases p
    · exact le_refl _
    · simp only [budgetNonMag]
      refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith

private lemma pi_div_two_ell_add_one_le_budget {B : ℕ → Polarization → ℝ}
    (hB : B = budgetGen ∨ B = budgetNonMag) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : Polarization) :
    Real.pi / (2 * (ℓ : ℝ) + 1) ≤ B ℓ p := by
  rcases hB with rfl | rfl
  · unfold budgetGen
    refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
    have : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
    linarith
  · cases p
    · simp only [budgetNonMag]
      refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
      have : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
      linarith
    · exact le_refl _

/-- Equivalence between `MultipoleChannel` and a sigma type indexed by `n = ℓ - 1`,
azimuthal index `m` in `[-n-1, n+1]`, and polarization. -/
private def multipoleEquiv :
    MultipoleChannel ≃ Σ n : ℕ, {m : ℤ // m ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)} × Polarization where
  toFun α :=
    ⟨α.ell - 1,
      ⟨⟨α.m, Finset.mem_Icc.mpr ⟨by
          have h1 : (α.m.natAbs : ℤ) ≤ α.ell := by exact_mod_cast α.m_le
          have h2 := α.ell_pos
          omega, by
          have h1 : (α.m.natAbs : ℤ) ≤ α.ell := by exact_mod_cast α.m_le
          have h2 := α.ell_pos
          omega⟩⟩, α.pol⟩⟩
  invFun s :=
    ⟨s.1 + 1, Nat.succ_pos s.1, s.2.1.1, by
      have h := Finset.mem_Icc.mp s.2.1.2
      omega, s.2.2⟩
  left_inv α := by
    cases α with
    | mk ell ell_pos m m_le pol =>
      simp only [Nat.sub_add_cancel ell_pos]
  right_inv s := by
    rcases s with ⟨n, ⟨⟨m, hm⟩, p⟩⟩
    rfl

private instance instCountableMultipoleChannel : Countable MultipoleChannel :=
  Countable.of_equiv _ multipoleEquiv.symm

private lemma card_Icc_neg_succ (n : ℕ) :
    (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).card = 2 * (n + 1) + 1 := by
  rw [Int.card_Icc]
  omega

/-- Rewriting an `ℝ≥0∞` `tsum` over `MultipoleChannel` by grouping over `n = ℓ - 1`. -/
private lemma tsum_multipole_ennreal (f : MultipoleChannel → ℝ≥0∞) :
    (∑' α : MultipoleChannel, f α) =
      ∑' n : ℕ,
        ∑ m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
          (f ⟨n + 1, Nat.succ_pos n, m.1, by
              have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩ +
           f ⟨n + 1, Nat.succ_pos n, m.1, by
              have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩) := by
  rw [← multipoleEquiv.symm.tsum_eq, tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, Fintype.sum_prod_type]
  have hpol : ∀ m : {m : ℤ // m ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)},
      (∑ p : Polarization, f (multipoleEquiv.symm ⟨n, m, p⟩)) =
        f (multipoleEquiv.symm ⟨n, m, Polarization.TM⟩) +
        f (multipoleEquiv.symm ⟨n, m, Polarization.TE⟩) := by
    intro m
    have huniv : (Finset.univ : Finset Polarization) = {Polarization.TM, Polarization.TE} := rfl
    rw [huniv, Finset.sum_pair (by decide)]
  simp_rw [hpol]
  rfl

/-- Comparing a nonnegative channel series against a degree-and-polarization-only upper bound. -/
private lemma summable_and_tsum_multipole_le
    {f : MultipoleChannel → ℝ} {g : ℕ → Polarization → ℝ}
    (hf_nn : ∀ α, 0 ≤ f α)
    (hfg : ∀ α, f α ≤ g α.ell α.pol)
    (hg_sum : Summable (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (g (n + 1) Polarization.TM + g (n + 1) Polarization.TE))) :
    Summable f ∧
      (∑' α : MultipoleChannel, f α) ≤
        ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (g (n + 1) Polarization.TM + g (n + 1) Polarization.TE) := by
  have hg_nn : ∀ n : ℕ, 0 ≤ (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (g (n + 1) Polarization.TM + g (n + 1) Polarization.TE) := fun n => by
    have h1 := le_trans (hf_nn ⟨n + 1, Nat.succ_pos n, 0, by simp, Polarization.TM⟩)
      (hfg ⟨n + 1, Nat.succ_pos n, 0, by simp, Polarization.TM⟩)
    have h2 := le_trans (hf_nn ⟨n + 1, Nat.succ_pos n, 0, by simp, Polarization.TE⟩)
      (hfg ⟨n + 1, Nat.succ_pos n, 0, by simp, Polarization.TE⟩)
    positivity
  have henn : (∑' α : MultipoleChannel, ENNReal.ofReal (f α)) ≤
      ENNReal.ofReal (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (g (n + 1) Polarization.TM + g (n + 1) Polarization.TE)) := by
    rw [tsum_multipole_ennreal, ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum]
    refine tsum_le_tsum fun n => ?_
    have hterm : ∀ m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
        ENNReal.ofReal (f ⟨n + 1, Nat.succ_pos n, m.1, by
            have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩) +
        ENNReal.ofReal (f ⟨n + 1, Nat.succ_pos n, m.1, by
            have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩) ≤
        ENNReal.ofReal (g (n + 1) Polarization.TM + g (n + 1) Polarization.TE) := by
      intro m _
      rw [← ENNReal.ofReal_add (hf_nn _) (hf_nn _)]
      exact ENNReal.ofReal_le_ofReal (add_le_add (hfg _) (hfg _))
    calc ∑ m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
            (ENNReal.ofReal (f ⟨n + 1, Nat.succ_pos n, m.1, by
              have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩) +
             ENNReal.ofReal (f ⟨n + 1, Nat.succ_pos n, m.1, by
              have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩))
        ≤ ∑ _m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
            ENNReal.ofReal (g (n + 1) Polarization.TM + g (n + 1) Polarization.TE) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).card : ℝ≥0∞) *
            ENNReal.ofReal (g (n + 1) Polarization.TM + g (n + 1) Polarization.TE) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ = ENNReal.ofReal ((2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (g (n + 1) Polarization.TM + g (n + 1) Polarization.TE)) := by
          rw [card_Icc_neg_succ, ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← ENNReal.ofReal_natCast]
          congr 1
          push_cast; ring
  have hlt : (∑' α : MultipoleChannel, ENNReal.ofReal (f α)) < ⊤ :=
    lt_of_le_of_lt henn ENNReal.ofReal_lt_top
  have hsum : Summable f :=
    ENNReal.summable_toReal hlt.ne |>.congr fun α => ENNReal.toReal_ofReal (hf_nn α)
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hsum] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hg_nn)).mp henn

/-- Exact channel count for `1 ≤ ℓ ≤ L`: `∑_{n=0}^{L-1} 2(2(n+1)+1) = 2 L (L + 2)`. -/
private lemma sum_two_mul_two_ell_add_one (L : ℕ) :
    (∑ n ∈ Finset.range L, 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)) =
      2 * (L : ℝ) * ((L : ℝ) + 2) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

/-- Push an a.e. property on `Ioi 0` through positive scaling `x ↦ c * x`. -/
private lemma ae_Ioi_comp_mul_left {P : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (hP : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), P x) :
    ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), P (c * x) := by
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hP ⊢
  have hpre : {x : ℝ | ¬ (x ∈ Ioi (0 : ℝ) → P (c * x))} =
      (fun x : ℝ => c * x) ⁻¹' {y : ℝ | ¬ (y ∈ Ioi (0 : ℝ) → P y)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    constructor
    · intro h h1
      exact h fun _ => h1 (mul_pos hc (by nlinarith))
    · intro h h1
      exact h fun hx => h1 (by nlinarith)
  rw [hpre, Real.volume_preimage_mul_left hc.ne', hP, mul_zero]

/-- Universal a.e. measurability of a countable `tsum` of a.e.-nonnegative measurable real functions. -/
private lemma aemeasurable_tsum_real_of_nonneg {ι : Type*} [Countable ι]
    {μ : Measure ℝ} {f : ι → ℝ → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x) :
    AEMeasurable (fun x => ∑' i : ι, f i x) μ := by
  have hmeas_enn : Measurable (fun x => (∑' i : ι, ENNReal.ofReal (f i x)).toReal) :=
    (Measurable.tsum fun i => (hf_meas i).ennreal_ofReal).ennreal_toReal
  refine hmeas_enn.aemeasurable.congr ?_
  have hall : ∀ᵐ x ∂μ, ∀ i : ι, 0 ≤ f i x := ae_all_iff.mpr hf_nn
  filter_upwards [hall] with x hx
  by_cases hsum : Summable (fun i : ι => f i x)
  · rw [← ENNReal.ofReal_tsum_of_nonneg hx hsum, ENNReal.toReal_ofReal (tsum_nonneg hx)]
  · rw [tsum_eq_zero_of_not_summable hsum]
    have htop : (∑' i : ι, ENNReal.ofReal (f i x)) = ⊤ := by
      by_contra hne
      apply hsum
      exact (ENNReal.summable_toReal hne).congr fun i => ENNReal.toReal_ofReal (hx i)
    rw [htop, ENNReal.toReal_top]

/-- The algebraic inequality `e ≤ 2 (1 - √(1 - e))` for `e ∈ [0, 1]`. -/
private lemma le_two_mul_one_sub_sqrt_one_sub {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    e ≤ 2 * (1 - Real.sqrt (1 - e)) := by
  have hsq : Real.sqrt (1 - e) ^ 2 = 1 - e := Real.sq_sqrt (by linarith)
  have hle : Real.sqrt (1 - e) ≤ 1 := by
    calc Real.sqrt (1 - e) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hnn : 0 ≤ Real.sqrt (1 - e) := Real.sqrt_nonneg _
  nlinarith

private lemma zero_isFeasibleSpectrum (ℓ : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    IsFeasibleSpectrum ℓ B (fun _ => 0) := by
  refine ⟨measurable_const, Eventually.of_forall fun _ => ⟨le_refl _, zero_le_one⟩, ?_, ?_⟩
  · simp [sub_zero, Real.sqrt_one, sub_self, mul_zero]
  · simpa [sub_zero, Real.sqrt_one, sub_self, mul_zero] using hB

private lemma channelOptWeight_nonneg (ℓ : ℕ) (w : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : BddAbove {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
      IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) ∧
      val = ∫ x in Ioi (0 : ℝ), w x * e x}) :
    0 ≤ channelOptWeight ℓ w B := by
  unfold channelOptWeight
  refine le_csSup hbdd ?_
  exact ⟨fun _ => 0, zero_isFeasibleSpectrum ℓ hB, by simp, by simp⟩

private lemma channelOptPenalizedWeight_nonneg (ℓ : ℕ) (w : ℝ → ℝ) (muP : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : BddAbove {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
      IntegrableOn (fun x : ℝ => w x * e x -
        muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x))) (Ioi (0 : ℝ)) ∧
      val = ∫ x in Ioi (0 : ℝ), (w x * e x -
        muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e x)))}) :
    0 ≤ channelOptPenalizedWeight ℓ w muP B := by
  unfold channelOptPenalizedWeight
  refine le_csSup hbdd ?_
  refine ⟨fun _ => 0, zero_isFeasibleSpectrum ℓ hB, ?_, ?_⟩
  · simp [mul_zero, sub_zero, Real.sqrt_one, sub_self]
  · simp

/-- General split upper bound for `channelOptWeight ℓ w B`:
if `0 ≤ w x` on `(0, ∞)`, `w x ≤ M * hankelSq ℓ x` on `(0, a]`, and `w` is integrable on `(a, ∞)`,
then every feasible `e` has `w * e` integrable and
`∫ w * e ≤ 2 * M * B + ∫_{Ioi a} w` (hence `channelOptWeight ℓ w B ≤ 2 * M * B + ∫_{Ioi a} w`). -/
private lemma channelOptWeight_split_le {ℓ : ℕ} {w : ℝ → ℝ} {B a M : ℝ}
    (hB : 0 ≤ B) (ha : 0 < a) (hM : 0 ≤ M)
    (hw_meas : AEMeasurable w (volume.restrict (Ioi (0 : ℝ))))
    (hw_nn : ∀ x, 0 < x → 0 ≤ w x)
    (hw_low : ∀ x, 0 < x → x ≤ a → w x ≤ M * hankelSq ℓ x)
    (hw_high : IntegrableOn w (Ioi a)) :
    (∀ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e →
      IntegrableOn (fun x => w x * e x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), w x * e x) ≤ 2 * M * B + ∫ x in Ioi a, w x) ∧
    0 ≤ channelOptWeight ℓ w B ∧
    channelOptWeight ℓ w B ≤ 2 * M * B + ∫ x in Ioi a, w x := by
  have hsub_ioc : Ioc (0 : ℝ) a ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hdom_fe : ∀ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e →
      IntegrableOn (fun x => w x * e x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), w x * e x) ≤ 2 * M * B + ∫ x in Ioi a, w x := by
    intro e ⟨he_meas, he_ae, he_int, he_le⟩
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) := Ioc_disjoint_Ioi_same
    have hint_low : IntegrableOn (fun x => w x * e x) (Ioc (0 : ℝ) a) := by
      have hdom : IntegrableOn (fun x => 2 * M * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x)))) (Ioc (0 : ℝ) a) :=
        (he_int.mono_set hsub_ioc).const_mul (2 * M)
      refine hdom.mono' ((hw_meas.mono_set hsub_ioc).mul he_meas.aemeasurable).aestronglyMeasurable ?_
      have hae' : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) a)), 0 ≤ e x ∧ e x ≤ 1 :=
        ae_restrict_of_ae_restrict_of_subset hsub_ioc he_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae'] with x hx ⟨he0, he1⟩
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn x hx.1) he0)]
      calc w x * e x
          ≤ (M * hankelSq ℓ x) * (2 * (1 - Real.sqrt (1 - e x))) :=
            mul_le_mul (hw_low x hx.1 hx.2) (le_two_mul_one_sub_sqrt_one_sub he0 he1)
              he0 (mul_nonneg hM (by unfold hankelSq; positivity))
        _ = 2 * M * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by ring
    have hint_high : IntegrableOn (fun x => w x * e x) (Ioi a) := by
      refine hw_high.mono' ((hw_meas.mono_set (Ioi_subset_Ioi ha.le)).mul he_meas.aemeasurable).aestronglyMeasurable ?_
      have hae' : ∀ᵐ x ∂(volume.restrict (Ioi a)), 0 ≤ e x ∧ e x ≤ 1 :=
        ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ha.le) he_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae'] with x hx ⟨he0, he1⟩
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn x (lt_trans ha hx)) he0)]
      calc w x * e x ≤ w x * 1 := mul_le_mul_of_nonneg_left he1 (hw_nn x (lt_trans ha hx))
        _ = w x := mul_one _
    have hint_all : IntegrableOn (fun x => w x * e x) (Ioi (0 : ℝ)) := by
      rw [hsplit]; exact hint_low.union hint_high
    refine ⟨hint_all, ?_⟩
    have hadd : (∫ x in Ioi (0 : ℝ), w x * e x) =
        (∫ x in Ioc (0 : ℝ) a, w x * e x) + (∫ x in Ioi a, w x * e x) := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_low hint_high]
    rw [hadd]
    have h1 : (∫ x in Ioc (0 : ℝ) a, w x * e x) ≤ 2 * M * B := by
      have hle1 : (∫ x in Ioc (0 : ℝ) a, w x * e x) ≤
          ∫ x in Ioc (0 : ℝ) a, 2 * M * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
        refine setIntegral_mono_ae_restrict hint_low
          ((he_int.mono_set hsub_ioc).const_mul (2 * M)) ?_
        have hae' : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) a)), 0 ≤ e x ∧ e x ≤ 1 :=
          ae_restrict_of_ae_restrict_of_subset hsub_ioc he_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hae'] with x hx ⟨he0, he1⟩
        calc w x * e x
            ≤ (M * hankelSq ℓ x) * (2 * (1 - Real.sqrt (1 - e x))) :=
              mul_le_mul (hw_low x hx.1 hx.2) (le_two_mul_one_sub_sqrt_one_sub he0 he1)
                he0 (mul_nonneg hM (by unfold hankelSq; positivity))
          _ = 2 * M * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by ring
      have hle2 : (∫ x in Ioc (0 : ℝ) a, hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) ≤
          ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) := by
        refine setIntegral_mono_set he_int ?_ (Eventually.of_forall hsub_ioc)
        filter_upwards [he_ae] with x ⟨he0, _⟩
        have hsq : Real.sqrt (1 - e x) ≤ 1 := by
          calc Real.sqrt (1 - e x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
            _ = 1 := Real.sqrt_one
        exact mul_nonneg (by unfold hankelSq; positivity) (by linarith)
      calc (∫ x in Ioc (0 : ℝ) a, w x * e x)
          ≤ 2 * M * ∫ x in Ioc (0 : ℝ) a, hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) := by
            rwa [integral_const_mul] at hle1
        _ ≤ 2 * M * ∫ x in Ioi (0 : ℝ), hankelSq ℓ x * (1 - Real.sqrt (1 - e x)) :=
            mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ ≤ 2 * M * B := mul_le_mul_of_nonneg_left he_le (by positivity)
    have h2 : (∫ x in Ioi a, w x * e x) ≤ ∫ x in Ioi a, w x := by
      refine setIntegral_mono_ae_restrict hint_high hw_high ?_
      have hae' : ∀ᵐ x ∂(volume.restrict (Ioi a)), 0 ≤ e x ∧ e x ≤ 1 :=
        ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ha.le) he_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae'] with x hx ⟨_, he1⟩
      calc w x * e x ≤ w x * 1 := mul_le_mul_of_nonneg_left he1 (hw_nn x (lt_trans ha hx))
        _ = w x := mul_one _
    exact add_le_add h1 h2
  have hbdd : BddAbove {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
      IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) ∧
      val = ∫ x in Ioi (0 : ℝ), w x * e x} :=
    ⟨2 * M * B + ∫ x in Ioi a, w x, by
      rintro _ ⟨e, he, _, rfl⟩; exact (hdom_fe e he).2⟩
  refine ⟨hdom_fe, channelOptWeight_nonneg ℓ w hB hbdd, ?_⟩
  unfold channelOptWeight
  refine csSup_le ⟨0, fun _ => 0, zero_isFeasibleSpectrum ℓ hB, by simp, by simp⟩ ?_
  rintro _ ⟨e, he, _, rfl⟩
  exact (hdom_fe e he).2

/-- Global ratio upper bound for `channelOptWeight ℓ w B` without splitting. -/
private lemma channelOptWeight_global_le {ℓ : ℕ} {w : ℝ → ℝ} {B M : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hw_meas : AEMeasurable w (volume.restrict (Ioi (0 : ℝ))))
    (hw_nn : ∀ x, 0 < x → 0 ≤ w x)
    (hw_le : ∀ x, 0 < x → w x ≤ M * hankelSq ℓ x) :
    (∀ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e →
      IntegrableOn (fun x => w x * e x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), w x * e x) ≤ 2 * M * B) ∧
    0 ≤ channelOptWeight ℓ w B ∧
    channelOptWeight ℓ w B ≤ 2 * M * B := by
  have hdom_fe : ∀ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e →
      IntegrableOn (fun x => w x * e x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), w x * e x) ≤ 2 * M * B := by
    intro e ⟨he_meas, he_ae, he_int, he_le⟩
    have hint : IntegrableOn (fun x => w x * e x) (Ioi (0 : ℝ)) := by
      refine (he_int.const_mul (2 * M)).mono'
        (hw_meas.mul he_meas.aemeasurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, he_ae] with x hx ⟨he0, he1⟩
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn x hx) he0)]
      calc w x * e x
          ≤ (M * hankelSq ℓ x) * (2 * (1 - Real.sqrt (1 - e x))) :=
            mul_le_mul (hw_le x hx) (le_two_mul_one_sub_sqrt_one_sub he0 he1)
              he0 (mul_nonneg hM (by unfold hankelSq; positivity))
        _ = 2 * M * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by ring
    refine ⟨hint, ?_⟩
    have hle1 : (∫ x in Ioi (0 : ℝ), w x * e x) ≤
        ∫ x in Ioi (0 : ℝ), 2 * M * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by
      refine setIntegral_mono_ae_restrict hint (he_int.const_mul (2 * M)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, he_ae] with x hx ⟨he0, he1⟩
      calc w x * e x
          ≤ (M * hankelSq ℓ x) * (2 * (1 - Real.sqrt (1 - e x))) :=
            mul_le_mul (hw_le x hx) (le_two_mul_one_sub_sqrt_one_sub he0 he1)
              he0 (mul_nonneg hM (by unfold hankelSq; positivity))
        _ = 2 * M * (hankelSq ℓ x * (1 - Real.sqrt (1 - e x))) := by ring
    rw [integral_const_mul] at hle1
    exact le_trans hle1 (mul_le_mul_of_nonneg_left he_le (by positivity))
  have hbdd : BddAbove {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
      IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) ∧
      val = ∫ x in Ioi (0 : ℝ), w x * e x} :=
    ⟨2 * M * B, by rintro _ ⟨e, he, _, rfl⟩; exact (hdom_fe e he).2⟩
  refine ⟨hdom_fe, channelOptWeight_nonneg ℓ w hB hbdd, ?_⟩
  unfold channelOptWeight
  refine csSup_le ⟨0, fun _ => 0, zero_isFeasibleSpectrum ℓ hB, by simp, by simp⟩ ?_
  rintro _ ⟨e, he, _, rfl⟩
  exact (hdom_fe e he).2

private lemma factorial_le_doubleFactorial (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Nat.factorial ℓ ≤ Nat.doubleFactorial (2 * ℓ - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  clear hℓ
  induction k with
  | zero => decide
  | succ m ih =>
    have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
    rw [h1, Nat.doubleFactorial_add_two, Nat.factorial_succ]
    have hle : m + 1 + 1 ≤ 2 * (m + 1) - 1 + 2 := by omega
    exact Nat.mul_le_mul hle ih

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (Nat.factorial n : ℝ) ≤ Real.exp x := by
  simpa using Real.sum_le_exp_of_nonneg hx (n + 1) |> le_trans
    (Finset.single_le_sum (f := fun k => x ^ k / (Nat.factorial k : ℝ))
      (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- Universal exponential decay of `channelOptWeight (n+1) w B` for any weight bounded by
`C0 * x^{-2} * exp(-α * x)` on `(0, ∞)`. -/
private lemma channelOptWeight_exp_decay {w : ℝ → ℝ} {C0 α : ℝ}
    (hC0 : 0 ≤ C0) (hα : 0 < α)
    (hw_meas : AEMeasurable w (volume.restrict (Ioi (0 : ℝ))))
    (hw_nn : ∀ x, 0 < x → 0 ≤ w x)
    (hw_bound : ∀ x, 0 < x → w x ≤ C0 * x ^ (-(2 : ℤ)) * Real.exp (-α * x))
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {B : ℝ} (hB : 0 ≤ B) :
    (∀ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e →
      IntegrableOn (fun x => w x * e x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), w x * e x) ≤ channelOptWeight ℓ w B) ∧
    0 ≤ channelOptWeight ℓ w B ∧
    channelOptWeight ℓ w B ≤
      2 * C0 * B * (Real.exp 1 / 4) ^ ℓ + (16 * C0 / α) * Real.exp (-(α / 4) * (ℓ : ℝ)) := by
  set a : ℝ := (ℓ : ℝ) / 4
  have ha : 0 < a := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  have hM_bound : ∀ x, 0 < x → x ≤ a →
      w x ≤ (C0 * (Real.exp 1 / 4) ^ ℓ) * hankelSq ℓ x := by
    intro x hx hxa
    have hlead := hankelSq_ge_leading ℓ hℓ x hx
    have hfac : (Nat.factorial ℓ : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by
      exact_mod_cast factorial_le_doubleFactorial ℓ hℓ
    have hfac_pos : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
    have h2a_pos : (0 : ℝ) ≤ 2 * a := by positivity
    have hexp_le : (2 * a) ^ ℓ / (Nat.factorial ℓ : ℝ) ≤ Real.exp (2 * a) :=
      pow_div_factorial_le_exp h2a_pos ℓ
    have ha_fac : a ^ ℓ / (Nat.factorial ℓ : ℝ) ≤ (Real.exp (1 / 2) / 2) ^ ℓ := by
      have h2a : (2 * a) ^ ℓ = 2 ^ ℓ * a ^ ℓ := mul_pow 2 a ℓ
      have hexp2a : Real.exp (2 * a) = (Real.exp (1 / 2)) ^ ℓ := by
        rw [← Real.exp_natCast_mul]
        congr 1; simp only [a]; ring
      rw [h2a, hexp2a] at hexp_le
      rw [div_pow (Real.exp (1 / 2)) 2 ℓ, div_le_div_iff₀ hfac_pos (by positivity)]
      rw [div_le_iff₀ hfac_pos] at hexp_le
      linarith
    have hsq : a ^ (2 * ℓ) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) ≤ (Real.exp 1 / 4) ^ ℓ := by
      have h1 : a ^ (2 * ℓ) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) ≤
          (a ^ ℓ / (Nat.factorial ℓ : ℝ)) ^ 2 := by
        rw [div_pow (a ^ ℓ) (Nat.factorial ℓ : ℝ) 2, show (a ^ ℓ) ^ 2 = a ^ (2 * ℓ) by
          rw [← pow_mul, mul_comm]]
        exact div_le_div_of_nonneg_left (pow_nonneg ha.le _) (sq_pos_of_pos hfac_pos)
          (sq_le_sq' (by linarith) hfac)
      have h2 : ((Real.exp (1 / 2) / 2) ^ ℓ) ^ 2 = (Real.exp 1 / 4) ^ ℓ := by
        rw [← pow_mul, mul_comm ℓ 2, pow_mul, div_pow, ← Real.exp_natCast_mul]
        norm_num
      calc a ^ (2 * ℓ) / ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)
          ≤ (a ^ ℓ / (Nat.factorial ℓ : ℝ)) ^ 2 := h1
        _ ≤ ((Real.exp (1 / 2) / 2) ^ ℓ) ^ 2 :=
            sq_le_sq' (by linarith [div_nonneg (pow_nonneg ha.le ℓ) hfac_pos.le]) ha_fac
        _ = (Real.exp 1 / 4) ^ ℓ := h2
    have hxp : x ^ (2 * ℓ) ≤ a ^ (2 * ℓ) := pow_le_pow_left₀ hx.le hxa (2 * ℓ)
    have hxw : w x ≤ C0 * x ^ (-(2 : ℤ)) := by
      calc w x ≤ C0 * x ^ (-(2 : ℤ)) * Real.exp (-α * x) := hw_bound x hx
        _ ≤ C0 * x ^ (-(2 : ℤ)) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0 (zpow_nonneg hx.le _))
            exact Real.exp_le_one_iff.mpr (by nlinarith)
        _ = C0 * x ^ (-(2 : ℤ)) := mul_one _
    have hinv_x : x ^ (-(2 : ℤ)) = x ^ (2 * ℓ) * x ^ (-(2 * (ℓ : ℤ) + 2)) := by
      rw [← zpow_natCast, ← zpow_add₀ hx.ne']
      congr 1; push_cast; ring
    have hdd_pos : (0 : ℝ) < (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 :=
      sq_pos_of_pos (lt_of_lt_of_le hfac_pos hfac)
    calc w x ≤ C0 * x ^ (-(2 : ℤ)) := hxw
      _ = C0 * (x ^ (2 * ℓ) / (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) *
            ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 * x ^ (-(2 * (ℓ : ℤ) + 2))) := by
          rw [hinv_x]; field_simp [hdd_pos.ne']
      _ ≤ C0 * (a ^ (2 * ℓ) / (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * hankelSq ℓ x := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hxp hdd_pos.le) hC0)
            hlead (mul_nonneg hdd_pos.le (zpow_nonneg hx.le _)) (by positivity)
      _ ≤ (C0 * (Real.exp 1 / 4) ^ ℓ) * hankelSq ℓ x := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC0)
            (by unfold hankelSq; positivity)
  have hdom_hi : IntegrableOn (fun x : ℝ => (16 * C0) * Real.exp (-α * x)) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) a).const_mul (16 * C0)
  have ha_ge : (1 / 4 : ℝ) ≤ a := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    simp only [a]; linarith
  have hw_hi_le : ∀ x, a < x → w x ≤ (16 * C0) * Real.exp (-α * x) := by
    intro x hx
    have hx0 : 0 < x := lt_trans ha hx
    have hx14 : (1 / 4 : ℝ) ≤ x := le_trans ha_ge hx.le
    have hinv : x ^ (-(2 : ℤ)) ≤ 16 := by
      rw [zpow_neg, zpow_ofNat, inv_le_comm₀ (pow_pos hx0 2) (by norm_num)]
      nlinarith
    calc w x ≤ C0 * x ^ (-(2 : ℤ)) * Real.exp (-α * x) := hw_bound x hx0
      _ ≤ C0 * 16 * Real.exp (-α * x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hC0) (Real.exp_pos _).le
      _ = (16 * C0) * Real.exp (-α * x) := by ring
  have hw_high : IntegrableOn w (Ioi a) := by
    refine hdom_hi.mono' (hw_meas.mono_set (Ioi_subset_Ioi ha.le)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hw_nn x (lt_trans ha hx))]
    exact hw_hi_le x hx
  have hint_hi_le : (∫ x in Ioi a, w x) ≤ (16 * C0 / α) * Real.exp (-(α / 4) * (ℓ : ℝ)) := by
    have h1 := setIntegral_mono_on hw_high hdom_hi measurableSet_Ioi (fun x hx => hw_hi_le x hx)
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hα) a] at h1
    refine le_trans h1 (le_of_eq ?_)
    have heq : -α * a = -(α / 4) * (ℓ : ℝ) := by simp only [a]; ring
    rw [heq]
    field_simp [hα.ne']
  obtain ⟨hdom_fe, hnn, hle⟩ := channelOptWeight_split_le hB ha (by positivity)
    hw_meas hw_nn hM_bound hw_high
  have hbdd : BddAbove {val : ℝ | ∃ e : ℝ → ℝ, IsFeasibleSpectrum ℓ B e ∧
      IntegrableOn (fun x : ℝ => w x * e x) (Ioi (0 : ℝ)) ∧
      val = ∫ x in Ioi (0 : ℝ), w x * e x} :=
    ⟨2 * (C0 * (Real.exp 1 / 4) ^ ℓ) * B + ∫ x in Ioi a, w x, by
      rintro _ ⟨e, he, _, rfl⟩; exact (hdom_fe e he).2⟩
  refine ⟨fun e he => ⟨(hdom_fe e he).1, le_csSup hbdd ⟨e, he, (hdom_fe e he).1, rfl⟩⟩, hnn, ?_⟩
  calc channelOptWeight ℓ w B
      ≤ 2 * (C0 * (Real.exp 1 / 4) ^ ℓ) * B + ∫ x in Ioi a, w x := hle
    _ ≤ 2 * C0 * B * (Real.exp 1 / 4) ^ ℓ + (16 * C0 / α) * Real.exp (-(α / 4) * (ℓ : ℝ)) := by
        linarith

/-- Summability of `(2(n+1)+1) * √(channelOptWeight (n+1) w_n B)` and of
`(2(n+1)+1) * channelOptWeight (n+1) w_n B` under a uniform exponential-inverse-square bound. -/
private lemma summable_sqrt_and_channelOptWeight_of_exp_decay
    {w : ℕ → ℝ → ℝ} {B : ℕ → Polarization → ℝ} {C0 α : ℝ}
    (hC0 : 0 ≤ C0) (hα : 0 < α)
    (hB : B = budgetGen ∨ B = budgetNonMag)
    (hw_meas : ∀ n, AEMeasurable (w n) (volume.restrict (Ioi (0 : ℝ))))
    (hw_nn : ∀ n x, 0 < x → 0 ≤ w n x)
    (hw_bound : ∀ n x, 0 < x → w n x ≤ C0 * x ^ (-(2 : ℤ)) * Real.exp (-α * x)) :
    Summable (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TM) +
       channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TE))) ∧
    Summable (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TM)) +
       Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TE)))) := by
  set r1 : ℝ := Real.exp 1 / 4
  set r2 : ℝ := Real.exp (-(α / 4))
  set r : ℝ := max r1 r2
  have hr1_lt : r1 < 1 := by
    have := Real.exp_one_lt_d9
    simp only [r1]; linarith
  have hr2_lt : r2 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) (le_max_left r1 r2)
  have hr_lt : r < 1 := max_lt hr1_lt hr2_lt
  set K : ℝ := 2 * C0 * Real.pi + 16 * C0 / α
  have hK : 0 ≤ K := by positivity
  have hterm_le : ∀ n p,
      channelOptWeight (n + 1) (w n) (B (n + 1) p) ≤ K * r ^ (n + 1) := by
    intro n p
    have hBp_pos := budget_pos hB (n + 1) (Nat.succ_pos n) p
    have hBp_le : B (n + 1) p ≤ Real.pi := by
      calc B (n + 1) p ≤ Real.pi / ((n + 1 : ℕ) : ℝ) :=
            budget_le_pi_div hB (n + 1) (Nat.succ_pos n) p
        _ ≤ Real.pi / 1 := div_le_div_of_nonneg_left Real.pi_pos.le one_pos (by exact_mod_cast Nat.succ_pos n)
        _ = Real.pi := div_one _
    have hdec := (channelOptWeight_exp_decay hC0 hα (hw_meas n) (hw_nn n) (hw_bound n)
      (n + 1) (Nat.succ_pos n) hBp_pos.le).2.2
    have hpow1 : r1 ^ (n + 1) ≤ r ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
    have hpow2 : Real.exp (-(α / 4) * ((n + 1 : ℕ) : ℝ)) ≤ r ^ (n + 1) := by
      have heq : Real.exp (-(α / 4) * ((n + 1 : ℕ) : ℝ)) = r2 ^ (n + 1) := by
        simp only [r2, ← Real.exp_natCast_mul]; congr 1; ring
      rw [heq]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) _
    calc channelOptWeight (n + 1) (w n) (B (n + 1) p)
        ≤ 2 * C0 * B (n + 1) p * r1 ^ (n + 1) + (16 * C0 / α) * Real.exp (-(α / 4) * ((n + 1 : ℕ) : ℝ)) := hdec
      _ ≤ 2 * C0 * Real.pi * r ^ (n + 1) + (16 * C0 / α) * r ^ (n + 1) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hpow2 (by positivity))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hBp_le (by positivity)) hpow1
            (by positivity) (by positivity)
      _ = K * r ^ (n + 1) := by simp only [K]; ring
  have hsum_poly_geom : ∀ q : ℝ, 0 ≤ q → q < 1 →
      Summable (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) + 1) * q ^ n) := by
    intro q hq0 hq1
    have h1 : Summable (fun n : ℕ => (n : ℝ) * q ^ n) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0])).summable
    have h2 : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
    refine ((h1.mul_left 2).add (h2.mul_left 3)).congr fun n => ?_
    push_cast; ring
  constructor
  · refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((hsum_poly_geom r hr_pos.le hr_lt).mul_right (2 * K * r))
    · have h1 := (channelOptWeight_exp_decay hC0 hα (hw_meas n) (hw_nn n) (hw_bound n)
        (n + 1) (Nat.succ_pos n) (budget_pos hB (n + 1) (Nat.succ_pos n) Polarization.TM).le).2.1
      have h2 := (channelOptWeight_exp_decay hC0 hα (hw_meas n) (hw_nn n) (hw_bound n)
        (n + 1) (Nat.succ_pos n) (budget_pos hB (n + 1) (Nat.succ_pos n) Polarization.TE).le).2.1
      positivity
    · have h1 := hterm_le n Polarization.TM
      have h2 := hterm_le n Polarization.TE
      have hpow : r ^ (n + 1) = r ^ n * r := pow_succ r n
      calc (2 * ((n + 1 : ℕ) : ℝ) + 1) *
              (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TM) +
               channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TE))
          ≤ (2 * ((n + 1 : ℕ) : ℝ) + 1) * (K * r ^ (n + 1) + K * r ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
        _ = (2 * ((n + 1 : ℕ) : ℝ) + 1) * r ^ n * (2 * K * r) := by rw [hpow]; ring
  · have hsr_lt : Real.sqrt r < 1 := by
      calc Real.sqrt r < Real.sqrt 1 := Real.sqrt_lt_sqrt hr_pos.le hr_lt
        _ = 1 := Real.sqrt_one
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((hsum_poly_geom (Real.sqrt r) (Real.sqrt_nonneg r) hsr_lt).mul_right (2 * Real.sqrt K * Real.sqrt r))
    have hsqrt_pow : ∀ k : ℕ, Real.sqrt (r ^ k) = (Real.sqrt r) ^ k := by
      intro k
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, mul_comm]
    have hsq_le : ∀ p, Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) p)) ≤
        Real.sqrt K * (Real.sqrt r) ^ (n + 1) := by
      intro p
      calc Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) p))
          ≤ Real.sqrt (K * r ^ (n + 1)) := Real.sqrt_le_sqrt (hterm_le n p)
        _ = Real.sqrt K * Real.sqrt (r ^ (n + 1)) := Real.sqrt_mul hK _
        _ = Real.sqrt K * (Real.sqrt r) ^ (n + 1) := by rw [hsqrt_pow]
    have hpow : (Real.sqrt r) ^ (n + 1) = (Real.sqrt r) ^ n * Real.sqrt r := pow_succ _ n
    calc (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TM)) +
             Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TE)))
        ≤ (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt K * (Real.sqrt r) ^ (n + 1) + Real.sqrt K * (Real.sqrt r) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hsq_le _) (hsq_le _)) (by positivity)
      _ = (2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.sqrt r) ^ n * (2 * Real.sqrt K * Real.sqrt r) := by
          rw [hpow]; ring

/-- Antitonicity of `u ↦ u^2 e^u / (e^u - 1)^2` on `(0, ∞)`. -/
private lemma conductance_kernel_antitone :
    AntitoneOn (fun u : ℝ => u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2) (Ioi (0 : ℝ)) := by
  have hpsi_mono : MonotoneOn (fun u : ℝ => (Real.exp (u / 2) - Real.exp (-(u / 2))) / u) (Ioi (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
    · refine ContinuousOn.div ?_ continuousOn_id (fun u hu => (Set.mem_Ioi.mp hu).ne')
      exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
        (Real.continuous_exp.comp ((continuous_id.div_const 2).neg))).continuousOn
    · intro u hu
      rw [interior_Ioi] at hu
      have h1 : DifferentiableAt ℝ (fun t : ℝ => Real.exp (t / 2)) u :=
        (Real.differentiableAt_exp).comp u (differentiableAt_id.div_const 2)
      have h2 : DifferentiableAt ℝ (fun t : ℝ => Real.exp (-(t / 2))) u :=
        (Real.differentiableAt_exp).comp u (differentiableAt_id.div_const 2).neg
      exact ((h1.sub h2).div differentiableAt_id (Set.mem_Ioi.mp hu).ne').differentiableWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      have hu0 : 0 < u := hu
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (t / 2)) (Real.exp (u / 2) * (1 / 2)) u := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id' u).div_const 2).exp
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t / 2)))
          (Real.exp (-(u / 2)) * (-(1 / 2))) u := by
        simpa [div_eq_mul_inv] using (((hasDerivAt_id' u).div_const 2).neg).exp
      have hd : HasDerivAt (fun t : ℝ => (Real.exp (t / 2) - Real.exp (-(t / 2))) / t)
          (((Real.exp (u / 2) * (1 / 2) - Real.exp (-(u / 2)) * (-(1 / 2))) * u -
            (Real.exp (u / 2) - Real.exp (-(u / 2))) * 1) / u ^ 2) u :=
        (h1.sub h2).div (hasDerivAt_id' u) hu0.ne'
      rw [hd.deriv]
      refine div_nonneg ?_ (sq_nonneg u)
      set v := u / 2
      have hv : 0 < v := half_pos hu0
      let η : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
      have hη_deriv : ∀ t : ℝ, HasDerivAt η (t * (Real.exp t - Real.exp (-t))) t := by
        intro t
        have ha : HasDerivAt (fun s => Real.exp s + Real.exp (-s)) (Real.exp t - Real.exp (-t)) t := by
          have hneg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
            ((hasDerivAt_id' t).neg).exp
          convert (Real.hasDerivAt_exp t).add hneg using 1; ring
        have hb : HasDerivAt (fun s => Real.exp s - Real.exp (-s)) (Real.exp t + Real.exp (-t)) t := by
          have hneg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
            ((hasDerivAt_id' t).neg).exp
          convert (Real.hasDerivAt_exp t).sub hneg using 1; ring
        have hc := ((hasDerivAt_id' t).mul ha).sub hb
        convert hc using 1; ring
      have hη_mono : MonotoneOn η (Ici (0 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact (continuous_id.mul (Real.continuous_exp.add
            (Real.continuous_exp.comp continuous_neg))).sub
            (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)) |>.continuousOn
        · intro t _; exact (hη_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hη_deriv t).deriv]
          have hlt : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp ht])
          exact mul_nonneg (Set.mem_Ioi.mp ht).le (sub_nonneg.mpr hlt)
      have hη_ge : 0 ≤ η v := by
        have h0 := hη_mono (le_refl 0) hv.le hv.le
        simpa [η] using h0
      have heq : (Real.exp (u / 2) * (1 / 2) - Real.exp (-(u / 2)) * -(1 / 2)) * u -
          (Real.exp (u / 2) - Real.exp (-(u / 2))) * 1 = η v := by
        simp only [η, v]; ring
      rw [heq]; exact hη_ge
  intro u hu v hv huv
  have hu0 : 0 < u := hu
  have hv0 : 0 < v := hv
  have hrewrite : ∀ t : ℝ, 0 < t →
      t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2 =
        (((Real.exp (t / 2) - Real.exp (-(t / 2))) / t) ^ 2)⁻¹ := by
    intro t ht
    have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsq : (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 * Real.exp t = (Real.exp t - 1) ^ 2 := by
      calc (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 * Real.exp t
          = ((Real.exp (t / 2) - Real.exp (-(t / 2))) * Real.exp (t / 2)) ^ 2 := by
            rw [mul_pow, ← h1]; ring
        _ = (Real.exp t - 1) ^ 2 := by rw [sub_mul, h1, h2]
    have hsinh_ne : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith)).ne'
    rw [div_pow, inv_div, ← hsq]
    field_simp [ht.ne', hsinh_ne, (Real.exp_pos t).ne']
  dsimp only
  rw [hrewrite u hu0, hrewrite v hv0]
  have hpu : 0 < (Real.exp (u / 2) - Real.exp (-(u / 2))) / u :=
    div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) hu0
  have hle := hpsi_mono hu hv huv
  exact inv_anti₀ (sq_pos_of_pos hpu) (sq_le_sq' (by linarith) hle)

/-- Monotonicity of `ξ ↦ planckConductanceWeight ξ x` for fixed `x > 0`. -/
private lemma planckConductanceWeight_mono_xi {ξ1 ξ2 x : ℝ}
    (hξ1 : 0 < ξ1) (hξ12 : ξ1 ≤ ξ2) (hx : 0 < x) :
    planckConductanceWeight ξ1 x ≤ planckConductanceWeight ξ2 x := by
  unfold planckConductanceWeight
  have hξ2 : 0 < ξ2 := lt_of_lt_of_le hξ1 hξ12
  exact conductance_kernel_antitone (div_pos hx hξ2) (div_pos hx hξ1)
    (div_le_div_of_nonneg_left hx.le hξ1 hξ12)

/-- Uniform MVT bound: for all `0 ≤ T2 < T1` and `ω > 0`,
`modalEnergy hbar kB T1 ω - modalEnergy hbar kB T2 ω ≤ (T1 - T2) * kB * planckConductanceWeight (thermalSize R kB T1 hbar c) (ω * R / c)`. -/
private lemma modalEnergy_sub_le_conductance {R hbar kB c T1 T2 ω : ℝ}
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c)
    (hT2 : 0 ≤ T2) (hT : T2 < T1) (hω : 0 < ω) :
    modalEnergy hbar kB T1 ω - modalEnergy hbar kB T2 ω ≤
      (T1 - T2) * (kB * planckConductanceWeight (thermalSize R kB T1 hbar c) (ω * R / c)) := by
  have hT1 : 0 < T1 := lt_of_le_of_lt hT2 hT
  set M := kB * planckConductanceWeight (thermalSize R kB T1 hbar c) (ω * R / c)
  let g : ℝ → ℝ := fun t => M * t - modalEnergy hbar kB t ω
  have hcont_m : ContinuousOn (fun t : ℝ => modalEnergy hbar kB t ω) (Icc T2 T1) := by
    intro t ht
    by_cases ht0 : 0 < t
    · have hderiv := modalEnergy_hasDerivAt_T hhbar hkB ht0 hω
      exact hderiv.continuousAt.continuousWithinAt
    · have hteq : t = 0 := le_antisymm (not_lt.mp ht0) (le_trans hT2 ht.1)
      subst hteq
      rw [ContinuousWithinAt, show modalEnergy hbar kB 0 ω = 0 by simp [modalEnergy]]
      have hlim_hi : Tendsto (fun s : ℝ => kB * s) (𝓝[Icc T2 T1] 0) (𝓝 0) := by
        have h : Tendsto (fun s : ℝ => kB * s) (𝓝 0) (𝓝 (kB * 0)) :=
          (continuous_id.tendsto 0).const_mul kB
        rw [mul_zero] at h
        exact h.mono_left (nhdsWithin_le_nhds (s := Icc T2 T1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
        (Eventually.of_forall fun s => by
          unfold modalEnergy
          split_ifs with hs
          · exact le_refl 0
          · have hs' : 0 < s := not_le.mp hs
            exact (div_pos (mul_pos hhbar hω)
              (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hhbar hω) (mul_pos hkB hs'))))).le)
        (eventually_nhdsWithin_of_forall fun s hs => by
          have hs_nn : 0 ≤ s := le_trans hT2 hs.1
          unfold modalEnergy
          split_ifs with hle
          · exact mul_nonneg hkB.le hs_nn
          · have hs' : 0 < s := not_le.mp hle
            have hu : 0 < hbar * ω / (kB * s) := div_pos (mul_pos hhbar hω) (mul_pos hkB hs')
            have hexp : hbar * ω / (kB * s) ≤ Real.exp (hbar * ω / (kB * s)) - 1 := by
              linarith [Real.add_one_le_exp (hbar * ω / (kB * s))]
            calc hbar * ω / (Real.exp (hbar * ω / (kB * s)) - 1)
                ≤ hbar * ω / (hbar * ω / (kB * s)) :=
                  div_le_div_of_nonneg_left (mul_pos hhbar hω).le hu hexp
              _ = kB * s := by field_simp [hhbar.ne', hω.ne', hkB.ne', hs'.ne'])
  have hg_mono : MonotoneOn g (Icc T2 T1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc T2 T1)
      ((continuous_const.mul continuous_id).continuousOn.sub hcont_m) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_of_le_of_lt hT2 ht.1
      have hd : HasDerivAt g (M * 1 - kB * planckConductanceWeight (thermalSize R kB t hbar c) (ω * R / c)) t :=
        ((hasDerivAt_id' t).const_mul M).sub
          (modalEnergy_hasDerivAt_T_thermalSize hR hhbar hkB hc ht0 hω)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_of_le_of_lt hT2 ht.1
      have hd : HasDerivAt g (M * 1 - kB * planckConductanceWeight (thermalSize R kB t hbar c) (ω * R / c)) t :=
        ((hasDerivAt_id' t).const_mul M).sub
          (modalEnergy_hasDerivAt_T_thermalSize hR hhbar hkB hc ht0 hω)
      rw [hd.deriv]
      have hle_xi : thermalSize R kB t hbar c ≤ thermalSize R kB T1 hbar c := by
        unfold thermalSize
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2.le (by positivity))
          (by positivity)
      have hle_w := planckConductanceWeight_mono_xi
        (show 0 < thermalSize R kB t hbar c by unfold thermalSize; positivity)
        hle_xi (div_pos (mul_pos hω hR) hc)
      simp only [M, mul_one]
      nlinarith
  have hle := hg_mono ⟨le_refl T2, hT.le⟩ ⟨hT.le, le_refl T1⟩ hT.le
  simp only [g] at hle
  linarith

/-! ### Section 2: Watson's Strict Hankel Inequality & Olver Turning-Point Upper Bound -/

/-- Binomial coefficients `b_k = (2k-1)!! / (2k)!!` of `(1 - t)^{-1/2}`. -/
private noncomputable def invSqrtCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) * invSqrtCoeff k

private lemma invSqrtCoeff_pos (k : ℕ) : 0 < invSqrtCoeff k := by
  induction k with
  | zero => simp [invSqrtCoeff]
  | succ k ih => simp only [invSqrtCoeff]; positivity

/-- Finite partial sum of `(1 - t)^{-1/2}` is bounded by `(1 - t)^{-1/2}` on `[0, 1)`,
proved via a direct telescoping derivative of `(1 - t)^{1/2} ∑_{k=0}^N b_k t^k`. -/
private lemma sum_invSqrtCoeff_le (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * t ^ k) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
  let S : ℝ → ℝ := fun u => ∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * u ^ k
  let g : ℝ → ℝ := fun u => (1 - u) ^ (1 / 2 : ℝ) * S u
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ((continuousOn_const.sub continuousOn_id).rpow_const
        (fun u hu => Or.inl (by change (1 : ℝ) - u ≠ 0; linarith [hu.2, ht1])))
    · have hS_cont : Continuous S := by
        unfold S
        fun_prop
      exact hS_cont.continuousOn
  have hg_deriv : ∀ u ∈ Ioo 0 t,
      HasDerivAt g (-((N : ℝ) + 1 / 2) * invSqrtCoeff N * u ^ N * (1 - u) ^ (-(1 / 2 : ℝ))) u := by
    intro u hu
    have hu1 : 0 < 1 - u := by linarith [hu.2, ht1]
    have hpow : HasDerivAt (fun s : ℝ => (1 - s) ^ (1 / 2 : ℝ))
        ((-1 : ℝ) * (1 / 2 : ℝ) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) u := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1
        norm_num
      exact h1.rpow_const (Or.inl hu1.ne')
    have hS : HasDerivAt S
        (∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * ((k : ℝ) * u ^ (k - 1))) u := by
      unfold S
      exact HasDerivAt.fun_sum (u := Finset.range (N + 1))
        (fun k _ => (hasDerivAt_pow k u).const_mul (invSqrtCoeff k))
    have hprod := hpow.mul hS
    have hneg : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    have h1u : (1 - u) ^ (1 / 2 : ℝ) = (1 - u) * (1 - u) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => rw [show (1 / 2 : ℝ) = 1 + (-(1 / 2 : ℝ)) by norm_num]
      rw [Real.rpow_add hu1, Real.rpow_one]
    convert hprod using 1
    rw [hneg, h1u]
    have hbrack :
        -(1 / 2 : ℝ) * S u +
          (1 - u) * (∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * ((k : ℝ) * u ^ (k - 1))) =
        -((N : ℝ) + 1 / 2) * invSqrtCoeff N * u ^ N := by
      have hsum_deriv :
          ∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * ((k : ℝ) * u ^ (k - 1)) =
            ∑ k ∈ Finset.range N, invSqrtCoeff (k + 1) * (((k + 1 : ℕ) : ℝ) * u ^ k) := by
        rw [Finset.sum_range_succ']
        simp
      have hsum_u :
          u * (∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * ((k : ℝ) * u ^ (k - 1))) =
            ∑ k ∈ Finset.range (N + 1), (k : ℝ) * invSqrtCoeff k * u ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
      have hS_split : S u = (∑ k ∈ Finset.range N, invSqrtCoeff k * u ^ k) + invSqrtCoeff N * u ^ N :=
        Finset.sum_range_succ _ N
      have hu_split : (∑ k ∈ Finset.range (N + 1), (k : ℝ) * invSqrtCoeff k * u ^ k) =
          (∑ k ∈ Finset.range N, (k : ℝ) * invSqrtCoeff k * u ^ k) + (N : ℝ) * invSqrtCoeff N * u ^ N :=
        Finset.sum_range_succ _ N
      have hcancel :
          ∑ k ∈ Finset.range N, invSqrtCoeff (k + 1) * (((k + 1 : ℕ) : ℝ) * u ^ k) =
            ∑ k ∈ Finset.range N, ((k : ℝ) + 1 / 2) * invSqrtCoeff k * u ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [invSqrtCoeff]
        have hk1 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
        push_cast
        field_simp [hk1]
      have hcombine :
          (∑ k ∈ Finset.range N, ((k : ℝ) + 1 / 2) * invSqrtCoeff k * u ^ k) -
          (∑ k ∈ Finset.range N, (k : ℝ) * invSqrtCoeff k * u ^ k) -
          (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, invSqrtCoeff k * u ^ k) = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun k _ => by ring
      calc -(1 / 2 : ℝ) * S u +
              (1 - u) * (∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * ((k : ℝ) * u ^ (k - 1)))
          = -(1 / 2 : ℝ) * S u +
              (∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * ((k : ℝ) * u ^ (k - 1))) -
              u * (∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * ((k : ℝ) * u ^ (k - 1))) := by ring
        _ = -(1 / 2 : ℝ) * ((∑ k ∈ Finset.range N, invSqrtCoeff k * u ^ k) + invSqrtCoeff N * u ^ N) +
              (∑ k ∈ Finset.range N, ((k : ℝ) + 1 / 2) * invSqrtCoeff k * u ^ k) -
              ((∑ k ∈ Finset.range N, (k : ℝ) * invSqrtCoeff k * u ^ k) + (N : ℝ) * invSqrtCoeff N * u ^ N) := by
            rw [hsum_u, hsum_deriv, hcancel, hS_split, hu_split]
        _ = -((N : ℝ) + 1 / 2) * invSqrtCoeff N * u ^ N := by linear_combination hcombine
    calc -((N : ℝ) + 1 / 2) * invSqrtCoeff N * u ^ N * (1 - u) ^ (-(1 / 2 : ℝ))
        = (-(1 / 2 : ℝ) * S u +
            (1 - u) * (∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * ((k : ℝ) * u ^ (k - 1)))) *
            (1 - u) ^ (-(1 / 2 : ℝ)) := by rw [hbrack]
      _ = -1 * (1 / 2) * (1 - u) ^ (-(1 / 2 : ℝ)) * S u +
            (1 - u) * (1 - u) ^ (-(1 / 2 : ℝ)) *
              ∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * ((k : ℝ) * u ^ (k - 1)) := by ring
  have hg_anti : AntitoneOn g (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hg_deriv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hg_deriv u hu).deriv]
      have hpos1 : 0 < invSqrtCoeff N := invSqrtCoeff_pos N
      have hpos2 : 0 ≤ u ^ N := pow_nonneg hu.1.le N
      have hpos3 : 0 ≤ (1 - u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hu.2, ht1]) _
      have hpos4 : 0 ≤ (N : ℝ) + 1 / 2 := by positivity
      nlinarith [mul_nonneg (mul_nonneg hpos4 hpos1.le) (mul_nonneg hpos2 hpos3)]
  have hgt : g t ≤ g 0 := hg_anti ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
  have hg0 : g 0 = 1 := by
    simp only [g, S, sub_zero, Real.one_rpow, one_mul]
    rw [Finset.sum_range_succ']
    simp [invSqrtCoeff]
  rw [hg0] at hgt
  have hpos : 0 < (1 - t) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hinv : ((1 - t) ^ (1 / 2 : ℝ))⁻¹ = (1 - t) ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_neg (by linarith) (1 / 2 : ℝ)).symm
  calc S t = ((1 - t) ^ (1 / 2 : ℝ))⁻¹ * g t := by
        simp only [g]; field_simp [hpos.ne']
    _ ≤ ((1 - t) ^ (1 / 2 : ℝ))⁻¹ * 1 := mul_le_mul_of_nonneg_left hgt (inv_nonneg.mpr hpos.le)
    _ = (1 - t) ^ (-(1 / 2 : ℝ)) := by rw [mul_one, hinv]

/-- **Watson's strict Bessel modulus inequality**: for all `ℓ ≥ 1` and `x > ℓ + 1/2`,
`|h_ℓ^{(1)}(x)|^2 < (x √(x^2 - (ℓ + 1/2)^2))⁻¹`. -/
private theorem watson_hankelSq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : (ℓ : ℝ) + 1 / 2 < x) :
    hankelSq ℓ x < (x * Real.sqrt (x ^ 2 - ((ℓ : ℝ) + 1 / 2) ^ 2))⁻¹ := by
  set ν : ℝ := (ℓ : ℝ) + 1 / 2
  have hν : 0 < ν := by positivity
  have hx0 : 0 < x := lt_trans hν hx
  have hcoeff_le : ∀ k ≤ ℓ, rayleighCoeff ℓ k ≤ invSqrtCoeff k * ν ^ (2 * k) := by
    intro k hk
    induction k with
    | zero => simp [rayleighCoeff_zero, invSqrtCoeff]
    | succ m ih =>
      have hm : m < ℓ := Nat.lt_of_succ_le hk
      rw [rayleighCoeff_rec ℓ m hm, invSqrtCoeff]
      have hfac : ((ℓ : ℝ) - (m : ℝ)) * ((ℓ : ℝ) + (m : ℝ) + 1) ≤ ν ^ 2 := by
        simp only [ν]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
        nlinarith
      have h2m : 0 ≤ (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) := by positivity
      calc ((2 * (m : ℝ) + 1) * ((ℓ : ℝ) - (m : ℝ)) * ((ℓ : ℝ) + (m : ℝ) + 1) /
              (2 * ((m : ℝ) + 1))) * rayleighCoeff ℓ m
          = ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) *
              (((ℓ : ℝ) - (m : ℝ)) * ((ℓ : ℝ) + (m : ℝ) + 1)) * rayleighCoeff ℓ m := by ring
        _ ≤ ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * ν ^ 2 *
              (invSqrtCoeff m * ν ^ (2 * m)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hfac h2m) (ih hm.le)
              (rayleighCoeff_pos ℓ m).le (by positivity)
        _ = ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * invSqrtCoeff m * ν ^ (2 * (m + 1)) := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
  have hcoeff_1_lt : rayleighCoeff ℓ 1 < invSqrtCoeff 1 * ν ^ 2 := by
    have h0 : 0 < ℓ := hℓ
    rw [rayleighCoeff_rec ℓ 0 h0, rayleighCoeff_zero, invSqrtCoeff, invSqrtCoeff]
    simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero, mul_one, ν]
    nlinarith
  set t : ℝ := ν ^ 2 / x ^ 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    rw [div_lt_one (sq_pos_of_pos hx0)]
    nlinarith
  have hsum_lt : x ^ 2 * hankelSq ℓ x < ∑ k ∈ Finset.range (ℓ + 1), invSqrtCoeff k * t ^ k := by
    rw [x_sq_mul_hankelSq_eq_rayleighSum ℓ hx0]
    change (∑ k ∈ Finset.range (ℓ + 1), rayleighCoeff ℓ k * x ^ (-(2 * (k : ℤ)))) <
      ∑ k ∈ Finset.range (ℓ + 1), invSqrtCoeff k * t ^ k
    refine Finset.sum_lt_sum ?_ ?_
    · intro k hk
      have hkl : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have htpow : t ^ k = ν ^ (2 * k) * x ^ (-(2 * (k : ℤ))) := by
        simp only [t, div_pow, ← pow_mul, mul_comm 2 k]
        rw [div_eq_mul_inv, zpow_neg, show 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, mul_comm k 2]
      rw [htpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcoeff_le k hkl) (zpow_nonneg hx0.le _)
    · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
      have ht1eq : t ^ 1 = ν ^ 2 * x ^ (-(2 * ((1 : ℕ) : ℤ))) := by
        simp only [t, pow_one, div_eq_mul_inv, Nat.cast_one, mul_one, zpow_neg, zpow_ofNat]
      rw [ht1eq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hcoeff_1_lt (zpow_pos hx0 _)
  have hsum_le : (∑ k ∈ Finset.range (ℓ + 1), invSqrtCoeff k * t ^ k) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) :=
    sum_invSqrtCoeff_le ℓ ht0 ht1
  have hsqrt_eq : (1 - t) ^ (-(1 / 2 : ℝ)) = x / Real.sqrt (x ^ 2 - ν ^ 2) := by
    have hdiff : 0 < x ^ 2 - ν ^ 2 := by nlinarith
    have h1t : 1 - t = (x ^ 2 - ν ^ 2) / x ^ 2 := by
      simp only [t]; field_simp [hx0.ne']
    rw [h1t, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div hdiff.le, Real.sqrt_sq hx0.le, inv_div]
  have hlt : x ^ 2 * hankelSq ℓ x < x / Real.sqrt (x ^ 2 - ν ^ 2) :=
    lt_of_lt_of_le hsum_lt (hsqrt_eq ▸ hsum_le)
  have hsq_pos : 0 < Real.sqrt (x ^ 2 - ν ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  calc hankelSq ℓ x = (x ^ 2 * hankelSq ℓ x) / x ^ 2 := by field_simp [hx0.ne']
    _ < (x / Real.sqrt (x ^ 2 - ν ^ 2)) / x ^ 2 := div_lt_div_of_pos_right hlt (sq_pos_of_pos hx0)
    _ = (x * Real.sqrt (x ^ 2 - ν ^ 2))⁻¹ := by field_simp [hx0.ne', hsq_pos.ne']

/-- Exact integral of Watson's majorant on `(ν, ∞)`:
`∫_{ν}^∞ (x √(x^2 - ν^2))⁻¹ dx = π / (2 ν)`. -/
private lemma integral_watson_majorant {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun x : ℝ => (x * Real.sqrt (x ^ 2 - ν ^ 2))⁻¹) (Ioi ν) ∧
    (∫ x in Ioi ν, (x * Real.sqrt (x ^ 2 - ν ^ 2))⁻¹) = Real.pi / (2 * ν) := by
  let F : ℝ → ℝ := fun x => -(1 / ν) * Real.arcsin (ν / x)
  have hderiv : ∀ x ∈ Ioi ν,
      HasDerivAt F (x * Real.sqrt (x ^ 2 - ν ^ 2))⁻¹ x := by
    intro x hx
    have hxν : ν < x := hx
    have hx0 : 0 < x := lt_trans hν hxν
    have h1 : HasDerivAt (fun s : ℝ => ν / s) (-(ν / x ^ 2)) x := by
      have heq : (fun s : ℝ => ν / s) = (fun s : ℝ => ν * s⁻¹) := by ext s; ring
      rw [heq]
      convert (hasDerivAt_inv hx0.ne').const_mul ν using 1
      ring
    have hne_neg1 : ν / x ≠ -1 := by
      intro h
      have hpos : 0 < ν / x := div_pos hν hx0
      linarith
    have hne_1 : ν / x ≠ 1 := by
      intro h
      have hlt : ν / x < 1 := (div_lt_one hx0).mpr hxν
      linarith
    have harg : HasDerivAt (fun s : ℝ => Real.arcsin (ν / s))
        ((1 / Real.sqrt (1 - (ν / x) ^ 2)) * (-(ν / x ^ 2))) x :=
      (Real.hasDerivAt_arcsin hne_neg1 hne_1).comp x h1
    have hF : HasDerivAt F (-(1 / ν) * ((1 / Real.sqrt (1 - (ν / x) ^ 2)) * (-(ν / x ^ 2)))) x :=
      harg.const_mul (-(1 / ν))
    convert hF using 1
    have hdiff : 0 < x ^ 2 - ν ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 - (ν / x) ^ 2) = Real.sqrt (x ^ 2 - ν ^ 2) / x := by
      have hrew : 1 - (ν / x) ^ 2 = (x ^ 2 - ν ^ 2) / x ^ 2 := by field_simp [hx0.ne']
      rw [hrew, Real.sqrt_div hdiff.le, Real.sqrt_sq hx0.le]
    rw [hsq]
    have hsq_ne : Real.sqrt (x ^ 2 - ν ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdiff).ne'
    field_simp [hν.ne', hx0.ne', hsq_ne]
  have hF_cont_at : ContinuousWithinAt F (Ici ν) ν := by
    have hdiv : ContinuousAt (fun x : ℝ => ν / x) ν :=
      continuousAt_const.div continuousAt_id hν.ne'
    exact ((Real.continuous_arcsin.continuousAt.comp hdiv).const_mul (-(1 / ν))).continuousWithinAt
  have hF_nu : F ν = -(Real.pi / (2 * ν)) := by
    simp only [F, div_self hν.ne', Real.arcsin_one]; ring
  have hlim_lo : Tendsto F (𝓝[>] ν) (𝓝 (-(Real.pi / (2 * ν)))) := by
    rw [← hF_nu]
    exact hF_cont_at.tendsto.mono_left (nhdsWithin_mono ν Ioi_subset_Ici_self)
  have hlim_hi : Tendsto F atTop (𝓝 0) := by
    have hdiv : Tendsto (fun x : ℝ => ν / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have harc : Tendsto (fun x : ℝ => Real.arcsin (ν / x)) atTop (𝓝 0) := by
      have h : Tendsto (Real.arcsin ∘ (fun x : ℝ => ν / x)) atTop (𝓝 (Real.arcsin 0)) :=
        (Real.continuous_arcsin.tendsto 0).comp hdiv
      rw [Real.arcsin_zero] at h
      exact h
    have hmul : Tendsto F atTop (𝓝 (-(1 / ν) * 0)) := harc.const_mul (-(1 / ν))
    simpa only [mul_zero] using hmul
  have hnn : ∀ x ∈ Ioi ν, 0 ≤ (x * Real.sqrt (x ^ 2 - ν ^ 2))⁻¹ := by
    intro x hx
    have hxν : ν < x := hx
    have hx0 : 0 < x := lt_trans hν hxν
    exact inv_nonneg.mpr (mul_nonneg hx0.le (Real.sqrt_nonneg _))
  have hint := integrableOn_Ioi_deriv_of_nonneg hF_cont_at hderiv hnn hlim_hi
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont_at hderiv hint hlim_hi
  refine ⟨hint, ?_⟩
  rw [heq, hF_nu]; ring

/-- Indicator `1_{(ℓ + 1/2, ∞)}` is feasible for every `ℓ ≥ 1` and both classes `gen` and `μ=1`. -/
private lemma indicator_watson_feasible {B : ℕ → Polarization → ℝ}
    (hB : B = budgetGen ∨ B = budgetNonMag) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (p : Polarization) :
    IsFeasibleSpectrum ℓ (B ℓ p) (fun x : ℝ => if (ℓ : ℝ) + 1 / 2 < x then 1 else 0) := by
  set ν : ℝ := (ℓ : ℝ) + 1 / 2
  have hν : 0 < ν := by positivity
  have hmeas : Measurable (fun x : ℝ => if ν < x then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  obtain ⟨hw_int, hw_eq⟩ := integral_watson_majorant hν
  have hh_int : IntegrableOn (hankelSq ℓ) (Ioi ν) := by
    refine hw_int.mono' ((hankelSq_continuousOn ℓ).mono (Ioi_subset_Ioi hν.le) |>.aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (by unfold hankelSq; positivity)]
    exact (watson_hankelSq ℓ hℓ hx).le
  have hsimp : (fun x : ℝ => hankelSq ℓ x * (1 - Real.sqrt (1 - if ν < x then (1 : ℝ) else 0))) =
      (Ioi ν).indicator (hankelSq ℓ) := by
    ext x
    by_cases hx : ν < x
    · simp [hx]
    · simp [hx]
  have hinter : Ioi ν ∩ Ioi (0 : ℝ) = Ioi ν := inter_eq_left.mpr (Ioi_subset_Ioi hν.le)
  have hinter' : Ioi (0 : ℝ) ∩ Ioi ν = Ioi ν := inter_eq_right.mpr (Ioi_subset_Ioi hν.le)
  refine ⟨hmeas, Eventually.of_forall fun x => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · rw [hsimp, integrableOn_indicator_iff (measurableSet_Ioi : MeasurableSet (Ioi ν)).nullMeasurableSet, hinter]
    exact hh_int
  · rw [hsimp, setIntegral_indicator measurableSet_Ioi, hinter']
    have hle : (∫ x in Ioi ν, hankelSq ℓ x) ≤ Real.pi / (2 * ν) := by
      rw [← hw_eq]
      exact setIntegral_mono_on hh_int hw_int measurableSet_Ioi
        (fun x hx => (watson_hankelSq ℓ hℓ hx).le)
    have h2ν : 2 * ν = 2 * (ℓ : ℝ) + 1 := by simp only [ν]; ring
    rw [h2ν] at hle
    exact le_trans hle (pi_div_two_ell_add_one_le_budget hB ℓ hℓ p)

/-- Pure algebraic helper for the Olver secant log-slope bound (avoids deep `set` unfolding). -/
private lemma olver_secant_algebra {ν tPlus H0 H1 : ℝ}
    (hν0 : 0 < ν) (ht4 : 4 ≤ tPlus)
    (hslope_big : Real.log 3 + 1 ≤ (1 / 4 : ℝ) * tPlus ^ (1 / 2 : ℝ))
    (_hH0_pos : 0 < H0) (hH1_pos : 0 < H1)
    (hH0_ge : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
      tPlus ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * tPlus ^ (3 / 2 : ℝ))) ≤ H0)
    (hH1_le : H1 ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
      (tPlus - 1) ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * (tPlus - 1) ^ (3 / 2 : ℝ)))) :
    ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (ν / 2) ^ (1 / 3 : ℝ) ≤
      Real.log H0 - Real.log H1 := by
  have ht_pos : 0 < tPlus := by linarith
  have ht1_ge : 1 ≤ tPlus - 1 := by linarith
  have ht1_pos : 0 < tPlus - 1 := by linarith
  have hlog_ge :
      (4 / 3 : ℝ) * (tPlus ^ (3 / 2 : ℝ) - (tPlus - 1) ^ (3 / 2 : ℝ)) -
        (1 / 2 : ℝ) * Real.log (tPlus / (tPlus - 1)) - Real.log 3 ≤
      Real.log H0 - Real.log H1 := by
    have h1 : Real.log ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
        tPlus ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * tPlus ^ (3 / 2 : ℝ)))) ≤ Real.log H0 :=
      Real.log_le_log (by positivity) hH0_ge
    have h2 : Real.log H1 ≤ Real.log ((3 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
        (tPlus - 1) ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * (tPlus - 1) ^ (3 / 2 : ℝ)))) :=
      Real.log_le_log hH1_pos hH1_le
    have hdiff_log :
        Real.log ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
          tPlus ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * tPlus ^ (3 / 2 : ℝ)))) -
        Real.log ((3 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
          (tPlus - 1) ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * (tPlus - 1) ^ (3 / 2 : ℝ)))) =
        (4 / 3 : ℝ) * (tPlus ^ (3 / 2 : ℝ) - (tPlus - 1) ^ (3 / 2 : ℝ)) -
          (1 / 2 : ℝ) * Real.log (tPlus / (tPlus - 1)) - Real.log 3 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hrat :
          ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
            tPlus ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * tPlus ^ (3 / 2 : ℝ)))) /
          ((3 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
            (tPlus - 1) ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * (tPlus - 1) ^ (3 / 2 : ℝ)))) =
          (Real.exp ((4 / 3 : ℝ) * (tPlus ^ (3 / 2 : ℝ) - (tPlus - 1) ^ (3 / 2 : ℝ))) *
            (tPlus / (tPlus - 1)) ^ (-(1 / 2 : ℝ))) / 3 := by
        rw [mul_sub, Real.exp_sub, Real.div_rpow ht_pos.le ht1_pos.le]
        have hne1 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hne2 : ν ^ (-(5 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hν0 _).ne'
        have hne3 : (tPlus - 1) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht1_pos _).ne'
        have hne4 : Real.exp ((4 / 3 : ℝ) * (tPlus - 1) ^ (3 / 2 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hne1, hne2, hne3, hne4]
      rw [hrat, Real.log_div (by positivity) (by norm_num),
        Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (div_pos ht_pos ht1_pos) _).ne',
        Real.log_exp, Real.log_rpow (div_pos ht_pos ht1_pos)]
      ring
    linarith
  have hpow_diff : (3 / 2 : ℝ) * (tPlus - 1) ^ (1 / 2 : ℝ) ≤
      tPlus ^ (3 / 2 : ℝ) - (tPlus - 1) ^ (3 / 2 : ℝ) := by
    let φ : ℝ → ℝ := fun u => u ^ (3 / 2 : ℝ) - (3 / 2 : ℝ) * (tPlus - 1) ^ (1 / 2 : ℝ) * u
    have hφ_mono : MonotoneOn φ (Icc (tPlus - 1) tPlus) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (tPlus - 1) tPlus) ?_ ?_ ?_
      · exact (continuousOn_id.rpow_const (fun u hu => Or.inl (by change u ≠ 0; linarith [hu.1, ht1_ge]))).sub
          (continuous_const.mul continuous_id).continuousOn
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : 0 < u := by linarith [hu.1, ht1_ge]
        have hd : HasDerivAt φ
            (1 * (3 / 2 : ℝ) * u ^ ((3 / 2 : ℝ) - 1) - (3 / 2 : ℝ) * (tPlus - 1) ^ (1 / 2 : ℝ) * 1) u :=
          ((hasDerivAt_id' u).rpow_const (Or.inl hu0.ne')).sub
            ((hasDerivAt_id' u).const_mul ((3 / 2 : ℝ) * (tPlus - 1) ^ (1 / 2 : ℝ)))
        exact hd.differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : 0 < u := by linarith [hu.1, ht1_ge]
        have hd : HasDerivAt φ
            (1 * (3 / 2 : ℝ) * u ^ ((3 / 2 : ℝ) - 1) - (3 / 2 : ℝ) * (tPlus - 1) ^ (1 / 2 : ℝ) * 1) u :=
          ((hasDerivAt_id' u).rpow_const (Or.inl hu0.ne')).sub
            ((hasDerivAt_id' u).const_mul ((3 / 2 : ℝ) * (tPlus - 1) ^ (1 / 2 : ℝ)))
        rw [hd.deriv]
        have hsub : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
        rw [hsub, one_mul, mul_one]
        have hle := Real.rpow_le_rpow ht1_pos.le hu.1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
    have hle := hφ_mono ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
    dsimp only [φ] at hle
    linarith
  have ht1_sqrt : (3 / 4 : ℝ) * tPlus ^ (1 / 2 : ℝ) ≤ (tPlus - 1) ^ (1 / 2 : ℝ) := by
    have h916 : (9 / 16 : ℝ) * tPlus ≤ tPlus - 1 := by linarith
    calc (3 / 4 : ℝ) * tPlus ^ (1 / 2 : ℝ)
        = (9 / 16 : ℝ) ^ (1 / 2 : ℝ) * tPlus ^ (1 / 2 : ℝ) := by
          congr 1
          rw [← Real.sqrt_eq_rpow]
          have : (9 / 16 : ℝ) = (3 / 4) ^ 2 := by norm_num
          rw [this, Real.sqrt_sq (by norm_num)]
      _ = ((9 / 16 : ℝ) * tPlus) ^ (1 / 2 : ℝ) := (Real.mul_rpow (by norm_num) ht_pos.le).symm
      _ ≤ (tPlus - 1) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h916 (by norm_num)
  have hlog_rat : (1 / 2 : ℝ) * Real.log (tPlus / (tPlus - 1)) ≤ 1 := by
    have hle : tPlus / (tPlus - 1) ≤ 2 := (div_le_iff₀ ht1_pos).mpr (by linarith)
    have hlog2 : Real.log (tPlus / (tPlus - 1)) ≤ Real.log 2 :=
      Real.log_le_log (div_pos ht_pos ht1_pos) hle
    have h2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hLHS_le : ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (ν / 2) ^ (1 / 3 : ℝ) ≤
      tPlus ^ (1 / 2 : ℝ) := by
    have h2le : (ν / 2) ^ (1 / 3 : ℝ) ≤ ν ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hνcancel : ν ^ (-(1 / 3 : ℝ)) * ν ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hν0, neg_add_cancel, Real.rpow_zero]
    calc ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (ν / 2) ^ (1 / 3 : ℝ)
        ≤ ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * ν ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left h2le (by positivity)
      _ = (ν ^ (-(1 / 3 : ℝ)) * ν ^ (1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) := by ring
      _ = tPlus ^ (1 / 2 : ℝ) := by rw [hνcancel, one_mul]
  have htp_nn : 0 ≤ tPlus ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht_pos.le _
  linarith

/-- Olver turning-point upper & log-slope bound derived directly from `OlverAiryInput` and
`log_hankelSq_convex`. -/
private lemma olver_upper_from_input (hOlver : OlverAiryInput)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (L0 : ℕ) (C : ℝ), 1 ≤ L0 ∧ 0 < C ∧
      ∀ ℓ : ℕ, L0 ≤ ℓ →
        let ν : ℝ := (ℓ : ℝ) + 1 / 2
        let tPlus : ℝ := ((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ)
        let x0 : ℝ := ν - (ν / 2) ^ (1 / 3 : ℝ) * tPlus
        ν / 2 ≤ x0 ∧ 1 ≤ tPlus ∧
        (∀ x y : ℝ, 0 < x → x ≤ y → y ≤ x0 →
          ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (y - x) ≤
            Real.log (hankelSq ℓ x) - Real.log (hankelSq ℓ y)) ∧
        (hankelSq ℓ x0)⁻¹ ≤ C * ν ^ ((4 - ε) / 3 : ℝ) * tPlus ^ (1 / 2 : ℝ) := by
  obtain ⟨L1, C1, hL1, hC1, hpt⟩ := hOlver.olver_pointwise
  have ht_atTop : Tendsto (fun ν : ℝ => ((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      (Tendsto.const_mul_atTop (by positivity) Real.tendsto_log_atTop)
  have hlog_div : ∀ p : ℝ, 0 < p →
      Tendsto (fun ν : ℝ => Real.log ν / ν ^ p) atTop (𝓝 0) := fun p hp =>
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
  have ht_div_pow : ∀ p : ℝ, 0 < p →
      Tendsto (fun ν : ℝ => ((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ) / ν ^ p) atTop (𝓝 0) := by
    intro p hp
    have hq : 0 < (3 / 2 : ℝ) * p := by positivity
    have h1 := ((hlog_div ((3 / 2 : ℝ) * p) hq).const_mul ((1 + ε) / 4)).rpow_const (p := (2 / 3 : ℝ))
      (Or.inr (by norm_num))
    simp only [mul_zero, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ν hν
    have hν0 : 0 < ν := by linarith
    have hlog0 : 0 < Real.log ν := Real.log_pos hν
    rw [show (1 + ε) / 4 * (Real.log ν / ν ^ ((3 / 2 : ℝ) * p)) =
        ((1 + ε) / 4 * Real.log ν) / ν ^ ((3 / 2 : ℝ) * p) by ring,
      Real.div_rpow (mul_nonneg (by positivity) hlog0.le) (Real.rpow_pos_of_pos hν0 _).le,
      ← Real.rpow_mul hν0.le]
    congr 2; ring
  have hev_t4 : ∀ᶠ ν : ℝ in atTop, 4 ≤ ((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ) :=
    ht_atTop.eventually (eventually_ge_atTop 4)
  have hev_t_ub : ∀ᶠ ν : ℝ in atTop,
      ((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ) ≤ ν ^ (1 / 4 : ℝ) := by
    filter_upwards [(ht_div_pow (1 / 4) (by norm_num)).eventually (eventually_lt_nhds zero_lt_one),
      eventually_gt_atTop (1 : ℝ)] with ν hlt hν
    have hpos : 0 < ν ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    exact (div_le_one hpos).mp hlt.le
  have hev_x0 : ∀ᶠ ν : ℝ in atTop,
      (ν / 2) ^ (1 / 3 : ℝ) * ((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ) ≤ ν / 2 := by
    filter_upwards [(ht_div_pow (2 / 3) (by norm_num)).eventually
        (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      eventually_gt_atTop (1 : ℝ)] with ν hlt hν
    have hν0 : 0 < ν := by linarith
    have hlog0 : 0 < Real.log ν := Real.log_pos hν
    have hpow : (ν / 2) ^ (1 / 3 : ℝ) ≤ ν ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hmul : ν ^ (1 / 3 : ℝ) * ν ^ (2 / 3 : ℝ) = ν := by
      rw [← Real.rpow_add hν0]; norm_num
    have htle : ((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ) ≤ (1 / 2) * ν ^ (2 / 3 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hν0 _)).mp hlt.le
    calc (ν / 2) ^ (1 / 3 : ℝ) * ((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ)
        ≤ ν ^ (1 / 3 : ℝ) * ((1 / 2) * ν ^ (2 / 3 : ℝ)) :=
          mul_le_mul hpow htle (Real.rpow_nonneg (mul_nonneg (by positivity) hlog0.le) _)
            (Real.rpow_nonneg hν0.le _)
      _ = (1 / 2) * (ν ^ (1 / 3 : ℝ) * ν ^ (2 / 3 : ℝ)) := by ring
      _ = ν / 2 := by rw [hmul]; ring
  have hev_err1 : ∀ᶠ ν : ℝ in atTop,
      C1 * ((((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ) - 1) ^ (-(3 / 2 : ℝ))) ≤ 1 / 4 := by
    have ht1_atTop : Tendsto (fun ν : ℝ => ((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ) - 1) atTop atTop :=
      ht_atTop.atTop_add tendsto_const_nhds
    have hlim : Tendsto (fun ν : ℝ => C1 * ((((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ) - 1) ^ (-(3 / 2 : ℝ))))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp ht1_atTop).const_mul C1
    filter_upwards [hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with ν h
    exact h.le
  have hev_err2 : ∀ᶠ ν : ℝ in atTop,
      C1 * ((((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) ≤ 1 / 4 := by
    have hlim : Tendsto (fun ν : ℝ =>
        C1 * ((((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))))
        atTop (𝓝 0) := by
      have hsub := ((ht_div_pow (4 / 15) (by norm_num)).rpow_const (p := (5 / 2 : ℝ))
        (Or.inr (by norm_num))).const_mul C1
      simp only [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0), mul_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with ν hν
      have hν0 : 0 < ν := by linarith
      have hlog0 : 0 < Real.log ν := Real.log_pos hν
      rw [Real.div_rpow (Real.rpow_nonneg (mul_nonneg (by positivity) hlog0.le) _)
          (Real.rpow_pos_of_pos hν0 _).le,
        ← Real.rpow_mul hν0.le, div_eq_mul_inv, ← Real.rpow_neg hν0.le]
      congr 3; norm_num
    filter_upwards [hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with ν h
    exact h.le
  have hev_slope : ∀ᶠ ν : ℝ in atTop,
      (Real.log 3 + 1) ≤ (1 / 4 : ℝ) * (((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hlim : Tendsto (fun ν : ℝ => (1 / 4 : ℝ) * (((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ))
        atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht_atTop)
    exact hlim.eventually (eventually_ge_atTop (Real.log 3 + 1))
  have hall := hev_t4.and (hev_t_ub.and (hev_x0.and (hev_err1.and (hev_err2.and
    (hev_slope.and (eventually_gt_atTop (2 : ℝ)))))))
  rw [eventually_atTop] at hall
  obtain ⟨N0, hN0⟩ := hall
  set L0 := max L1 (Nat.ceil N0 + 1)
  refine ⟨L0, 2 * (2 : ℝ) ^ (1 / 3 : ℝ), le_trans hL1 (le_max_left _ _), by positivity, ?_⟩
  intro ℓ hℓ
  have hℓL1 : L1 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ_pos : 1 ≤ ℓ := le_trans hL1 hℓL1
  set ν : ℝ := (ℓ : ℝ) + 1 / 2
  set tPlus : ℝ := ((1 + ε) / 4 * Real.log ν) ^ (2 / 3 : ℝ)
  set x0 : ℝ := ν - (ν / 2) ^ (1 / 3 : ℝ) * tPlus
  have hν_ge : N0 ≤ ν := by
    have h1 : (Nat.ceil N0 : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hℓ)
    have h2 : N0 ≤ (Nat.ceil N0 : ℝ) := Nat.le_ceil N0
    simp only [ν]; linarith
  obtain ⟨ht4, ht_ub, hx0_half, herr1, herr2, hslope_big, hν2⟩ := hN0 ν hν_ge
  have hν0 : 0 < ν := by linarith
  have ht_pos : 0 < tPlus := by linarith
  have hx0_ge : ν / 2 ≤ x0 := by simp only [x0]; linarith
  have hx0_pos : 0 < x0 := by linarith
  set t1 : ℝ := tPlus - 1
  set x1 : ℝ := ν - (ν / 2) ^ (1 / 3 : ℝ) * t1
  have ht1_ge : 1 ≤ t1 := by simp only [t1]; linarith
  have ht1_le : t1 ≤ ν ^ (1 / 4 : ℝ) := by simp only [t1]; linarith
  have hx0_lt_x1 : x0 < x1 := by
    simp only [x0, x1, t1]
    have hpos : 0 < (ν / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  have hpt0 := hpt ℓ hℓL1 tPlus (by linarith) ht_ub
  have hpt1 := hpt ℓ hℓL1 t1 ht1_ge ht1_le
  have herr_tPlus : C1 * (tPlus ^ (-(3 / 2 : ℝ)) + tPlus ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) ≤ 1 / 2 := by
    have h1 : tPlus ^ (-(3 / 2 : ℝ)) ≤ t1 ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by simp only [t1]; linarith) (by norm_num)
    calc C1 * (tPlus ^ (-(3 / 2 : ℝ)) + tPlus ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ)))
        = C1 * tPlus ^ (-(3 / 2 : ℝ)) + C1 * (tPlus ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) := by ring
      _ ≤ C1 * t1 ^ (-(3 / 2 : ℝ)) + 1 / 4 := add_le_add (mul_le_mul_of_nonneg_left h1 hC1.le) herr2
      _ ≤ 1 / 4 + 1 / 4 := add_le_add herr1 (le_refl _)
      _ = 1 / 2 := by norm_num
  have herr_t1 : C1 * (t1 ^ (-(3 / 2 : ℝ)) + t1 ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) ≤ 1 / 2 := by
    have h2 : t1 ^ (5 / 2 : ℝ) ≤ tPlus ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by simp only [t1]; linarith) (by norm_num)
    calc C1 * (t1 ^ (-(3 / 2 : ℝ)) + t1 ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ)))
        = C1 * t1 ^ (-(3 / 2 : ℝ)) + C1 * (t1 ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) := by ring
      _ ≤ 1 / 4 + C1 * (tPlus ^ (5 / 2 : ℝ) * ν ^ (-(2 / 3 : ℝ))) :=
          add_le_add herr1 (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hν0.le _)) hC1.le)
      _ ≤ 1 / 4 + 1 / 4 := add_le_add (le_refl _) herr2
      _ = 1 / 2 := by norm_num
  set main0 : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
      tPlus ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * tPlus ^ (3 / 2 : ℝ))
  set main1 : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) *
      t1 ^ (-(1 / 2 : ℝ)) * Real.exp ((4 / 3 : ℝ) * t1 ^ (3 / 2 : ℝ))
  have hmain0_pos : 0 < main0 := by positivity
  have hmain1_pos : 0 < main1 := by positivity
  have hH0_ge : (1 / 2 : ℝ) * main0 ≤ hankelSq ℓ x0 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hmain0_pos.le) hpt0.1
  have hH1_le : hankelSq ℓ x1 ≤ (3 / 2 : ℝ) * main1 :=
    le_trans hpt1.2 (mul_le_mul_of_nonneg_right (by linarith) hmain1_pos.le)
  have hH0_pos : 0 < hankelSq ℓ x0 := (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 x0 hx0_pos
  have hH1_pos : 0 < hankelSq ℓ x1 :=
    (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 x1 (lt_trans hx0_pos hx0_lt_x1)
  have hexp_tPlus : Real.exp ((4 / 3 : ℝ) * tPlus ^ (3 / 2 : ℝ)) = ν ^ ((1 + ε) / 3 : ℝ) := by
    have hlog0 : 0 < Real.log ν := Real.log_pos (by linarith)
    have ht32 : tPlus ^ (3 / 2 : ℝ) = (1 + ε) / 4 * Real.log ν := by
      simp only [tPlus, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (1 + ε) / 4 * Real.log ν)]
      norm_num
    rw [ht32, Real.rpow_def_of_pos hν0]
    congr 1; ring
  have hinv_x0 : (hankelSq ℓ x0)⁻¹ ≤ 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * ν ^ ((4 - ε) / 3 : ℝ) * tPlus ^ (1 / 2 : ℝ) := by
    have hle := inv_anti₀ (mul_pos (by norm_num) hmain0_pos) hH0_ge
    refine le_trans hle (le_of_eq ?_)
    simp only [main0, hexp_tPlus]
    have h2 : ((2 : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ = (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_neg (by norm_num), neg_neg]
    have hνp : (ν ^ (-(5 / 3 : ℝ)) * ν ^ ((1 + ε) / 3 : ℝ))⁻¹ = ν ^ ((4 - ε) / 3 : ℝ) := by
      rw [← Real.rpow_add hν0, ← Real.rpow_neg hν0.le]
      congr 1; ring
    have htp : (tPlus ^ (-(1 / 2 : ℝ)))⁻¹ = tPlus ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_neg ht_pos.le, neg_neg]
    rw [show (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * ν ^ (-(5 / 3 : ℝ)) * tPlus ^ (-(1 / 2 : ℝ)) *
        ν ^ ((1 + ε) / 3 : ℝ)) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (ν ^ (-(5 / 3 : ℝ)) * ν ^ ((1 + ε) / 3 : ℝ)) *
          tPlus ^ (-(1 / 2 : ℝ)) by ring]
    rw [mul_inv, mul_inv, mul_inv, h2, hνp, htp]
    norm_num
  have hsecant : ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) ≤
      (Real.log (hankelSq ℓ x0) - Real.log (hankelSq ℓ x1)) / (x1 - x0) := by
    have hxdiff : x1 - x0 = (ν / 2) ^ (1 / 3 : ℝ) := by simp only [x0, x1, t1]; ring
    have hxdiff_pos : 0 < x1 - x0 := sub_pos.mpr hx0_lt_x1
    rw [le_div_iff₀ hxdiff_pos, hxdiff]
    exact olver_secant_algebra hν0 ht4 hslope_big hH0_pos hH1_pos hH0_ge hH1_le
  refine ⟨hx0_ge, by linarith, ?_, hinv_x0⟩
  intro x y hx hxy hyx0
  by_cases hxeq : x = y
  · subst hxeq; simp
  have hxy_lt : x < y := lt_of_le_of_ne hxy hxeq
  have hconv := log_hankelSq_convex ℓ hℓ_pos
  have hx1_mem : x1 ∈ Ioi (0 : ℝ) := lt_trans hx0_pos hx0_lt_x1
  have hsec_le : (Real.log (hankelSq ℓ y) - Real.log (hankelSq ℓ x)) / (y - x) ≤
      (Real.log (hankelSq ℓ x1) - Real.log (hankelSq ℓ x0)) / (x1 - x0) := by
    by_cases hy0 : y = x0
    · subst hy0
      have hswap : (Real.log (hankelSq ℓ x0) - Real.log (hankelSq ℓ x)) / (x0 - x) =
          (Real.log (hankelSq ℓ x) - Real.log (hankelSq ℓ x0)) / (x - x0) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hswap]
      exact hconv.secant_mono hx0_pos hx hx1_mem hxy_lt.ne hx0_lt_x1.ne'
        (lt_trans hxy_lt hx0_lt_x1).le
    · have hy_lt : y < x0 := lt_of_le_of_ne hyx0 hy0
      have h1 : (Real.log (hankelSq ℓ y) - Real.log (hankelSq ℓ x)) / (y - x) ≤
          (Real.log (hankelSq ℓ x0) - Real.log (hankelSq ℓ x)) / (x0 - x) :=
        hconv.secant_mono hx (lt_trans hx hxy_lt) hx0_pos hxy_lt.ne' (lt_trans hxy_lt hy_lt).ne' hy_lt.le
      have h2 : (Real.log (hankelSq ℓ x) - Real.log (hankelSq ℓ x0)) / (x - x0) ≤
          (Real.log (hankelSq ℓ x1) - Real.log (hankelSq ℓ x0)) / (x1 - x0) :=
        hconv.secant_mono hx0_pos hx hx1_mem (lt_trans hxy_lt hy_lt).ne hx0_lt_x1.ne'
          (lt_trans (lt_trans hxy_lt hy_lt) hx0_lt_x1).le
      have hswap : (Real.log (hankelSq ℓ x0) - Real.log (hankelSq ℓ x)) / (x0 - x) =
          (Real.log (hankelSq ℓ x) - Real.log (hankelSq ℓ x0)) / (x - x0) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      linarith
  have hneg : (Real.log (hankelSq ℓ x0) - Real.log (hankelSq ℓ x1)) / (x1 - x0) ≤
      (Real.log (hankelSq ℓ x) - Real.log (hankelSq ℓ y)) / (y - x) := by
    have h1 : (Real.log (hankelSq ℓ x) - Real.log (hankelSq ℓ y)) / (y - x) =
        -((Real.log (hankelSq ℓ y) - Real.log (hankelSq ℓ x)) / (y - x)) := by ring
    have h2 : (Real.log (hankelSq ℓ x0) - Real.log (hankelSq ℓ x1)) / (x1 - x0) =
        -((Real.log (hankelSq ℓ x1) - Real.log (hankelSq ℓ x0)) / (x1 - x0)) := by ring
    linarith
  have hcomb := le_trans hsecant hneg
  exact (le_div_iff₀ (sub_pos.mpr hxy_lt)).mp hcomb

/-! ### Section 3: Part (i-a) Bath Ceilings and Part (i-c) All-`ξ` Purcell Conductance Ceiling -/

/-- Tonelli exchange + per-channel optimum upper bound for any nonnegative measurable weight `w`
with exponential decay. -/
private lemma integral_weight_tsum_le {w : ℝ → ℝ} {B : ℕ → Polarization → ℝ}
    {C0 α : ℝ} (hC0 : 0 ≤ C0) (hα : 0 < α)
    (hB : B = budgetGen ∨ B = budgetNonMag)
    (hw_meas : Measurable w)
    (hw_nn : ∀ x, 0 < x → 0 ≤ w x)
    (hw_bound : ∀ x, 0 < x → w x ≤ C0 * x ^ (-(2 : ℤ)) * Real.exp (-α * x))
    (e : MultipoleChannel → ℝ → ℝ)
    (he : ∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) :
    IntegrableOn (fun x : ℝ => w x * (∑' α : MultipoleChannel, e α x)) (Ioi (0 : ℝ)) ∧
    (∀ α : MultipoleChannel, IntegrableOn (fun x : ℝ => w x * e α x) (Ioi (0 : ℝ))) ∧
    Summable (fun α : MultipoleChannel => ∫ x in Ioi (0 : ℝ), w x * e α x) ∧
    (∫ x in Ioi (0 : ℝ), w x * (∑' α : MultipoleChannel, e α x)) =
      (∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), w x * e α x) ∧
    (∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), w x * e α x) ≤
      ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOptWeight (n + 1) w (B (n + 1) Polarization.TM) +
         channelOptWeight (n + 1) w (B (n + 1) Polarization.TE)) := by
  have he_int_le : ∀ γ : MultipoleChannel,
      IntegrableOn (fun x => w x * e γ x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), w x * e γ x) ≤ channelOptWeight γ.ell w (B γ.ell γ.pol) := fun γ =>
    (channelOptWeight_exp_decay hC0 hα hw_meas.aemeasurable hw_nn hw_bound γ.ell γ.ell_pos
      (budget_pos hB γ.ell γ.ell_pos γ.pol).le).1 (e γ) (he γ)
  have hsum_opt := (summable_sqrt_and_channelOptWeight_of_exp_decay hC0 hα hB
    (fun _ => hw_meas.aemeasurable) (fun _ => hw_nn) (fun _ => hw_bound)).1
  have hf_nn : ∀ γ : MultipoleChannel, 0 ≤ ∫ x in Ioi (0 : ℝ), w x * e γ x := fun γ => by
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, (he γ).2.1] with x hx ⟨he0, _⟩
    exact mul_nonneg (hw_nn x hx) he0
  obtain ⟨hsum_e, htsum_le⟩ := summable_and_tsum_multipole_le
    (g := fun ℓ p => channelOptWeight ℓ w (B ℓ p)) hf_nn (fun γ => (he_int_le γ).2) hsum_opt
  have hae_e : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ∀ γ : MultipoleChannel, 0 ≤ e γ x ∧ e γ x ≤ 1 :=
    ae_all_iff.mpr (fun γ => (he γ).2.1)
  have hterm_meas : ∀ γ : MultipoleChannel, Measurable (fun x => ENNReal.ofReal (w x * e γ x)) :=
    fun γ => (hw_meas.mul (he γ).1).ennreal_ofReal
  have hlint_eq : (∫⁻ x in Ioi (0 : ℝ), ∑' γ : MultipoleChannel, ENNReal.ofReal (w x * e γ x)) =
      ENNReal.ofReal (∑' γ : MultipoleChannel, ∫ x in Ioi (0 : ℝ), w x * e γ x) := by
    rw [lintegral_tsum (fun γ => (hterm_meas γ).aemeasurable)]
    have hterm : ∀ γ : MultipoleChannel,
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (w x * e γ x)) =
          ENNReal.ofReal (∫ x in Ioi (0 : ℝ), w x * e γ x) := fun γ =>
      (ofReal_integral_eq_lintegral_ofReal (he_int_le γ).1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, (he γ).2.1] with x hx ⟨he0, _⟩
        exact mul_nonneg (hw_nn x hx) he0)).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hsum_e]
  have hlt_top : (∫⁻ x in Ioi (0 : ℝ), ∑' γ : MultipoleChannel, ENNReal.ofReal (w x * e γ x)) < ⊤ := by
    rw [hlint_eq]; exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      (∑' γ : MultipoleChannel, ENNReal.ofReal (w x * e γ x)) ≠ ⊤ :=
    (ae_lt_top (Measurable.tsum hterm_meas) hlt_top.ne).mono fun _ h => h.ne
  have hae_eq : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (w x * (∑' γ : MultipoleChannel, e γ x)) =
        ∑' γ : MultipoleChannel, ENNReal.ofReal (w x * e γ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_e, hae_fin] with x hx hγ hfin
    by_cases hwx : w x = 0
    · simp [hwx]
    · have hwx_pos : 0 < w x := lt_of_le_of_ne (hw_nn x hx) (Ne.symm hwx)
      have hsum_we : Summable (fun γ : MultipoleChannel => w x * e γ x) :=
        (ENNReal.summable_toReal hfin).congr fun γ =>
          ENNReal.toReal_ofReal (mul_nonneg hwx_pos.le (hγ γ).1)
      have hsum_e_x : Summable (fun γ : MultipoleChannel => e γ x) := by
        refine (hsum_we.mul_left (w x)⁻¹).congr fun γ => ?_
        field_simp [hwx_pos.ne']
      rw [← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun γ => mul_nonneg hwx_pos.le (hγ γ).1) hsum_we]
  have hmeas_sum : AEMeasurable (fun x : ℝ => w x * (∑' γ : MultipoleChannel, e γ x))
      (volume.restrict (Ioi (0 : ℝ))) :=
    hw_meas.aemeasurable.mul
      (aemeasurable_tsum_real_of_nonneg (fun γ => (he γ).1)
        (fun γ => (he γ).2.1.mono fun _ h => h.1))
  have hnn_sum : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ w x * (∑' γ : MultipoleChannel, e γ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_e] with x hx hγ
    exact mul_nonneg (hw_nn x hx) (tsum_nonneg fun γ => (hγ γ).1)
  have hlint_sum : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (w x * (∑' γ : MultipoleChannel, e γ x))) =
      ENNReal.ofReal (∑' γ : MultipoleChannel, ∫ x in Ioi (0 : ℝ), w x * e γ x) := by
    rw [lintegral_congr_ae hae_eq, hlint_eq]
  have hint_sum : IntegrableOn (fun x : ℝ => w x * (∑' γ : MultipoleChannel, e γ x)) (Ioi (0 : ℝ)) := by
    refine ⟨hmeas_sum.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (∫⁻ x in Ioi (0 : ℝ), ‖w x * (∑' γ : MultipoleChannel, e γ x)‖ₑ) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (w x * (∑' γ : MultipoleChannel, e γ x)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hnn_sum] with x hx
      exact Real.eNorm_eq_ofReal hx
    rw [hnorm, hlint_sum]
    exact ENNReal.ofReal_lt_top
  have hint_eq : (∫ x in Ioi (0 : ℝ), w x * (∑' γ : MultipoleChannel, e γ x)) =
      ∑' γ : MultipoleChannel, ∫ x in Ioi (0 : ℝ), w x * e γ x := by
    have h := ofReal_integral_eq_lintegral_ofReal hint_sum hnn_sum
    rw [hlint_sum] at h
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg_of_ae_restrict hnn_sum) (tsum_nonneg hf_nn)).mp h
  exact ⟨hint_sum, fun γ => (he_int_le γ).1, hsum_e, hint_eq, htsum_le⟩

/-- Part (i-a1): Equilibrium vanishing at `T1 = T2`. -/
private lemma theorem_5_ia_eq
    (R hbar kB c T : ℝ) (B : ℕ → Polarization → ℝ) (e a : MultipoleChannel → ℝ → ℝ)
    (hR : 0 < R) (_hhbar : 0 < hbar) (_hkB : 0 < kB) (hc : 0 < c) (_hT : 0 < T)
    (_hB : B = budgetGen ∨ B = budgetNonMag)
    (_he : ∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α))
    (_ha : ∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (a α))
    (hK : HasGlobalKirchhoff e a) :
    netRadiatedPower R hbar kB c T T e a = 0 ∧
    netRadiatedPower R hbar kB c T T e a * (T⁻¹ - T⁻¹) = 0 := by
  have hzero : netRadiatedPower R hbar kB c T T e a = 0 := by
    unfold netRadiatedPower
    have hcomp : ∀ᵐ ω : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        (∑' α : MultipoleChannel, e α (ω * R / c)) =
          (∑' α : MultipoleChannel, a α (ω * R / c)) := by
      have h := ae_Ioi_comp_mul_left (div_pos hR hc) hK
      filter_upwards [h] with ω hω
      simpa [show R / c * ω = ω * R / c by ring] using hω.2.2
    have hae0 : (fun ω : ℝ => (1 / (2 * Real.pi)) *
        (modalEnergy hbar kB T ω * (∑' α : MultipoleChannel, e α (ω * R / c)) -
         modalEnergy hbar kB T ω * (∑' α : MultipoleChannel, a α (ω * R / c)))) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hcomp] with ω hω
      rw [hω, sub_self, mul_zero]
    rw [integral_congr_ae hae0, integral_zero]
  exact ⟨hzero, by simp [hzero]⟩

private lemma measurable_planckWeight (ξ : ℝ) : Measurable (planckWeight ξ) :=
  measurable_id.div ((Real.measurable_exp.comp (measurable_id.div_const ξ)).sub measurable_const)

private lemma measurable_planckConductanceWeight (ξ : ℝ) : Measurable (planckConductanceWeight ξ) :=
  (((measurable_id.div_const ξ).pow_const 2).mul
    (Real.measurable_exp.comp (measurable_id.div_const ξ))).div
    (((Real.measurable_exp.comp (measurable_id.div_const ξ)).sub measurable_const).pow_const 2)

/-- Weak duality helper: under `HasPurcellBudget (Pi_val / 2) e`, the primal sum is bounded by
`unifDualRaw w B Pi_val`. -/
private lemma tsum_integral_le_unifDualRaw {w : ℝ → ℝ} {B : ℕ → Polarization → ℝ}
    {C0 α Pi_val : ℝ} (hC0 : 0 ≤ C0) (hα : 0 < α)
    (hB : B = budgetGen ∨ B = budgetNonMag)
    (hw_meas : Measurable w)
    (hw_nn : ∀ x, 0 < x → 0 ≤ w x)
    (hw_bound : ∀ x, 0 < x → w x ≤ C0 * x ^ (-(2 : ℤ)) * Real.exp (-α * x))
    (e : MultipoleChannel → ℝ → ℝ)
    (he : ∀ γ : MultipoleChannel, IsFeasibleSpectrum γ.ell (B γ.ell γ.pol) (e γ))
    (hPurcell : HasPurcellBudget (Pi_val / 2) e) :
    (∑' γ : MultipoleChannel, ∫ x in Ioi (0 : ℝ), w x * e γ x) ≤
      unifDualRaw w B Pi_val := by
  obtain ⟨_, hint_each, hsum_each, _, _⟩ :=
    integral_weight_tsum_le hC0 hα hB hw_meas hw_nn hw_bound e he
  have hsum_opt := (summable_sqrt_and_channelOptWeight_of_exp_decay hC0 hα hB
    (fun _ => hw_meas.aemeasurable) (fun _ => hw_nn) (fun _ => hw_bound)).1
  have hlow : ∀ muP : ℝ, 0 ≤ muP →
      (∑' γ : MultipoleChannel, ∫ x in Ioi (0 : ℝ), w x * e γ x) ≤
        unifDualObj w B Pi_val muP := by
    intro muP hmuP
    unfold unifDualObj
    have hbdd_pen : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ p : Polarization,
        BddAbove {val : ℝ | ∃ f : ℝ → ℝ, IsFeasibleSpectrum ℓ (B ℓ p) f ∧
          IntegrableOn (fun x => w x * f x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x))) (Ioi (0 : ℝ)) ∧
          val = ∫ x in Ioi (0 : ℝ), (w x * f x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x)))} ∧
        0 ≤ channelOptPenalizedWeight ℓ w muP (B ℓ p) ∧
        channelOptPenalizedWeight ℓ w muP (B ℓ p) ≤ channelOptWeight ℓ w (B ℓ p) := by
      intro ℓ hℓ p
      have hBp := (budget_pos hB ℓ hℓ p).le
      have hle_opt : ∀ f, IsFeasibleSpectrum ℓ (B ℓ p) f →
          IntegrableOn (fun x => w x * f x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x))) (Ioi (0 : ℝ)) →
          (∫ x in Ioi (0 : ℝ), (w x * f x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x)))) ≤
            channelOptWeight ℓ w (B ℓ p) := by
        intro f hf hf_int
        have hf_w := (channelOptWeight_exp_decay hC0 hα hw_meas.aemeasurable hw_nn hw_bound ℓ hℓ hBp).1 f hf
        refine le_trans ?_ hf_w.2
        refine setIntegral_mono_ae_restrict hf_int hf_w.1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hf.2.1] with x hx ⟨hf0, _⟩
        have hsq : Real.sqrt (1 - f x) ≤ 1 := by
          calc Real.sqrt (1 - f x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
            _ = 1 := Real.sqrt_one
        have hnn : 0 ≤ muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x)) :=
          mul_nonneg (mul_nonneg hmuP (zpow_nonneg hx.le _)) (by linarith)
        linarith
      have hbdd : BddAbove {val : ℝ | ∃ f : ℝ → ℝ, IsFeasibleSpectrum ℓ (B ℓ p) f ∧
          IntegrableOn (fun x => w x * f x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x))) (Ioi (0 : ℝ)) ∧
          val = ∫ x in Ioi (0 : ℝ), (w x * f x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x)))} :=
        ⟨channelOptWeight ℓ w (B ℓ p), by rintro _ ⟨f, hf, hf_int, rfl⟩; exact hle_opt f hf hf_int⟩
      refine ⟨hbdd, channelOptPenalizedWeight_nonneg ℓ w muP hBp hbdd, ?_⟩
      unfold channelOptPenalizedWeight
      refine csSup_le ⟨0, fun _ => 0, zero_isFeasibleSpectrum ℓ hBp,
        by simp [mul_zero, sub_zero, Real.sqrt_one, sub_self], by simp⟩ ?_
      rintro _ ⟨f, hf, hf_int, rfl⟩
      exact hle_opt f hf hf_int
    have hsum_pen : Summable (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOptPenalizedWeight (n + 1) w muP (B (n + 1) Polarization.TM) +
         channelOptPenalizedWeight (n + 1) w muP (B (n + 1) Polarization.TE))) := by
      refine Summable.of_nonneg_of_le (fun n => by
          have h1 := (hbdd_pen (n + 1) (Nat.succ_pos n) Polarization.TM).2.1
          have h2 := (hbdd_pen (n + 1) (Nat.succ_pos n) Polarization.TE).2.1
          positivity)
        (fun n => mul_le_mul_of_nonneg_left
          (add_le_add (hbdd_pen (n + 1) (Nat.succ_pos n) Polarization.TM).2.2
            (hbdd_pen (n + 1) (Nat.succ_pos n) Polarization.TE).2.2) (by positivity))
        hsum_opt
    have hpur_int : ∀ γ : MultipoleChannel,
        IntegrableOn (fun x => muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e γ x))) (Ioi (0 : ℝ)) := by
      intro γ
      have h1 : IntegrableOn (fun x => muP * ((1 - Real.sqrt (1 - e γ x)) / x ^ 4)) (Ioi (0 : ℝ)) :=
        (hPurcell.2.1 γ).const_mul muP
      exact IntegrableOn.congr_fun h1 (fun x _ => by rw [zpow_neg, zpow_ofNat]; ring) measurableSet_Ioi
    have hpos_le : ∀ γ : MultipoleChannel,
        max 0 (∫ x in Ioi (0 : ℝ), (w x * e γ x -
          muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e γ x)))) ≤
          channelOptPenalizedWeight γ.ell w muP (B γ.ell γ.pol) := by
      intro γ
      have hinfo := hbdd_pen γ.ell γ.ell_pos γ.pol
      exact max_le hinfo.2.1
        (le_csSup hinfo.1 ⟨e γ, he γ, (hint_each γ).sub (hpur_int γ), rfl⟩)
    obtain ⟨hsum_max, htsum_max⟩ := summable_and_tsum_multipole_le
      (g := fun ℓ p => channelOptPenalizedWeight ℓ w muP (B ℓ p))
      (fun _ => le_max_left 0 _) hpos_le hsum_pen
    have hsum_pur := hPurcell.2.2.1.mul_left muP
    have hsplit_ch : ∀ γ : MultipoleChannel,
        (∫ x in Ioi (0 : ℝ), w x * e γ x) =
          (∫ x in Ioi (0 : ℝ), (w x * e γ x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e γ x)))) +
          muP * (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e γ x)) / x ^ 4) := by
      intro γ
      have hsub := integral_sub (hint_each γ) (hpur_int γ)
      have hpur_eq : (∫ x in Ioi (0 : ℝ), muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e γ x))) =
          muP * (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e γ x)) / x ^ 4) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [zpow_neg, zpow_ofNat]; ring
      rw [hsub, hpur_eq]; ring
    have hle_sum : (∑' γ : MultipoleChannel, ∫ x in Ioi (0 : ℝ), w x * e γ x) ≤
        (∑' γ : MultipoleChannel, max 0 (∫ x in Ioi (0 : ℝ), (w x * e γ x -
          muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - e γ x))))) +
        muP * (∑' γ : MultipoleChannel, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e γ x)) / x ^ 4) := by
      rw [← tsum_mul_left, ← Summable.tsum_add hsum_max hsum_pur]
      refine Summable.tsum_le_tsum (fun γ => ?_) hsum_each (hsum_max.add hsum_pur)
      rw [hsplit_ch γ]
      exact add_le_add (le_max_right 0 _) (le_refl _)
    have hpur_cap : muP * (∑' γ : MultipoleChannel,
        ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e γ x)) / x ^ 4) ≤ muP * Pi_val / 2 := by
      have h := mul_le_mul_of_nonneg_left hPurcell.2.2.2 hmuP
      linarith
    linarith
  unfold unifDualRaw
  refine le_csInf ⟨unifDualObj w B Pi_val 0, 0, le_refl 0, rfl⟩ ?_
  rintro _ ⟨muP, hmuP, rfl⟩
  exact hlow muP hmuP

/-- Part (i-a2): Nonequilibrium bath ceilings (`netPowerMax`, entropy production, reverse ordering,
and `netPowerMaxUnif`). -/
private lemma theorem_5_ia_neq
    (R hbar kB c T1 T2 : ℝ) (B : ℕ → Polarization → ℝ)
    (e a : MultipoleChannel → ℝ → ℝ)
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT2 : 0 < T2) (hT : T2 < T1)
    (hB : B = budgetGen ∨ B = budgetNonMag)
    (he : ∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α))
    (_ha : ∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (a α))
    (hK : HasGlobalKirchhoff e a) :
    netRadiatedPower R hbar kB c T1 T2 e a ≤ netPowerMax R hbar kB c T1 T2 B ∧
    netRadiatedPower R hbar kB c T1 T2 e a * (T2⁻¹ - T1⁻¹) ≤
      netPowerMax R hbar kB c T1 T2 B * (T2⁻¹ - T1⁻¹) ∧
    |netRadiatedPower R hbar kB c T2 T1 e a| ≤ netPowerMax R hbar kB c T1 T2 B ∧
    (∀ Pi_val : ℝ, 0 < Pi_val → HasPurcellBudget (Pi_val / 2) e →
      netRadiatedPower R hbar kB c T1 T2 e a ≤
        netPowerMaxUnif R hbar kB c T1 T2 B Pi_val) := by
  have hT1 : 0 < T1 := lt_trans hT2 hT
  set ξ1 : ℝ := thermalSize R kB T1 hbar c
  set ξ2 : ℝ := thermalSize R kB T2 hbar c
  have hξ1 : 0 < ξ1 := by unfold ξ1 thermalSize; positivity
  have hξ2 : 0 < ξ2 := by unfold ξ2 thermalSize; positivity
  set w : ℝ → ℝ := fun x => planckWeight ξ1 x - planckWeight ξ2 x
  have hmod_eq : ∀ ω : ℝ, 0 < ω →
      modalEnergy hbar kB T1 ω - modalEnergy hbar kB T2 ω =
        (hbar * c / R) * w (ω * R / c) := by
    intro ω hω
    simp only [modalEnergy, not_le.mpr hT1, not_le.mpr hT2, ↓reduceIte, w, planckWeight, ξ1, ξ2,
      thermalSize]
    have hr1 : ω * R / c / (R * kB * T1 / (hbar * c)) = hbar * ω / (kB * T1) := by
      field_simp [hR.ne', hhbar.ne', hkB.ne', hc.ne', hT1.ne']
    have hr2 : ω * R / c / (R * kB * T2 / (hbar * c)) = hbar * ω / (kB * T2) := by
      field_simp [hR.ne', hhbar.ne', hkB.ne', hc.ne', hT2.ne']
    rw [hr1, hr2]
    field_simp [hR.ne', hc.ne']
  have hw_nn : ∀ x, 0 < x → 0 ≤ w x := by
    intro x hx
    have hω : 0 < c * x / R := by positivity
    have hlt := modalEnergy_lt_of_lt hhbar hkB hω hT2 hT
    have hrew := hmod_eq (c * x / R) hω
    have hxrew : c * x / R * R / c = x := by field_simp [hR.ne', hc.ne']
    rw [hxrew] at hrew
    have hpos : 0 < hbar * c / R := by positivity
    nlinarith
  have hw_meas : Measurable w := (measurable_planckWeight ξ1).sub (measurable_planckWeight ξ2)
  have hw_bound : ∀ x, 0 < x →
      w x ≤ (64 * ξ1 ^ 3) * x ^ (-(2 : ℤ)) * Real.exp (-(1 / (4 * ξ1)) * x) := by
    intro x hx
    have hle1 : w x ≤ planckWeight ξ1 x := by
      simp only [w]; linarith [planckWeight_pos hξ2 hx]
    have hle2 := planckWeight_le_two_mul_exp hξ1 hx
    have hu : 0 < x / (4 * ξ1) := by positivity
    have hsq : (x / (4 * ξ1)) ^ 2 / 2 ≤ Real.exp (x / (4 * ξ1)) := by
      simpa [Nat.factorial] using pow_div_factorial_le_exp hu.le 2
    have hmul : x ^ 2 * Real.exp (-x / (2 * ξ1)) ≤ 32 * ξ1 ^ 2 * Real.exp (-(1 / (4 * ξ1)) * x) := by
      have hexp : Real.exp (-x / (2 * ξ1)) = Real.exp (-(1 / (4 * ξ1)) * x) * (Real.exp (x / (4 * ξ1)))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hinv : x ^ 2 * (Real.exp (x / (4 * ξ1)))⁻¹ ≤ 32 * ξ1 ^ 2 := by
        rw [mul_inv_le_iff₀ (Real.exp_pos _)]
        have : x ^ 2 = 32 * ξ1 ^ 2 * ((x / (4 * ξ1)) ^ 2 / 2) := by field_simp [hξ1.ne']; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      calc x ^ 2 * (Real.exp (-(1 / (4 * ξ1)) * x) * (Real.exp (x / (4 * ξ1)))⁻¹)
          = (x ^ 2 * (Real.exp (x / (4 * ξ1)))⁻¹) * Real.exp (-(1 / (4 * ξ1)) * x) := by ring
        _ ≤ (32 * ξ1 ^ 2) * Real.exp (-(1 / (4 * ξ1)) * x) :=
            mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    have hinv2 : x ^ (-(2 : ℤ)) = (x ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    rw [hinv2]
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    calc w x ≤ 2 * ξ1 * Real.exp (-x / (2 * ξ1)) := le_trans hle1 hle2
      _ = 2 * ξ1 * (x ^ 2 * Real.exp (-x / (2 * ξ1))) * (x ^ 2)⁻¹ := by field_simp [hx2.ne']
      _ ≤ 2 * ξ1 * (32 * ξ1 ^ 2 * Real.exp (-(1 / (4 * ξ1)) * x)) * (x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by positivity)) (by positivity)
      _ = 64 * ξ1 ^ 3 * (x ^ 2)⁻¹ * Real.exp (-(1 / (4 * ξ1)) * x) := by ring
  have hK_omega : ∀ᵐ ω : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      (∑' α : MultipoleChannel, e α (ω * R / c)) =
        (∑' α : MultipoleChannel, a α (ω * R / c)) := by
    have h := ae_Ioi_comp_mul_left (div_pos hR hc) hK
    filter_upwards [h] with ω hω
    simpa [show R / c * ω = ω * R / c by ring] using hω.2.2
  have hP_eq : netRadiatedPower R hbar kB c T1 T2 e a =
      (hbar * c ^ 2 / (2 * Real.pi * R ^ 2)) *
        ∫ x in Ioi (0 : ℝ), w x * (∑' α : MultipoleChannel, e α x) := by
    unfold netRadiatedPower
    have hae : (fun ω : ℝ => (1 / (2 * Real.pi)) *
        (modalEnergy hbar kB T1 ω * (∑' α : MultipoleChannel, e α (ω * R / c)) -
         modalEnergy hbar kB T2 ω * (∑' α : MultipoleChannel, a α (ω * R / c)))) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun ω : ℝ => (hbar * c / (2 * Real.pi * R)) *
          (w ((R / c) * ω) * (∑' α : MultipoleChannel, e α ((R / c) * ω)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hK_omega] with ω hω hKa
      rw [← hKa, ← sub_mul, hmod_eq ω hω]
      have hrc : ω * R / c = (R / c) * ω := by ring
      rw [hrc]; ring
    rw [integral_congr_ae hae, integral_const_mul]
    have hsub := integral_comp_mul_left_Ioi
      (fun x : ℝ => w x * (∑' α : MultipoleChannel, e α x)) 0 (div_pos hR hc)
    rw [mul_zero, smul_eq_mul] at hsub
    rw [hsub]
    field_simp [hR.ne', hc.ne']
  have hP_rev : netRadiatedPower R hbar kB c T2 T1 e a =
      -netRadiatedPower R hbar kB c T1 T2 e a := by
    unfold netRadiatedPower
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hK_omega] with ω hKa
    rw [← hKa]; ring
  obtain ⟨_, _, _, hint_eq, htsum_le⟩ :=
    integral_weight_tsum_le (by positivity) (by positivity) hB hw_meas hw_nn hw_bound e he
  have hP_nn : 0 ≤ netRadiatedPower R hbar kB c T1 T2 e a := by
    rw [hP_eq]
    refine mul_nonneg (by positivity) (setIntegral_nonneg_of_ae_restrict ?_)
    have hae_e : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ∀ α : MultipoleChannel, 0 ≤ e α x ∧ e α x ≤ 1 :=
      ae_all_iff.mpr (fun α => (he α).2.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_e] with x hx hα
    exact mul_nonneg (hw_nn x hx) (tsum_nonneg fun α => (hα α).1)
  have hP_le : netRadiatedPower R hbar kB c T1 T2 e a ≤ netPowerMax R hbar kB c T1 T2 B := by
    rw [hP_eq, hint_eq]
    unfold netPowerMax
    exact mul_le_mul_of_nonneg_left htsum_le (by positivity)
  refine ⟨hP_le, ?_, ?_, ?_⟩
  · have hinv : 0 < T2⁻¹ - T1⁻¹ := sub_pos.mpr (inv_strictAnti₀ hT2 hT)
    exact mul_le_mul_of_nonneg_right hP_le hinv.le
  · rw [hP_rev, abs_neg, abs_of_nonneg hP_nn]
    exact hP_le
  · intro Pi_val _hPi hPurcell
    rw [hP_eq, hint_eq]
    unfold netPowerMaxUnif
    exact mul_le_mul_of_nonneg_left
      (tsum_integral_le_unifDualRaw (by positivity) (by positivity) hB hw_meas hw_nn hw_bound e he hPurcell)
      (by positivity)

/-- Part (i-c): All-`ξ` unified Purcell conductance ceiling under `HasPurcellBudget (2 * π) e`. -/
private lemma theorem_5_ic
    (R hbar kB c T : ℝ) (e : MultipoleChannel → ℝ → ℝ)
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT : 0 < T)
    (hPurcell : HasPurcellBudget (2 * Real.pi) e) :
    let ξ : ℝ := thermalSize R kB T hbar c
    let Grad : ℝ := (kB * c / (2 * Real.pi * R)) *
      ∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x)
    Grad ≤ 16 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 3 *
      ((15 * M6Const / (2 * Real.pi ^ 3)) * ξ) := by
  intro ξ Grad
  have hξ : 0 < ξ := by unfold ξ thermalSize; positivity
  have hM6_pos : 0 < M6Const := M6Const_pos
  have hw_meas : Measurable (planckConductanceWeight ξ) := measurable_planckConductanceWeight ξ
  have hpt : ∀ α : MultipoleChannel, ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      planckConductanceWeight ξ x * e α x ≤
        (2 * ξ ^ 4 * M6Const) * ((1 - Real.sqrt (1 - e α x)) / x ^ 4) := by
    intro α
    filter_upwards [ae_restrict_mem measurableSet_Ioi, (hPurcell.1 α).2] with x hx ⟨he0, he1⟩
    have hx0 : 0 < x := hx
    have hu : 0 < x / ξ := div_pos hx0 hξ
    have hM6 := pow_six_mul_exp_div_sq_le_M6 hu
    have hwx : x ^ 4 * planckConductanceWeight ξ x ≤ ξ ^ 4 * M6Const := by
      unfold planckConductanceWeight
      have heq : x ^ 4 * ((x / ξ) ^ 2 * Real.exp (x / ξ) / (Real.exp (x / ξ) - 1) ^ 2) =
          ξ ^ 4 * ((x / ξ) ^ 6 * Real.exp (x / ξ) / (Real.exp (x / ξ) - 1) ^ 2) := by
        field_simp [hξ.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hM6 (by positivity)
    have hwx' : planckConductanceWeight ξ x ≤ ξ ^ 4 * M6Const / x ^ 4 := by
      rw [le_div_iff₀ (pow_pos hx0 4)]; linarith
    have he2 := le_two_mul_one_sub_sqrt_one_sub he0 he1
    calc planckConductanceWeight ξ x * e α x
        ≤ (ξ ^ 4 * M6Const / x ^ 4) * (2 * (1 - Real.sqrt (1 - e α x))) :=
          mul_le_mul hwx' he2 he0 (by positivity)
      _ = (2 * ξ ^ 4 * M6Const) * ((1 - Real.sqrt (1 - e α x)) / x ^ 4) := by ring
  have hterm_meas : ∀ α : MultipoleChannel,
      Measurable (fun x => ENNReal.ofReal (planckConductanceWeight ξ x * e α x)) :=
    fun α => (hw_meas.mul (hPurcell.1 α).1).ennreal_ofReal
  have hlint_le : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal
      (planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x))) ≤
      ENNReal.ofReal ((2 * ξ ^ 4 * M6Const) * (2 * Real.pi)) := by
    have hterm_le : ∀ α : MultipoleChannel,
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (planckConductanceWeight ξ x * e α x)) ≤
          ENNReal.ofReal ((2 * ξ ^ 4 * M6Const) *
            ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) := by
      intro α
      have hdom := (hPurcell.2.1 α).const_mul (2 * ξ ^ 4 * M6Const)
      have hint_α : IntegrableOn (fun x => planckConductanceWeight ξ x * e α x) (Ioi (0 : ℝ)) := by
        refine hdom.mono' (hw_meas.mul (hPurcell.1 α).1).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi, (hPurcell.1 α).2, hpt α] with x hx ⟨he0, _⟩ hle
        rw [Real.norm_of_nonneg (mul_nonneg (planckConductanceWeight_pos hξ hx).le he0)]
        exact hle
      rw [← ofReal_integral_eq_lintegral_ofReal hint_α (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, (hPurcell.1 α).2] with x hx ⟨he0, _⟩
        exact mul_nonneg (planckConductanceWeight_pos hξ hx).le he0)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← integral_const_mul]
      exact setIntegral_mono_ae_restrict hint_α hdom (hpt α)
    have hsum_enn : (∫⁻ x in Ioi (0 : ℝ), ∑' α : MultipoleChannel,
        ENNReal.ofReal (planckConductanceWeight ξ x * e α x)) ≤
        ENNReal.ofReal ((2 * ξ ^ 4 * M6Const) * (2 * Real.pi)) := by
      rw [lintegral_tsum (fun α => (hterm_meas α).aemeasurable)]
      calc (∑' α : MultipoleChannel, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (planckConductanceWeight ξ x * e α x))
          ≤ ∑' α : MultipoleChannel, ENNReal.ofReal ((2 * ξ ^ 4 * M6Const) *
              ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) :=
            tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (∑' α : MultipoleChannel, (2 * ξ ^ 4 * M6Const) *
              ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) := by
            rw [ENNReal.ofReal_tsum_of_nonneg _ (hPurcell.2.2.1.mul_left _)]
            intro α
            refine mul_nonneg (by positivity) (setIntegral_nonneg_of_ae_restrict ?_)
            filter_upwards [ae_restrict_mem measurableSet_Ioi, (hPurcell.1 α).2] with x hx ⟨he0, _⟩
            have hsq : Real.sqrt (1 - e α x) ≤ 1 := by
              calc Real.sqrt (1 - e α x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
                _ = 1 := Real.sqrt_one
            exact div_nonneg (by linarith) (pow_nonneg hx.le 4)
        _ = ENNReal.ofReal ((2 * ξ ^ 4 * M6Const) *
              ∑' α : MultipoleChannel, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e α x)) / x ^ 4) := by
            rw [tsum_mul_left]
        _ ≤ ENNReal.ofReal ((2 * ξ ^ 4 * M6Const) * (2 * Real.pi)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPurcell.2.2.2 (by positivity))
    have hae_fin : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
        (∑' α : MultipoleChannel, ENNReal.ofReal (planckConductanceWeight ξ x * e α x)) ≠ ⊤ :=
      (ae_lt_top (Measurable.tsum hterm_meas)
        (lt_of_le_of_lt hsum_enn ENNReal.ofReal_lt_top).ne).mono fun _ h => h.ne
    have hae_e : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ∀ α : MultipoleChannel, 0 ≤ e α x ∧ e α x ≤ 1 :=
      ae_all_iff.mpr (fun α => (hPurcell.1 α).2)
    have hae_eq : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
        ENNReal.ofReal (planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x)) =
          ∑' α : MultipoleChannel, ENNReal.ofReal (planckConductanceWeight ξ x * e α x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_e, hae_fin] with x hx hα hfin
      have hwx : 0 < planckConductanceWeight ξ x := planckConductanceWeight_pos hξ hx
      have hsum_we : Summable (fun α => planckConductanceWeight ξ x * e α x) :=
        (ENNReal.summable_toReal hfin).congr fun α =>
          ENNReal.toReal_ofReal (mul_nonneg hwx.le (hα α).1)
      have hsum_e_x : Summable (fun α => e α x) := by
        refine (hsum_we.mul_left (planckConductanceWeight ξ x)⁻¹).congr fun α => ?_
        field_simp [hwx.ne']
      rw [← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun α => mul_nonneg hwx.le (hα α).1) hsum_we]
    rwa [lintegral_congr_ae hae_eq]
  have hae_e : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ∀ α : MultipoleChannel, 0 ≤ e α x ∧ e α x ≤ 1 :=
    ae_all_iff.mpr (fun α => (hPurcell.1 α).2)
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_e] with x hx hα
    exact mul_nonneg (planckConductanceWeight_pos hξ hx).le (tsum_nonneg fun α => (hα α).1)
  have hint : IntegrableOn (fun x => planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x)) (Ioi (0 : ℝ)) := by
    refine ⟨(hw_meas.aemeasurable.mul
      (aemeasurable_tsum_real_of_nonneg (fun α => (hPurcell.1 α).1)
        (fun α => (hPurcell.1 α).2.mono fun _ h => h.1))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (∫⁻ x in Ioi (0 : ℝ), ‖planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x)‖ₑ) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hnn] with x hx; exact Real.eNorm_eq_ofReal hx
    rw [hnorm]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hint_le : (∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x)) ≤
      (2 * ξ ^ 4 * M6Const) * (2 * Real.pi) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  have hpref : 16 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 3 *
      ((15 * M6Const / (2 * Real.pi ^ 3)) * ξ) =
      (kB * c / (2 * Real.pi * R)) * ((2 * ξ ^ 4 * M6Const) * (2 * Real.pi)) := by
    unfold stefanBoltzmannConst ξ thermalSize
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hR.ne', hhbar.ne', hkB.ne', hc.ne', hT.ne', hpi]
    ring
  rw [hpref]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

/-! ### Section 4: Part (i-b) Conductance `HasDerivAt`, `PsiG → 1`, and Exact Small-`ξ` `M_6` Slopes -/

/-- Inverse-square exponential bound for `planckConductanceWeight ξ`. -/
private lemma planckConductanceWeight_exp_bound {ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) (hx : 0 < x) :
    planckConductanceWeight ξ x ≤
      (648 * ξ ^ 2) * x ^ (-(2 : ℤ)) * Real.exp (-(1 / (6 * ξ)) * x) := by
  have h1 := planckConductanceWeight_le_nine_mul_exp hξ hx
  have hu : 0 < x / (6 * ξ) := by positivity
  have hsq : (x / (6 * ξ)) ^ 2 / 2 ≤ Real.exp (x / (6 * ξ)) := by
    simpa [Nat.factorial] using pow_div_factorial_le_exp hu.le 2
  have hmul : x ^ 2 * Real.exp (-x / (3 * ξ)) ≤ 72 * ξ ^ 2 * Real.exp (-(1 / (6 * ξ)) * x) := by
    have hexp : Real.exp (-x / (3 * ξ)) = Real.exp (-(1 / (6 * ξ)) * x) * (Real.exp (x / (6 * ξ)))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hinv : x ^ 2 * (Real.exp (x / (6 * ξ)))⁻¹ ≤ 72 * ξ ^ 2 := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      have : x ^ 2 = 72 * ξ ^ 2 * ((x / (6 * ξ)) ^ 2 / 2) := by field_simp [hξ.ne']; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    calc x ^ 2 * (Real.exp (-(1 / (6 * ξ)) * x) * (Real.exp (x / (6 * ξ)))⁻¹)
        = (x ^ 2 * (Real.exp (x / (6 * ξ)))⁻¹) * Real.exp (-(1 / (6 * ξ)) * x) := by ring
      _ ≤ (72 * ξ ^ 2) * Real.exp (-(1 / (6 * ξ)) * x) :=
          mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
  have hinv2 : x ^ (-(2 : ℤ)) = (x ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hinv2]
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  calc planckConductanceWeight ξ x
      ≤ 9 * Real.exp (-x / (3 * ξ)) := h1
    _ = 9 * (x ^ 2 * Real.exp (-x / (3 * ξ))) * (x ^ 2)⁻¹ := by field_simp [hx2.ne']
    _ ≤ 9 * (72 * ξ ^ 2 * Real.exp (-(1 / (6 * ξ)) * x)) * (x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) (by positivity)
    _ = 648 * ξ ^ 2 * (x ^ 2)⁻¹ * Real.exp (-(1 / (6 * ξ)) * x) := by ring

/-- Integral comparison bound: for all `p ≥ 0` and `β > 0`,
`∑' n, (n + 1)^p * exp(-β (n + 1)) ≤ exp(β) * β^{-(p + 1)} * Γ(p + 1)`. -/
private lemma tsum_rpow_mul_exp_neg_le {p β : ℝ} (hp : 0 ≤ p) (hβ : 0 < β) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-β * ((n + 1 : ℕ) : ℝ))) ∧
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-β * ((n + 1 : ℕ) : ℝ))) ≤
      Real.exp β * β ^ (-(p + 1)) * Real.Gamma (p + 1) := by
  obtain ⟨hint, heq⟩ := integral_rpow_mul_exp_neg_mul (p + 1) β (by linarith) hβ
  have hsimp_int : IntegrableOn (fun x : ℝ => x ^ p * Real.exp (-β * x)) (Ioi (0 : ℝ)) := by
    simpa only [add_sub_cancel_right] using hint
  have hsimp_eq : (∫ x in Ioi (0 : ℝ), x ^ p * Real.exp (-β * x)) = β ^ (-(p + 1)) * Real.Gamma (p + 1) := by
    simpa only [add_sub_cancel_right] using heq
  have hstep : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-β * ((n + 1 : ℕ) : ℝ)) ≤
        Real.exp β * ∫ x in Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ), x ^ p * Real.exp (-β * x) := by
    intro n
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsub : Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) ⊆ Ioi (0 : ℝ) :=
      fun x hx => lt_trans hn1 hx.1
    have hint_n : IntegrableOn (fun x : ℝ => x ^ p * Real.exp (-β * x))
        (Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := hsimp_int.mono_set hsub
    have hconst_int : IntegrableOn (fun _ : ℝ => ((n + 1 : ℕ) : ℝ) ^ p *
        Real.exp (-β * ((n + 2 : ℕ) : ℝ))) (Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hle_int : (∫ _x in Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-β * ((n + 2 : ℕ) : ℝ))) ≤
        ∫ x in Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ), x ^ p * Real.exp (-β * x) := by
      refine setIntegral_mono_on hconst_int hint_n measurableSet_Ioc fun x hx => ?_
      have hx_pow : ((n + 1 : ℕ) : ℝ) ^ p ≤ x ^ p := Real.rpow_le_rpow hn1.le hx.1.le hp
      have hx_exp : Real.exp (-β * ((n + 2 : ℕ) : ℝ)) ≤ Real.exp (-β * x) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.2])
      exact mul_le_mul hx_pow hx_exp (Real.exp_pos _).le (Real.rpow_nonneg (lt_trans hn1 hx.1).le _)
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc] at hle_int
    have hdiff : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hdiff, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at hle_int
    have hexp_mul : Real.exp β * Real.exp (-β * ((n + 2 : ℕ) : ℝ)) =
        Real.exp (-β * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-β * ((n + 1 : ℕ) : ℝ))
        = Real.exp β * (((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-β * ((n + 2 : ℕ) : ℝ))) := by
          rw [← mul_assoc, mul_comm (Real.exp β), mul_assoc, hexp_mul]
      _ ≤ Real.exp β * ∫ x in Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ), x ^ p * Real.exp (-β * x) :=
          mul_le_mul_of_nonneg_left hle_int (Real.exp_pos _).le
  have hsum_range : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-β * ((n + 1 : ℕ) : ℝ))) ≤
        Real.exp β * β ^ (-(p + 1)) * Real.Gamma (p + 1) := by
    intro N
    have hunion : ∀ M : ℕ,
        (∑ n ∈ Finset.range M, ∫ x in Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ), x ^ p * Real.exp (-β * x)) =
          ∫ x in Ioc (1 : ℝ) ((M + 1 : ℕ) : ℝ), x ^ p * Real.exp (-β * x) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hdisj : Disjoint (Ioc (1 : ℝ) ((k + 1 : ℕ) : ℝ))
            (Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) :=
          Ioc_disjoint_Ioc_of_le (le_refl _)
        have hu : Ioc (1 : ℝ) ((k + 1 : ℕ) : ℝ) ∪ Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) =
            Ioc (1 : ℝ) ((k + 2 : ℕ) : ℝ) :=
          Ioc_union_Ioc_eq_Ioc (by exact_mod_cast Nat.succ_pos k) (by push_cast; linarith)
        have hi1 : IntegrableOn (fun x : ℝ => x ^ p * Real.exp (-β * x))
            (Ioc (1 : ℝ) ((k + 1 : ℕ) : ℝ)) :=
          hsimp_int.mono_set (fun x hx => lt_trans zero_lt_one hx.1)
        have hi2 : IntegrableOn (fun x : ℝ => x ^ p * Real.exp (-β * x))
            (Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) :=
          hsimp_int.mono_set (fun x hx => lt_trans (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hx.1)
        rw [← setIntegral_union hdisj measurableSet_Ioc hi1 hi2, hu]
    have hle1 : (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-β * ((n + 1 : ℕ) : ℝ))) ≤
        Real.exp β * ∫ x in Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), x ^ p * Real.exp (-β * x) := by
      rw [← hunion N, Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ => hstep n
    have hle2 : (∫ x in Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), x ^ p * Real.exp (-β * x)) ≤
        ∫ x in Ioi (0 : ℝ), x ^ p * Real.exp (-β * x) := by
      refine setIntegral_mono_set hsimp_int ?_ (Eventually.of_forall fun x hx => lt_trans zero_lt_one hx.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
    calc (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-β * ((n + 1 : ℕ) : ℝ)))
        ≤ Real.exp β * ∫ x in Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), x ^ p * Real.exp (-β * x) := hle1
      _ ≤ Real.exp β * ∫ x in Ioi (0 : ℝ), x ^ p * Real.exp (-β * x) :=
          mul_le_mul_of_nonneg_left hle2 (Real.exp_pos _).le
      _ = Real.exp β * β ^ (-(p + 1)) * Real.Gamma (p + 1) := by rw [hsimp_eq]; ring
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-β * ((n + 1 : ℕ) : ℝ))) :=
    summable_of_sum_range_le (fun _ => by positivity) hsum_range
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hsum_range⟩

/-- Part (i-b1): Linear-response radiative conductance `HasDerivAt` and Herglotz--Chu ceiling. -/
private lemma theorem_5_ib_deriv
    (R hbar kB c T : ℝ) (B : ℕ → Polarization → ℝ) (e a : MultipoleChannel → ℝ → ℝ)
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT : 0 < T)
    (hB : B = budgetGen ∨ B = budgetNonMag)
    (he : ∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α))
    (ha : ∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (a α))
    (hK : HasGlobalKirchhoff e a) :
    let ξ : ℝ := thermalSize R kB T hbar c
    let Grad : ℝ := (kB * c / (2 * Real.pi * R)) *
      ∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x)
    HasDerivAt (fun T1 : ℝ => netRadiatedPower R hbar kB c T1 T e a) Grad T ∧
    Grad ≤ 16 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 3 * PsiG B ξ := by
  intro ξ Grad
  have hξ : 0 < ξ := by unfold ξ thermalSize; positivity
  set ξhi : ℝ := thermalSize R kB (3 * T / 2) hbar c
  have hξhi : 0 < ξhi := by unfold ξhi thermalSize; positivity
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun T1 ω => (1 / (2 * Real.pi)) *
    (modalEnergy hbar kB T1 ω * (∑' α : MultipoleChannel, e α (ω * R / c)) -
     modalEnergy hbar kB T ω * (∑' α : MultipoleChannel, a α (ω * R / c)))
  let F' : ℝ → ℝ → ℝ := fun T1 ω => (1 / (2 * Real.pi)) *
    (kB * planckConductanceWeight (thermalSize R kB T1 hbar c) (ω * R / c) *
      (∑' α : MultipoleChannel, e α (ω * R / c)))
  let bound : ℝ → ℝ := fun ω => (1 / (2 * Real.pi)) *
    (kB * planckConductanceWeight ξhi (ω * R / c) *
      (∑' α : MultipoleChannel, e α (ω * R / c)))
  have he_sum_meas : AEMeasurable (fun ω : ℝ => ∑' α : MultipoleChannel, e α (ω * R / c)) μ := by
    refine aemeasurable_tsum_real_of_nonneg
      (fun α => (he α).1.comp ((measurable_id.mul_const R).div_const c)) (fun α => ?_)
    have h := ae_Ioi_comp_mul_left (div_pos hR hc) ((he α).2.1.mono fun _ h => h.1)
    filter_upwards [h] with ω hω
    simpa [show R / c * ω = ω * R / c by ring] using hω
  have ha_sum_meas : AEMeasurable (fun ω : ℝ => ∑' α : MultipoleChannel, a α (ω * R / c)) μ := by
    refine aemeasurable_tsum_real_of_nonneg
      (fun α => (ha α).1.comp ((measurable_id.mul_const R).div_const c)) (fun α => ?_)
    have h := ae_Ioi_comp_mul_left (div_pos hR hc) ((ha α).2.1.mono fun _ h => h.1)
    filter_upwards [h] with ω hω
    simpa [show R / c * ω = ω * R / c by ring] using hω
  have hmod_meas : ∀ t : ℝ, Measurable (fun ω : ℝ => modalEnergy hbar kB t ω) := by
    intro t
    unfold modalEnergy
    by_cases ht : t ≤ 0
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      exact (measurable_const.mul measurable_id).div
        ((Real.measurable_exp.comp ((measurable_const.mul measurable_id).div_const (kB * t))).sub measurable_const)
  have hF_meas : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t =>
      (aemeasurable_const.mul (((hmod_meas t).aemeasurable.mul he_sum_meas).sub
        ((hmod_meas T).aemeasurable.mul ha_sum_meas))).aestronglyMeasurable
  have hF_int : Integrable (F T) μ := by
    have hK_omega : ∀ᵐ ω : ℝ ∂μ,
        (∑' α : MultipoleChannel, e α (ω * R / c)) = (∑' α : MultipoleChannel, a α (ω * R / c)) := by
      have h := ae_Ioi_comp_mul_left (div_pos hR hc) hK
      filter_upwards [h] with ω hω
      simpa [show R / c * ω = ω * R / c by ring] using hω.2.2
    refine (integrable_zero ℝ ℝ μ).congr ?_
    filter_upwards [hK_omega] with ω hω
    simp [F, hω]
  have hF'_meas : AEStronglyMeasurable (F' T) μ :=
    (aemeasurable_const.mul ((aemeasurable_const.mul
      ((measurable_planckConductanceWeight ξ).comp
        ((measurable_id.mul_const R).div_const c)).aemeasurable).mul he_sum_meas)).aestronglyMeasurable
  have hae_e_omega : ∀ᵐ ω : ℝ ∂μ, ∀ α : MultipoleChannel, 0 ≤ e α (ω * R / c) ∧ e α (ω * R / c) ≤ 1 := by
    refine ae_all_iff.mpr fun α => ?_
    have h := ae_Ioi_comp_mul_left (div_pos hR hc) (he α).2.1
    filter_upwards [h] with ω hω
    simpa [show R / c * ω = ω * R / c by ring] using hω
  have h_bound : ∀ᵐ ω ∂μ, ∀ t ∈ Metric.ball T (T / 2), ‖F' t ω‖ ≤ bound ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_e_omega] with ω hω hα t ht
    have hω0 : 0 < ω := hω
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_pos : 0 < t := by linarith
    have ht_le : t ≤ 3 * T / 2 := by linarith
    have hξt_pos : 0 < thermalSize R kB t hbar c := by unfold thermalSize; positivity
    have hξt_le : thermalSize R kB t hbar c ≤ ξhi := by
      unfold ξhi thermalSize
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by positivity)) (by positivity)
    have htsum_nn : 0 ≤ ∑' α : MultipoleChannel, e α (ω * R / c) := tsum_nonneg fun α => (hα α).1
    have hwx_nn : 0 ≤ planckConductanceWeight (thermalSize R kB t hbar c) (ω * R / c) :=
      (planckConductanceWeight_pos hξt_pos (by positivity)).le
    have hF'_nn : 0 ≤ F' t ω := by
      simp only [F']; positivity
    rw [Real.norm_of_nonneg hF'_nn]
    have hmono := planckConductanceWeight_mono_xi hξt_pos hξt_le (show 0 < ω * R / c by positivity)
    simp only [F', bound]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hkB.le) htsum_nn) (by positivity)
  have hbound_int : Integrable bound μ := by
    obtain ⟨hint_hi, _, _, _, _⟩ := integral_weight_tsum_le (by positivity) (by positivity) hB
      (measurable_planckConductanceWeight ξhi)
      (fun x hx => (planckConductanceWeight_pos hξhi hx).le)
      (fun x hx => planckConductanceWeight_exp_bound hξhi x hx) e he
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (fun x => planckConductanceWeight ξhi x * (∑' α : MultipoleChannel, e α x)) 0 (div_pos hR hc)).mpr
      (by simpa [mul_zero] using hint_hi)
    have hconst : IntegrableOn (fun ω : ℝ => (1 / (2 * Real.pi) * kB) *
        (planckConductanceWeight ξhi (R / c * ω) * (∑' α : MultipoleChannel, e α (R / c * ω)))) (Ioi (0 : ℝ)) :=
      hcomp.const_mul (1 / (2 * Real.pi) * kB)
    exact IntegrableOn.congr_fun hconst (fun ω _ => by
      simp only [bound, show R / c * ω = ω * R / c by ring]; ring) measurableSet_Ioi
  have h_diff : ∀ᵐ ω ∂μ, ∀ t ∈ Metric.ball T (T / 2), HasDerivAt (F · ω) (F' t ω) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_pos : 0 < t := by linarith
    have hm := modalEnergy_hasDerivAt_T_thermalSize hR hhbar hkB hc ht_pos hω
    have h1 := ((hm.mul_const (∑' α : MultipoleChannel, e α (ω * R / c))).sub_const
      (modalEnergy hbar kB T ω * (∑' α : MultipoleChannel, a α (ω * R / c)))).const_mul (1 / (2 * Real.pi))
    exact h1
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds T (half_pos hT))
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hGrad_eq : (∫ ω, F' T ω ∂μ) = Grad := by
    have hrew : (∫ ω in Ioi (0 : ℝ), F' T ω) =
        (kB / (2 * Real.pi)) *
          ∫ ω in Ioi (0 : ℝ), planckConductanceWeight ξ ((R / c) * ω) *
            (∑' α : MultipoleChannel, e α ((R / c) * ω)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ω _ => ?_
      simp only [F', ξ, show R / c * ω = ω * R / c by ring]; ring
    change (∫ ω in Ioi (0 : ℝ), F' T ω) = Grad
    rw [hrew]
    have hsub := integral_comp_mul_left_Ioi
      (fun x : ℝ => planckConductanceWeight ξ x * (∑' α : MultipoleChannel, e α x)) 0 (div_pos hR hc)
    rw [mul_zero, smul_eq_mul] at hsub
    rw [hsub]
    simp only [Grad]
    field_simp [hR.ne', hc.ne']
  rw [hGrad_eq] at hres
  refine ⟨hres, ?_⟩
  obtain ⟨_, _, _, hint_eq, htsum_le⟩ := integral_weight_tsum_le (by positivity) (by positivity) hB
    (measurable_planckConductanceWeight ξ)
    (fun x hx => (planckConductanceWeight_pos hξ hx).le)
    (fun x hx => planckConductanceWeight_exp_bound hξ x hx) e he
  have hpref : 16 * Real.pi * R ^ 2 * stefanBoltzmannConst kB hbar c * T ^ 3 *
      (15 / (8 * Real.pi ^ 4 * ξ ^ 3)) = kB * c / (2 * Real.pi * R) := by
    unfold stefanBoltzmannConst ξ thermalSize
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hR.ne', hhbar.ne', hkB.ne', hc.ne', hT.ne', hpi]
    ring
  unfold PsiG
  rw [← mul_assoc, hpref]
  simp only [Grad]
  rw [hint_eq]
  exact mul_le_mul_of_nonneg_left htsum_le (by positivity)

/-- Helper: `∫_0^∞ x * planckConductanceWeight ξ x dx = ξ^2 * ∫_0^∞ u^3 e^u / (e^u - 1)^2 du`. -/
private lemma integral_planckConductanceWeight_mul_id {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (fun x : ℝ => x * planckConductanceWeight ξ x) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), x * planckConductanceWeight ξ x) ≤ 243 * ξ ^ 2 := by
  have hdom_u : IntegrableOn (fun u : ℝ => 9 * (u * Real.exp (-(1 / 3 : ℝ) * u))) (Ioi (0 : ℝ)) := by
    have h := (integral_rpow_mul_exp_neg_mul 2 (1 / 3) (by norm_num) (by norm_num)).1
    have h' : IntegrableOn (fun u : ℝ => u * Real.exp (-(1 / 3 : ℝ) * u)) (Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun h (fun u _ => by norm_num) measurableSet_Ioi
    exact h'.const_mul 9
  have hdom : IntegrableOn (fun x : ℝ => 9 * (x * Real.exp (-(1 / (3 * ξ)) * x))) (Ioi (0 : ℝ)) := by
    have h := (integral_rpow_mul_exp_neg_mul 2 (1 / (3 * ξ)) (by norm_num) (by positivity)).1
    have h' : IntegrableOn (fun x : ℝ => x * Real.exp (-(1 / (3 * ξ)) * x)) (Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun h (fun x _ => by norm_num) measurableSet_Ioi
    exact h'.const_mul 9
  have hint : IntegrableOn (fun x : ℝ => x * planckConductanceWeight ξ x) (Ioi (0 : ℝ)) := by
    refine hdom.mono' (measurable_id.mul (measurable_planckConductanceWeight ξ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg hx.le (planckConductanceWeight_pos hξ hx).le)]
    have hle := planckConductanceWeight_le_nine_mul_exp hξ hx
    have heq : -x / (3 * ξ) = -(1 / (3 * ξ)) * x := by ring
    rw [heq] at hle
    calc x * planckConductanceWeight ξ x ≤ x * (9 * Real.exp (-(1 / (3 * ξ)) * x)) :=
          mul_le_mul_of_nonneg_left hle hx.le
      _ = 9 * (x * Real.exp (-(1 / (3 * ξ)) * x)) := by ring
  refine ⟨hint, ?_⟩
  have hle_int : (∫ x in Ioi (0 : ℝ), x * planckConductanceWeight ξ x) ≤
      ∫ x in Ioi (0 : ℝ), 9 * (x * Real.exp (-(1 / (3 * ξ)) * x)) := by
    refine setIntegral_mono_on hint hdom measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hle := planckConductanceWeight_le_nine_mul_exp hξ hx0
    have heq : -x / (3 * ξ) = -(1 / (3 * ξ)) * x := by ring
    rw [heq] at hle
    nlinarith
  have heq_dom : (∫ x in Ioi (0 : ℝ), x * Real.exp (-(1 / (3 * ξ)) * x)) = 9 * ξ ^ 2 := by
    have h := (integral_rpow_mul_exp_neg_mul 2 (1 / (3 * ξ)) (by norm_num) (by positivity)).2
    have hcongr : (∫ x in Ioi (0 : ℝ), x * Real.exp (-(1 / (3 * ξ)) * x)) =
        ∫ x in Ioi (0 : ℝ), x ^ ((2 : ℝ) - 1) * Real.exp (-(1 / (3 * ξ)) * x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by norm_num
    rw [hcongr, h]
    have hG2 : Real.Gamma 2 = 1 := by
      have : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_nat_eq_factorial]; norm_num
    rw [hG2, mul_one, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp [hξ.ne']
    ring
  rw [integral_const_mul, heq_dom] at hle_int
  nlinarith [sq_nonneg ξ]

/-- Helper for `PsiG_tendsto_one` upper bound: Tonelli sum of shifted conductance tail integrals. -/
private lemma tsum_shifted_conductance_le {ξ η : ℝ} (hξ : 0 < ξ) (hη0 : 0 < η) (hη1 : η < 1) :
    Summable (fun n : ℕ => 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      ∫ x in Ioi ((1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2)), planckConductanceWeight ξ x) ∧
    (∑' n : ℕ, 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      ∫ x in Ioi ((1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2)), planckConductanceWeight ξ x) ≤
      (1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3) + (4 * (1 - η)⁻¹ * 243) * ξ ^ 2 := by
  have hw_nn : ∀ x, 0 < x → 0 ≤ planckConductanceWeight ξ x :=
    fun x hx => (planckConductanceWeight_pos hξ hx).le
  have hw_meas : Measurable (planckConductanceWeight ξ) := measurable_planckConductanceWeight ξ
  have h1η : 0 < 1 - η := by linarith
  let hfun : ℕ → ℝ → ℝ := fun n x =>
    if (1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2) < x then
      2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) * planckConductanceWeight ξ x else 0
  have hh_int : ∀ n : ℕ,
      IntegrableOn (hfun n) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), hfun n x) =
        2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          ∫ x in Ioi ((1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2)), planckConductanceWeight ξ x := by
    intro n
    set a : ℝ := (1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2)
    have ha0 : 0 < a := mul_pos h1η (by positivity)
    have hrew : hfun n = (Ioi a).indicator (fun x => 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) * planckConductanceWeight ξ x) := by
      ext x
      by_cases hx : a < x
      · have hmem : x ∈ Ioi a := hx
        rw [Set.indicator_of_mem hmem]
        exact ite_eq_left_iff.mpr fun h => (h hx).elim
      · have hnmem : x ∉ Ioi a := hx
        rw [Set.indicator_of_notMem hnmem]
        exact ite_eq_right_iff.mpr fun h => (hx h).elim
    rw [hrew]
    have hi : IntegrableOn (fun x => 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) * planckConductanceWeight ξ x) (Ioi a) :=
      ((planckConductanceWeight_integrableOn hξ).mono_set (Ioi_subset_Ioi ha0.le)).const_mul _
    refine ⟨?_, ?_⟩
    · rw [integrableOn_indicator_iff (measurableSet_Ioi : MeasurableSet (Ioi a)).nullMeasurableSet,
        inter_eq_left.mpr (Ioi_subset_Ioi ha0.le)]
      exact hi
    · rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ha0.le),
        integral_const_mul]
  have hh_pt : ∀ x : ℝ, 0 < x →
      (∑' n : ℕ, ENNReal.ofReal (hfun n x)) ≤
        ENNReal.ofReal ((2 * (1 - η) ^ (-(2 : ℤ)) * x ^ 2 + 4 * (1 - η)⁻¹ * x) *
          planckConductanceWeight ξ x) := by
    intro x hx
    set M : ℕ := Nat.floor (x / (1 - η))
    have hM_le : (M : ℝ) ≤ x / (1 - η) := Nat.floor_le (div_nonneg hx.le h1η.le)
    have hsupp : ∀ n ∉ Finset.range M, ENNReal.ofReal (hfun n x) = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hge : x ≤ (1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2) := by
        have hlt1 : x / (1 - η) < (M : ℝ) + 1 := Nat.lt_floor_add_one (x / (1 - η))
        have hle2 : (M : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
        have hlt3 : x / (1 - η) < ((n + 1 : ℕ) : ℝ) + 1 / 2 := by linarith
        have := (div_lt_iff₀ h1η).mp hlt3
        linarith
      have hnot : ¬ (1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2) < x := not_lt.mpr hge
      rw [show hfun n x = 0 from ite_eq_right_iff.mpr (fun h => (hnot h).elim), ENNReal.ofReal_zero]
    rw [tsum_eq_sum hsupp, ← ENNReal.ofReal_sum_of_nonneg (fun n _ => by
      dsimp only [hfun]; split_ifs
      · exact mul_nonneg (by positivity) (hw_nn x hx)
      · exact le_refl 0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_sum : (∑ n ∈ Finset.range M, hfun n x) ≤
        (∑ n ∈ Finset.range M, 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)) * planckConductanceWeight ξ x := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n _ => ?_
      dsimp only [hfun]; split_ifs
      · exact le_refl _
      · exact mul_nonneg (by positivity) (hw_nn x hx)
    rw [sum_two_mul_two_ell_add_one] at hle_sum
    have hquad : 2 * (M : ℝ) * ((M : ℝ) + 2) ≤ 2 * (1 - η) ^ (-(2 : ℤ)) * x ^ 2 + 4 * (1 - η)⁻¹ * x := by
      have h1 : 2 * (M : ℝ) * ((M : ℝ) + 2) ≤ 2 * (x / (1 - η)) * (x / (1 - η) + 2) := by
        have : (0 : ℝ) ≤ (M : ℝ) := by positivity
        nlinarith
      have h2 : 2 * (x / (1 - η)) * (x / (1 - η) + 2) =
          2 * (1 - η) ^ (-(2 : ℤ)) * x ^ 2 + 4 * (1 - η)⁻¹ * x := by
        rw [zpow_neg, zpow_ofNat]; field_simp [h1η.ne']; ring
      linarith
    exact le_trans hle_sum (mul_le_mul_of_nonneg_right hquad (hw_nn x hx))
  have hD_rhs_int : IntegrableOn (fun x : ℝ =>
      (2 * (1 - η) ^ (-(2 : ℤ)) * x ^ 2 + 4 * (1 - η)⁻¹ * x) * planckConductanceWeight ξ x) (Ioi (0 : ℝ)) := by
    have hi1 := (integrableOn_planckConductanceWeight_mul_sq ξ hξ).const_mul (2 * (1 - η) ^ (-(2 : ℤ)))
    have hi2 := (integral_planckConductanceWeight_mul_id hξ).1.const_mul (4 * (1 - η)⁻¹)
    have hfun_add : (fun x : ℝ => (2 * (1 - η) ^ (-(2 : ℤ)) * x ^ 2 + 4 * (1 - η)⁻¹ * x) * planckConductanceWeight ξ x) =
        (fun x : ℝ => 2 * (1 - η) ^ (-(2 : ℤ)) * (x ^ 2 * planckConductanceWeight ξ x) +
          4 * (1 - η)⁻¹ * (x * planckConductanceWeight ξ x)) := by ext x; ring
    rw [hfun_add]
    exact hi1.add hi2
  have hD_rhs_le : (∫ x in Ioi (0 : ℝ),
      (2 * (1 - η) ^ (-(2 : ℤ)) * x ^ 2 + 4 * (1 - η)⁻¹ * x) * planckConductanceWeight ξ x) ≤
      (1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3) + (4 * (1 - η)⁻¹ * 243) * ξ ^ 2 := by
    have hi1 := (integrableOn_planckConductanceWeight_mul_sq ξ hξ).const_mul (2 * (1 - η) ^ (-(2 : ℤ)))
    have hi2 := (integral_planckConductanceWeight_mul_id hξ).1.const_mul (4 * (1 - η)⁻¹)
    have hsplit : (∫ x in Ioi (0 : ℝ),
        (2 * (1 - η) ^ (-(2 : ℤ)) * x ^ 2 + 4 * (1 - η)⁻¹ * x) * planckConductanceWeight ξ x) =
        (2 * (1 - η) ^ (-(2 : ℤ))) * (∫ x in Ioi (0 : ℝ), x ^ 2 * planckConductanceWeight ξ x) +
        (4 * (1 - η)⁻¹) * (∫ x in Ioi (0 : ℝ), x * planckConductanceWeight ξ x) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [hsplit, integral_planckConductanceWeight_mul_sq ξ hξ]
    have hid := (integral_planckConductanceWeight_mul_id hξ).2
    have h2 := mul_le_mul_of_nonneg_left hid (show 0 ≤ 4 * (1 - η)⁻¹ by positivity)
    linarith
  have hD_lint : (∑' n : ℕ, ENNReal.ofReal (∫ x in Ioi (0 : ℝ), hfun n x)) ≤
      ENNReal.ofReal ((1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3) +
        (4 * (1 - η)⁻¹ * 243) * ξ ^ 2) := by
    have hh_meas : ∀ n : ℕ, Measurable (hfun n) := fun n =>
      Measurable.ite measurableSet_Ioi (measurable_const.mul hw_meas) measurable_const
    have hterm : ∀ n : ℕ, ENNReal.ofReal (∫ x in Ioi (0 : ℝ), hfun n x) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (hfun n x) := fun n =>
      ofReal_integral_eq_lintegral_ofReal (hh_int n).1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        dsimp only [hfun]; split_ifs
        · exact mul_nonneg (by positivity) (hw_nn x hx)
        · exact le_refl 0)
    simp_rw [hterm]
    rw [← lintegral_tsum fun n => (hh_meas n).ennreal_ofReal.aemeasurable]
    calc (∫⁻ x in Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (hfun n x))
        ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((2 * (1 - η) ^ (-(2 : ℤ)) * x ^ 2 + 4 * (1 - η)⁻¹ * x) *
            planckConductanceWeight ξ x) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact hh_pt x hx
      _ = ENNReal.ofReal (∫ x in Ioi (0 : ℝ),
            (2 * (1 - η) ^ (-(2 : ℤ)) * x ^ 2 + 4 * (1 - η)⁻¹ * x) * planckConductanceWeight ξ x) :=
          (ofReal_integral_eq_lintegral_ofReal hD_rhs_int (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hx0 : 0 < x := hx
            have h2 : 0 ≤ (1 - η) ^ (-(2 : ℤ)) := zpow_nonneg h1η.le _
            exact mul_nonneg (by positivity) (hw_nn x hx0))).symm
      _ ≤ ENNReal.ofReal ((1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3) +
            (4 * (1 - η)⁻¹ * 243) * ξ ^ 2) :=
          ENNReal.ofReal_le_ofReal hD_rhs_le
  have hD_nn : ∀ n : ℕ, 0 ≤ ∫ x in Ioi (0 : ℝ), hfun n x := fun n => by
    rw [(hh_int n).2]
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx =>
      hw_nn x (lt_trans (mul_pos h1η (by positivity)) hx))
  have hsum_D : Summable (fun n : ℕ => ∫ x in Ioi (0 : ℝ), hfun n x) :=
    (ENNReal.summable_toReal (lt_of_le_of_lt hD_lint ENNReal.ofReal_lt_top).ne).congr
      fun n => ENNReal.toReal_ofReal (hD_nn n)
  have hval_D : (∑' n : ℕ, ∫ x in Ioi (0 : ℝ), hfun n x) ≤
      (1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3) + (4 * (1 - η)⁻¹ * 243) * ξ ^ 2 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hD_nn hsum_D] at hD_lint
    have h2 : 0 ≤ (1 - η) ^ (-(2 : ℤ)) := zpow_nonneg h1η.le _
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hD_lint
  refine ⟨hsum_D.congr fun n => (hh_int n).2, ?_⟩
  simpa only [← (hh_int _).2] using hval_D

/-- Large-`ξ` lower bound on `PsiG B ξ` via Watson's Bessel inequality (`1 - O(1/ξ) ≤ PsiG B ξ`). -/
private lemma PsiG_large_xi_lower {B : ℕ → Polarization → ℝ}
    (hB : B = budgetGen ∨ B = budgetNonMag) {ξ : ℝ} (hξ : 0 < ξ) :
    1 - (15 * 972 / (8 * Real.pi ^ 4)) / ξ ≤ PsiG B ξ := by
  have hw_nn : ∀ x, 0 < x → 0 ≤ planckConductanceWeight ξ x :=
    fun x hx => (planckConductanceWeight_pos hξ hx).le
  have hw_meas : Measurable (planckConductanceWeight ξ) := measurable_planckConductanceWeight ξ
  have hch_ge : ∀ (n : ℕ) (p : Polarization),
      (∫ x in Ioi (((n + 1 : ℕ) : ℝ) + 1 / 2), planckConductanceWeight ξ x) ≤
        channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) p) := by
    intro n p
    set ν : ℝ := ((n + 1 : ℕ) : ℝ) + 1 / 2
    have hν : 0 < ν := by positivity
    have hfeas := indicator_watson_feasible hB (n + 1) (Nat.succ_pos n) p
    have hdom := (channelOptWeight_exp_decay (by positivity) (by positivity) hw_meas.aemeasurable
      hw_nn (fun x hx => planckConductanceWeight_exp_bound hξ x hx) (n + 1) (Nat.succ_pos n)
      (budget_pos hB (n + 1) (Nat.succ_pos n) p).le).1 _ hfeas
    refine le_trans ?_ hdom.2
    have heq : (∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * (if ν < x then (1 : ℝ) else 0)) =
        ∫ x in Ioi ν, planckConductanceWeight ξ x := by
      have hfun : (fun x : ℝ => planckConductanceWeight ξ x * (if ν < x then (1 : ℝ) else 0)) =
          (Ioi ν).indicator (planckConductanceWeight ξ) := by
        ext x; by_cases hx : ν < x <;> simp [hx]
      rw [hfun, setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi hν.le)]
    exact le_of_eq heq.symm
  have hsum_opt := (summable_sqrt_and_channelOptWeight_of_exp_decay (by positivity) (by positivity) hB
    (fun _ => hw_meas.aemeasurable) (fun _ => hw_nn)
    (fun _ x hx => planckConductanceWeight_exp_bound hξ x hx)).1
  let g : ℕ → ℝ → ℝ := fun n x =>
    if ((n + 1 : ℕ) : ℝ) + 1 / 2 < x then 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) * planckConductanceWeight ξ x else 0
  have hg_int_eq : ∀ n : ℕ,
      IntegrableOn (g n) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), g n x) =
        2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          ∫ x in Ioi (((n + 1 : ℕ) : ℝ) + 1 / 2), planckConductanceWeight ξ x := by
    intro n
    set ν : ℝ := ((n + 1 : ℕ) : ℝ) + 1 / 2
    have hν : 0 < ν := by positivity
    have hfun : g n = (Ioi ν).indicator (fun x => 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) * planckConductanceWeight ξ x) := by
      ext x
      by_cases hx : ν < x
      · have hmem : x ∈ Ioi ν := hx
        rw [Set.indicator_of_mem hmem]
        exact ite_eq_left_iff.mpr fun h => (h hx).elim
      · have hnmem : x ∉ Ioi ν := hx
        rw [Set.indicator_of_notMem hnmem]
        exact ite_eq_right_iff.mpr fun h => (hx h).elim
    rw [hfun]
    have hi : IntegrableOn (fun x => 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) * planckConductanceWeight ξ x) (Ioi ν) :=
      ((planckConductanceWeight_integrableOn hξ).mono_set (Ioi_subset_Ioi hν.le)).const_mul _
    refine ⟨?_, ?_⟩
    · rw [integrableOn_indicator_iff (measurableSet_Ioi : MeasurableSet (Ioi ν)).nullMeasurableSet,
        inter_eq_left.mpr (Ioi_subset_Ioi hν.le)]
      exact hi
    · rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hν.le),
        integral_const_mul]
  have hg_sum : Summable (fun n : ℕ => ∫ x in Ioi (0 : ℝ), g n x) := by
    refine Summable.of_nonneg_of_le (fun n => by
        rw [(hg_int_eq n).2]
        refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx => ?_)
        exact hw_nn x (lt_trans (by positivity) hx))
      (fun n => by
        rw [(hg_int_eq n).2]
        have h1 := hch_ge n Polarization.TM
        have h2 := hch_ge n Polarization.TE
        have : 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            ∫ x in Ioi (((n + 1 : ℕ) : ℝ) + 1 / 2), planckConductanceWeight ξ x =
            (2 * ((n + 1 : ℕ) : ℝ) + 1) *
              ((∫ x in Ioi (((n + 1 : ℕ) : ℝ) + 1 / 2), planckConductanceWeight ξ x) +
               (∫ x in Ioi (((n + 1 : ℕ) : ℝ) + 1 / 2), planckConductanceWeight ξ x)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))
      hsum_opt
  have hpt_lb : ∀ x : ℝ, 0 < x →
      (2 * x ^ 2 - 4 * x) * planckConductanceWeight ξ x ≤
        (∑' n : ℕ, ENNReal.ofReal (g n x)).toReal := by
    intro x hx
    by_cases hx2 : x < 2
    · have hneg : (2 * x ^ 2 - 4 * x) * planckConductanceWeight ξ x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (hw_nn x hx)
      exact le_trans hneg ENNReal.toReal_nonneg
    · push Not at hx2
      set M : ℕ := Nat.floor (x - 1)
      have hM_le : (M : ℝ) ≤ x - 1 := Nat.floor_le (by linarith)
      have hM_gt : x - 2 < (M : ℝ) := by
        have := Nat.lt_floor_add_one (x - 1)
        linarith
      have hfin_eq : (∑ n ∈ Finset.range M, g n x) =
          2 * (M : ℝ) * ((M : ℝ) + 2) * planckConductanceWeight ξ x := by
        have hterm : ∀ n ∈ Finset.range M,
            g n x = 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) * planckConductanceWeight ξ x := by
          intro n hn
          have hnM : n + 1 ≤ M := Finset.mem_range.mp hn
          have hlt : ((n + 1 : ℕ) : ℝ) + 1 / 2 < x := by
            have : ((n + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
            linarith
          exact ite_eq_left_iff.mpr fun h => (h hlt).elim
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_two_mul_two_ell_add_one]
      have hsum_fin_le : (∑ n ∈ Finset.range M, g n x) ≤
          (∑' n : ℕ, ENNReal.ofReal (g n x)).toReal := by
        have hfin_enn : ENNReal.ofReal (∑ n ∈ Finset.range M, g n x) ≤
            ∑' n : ℕ, ENNReal.ofReal (g n x) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => by
            dsimp only [g]; split_ifs
            · exact mul_nonneg (by positivity) (hw_nn x hx)
            · exact le_refl 0)]
          exact CompleteLattice.summable.sum_le_tsum (Finset.range M) (fun _ _ => bot_le)
        have hlt_top : (∑' n : ℕ, ENNReal.ofReal (g n x)) ≠ ⊤ := by
          have hsupp : ∀ n ∉ Finset.range (Nat.ceil x), ENNReal.ofReal (g n x) = 0 := by
            intro n hn
            rw [Finset.mem_range, not_lt] at hn
            have hge : x ≤ ((n + 1 : ℕ) : ℝ) + 1 / 2 := by
              have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
              have h2 : (Nat.ceil x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              push_cast; linarith
            rw [show g n x = 0 from ite_eq_right_iff.mpr (fun h => (not_lt.mpr hge h).elim),
              ENNReal.ofReal_zero]
          rw [tsum_eq_sum hsupp]
          exact (ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)).ne
        have hto := ENNReal.toReal_mono hlt_top hfin_enn
        rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ => by
          dsimp only [g]; split_ifs
          · exact mul_nonneg (by positivity) (hw_nn x hx)
          · exact le_refl 0)] at hto
      have hquad : 2 * x ^ 2 - 4 * x ≤ 2 * (M : ℝ) * ((M : ℝ) + 2) := by nlinarith
      calc (2 * x ^ 2 - 4 * x) * planckConductanceWeight ξ x
          ≤ 2 * (M : ℝ) * ((M : ℝ) + 2) * planckConductanceWeight ξ x :=
            mul_le_mul_of_nonneg_right hquad (hw_nn x hx)
        _ = ∑ n ∈ Finset.range M, g n x := hfin_eq.symm
        _ ≤ (∑' n : ℕ, ENNReal.ofReal (g n x)).toReal := hsum_fin_le
  have hlint_g : (∫⁻ x in Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (g n x)) =
      ENNReal.ofReal (∑' n : ℕ, ∫ x in Ioi (0 : ℝ), g n x) := by
    have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n =>
      Measurable.ite measurableSet_Ioi (measurable_const.mul hw_meas) measurable_const
    rw [lintegral_tsum fun n => (hg_meas n).ennreal_ofReal.aemeasurable]
    have hterm : ∀ n : ℕ, (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g n x)) =
        ENNReal.ofReal (∫ x in Ioi (0 : ℝ), g n x) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hg_int_eq n).1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        simp only [g]; split_ifs
        · exact mul_nonneg (by positivity) (hw_nn x hx)
        · exact le_refl 0)).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
        rw [(hg_int_eq n).2]
        exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx =>
          hw_nn x (lt_trans (by positivity) hx))) hg_sum]
  have hlb_int : (∫ x in Ioi (0 : ℝ), (2 * x ^ 2 - 4 * x) * planckConductanceWeight ξ x) ≤
      ∑' n : ℕ, ∫ x in Ioi (0 : ℝ), g n x := by
    have h1_int := (integrableOn_planckConductanceWeight_mul_sq ξ hξ).const_mul 2
    have h2_int := (integral_planckConductanceWeight_mul_id hξ).1.const_mul 4
    have hdiff_int : IntegrableOn (fun x => (2 * x ^ 2 - 4 * x) * planckConductanceWeight ξ x) (Ioi (0 : ℝ)) := by
      have hrew : (fun x : ℝ => (2 * x ^ 2 - 4 * x) * planckConductanceWeight ξ x) =
          (fun x : ℝ => 2 * (x ^ 2 * planckConductanceWeight ξ x) - 4 * (x * planckConductanceWeight ξ x)) := by
        ext x; ring
      rw [hrew]; exact h1_int.sub h2_int
    have htoReal_int : IntegrableOn (fun x => (∑' n : ℕ, ENNReal.ofReal (g n x)).toReal) (Ioi (0 : ℝ)) := by
      have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n =>
        Measurable.ite measurableSet_Ioi (measurable_const.mul hw_meas) measurable_const
      refine ⟨(Measurable.tsum fun n => (hg_meas n).ennreal_ofReal).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hle_e : (∫⁻ x in Ioi (0 : ℝ), ‖(∑' n : ℕ, ENNReal.ofReal (g n x)).toReal‖ₑ) ≤
          ∫⁻ x in Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (g n x) := by
        refine lintegral_mono fun x => ?_
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      exact lt_of_le_of_lt hle_e (by rw [hlint_g]; exact ENNReal.ofReal_lt_top)
    have htoReal_eq : (∫ x in Ioi (0 : ℝ), (∑' n : ℕ, ENNReal.ofReal (g n x)).toReal) =
        ∑' n : ℕ, ∫ x in Ioi (0 : ℝ), g n x := by
      have hlt_top : (∫⁻ x in Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (g n x)) ≠ ⊤ := by
        rw [hlint_g]; exact ENNReal.ofReal_ne_top
      have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n =>
        Measurable.ite measurableSet_Ioi (measurable_const.mul hw_meas) measurable_const
      have hae_fin := ae_lt_top (Measurable.tsum fun n => (hg_meas n).ennreal_ofReal) hlt_top
      have hof := ofReal_integral_eq_lintegral_ofReal htoReal_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      have hcongr : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (∑' n : ℕ, ENNReal.ofReal (g n x)).toReal) =
          ∫⁻ x in Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (g n x) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae_fin] with x hx
        exact ENNReal.ofReal_toReal hx.ne
      rw [hcongr, hlint_g] at hof
      exact (ENNReal.ofReal_eq_ofReal_iff
        (setIntegral_nonneg measurableSet_Ioi fun _ _ => ENNReal.toReal_nonneg)
        (tsum_nonneg fun n => by
          rw [(hg_int_eq n).2]
          exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx =>
            hw_nn x (lt_trans (by positivity) hx)))).mp hof
    rw [← htoReal_eq]
    exact setIntegral_mono_on hdiff_int htoReal_int measurableSet_Ioi hpt_lb
  have htsum_le_opt : (∑' n : ℕ, ∫ x in Ioi (0 : ℝ), g n x) ≤
      ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TM) +
         channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TE)) := by
    refine Summable.tsum_le_tsum (fun n => ?_) hg_sum hsum_opt
    rw [(hg_int_eq n).2]
    have h1 := hch_ge n Polarization.TM
    have h2 := hch_ge n Polarization.TE
    have : 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        ∫ x in Ioi (((n + 1 : ℕ) : ℝ) + 1 / 2), planckConductanceWeight ξ x =
        (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          ((∫ x in Ioi (((n + 1 : ℕ) : ℝ) + 1 / 2), planckConductanceWeight ξ x) +
           (∫ x in Ioi (((n + 1 : ℕ) : ℝ) + 1 / 2), planckConductanceWeight ξ x)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
  have hdiff_eval : (8 * Real.pi ^ 4 / 15) * ξ ^ 3 - 972 * ξ ^ 2 ≤
      ∫ x in Ioi (0 : ℝ), (2 * x ^ 2 - 4 * x) * planckConductanceWeight ξ x := by
    have h1 := integral_planckConductanceWeight_mul_sq ξ hξ
    have h2 := (integral_planckConductanceWeight_mul_id hξ).2
    have hsplit : (∫ x in Ioi (0 : ℝ), (2 * x ^ 2 - 4 * x) * planckConductanceWeight ξ x) =
        2 * (∫ x in Ioi (0 : ℝ), x ^ 2 * planckConductanceWeight ξ x) -
        4 * (∫ x in Ioi (0 : ℝ), x * planckConductanceWeight ξ x) := by
      have hi1 := (integrableOn_planckConductanceWeight_mul_sq ξ hξ).const_mul 2
      have hi2 := (integral_planckConductanceWeight_mul_id hξ).1.const_mul 4
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi1 hi2]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [hsplit, h1]
    linarith
  have hcomb := le_trans (le_trans hdiff_eval hlb_int) htsum_le_opt
  unfold PsiG
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 15 / (8 * Real.pi ^ 4 * ξ ^ 3) by positivity)
  refine le_trans ?_ hmul
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine le_of_eq ?_
  field_simp [hpi, hξ.ne']

/-- Large-`ξ` limit: `PsiG B ξ → 1` as `ξ → ∞` for `B = budgetGen ∨ B = budgetNonMag`. -/
private lemma PsiG_tendsto_one (hOlver : OlverAiryInput) {B : ℕ → Polarization → ℝ}
    (hB : B = budgetGen ∨ B = budgetNonMag) :
    Tendsto (PsiG B) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hlower : ∀ ξ : ℝ, 0 < ξ → 1 - (15 * 972 / (8 * Real.pi ^ 4)) / ξ ≤ PsiG B ξ :=
    fun _ hξ => PsiG_large_xi_lower hB hξ
  -- Upper bound: pick η ∈ (0, 1/2) with (1 - η)^{-2} < 1 + δ / 2
  set η : ℝ := min (1 / 4) (δ / (16 * (1 + δ)))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_inv : (1 - η) ^ (-(2 : ℤ)) < 1 + δ / 2 := by
    rw [zpow_neg, zpow_ofNat, inv_lt_iff_one_lt_mul₀ (by nlinarith)]
    have hη2 : η ≤ δ / (16 * (1 + δ)) := min_le_right _ _
    have h1 : η * (16 * (1 + δ)) ≤ δ := (le_div_iff₀ (by positivity)).mp hη2
    nlinarith
  obtain ⟨L0, C0, hL0, hC0, hOlv⟩ := olver_upper_from_input hOlver (1 / 8) (by norm_num) (by norm_num)
  -- Find L1 ≥ L0 such that for all ℓ ≥ L1, x0(ℓ) ≥ (1 - η) * ν
  have hrat_zero : Tendsto (fun ν : ℝ =>
      (ν / 2) ^ (1 / 3 : ℝ) * ((1 + (1 / 8 : ℝ)) / 4 * Real.log ν) ^ (2 / 3 : ℝ) / ν) atTop (𝓝 0) := by
    have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h1 := ((hlog.const_mul ((1 + (1 / 8 : ℝ)) / 4)).rpow_const (p := (2 / 3 : ℝ))
      (Or.inr (by norm_num))).const_mul ((1 / 2 : ℝ) ^ (1 / 3 : ℝ))
    simp only [mul_zero, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ν hν
    have hν0 : 0 < ν := by linarith
    have hlog0 : 0 < Real.log ν := Real.log_pos hν
    rw [Real.rpow_one, show (1 + (1 / 8 : ℝ)) / 4 * (Real.log ν / ν) =
        ((1 + (1 / 8 : ℝ)) / 4 * Real.log ν) / ν by ring,
      Real.div_rpow (mul_nonneg (by positivity) hlog0.le) hν0.le,
      show ν / 2 = (1 / 2 : ℝ) * ν by ring, Real.mul_rpow (by norm_num) hν0.le]
    have hνprod : ν ^ (1 / 3 : ℝ) * ν ^ (2 / 3 : ℝ) = ν := by
      rw [← Real.rpow_add hν0]; norm_num
    have hne : ν ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hν0 _).ne'
    calc (1 / 2 : ℝ) ^ (1 / 3 : ℝ) * (((1 + 1 / 8 : ℝ) / 4 * Real.log ν) ^ (2 / 3 : ℝ) / ν ^ (2 / 3 : ℝ))
        = (1 / 2 : ℝ) ^ (1 / 3 : ℝ) * ((1 + 1 / 8 : ℝ) / 4 * Real.log ν) ^ (2 / 3 : ℝ) *
            (ν ^ (1 / 3 : ℝ) / (ν ^ (1 / 3 : ℝ) * ν ^ (2 / 3 : ℝ))) := by
          field_simp [hne, (Real.rpow_pos_of_pos hν0 (1 / 3 : ℝ)).ne']
      _ = (1 / 2 : ℝ) ^ (1 / 3 : ℝ) * ν ^ (1 / 3 : ℝ) *
            ((1 + 1 / 8 : ℝ) / 4 * Real.log ν) ^ (2 / 3 : ℝ) / ν := by
          rw [hνprod]; ring
  have hev_eta := hrat_zero.eventually (eventually_lt_nhds hη0)
  rw [eventually_atTop] at hev_eta
  obtain ⟨M_eta, hM_eta⟩ := hev_eta
  set L1 : ℕ := max L0 (max 2 (Nat.ceil M_eta + 1))
  have hsum_decay : Summable (fun n : ℕ =>
      let ν : ℝ := ((n + 1 : ℕ) : ℝ) + 1 / 2
      ν ^ (15 / 8 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_realZeta 2 (by norm_num)).mul_left (64 * (Nat.factorial 6 : ℝ)))
    set ν : ℝ := ((n + 1 : ℕ) : ℝ) + 1 / 2
    have hν1 : (1 : ℝ) ≤ ν := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      simp only [ν]; push_cast; linarith
    have hν0 : 0 < ν := by linarith
    have hexp := pow_div_factorial_le_exp (show 0 ≤ (1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ) by positivity) 6
    have hpow6 : ((1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) ^ 6 = (1 / 64 : ℝ) * ν ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast (ν ^ (2 / 3 : ℝ)) 6, ← Real.rpow_mul hν0.le]
      norm_num
    rw [hpow6] at hexp
    have hexp_inv : Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) ≤
        (64 * (Nat.factorial 6 : ℝ)) * ν ^ (-(4 : ℝ)) := by
      rw [show -(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ) = -((1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) by ring,
        Real.exp_neg, Real.rpow_neg hν0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have hfac_pos : (0 : ℝ) < (Nat.factorial 6 : ℝ) := by positivity
      have h1 : ν ^ 4 ≤ 64 * (Nat.factorial 6 : ℝ) * Real.exp ((1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) := by
        rw [div_le_iff₀ hfac_pos] at hexp; linarith
      have hne : ν ^ 4 ≠ 0 := by positivity
      calc (1 : ℝ) = ν ^ 4 * (ν ^ 4)⁻¹ := (mul_inv_cancel₀ hne).symm
        _ ≤ (64 * (Nat.factorial 6 : ℝ) * Real.exp ((1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ))) * (ν ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 64 * (Nat.factorial 6 : ℝ) * (ν ^ 4)⁻¹ * Real.exp ((1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) := by ring
    have hmul : ν ^ (15 / 8 : ℝ) * ν ^ (-(4 : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hν0]
      calc ν ^ ((15 / 8 : ℝ) + -(4 : ℝ))
          ≤ ν ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by simp only [ν]; linarith) (by norm_num)
    calc ν ^ (15 / 8 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ))
        ≤ ν ^ (15 / 8 : ℝ) * ((64 * (Nat.factorial 6 : ℝ)) * ν ^ (-(4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = 64 * (Nat.factorial 6 : ℝ) * (ν ^ (15 / 8 : ℝ) * ν ^ (-(4 : ℝ))) := by ring
      _ ≤ 64 * (Nat.factorial 6 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  set S_dec : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
      Real.exp (-(1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ))
  -- Establish a concrete upper bound PsiG B ξ ≤ (1 - η)^{-2} + C_rem * ξ^{-1/8} for ξ ≥ 1
  set C_small : ℝ := (L1 : ℝ) * (2 * (L1 : ℝ) + 1) * 54
  set C_sub1 : ℝ := 108 * Real.pi * C0 * S_dec
  set C_sub2 : ℝ := 108 * Real.pi * C0 * 2 ^ (15 / 8 : ℝ) * Real.exp (1 / 6) * Real.Gamma (23 / 8 : ℝ) * 6 ^ (23 / 8 : ℝ)
  set C_lin : ℝ := 4 * (1 - η)⁻¹ * 243
  set C_tot : ℝ := (15 / (8 * Real.pi ^ 4)) * (C_small + C_sub1 + C_sub2 + C_lin)
  have hupper : ∀ ξ : ℝ, 1 ≤ ξ →
      PsiG B ξ ≤ (1 - η) ^ (-(2 : ℤ)) + C_tot * ξ ^ (-(1 / 8 : ℝ)) := by
    intro ξ hξ1
    have hξ : 0 < ξ := by linarith
    have hw_nn : ∀ x, 0 < x → 0 ≤ planckConductanceWeight ξ x :=
      fun x hx => (planckConductanceWeight_pos hξ hx).le
    have hw_meas : Measurable (planckConductanceWeight ξ) := measurable_planckConductanceWeight ξ
    have hsum_opt := (summable_sqrt_and_channelOptWeight_of_exp_decay (by positivity) (by positivity) hB
      (fun _ => hw_meas.aemeasurable) (fun _ => hw_nn)
      (fun _ x hx => planckConductanceWeight_exp_bound hξ x hx)).1
    -- Bound each term n < L1 by (2 L1 + 1) * 54 * ξ
    have hlow_n : ∀ n < L1,
        (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TM) +
           channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TE)) ≤
          (2 * (L1 : ℝ) + 1) * 54 * ξ := by
      intro n hn
      have hch_le : ∀ p : Polarization,
          channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) p) ≤ 27 * ξ := by
        intro p
        have hBp := (budget_pos hB (n + 1) (Nat.succ_pos n) p).le
        unfold channelOptWeight
        refine csSup_le ⟨0, fun _ => 0, zero_isFeasibleSpectrum (n + 1) hBp, by simp, by simp⟩ ?_
        rintro _ ⟨e, he, hint_e, rfl⟩
        have hle1 : (∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * e x) ≤
            ∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x := by
          refine setIntegral_mono_ae_restrict hint_e (planckConductanceWeight_integrableOn hξ) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx ⟨_, he1⟩
          calc planckConductanceWeight ξ x * e x ≤ planckConductanceWeight ξ x * 1 :=
                mul_le_mul_of_nonneg_left he1 (hw_nn x hx)
            _ = planckConductanceWeight ξ x := mul_one _
        have hle2 : (∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x) ≤ 27 * ξ := by
          have ha : -(1 / (3 * ξ)) < 0 := neg_lt_zero.mpr (by positivity)
          have hdom := (integrableOn_exp_mul_Ioi ha 0).const_mul 9
          have h1 := setIntegral_mono_on (planckConductanceWeight_integrableOn hξ) hdom measurableSet_Ioi
            (fun x hx => by
              have h := planckConductanceWeight_le_nine_mul_exp hξ hx
              rwa [show -x / (3 * ξ) = -(1 / (3 * ξ)) * x by ring] at h)
          rw [integral_const_mul, integral_exp_mul_Ioi ha 0] at h1
          refine le_trans h1 (le_of_eq ?_)
          simp only [mul_zero, Real.exp_zero]
          field_simp [hξ.ne']; ring
        exact le_trans hle1 hle2
      have h1 := hch_le Polarization.TM
      have h2 := hch_le Polarization.TE
      have hnL : (2 * ((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * (L1 : ℝ) + 1 := by
        have : ((n + 1 : ℕ) : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hn
        linarith
      nlinarith [h1, h2]
    -- For n ≥ L1, split channelOptWeight at x0(n+1) using hOlv
    have hhi_n : ∀ n : ℕ, L1 ≤ n →
        (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TM) +
           channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TE)) ≤
          108 * Real.pi * C0 * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)) +
          108 * Real.pi * C0 * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
            Real.exp (-(1 / (6 * ξ)) * (((n + 1 : ℕ) : ℝ) + 1 / 2)) +
          2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            ∫ x in Ioi ((1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2)), planckConductanceWeight ξ x := by
      intro n hn
      set ℓ : ℕ := n + 1
      have hℓL0 : L0 ≤ ℓ := le_trans (le_max_left _ _) (le_trans hn (Nat.le_succ n))
      have hℓ_pos : 1 ≤ ℓ := Nat.succ_pos n
      set ν : ℝ := (ℓ : ℝ) + 1 / 2
      set tPlus : ℝ := ((1 + (1 / 8 : ℝ)) / 4 * Real.log ν) ^ (2 / 3 : ℝ)
      set x0 : ℝ := ν - (ν / 2) ^ (1 / 3 : ℝ) * tPlus
      obtain ⟨hx0_half, ht1, hslope, hinv⟩ := hOlv ℓ hℓL0
      change ν / 2 ≤ x0 at hx0_half
      change 1 ≤ tPlus at ht1
      have hν2 : 2 ≤ ν := by
        have h1 : (2 : ℕ) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
        have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans h1 (Nat.le_succ n)
        simp only [ν]; linarith
      have hν0 : 0 < ν := by linarith
      have hx0_pos : 0 < x0 := by linarith
      have hx0_eta : (1 - η) * ν ≤ x0 := by
        have hM_le : M_eta ≤ ν := by
          have h1 : Nat.ceil M_eta + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
          have h2 : (Nat.ceil M_eta : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) (le_trans h1 (Nat.le_succ n))
          have h3 : M_eta ≤ (Nat.ceil M_eta : ℝ) := Nat.le_ceil M_eta
          simp only [ν]; linarith
        have hlt := hM_eta ν hM_le
        have hle := (div_lt_iff₀ hν0).mp hlt
        simp only [x0, tPlus]; linarith
      have ht_sqrt_le : tPlus ^ (1 / 2 : ℝ) ≤ ν ^ (7 / 12 : ℝ) := by
        have hlog_le : Real.log ν ≤ ν := by linarith [Real.log_le_sub_one_of_pos hν0]
        have ht_le : tPlus ≤ ν ^ (2 / 3 : ℝ) := by
          refine Real.rpow_le_rpow (by
            have hlog0 : 0 ≤ Real.log ν := Real.log_nonneg (by linarith)
            positivity) ?_ (by norm_num)
          have hlog0 : 0 ≤ Real.log ν := Real.log_nonneg (by linarith)
          linarith
        calc tPlus ^ (1 / 2 : ℝ)
            ≤ (ν ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) ht_le (by norm_num)
          _ = ν ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hν0.le]; norm_num
          _ ≤ ν ^ (7 / 12 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      set M : ℝ := 9 * C0 * ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ) * tPlus ^ (1 / 2 : ℝ) *
          (Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν))
      have hw_low : ∀ x : ℝ, 0 < x → x ≤ x0 → planckConductanceWeight ξ x ≤ M * hankelSq ℓ x := by
        intro x hx hxx0
        have hH_pos : 0 < hankelSq ℓ x := (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 x hx
        have hH0_pos : 0 < hankelSq ℓ x0 := (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 x0 hx0_pos
        have hlog_sl := hslope x x0 hx hxx0 (le_refl x0)
        have hH_ratio : (hankelSq ℓ x)⁻¹ ≤
            (hankelSq ℓ x0)⁻¹ * Real.exp (-(ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x))) := by
          have hlog_div : Real.log (hankelSq ℓ x / hankelSq ℓ x0) ≥
              ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x) := by
            rw [Real.log_div hH_pos.ne' hH0_pos.ne']; exact hlog_sl
          have hexp_ge := Real.exp_le_exp.mpr hlog_div
          rw [Real.exp_log (div_pos hH_pos hH0_pos)] at hexp_ge
          rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hH_pos (Real.exp_pos _)]
          rw [le_div_iff₀ hH0_pos] at hexp_ge
          have h1 := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hH0_pos.le)
          rw [mul_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ hH0_pos.ne', one_mul] at h1
          linarith
        have hw9 := planckConductanceWeight_le_nine_mul_exp hξ hx
        have hexp_sum : Real.exp (-x / (3 * ξ)) *
            Real.exp (-(ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x))) ≤
            Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν) := by
          rw [← Real.exp_add]
          set s : ℝ := ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)
          have hs_x0 : (1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ) ≤ s * x0 := by
            have ht_ge1 : (1 : ℝ) ≤ tPlus ^ (1 / 2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
            have hν_pow : ν ^ (-(1 / 3 : ℝ)) * (ν / 2) = (1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ) := by
              rw [show ν / 2 = (1 / 2 : ℝ) * ν by ring, ← mul_assoc, mul_comm (ν ^ _), mul_assoc]
              congr 1
              nth_rw 2 [← Real.rpow_one ν]
              rw [← Real.rpow_add hν0]; norm_num
            calc (1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)
                = ν ^ (-(1 / 3 : ℝ)) * (ν / 2) := hν_pow.symm
              _ ≤ ν ^ (-(1 / 3 : ℝ)) * (tPlus ^ (1 / 2 : ℝ) * x0) :=
                  mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
              _ = s * x0 := by simp only [s]; ring
          have hx0_xi : (1 / (6 * ξ)) * ν ≤ x0 / (3 * ξ) := by
            have : ν / 2 / (3 * ξ) = (1 / (6 * ξ)) * ν := by ring
            rw [← this]
            exact div_le_div_of_nonneg_right hx0_half (by positivity)
          have hlin : min (s * x0) (x0 / (3 * ξ)) ≤ s * (x0 - x) + x / (3 * ξ) := by
            by_cases hcmp : s ≤ 1 / (3 * ξ)
            · calc min (s * x0) (x0 / (3 * ξ)) ≤ s * x0 := min_le_left _ _
                _ = s * (x0 - x) + s * x := by ring
                _ ≤ s * (x0 - x) + (1 / (3 * ξ)) * x :=
                    add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hcmp hx.le)
                _ = s * (x0 - x) + x / (3 * ξ) := by ring
            · push Not at hcmp
              calc min (s * x0) (x0 / (3 * ξ)) ≤ x0 / (3 * ξ) := min_le_right _ _
                _ = (1 / (3 * ξ)) * (x0 - x) + x / (3 * ξ) := by ring
                _ ≤ s * (x0 - x) + x / (3 * ξ) :=
                    add_le_add (mul_le_mul_of_nonneg_right hcmp.le (sub_nonneg.mpr hxx0)) (le_refl _)
          have hmin : min ((1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) ((1 / (6 * ξ)) * ν) ≤
              s * (x0 - x) + x / (3 * ξ) :=
            le_trans (min_le_min hs_x0 hx0_xi) hlin
          have hneg : -x / (3 * ξ) + -(s * (x0 - x)) ≤
              -min ((1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) ((1 / (6 * ξ)) * ν) := by
            have : -x / (3 * ξ) = -(x / (3 * ξ)) := neg_div (3 * ξ) x
            linarith
          calc Real.exp (-x / (3 * ξ) + -(s * (x0 - x)))
              ≤ Real.exp (-min ((1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) ((1 / (6 * ξ)) * ν)) :=
                Real.exp_le_exp.mpr hneg
            _ ≤ Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν) := by
                rcases min_cases ((1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) ((1 / (6 * ξ)) * ν) with ⟨h, _⟩ | ⟨h, _⟩
                · rw [h, show -(1 / 2 * ν ^ (2 / 3 : ℝ)) = -(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ) by ring]
                  linarith [Real.exp_pos (-(1 / (6 * ξ)) * ν)]
                · rw [h, show -(1 / (6 * ξ) * ν) = -(1 / (6 * ξ)) * ν by ring]
                  linarith [Real.exp_pos (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ))]
        have hrat : planckConductanceWeight ξ x * (hankelSq ℓ x)⁻¹ ≤ M := by
          calc planckConductanceWeight ξ x * (hankelSq ℓ x)⁻¹
              ≤ (9 * Real.exp (-x / (3 * ξ))) *
                  ((hankelSq ℓ x0)⁻¹ * Real.exp (-(ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x)))) :=
                mul_le_mul hw9 hH_ratio (inv_nonneg.mpr hH_pos.le) (by positivity)
            _ = 9 * (hankelSq ℓ x0)⁻¹ *
                  (Real.exp (-x / (3 * ξ)) * Real.exp (-(ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x)))) := by ring
            _ ≤ 9 * (C0 * ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ) * tPlus ^ (1 / 2 : ℝ)) *
                  (Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinv (by norm_num)) hexp_sum (by positivity) (by positivity)
            _ = M := by simp only [M]; ring
        calc planckConductanceWeight ξ x
            = (planckConductanceWeight ξ x * (hankelSq ℓ x)⁻¹) * hankelSq ℓ x := by
              field_simp [hH_pos.ne']
          _ ≤ M * hankelSq ℓ x := mul_le_mul_of_nonneg_right hrat hH_pos.le
      have hch_split : ∀ p : Polarization,
          channelOptWeight ℓ (planckConductanceWeight ξ) (B ℓ p) ≤
            2 * M * (Real.pi / (ℓ : ℝ)) + ∫ x in Ioi ((1 - η) * ν), planckConductanceWeight ξ x := by
        intro p
        have hBp := (budget_pos hB ℓ hℓ_pos p).le
        have hsp := (channelOptWeight_split_le hBp hx0_pos (by simp only [M]; positivity)
          hw_meas.aemeasurable hw_nn hw_low
          ((planckConductanceWeight_integrableOn hξ).mono_set (Ioi_subset_Ioi hx0_pos.le))).2.2
        have hB_le := budget_le_pi_div hB ℓ hℓ_pos p
        have hint_mono : (∫ x in Ioi x0, planckConductanceWeight ξ x) ≤
            ∫ x in Ioi ((1 - η) * ν), planckConductanceWeight ξ x := by
          refine setIntegral_mono_set
            ((planckConductanceWeight_integrableOn hξ).mono_set (Ioi_subset_Ioi (by nlinarith)))
            ?_ (Eventually.of_forall (Ioi_subset_Ioi hx0_eta))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact hw_nn x (lt_trans (by nlinarith) hx)
        calc channelOptWeight ℓ (planckConductanceWeight ξ) (B ℓ p)
            ≤ 2 * M * B ℓ p + ∫ x in Ioi x0, planckConductanceWeight ξ x := hsp
          _ ≤ 2 * M * (Real.pi / (ℓ : ℝ)) + ∫ x in Ioi ((1 - η) * ν), planckConductanceWeight ξ x :=
              add_le_add (mul_le_mul_of_nonneg_left hB_le (by simp only [M]; positivity)) hint_mono
      have h1 := hch_split Polarization.TM
      have h2 := hch_split Polarization.TE
      have h2l_le : (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pos
        linarith
      have hν_pow : ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ) * tPlus ^ (1 / 2 : ℝ) ≤ ν ^ (15 / 8 : ℝ) := by
        calc ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ) * tPlus ^ (1 / 2 : ℝ)
            ≤ ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ) * ν ^ (7 / 12 : ℝ) :=
              mul_le_mul_of_nonneg_left ht_sqrt_le (by positivity)
          _ = ν ^ (((4 - (1 / 8 : ℝ)) / 3 : ℝ) + (7 / 12 : ℝ)) := (Real.rpow_add hν0 _ _).symm
          _ = ν ^ (15 / 8 : ℝ) := by congr 1; norm_num
      have hM_le : (2 * (ℓ : ℝ) + 1) * (4 * M * (Real.pi / (ℓ : ℝ))) ≤
          108 * Real.pi * C0 * ν ^ (15 / 8 : ℝ) *
            (Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν)) := by
        have hrew : (2 * (ℓ : ℝ) + 1) * (4 * M * (Real.pi / (ℓ : ℝ))) =
            ((2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) * (4 * Real.pi * M) := by field_simp [show (ℓ : ℝ) ≠ 0 by positivity]
        rw [hrew]
        have hM_bound : M ≤ 9 * C0 * ν ^ (15 / 8 : ℝ) *
            (Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν)) := by
          simp only [M]
          have h1' : 9 * C0 * (ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ) * tPlus ^ (1 / 2 : ℝ)) ≤
              9 * C0 * ν ^ (15 / 8 : ℝ) := mul_le_mul_of_nonneg_left hν_pow (by positivity)
          have h2' := mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν))
          linarith
        calc ((2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) * (4 * Real.pi * M)
            ≤ 3 * (4 * Real.pi * (9 * C0 * ν ^ (15 / 8 : ℝ) *
                (Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν)))) :=
              mul_le_mul h2l_le (mul_le_mul_of_nonneg_left hM_bound (by positivity))
                (by simp only [M]; positivity) (by norm_num)
          _ = 108 * Real.pi * C0 * ν ^ (15 / 8 : ℝ) *
                (Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν)) := by ring
      have hadd := add_le_add h1 h2
      have hmul := mul_le_mul_of_nonneg_left hadd (show 0 ≤ 2 * (ℓ : ℝ) + 1 by positivity)
      calc (2 * ((n + 1 : ℕ) : ℝ) + 1) *
              (channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TM) +
               channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TE))
          ≤ (2 * (ℓ : ℝ) + 1) * (4 * M * (Real.pi / (ℓ : ℝ))) +
              2 * (2 * (ℓ : ℝ) + 1) * ∫ x in Ioi ((1 - η) * ν), planckConductanceWeight ξ x := by
            linarith
        _ ≤ 108 * Real.pi * C0 * ν ^ (15 / 8 : ℝ) *
              (Real.exp (-(1 / 2 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν)) +
              2 * (2 * (ℓ : ℝ) + 1) * ∫ x in Ioi ((1 - η) * ν), planckConductanceWeight ξ x :=
            add_le_add hM_le (le_refl _)
        _ = _ := by simp only [ℓ, ν]; ring
    -- Now sum all 4 pieces!
    -- Term A: ∑_{n < L1} ≤ C_small * ξ
    have hsum_small : (∑ n ∈ Finset.range L1, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TM) +
           channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TE))) ≤
        C_small * ξ := by
      calc _ ≤ ∑ _n ∈ Finset.range L1, (2 * (L1 : ℝ) + 1) * 54 * ξ :=
            Finset.sum_le_sum fun n hn => hlow_n n (Finset.mem_range.mp hn)
        _ = C_small * ξ := by simp [C_small]; ring
    -- Term B: ∑' n, 108 π C0 ν^{15/8} exp(-(1/2) ν^{2/3}) = C_sub1
    have hsum_B : Summable (fun n : ℕ => 108 * Real.pi * C0 * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ))) := by
      refine (hsum_decay.mul_left (108 * Real.pi * C0)).congr fun n => by ring
    have hval_B : (∑' n : ℕ, 108 * Real.pi * C0 * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ))) = C_sub1 := by
      simp only [C_sub1, S_dec, ← tsum_mul_left]
      exact tsum_congr fun n => by ring
    -- Term C: ∑' n, 108 π C0 ν^{15/8} exp(-(1/(6ξ)) ν) ≤ C_sub2 * ξ^{23/8}
    obtain ⟨hsum_gam, hval_gam⟩ := tsum_rpow_mul_exp_neg_le (p := 15 / 8) (β := 1 / (6 * ξ))
      (by norm_num) (by positivity)
    have hterm_C : ∀ n : ℕ,
        108 * Real.pi * C0 * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
          Real.exp (-(1 / (6 * ξ)) * (((n + 1 : ℕ) : ℝ) + 1 / 2)) ≤
        (108 * Real.pi * C0 * 2 ^ (15 / 8 : ℝ)) *
          (((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ) * Real.exp (-(1 / (6 * ξ)) * ((n + 1 : ℕ) : ℝ))) := by
      intro n
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hν_le : ((n + 1 : ℕ) : ℝ) + 1 / 2 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith
      have hpow : (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) ≤
          2 ^ (15 / 8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by linarith) hν_le (by norm_num)
      have hexp : Real.exp (-(1 / (6 * ξ)) * (((n + 1 : ℕ) : ℝ) + 1 / 2)) ≤
          Real.exp (-(1 / (6 * ξ)) * ((n + 1 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) < 1 / (6 * ξ) by positivity])
      calc 108 * Real.pi * C0 * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
              Real.exp (-(1 / (6 * ξ)) * (((n + 1 : ℕ) : ℝ) + 1 / 2))
          ≤ 108 * Real.pi * C0 * (2 ^ (15 / 8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ)) *
              Real.exp (-(1 / (6 * ξ)) * ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hexp
              (Real.exp_pos _).le (by positivity)
        _ = (108 * Real.pi * C0 * 2 ^ (15 / 8 : ℝ)) *
              (((n + 1 : ℕ) : ℝ) ^ (15 / 8 : ℝ) * Real.exp (-(1 / (6 * ξ)) * ((n + 1 : ℕ) : ℝ))) := by ring
    have hsum_C : Summable (fun n : ℕ => 108 * Real.pi * C0 * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
        Real.exp (-(1 / (6 * ξ)) * (((n + 1 : ℕ) : ℝ) + 1 / 2))) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hterm_C (hsum_gam.mul_left _)
    have hval_C : (∑' n : ℕ, 108 * Real.pi * C0 * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
        Real.exp (-(1 / (6 * ξ)) * (((n + 1 : ℕ) : ℝ) + 1 / 2))) ≤ C_sub2 * ξ ^ (23 / 8 : ℝ) := by
      have h1 := Summable.tsum_le_tsum hterm_C hsum_C (hsum_gam.mul_left _)
      rw [tsum_mul_left] at h1
      have h2 := mul_le_mul_of_nonneg_left hval_gam (show 0 ≤ 108 * Real.pi * C0 * 2 ^ (15 / 8 : ℝ) by positivity)
      have hexp16 : Real.exp (1 / (6 * ξ)) ≤ Real.exp (1 / 6) :=
        Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
      have hpow23 : (1 / (6 * ξ)) ^ (-((15 / 8 : ℝ) + 1)) = 6 ^ (23 / 8 : ℝ) * ξ ^ (23 / 8 : ℝ) := by
        rw [show (15 / 8 : ℝ) + 1 = 23 / 8 by norm_num, Real.rpow_neg (by positivity),
          one_div, Real.inv_rpow (by positivity), inv_inv, Real.mul_rpow (by norm_num) hξ.le]
      have hgam_pos : 0 < Real.Gamma (23 / 8 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      calc _ ≤ (108 * Real.pi * C0 * 2 ^ (15 / 8 : ℝ)) *
              (Real.exp (1 / (6 * ξ)) * (1 / (6 * ξ)) ^ (-((15 / 8 : ℝ) + 1)) * Real.Gamma ((15 / 8 : ℝ) + 1)) :=
            le_trans h1 h2
        _ ≤ (108 * Real.pi * C0 * 2 ^ (15 / 8 : ℝ)) *
              (Real.exp (1 / 6) * (6 ^ (23 / 8 : ℝ) * ξ ^ (23 / 8 : ℝ)) * Real.Gamma (23 / 8 : ℝ)) := by
            rw [hpow23, show (15 / 8 : ℝ) + 1 = 23 / 8 by norm_num]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp16 (by positivity)) hgam_pos.le
        _ = C_sub2 * ξ ^ (23 / 8 : ℝ) := by simp only [C_sub2]; ring
    -- Term D via tsum_shifted_conductance_le
    obtain ⟨hsum_D, hval_D⟩ := tsum_shifted_conductance_le hξ hη0 (by linarith)
    have hD_nn : ∀ n : ℕ, 0 ≤ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        ∫ x in Ioi ((1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2)), planckConductanceWeight ξ x := fun n =>
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx =>
        hw_nn x (lt_trans (mul_pos (by linarith) (by positivity)) hx))
    -- Combine small (< L1) and large (≥ L1) sums!
    have htsum_le_tot :
        (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TM) +
           channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TE))) ≤
        (1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3) +
          (C_small + C_sub1 + C_sub2 + C_lin) * ξ ^ (23 / 8 : ℝ) := by
      have htsum_split := (hsum_opt.sum_add_tsum_nat_add L1).symm
      have hsum_opt' := (summable_nat_add_iff L1).mpr hsum_opt
      have hsum_B' := (summable_nat_add_iff L1).mpr hsum_B
      have hsum_C' := (summable_nat_add_iff L1).mpr hsum_C
      have hsum_D' := (summable_nat_add_iff L1).mpr hsum_D
      have hle1 := Summable.tsum_le_tsum (fun n => hhi_n (n + L1) (Nat.le_add_left L1 n))
        hsum_opt' ((hsum_B'.add hsum_C').add hsum_D')
      rw [Summable.tsum_add (hsum_B'.add hsum_C') hsum_D', Summable.tsum_add hsum_B' hsum_C'] at hle1
      have hle_b1 : (∑' n : ℕ, 108 * Real.pi * C0 * (((n + L1 + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * (((n + L1 + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ))) ≤ C_sub1 := by
        have h := hsum_B.sum_add_tsum_nat_add L1
        have hnn : 0 ≤ ∑ n ∈ Finset.range L1, 108 * Real.pi * C0 * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact le_trans (le_add_of_nonneg_left hnn) (le_of_eq (h.trans hval_B))
      have hle_b2 : (∑' n : ℕ, 108 * Real.pi * C0 * (((n + L1 + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
          Real.exp (-(1 / (6 * ξ)) * (((n + L1 + 1 : ℕ) : ℝ) + 1 / 2))) ≤ C_sub2 * ξ ^ (23 / 8 : ℝ) := by
        have h := hsum_C.sum_add_tsum_nat_add L1
        have hnn : 0 ≤ ∑ n ∈ Finset.range L1, 108 * Real.pi * C0 * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (15 / 8 : ℝ) *
            Real.exp (-(1 / (6 * ξ)) * (((n + 1 : ℕ) : ℝ) + 1 / 2)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact le_trans (le_add_of_nonneg_left hnn) (le_trans (le_of_eq h) hval_C)
      have hle_b3 : (∑' n : ℕ, 2 * (2 * ((n + L1 + 1 : ℕ) : ℝ) + 1) *
          ∫ x in Ioi ((1 - η) * (((n + L1 + 1 : ℕ) : ℝ) + 1 / 2)), planckConductanceWeight ξ x) ≤
          (1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3) + C_lin * ξ ^ 2 := by
        have h := hsum_D.sum_add_tsum_nat_add L1
        have hnn : 0 ≤ ∑ n ∈ Finset.range L1, 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            ∫ x in Ioi ((1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2)), planckConductanceWeight ξ x :=
          Finset.sum_nonneg fun n _ => hD_nn n
        have hval_D' : (∑' n : ℕ, 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            ∫ x in Ioi ((1 - η) * (((n + 1 : ℕ) : ℝ) + 1 / 2)), planckConductanceWeight ξ x) ≤
            (1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3) + C_lin * ξ ^ 2 := hval_D
        exact le_trans (le_add_of_nonneg_left hnn) (le_trans (le_of_eq h) hval_D')
      have htail_le := le_trans hle1 (add_le_add (add_le_add hle_b1 hle_b2) hle_b3)
      have hpow_1 : (1 : ℝ) ≤ ξ ^ (23 / 8 : ℝ) := Real.one_le_rpow hξ1 (by norm_num)
      have hpow_xi : ξ ≤ ξ ^ (23 / 8 : ℝ) := by
        nth_rw 1 [← Real.rpow_one ξ]
        exact Real.rpow_le_rpow_of_exponent_le hξ1 (by norm_num)
      have hpow_xi2 : ξ ^ 2 ≤ ξ ^ (23 / 8 : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hξ1 (by norm_num)
      have hCsub1_nn : 0 ≤ C_sub1 := by
        have hSnn : 0 ≤ S_dec := tsum_nonneg fun _ => by positivity
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hC0.le) hSnn
      have hClin_nn : 0 ≤ C_lin := by
        have : 0 < 1 - η := by linarith
        exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr this.le)) (by norm_num)
      have hCsmall_nn : 0 ≤ C_small := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
      have h1 : C_small * ξ ≤ C_small * ξ ^ (23 / 8 : ℝ) := mul_le_mul_of_nonneg_left hpow_xi hCsmall_nn
      have h2 : C_sub1 ≤ C_sub1 * ξ ^ (23 / 8 : ℝ) :=
        le_trans (le_of_eq (mul_one C_sub1).symm) (mul_le_mul_of_nonneg_left hpow_1 hCsub1_nn)
      have h3 : C_lin * ξ ^ 2 ≤ C_lin * ξ ^ (23 / 8 : ℝ) := mul_le_mul_of_nonneg_left hpow_xi2 hClin_nn
      rw [htsum_split]
      have hsum_comb := add_le_add hsum_small htail_le
      have hstep := add_le_add h1 (add_le_add (add_le_add h2 (le_refl (C_sub2 * ξ ^ (23 / 8 : ℝ))))
        (add_le_add (le_refl ((1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3))) h3))
      have hfinal := le_trans hsum_comb hstep
      have hring : C_small * ξ ^ (23 / 8 : ℝ) +
          (C_sub1 * ξ ^ (23 / 8 : ℝ) + C_sub2 * ξ ^ (23 / 8 : ℝ) +
            ((1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3) + C_lin * ξ ^ (23 / 8 : ℝ))) =
          (1 - η) ^ (-(2 : ℤ)) * ((8 * Real.pi ^ 4 / 15) * ξ ^ 3) +
            (C_small + C_sub1 + C_sub2 + C_lin) * ξ ^ (23 / 8 : ℝ) := by ring
      rwa [hring] at hfinal
    unfold PsiG
    have hmul := mul_le_mul_of_nonneg_left htsum_le_tot (show 0 ≤ 15 / (8 * Real.pi ^ 4 * ξ ^ 3) by positivity)
    refine le_trans hmul (le_of_eq ?_)
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hξpow : ξ ^ (23 / 8 : ℝ) / ξ ^ 3 = ξ ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast ξ 3, ← Real.rpow_sub hξ]; norm_num
    rw [mul_add]
    congr 1
    · field_simp [hpi, hξ.ne']
    · have hCtot : C_tot = (15 / (8 * Real.pi ^ 4)) * (C_small + C_sub1 + C_sub2 + C_lin) := rfl
      rw [hCtot]
      calc (15 / (8 * Real.pi ^ 4 * ξ ^ 3)) * ((C_small + C_sub1 + C_sub2 + C_lin) * ξ ^ (23 / 8 : ℝ))
          = (15 / (8 * Real.pi ^ 4)) * (C_small + C_sub1 + C_sub2 + C_lin) * (ξ ^ (23 / 8 : ℝ) / ξ ^ 3) := by
            field_simp [hpi, hξ.ne']
        _ = (15 / (8 * Real.pi ^ 4)) * (C_small + C_sub1 + C_sub2 + C_lin) * ξ ^ (-(1 / 8 : ℝ)) := by
            rw [hξpow]
  -- Now choose M large enough so both lower and upper error terms are < δ/2
  have hlim_lo : Tendsto (fun ξ : ℝ => (15 * 972 / (8 * Real.pi ^ 4)) / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim_hi : Tendsto (fun ξ : ℝ => C_tot * ξ ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul C_tot
  have hev := (hlim_lo.eventually (eventually_lt_nhds hδ)).and
    ((hlim_hi.eventually (eventually_lt_nhds (half_pos hδ))).and (eventually_ge_atTop (1 : ℝ)))
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨M, fun ξ hξM => ?_⟩
  obtain ⟨hlo_lt, hhi_lt, hξ1⟩ := hM ξ hξM
  have h1 := hlower ξ (by linarith)
  have h2 := hupper ξ hξ1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Explicit Rayleigh closed form for the dipole channel `ℓ = 1`: `|h_1^{(1)}(x)|^2 = x^{-4} + x^{-2}`. -/
private lemma hankelSq_one_eq {x : ℝ} (hx : 0 < x) :
    hankelSq 1 x = x ^ (-(4 : ℤ)) + x ^ (-(2 : ℤ)) := by
  have h := x_sq_mul_hankelSq_eq_rayleighSum 1 hx
  unfold rayleighSum at h
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.factorial, Nat.cast_zero, mul_zero, pow_zero, mul_one,
    Nat.cast_one, Nat.sub_self, Nat.sub_zero] at h
  norm_num at h
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  field_simp [hx2] at h ⊢
  nlinarith

/-- Uniform small-`ξ` spike lower bound on a single dipole channel `ℓ = 1` with budget `B > 0`:
for any `η ∈ (0, 1/2)` and all sufficiently small `ξ > 0`, there is a feasible spectrum `e`
satisfying `∫ hankelSq 1 x * (1 - √(1 - e x)) ≤ B` and
`∫ planckConductanceWeight ξ x * e x ≥ (2 - η) * (1 - η)^2 * B * M6Const * ξ^4`. -/
private lemma dipole_conductance_spike {B η : ℝ} (hB : 0 < B) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ ξ0 : ℝ, 0 < ξ0 ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξ0 →
      ∃ e : ℝ → ℝ, IsFeasibleSpectrum 1 B e ∧
        IntegrableOn (fun x => (1 - Real.sqrt (1 - e x)) / x ^ 4) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e x)) / x ^ 4) ≤ B ∧
        IntegrableOn (fun x => planckConductanceWeight ξ x * e x) (Ioi (0 : ℝ)) ∧
        (2 - η) * (1 - η) ^ 2 * B * M6Const * ξ ^ 4 ≤
          ∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * e x := by
  obtain ⟨u0, hu0, hu0_eq⟩ := exists_attains_M6
  have hM6_pos : 0 < M6Const := M6Const_pos
  have hcont := (continuousOn_pow_mul_exp_div_sq 6).continuousAt (Ioi_mem_nhds hu0)
  have hmem : ∀ᶠ u in 𝓝 u0, (1 - η) * M6Const < u ^ 6 * Real.exp u / (Real.exp u - 1) ^ 2 := by
    have hlt : (1 - η) * M6Const < u0 ^ 6 * Real.exp u0 / (Real.exp u0 - 1) ^ 2 := by
      rw [hu0_eq]; nlinarith
    exact hcont.tendsto.eventually (lt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hmem
  obtain ⟨r, hr, hr_gt⟩ := hmem
  set δ : ℝ := min (r / 2) (u0 / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hu0)
  have hu_lo : 0 < u0 - δ := by have : δ ≤ u0 / 2 := min_le_right _ _; linarith
  have hu_hi : 0 < u0 + δ := by linarith
  have hf_on : ∀ u ∈ Icc (u0 - δ) (u0 + δ), (1 - η) * M6Const ≤ u ^ 6 * Real.exp u / (Real.exp u - 1) ^ 2 := by
    intro u hu
    have hdist : dist u u0 < r := by
      rw [Real.dist_eq, abs_lt]
      have : δ ≤ r / 2 := min_le_left _ _
      constructor <;> linarith [hu.1, hu.2]
    exact (hr_gt hdist).le
  -- Choose ξ0 so that for 0 < ξ < ξ0:
  -- (1) (ξ * (u0 + δ))^2 ≤ η / (1 - η), i.e., 1 - η ≤ (1 + (ξ * (u0 + δ))^2)^{-1}
  -- (2) B / (2 * δ * (u0 + δ)^{-4} * ξ^{-3}) ≤ η, i.e., ξ^3 ≤ η * 2 * δ / (B * (u0 + δ)^4)
  set ξ1 : ℝ := Real.sqrt (η) / (u0 + δ)
  set ξ2 : ℝ := ((η * 2 * δ) / (B * (u0 + δ) ^ 4)) ^ (1 / 3 : ℝ)
  set ξ0 : ℝ := min ξ1 ξ2
  have hξ0 : 0 < ξ0 := lt_min (div_pos (Real.sqrt_pos.mpr hη0) hu_hi) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨ξ0, hξ0, fun ξ hξ hξlt => ?_⟩
  set a : ℝ := ξ * (u0 - δ)
  set b : ℝ := ξ * (u0 + δ)
  have ha0 : 0 < a := mul_pos hξ hu_lo
  have hab : a < b := mul_lt_mul_of_pos_left (by linarith) hξ
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha0 hx.1
  have hh_int_ab : IntegrableOn (hankelSq 1) (Icc a b) :=
    ((hankelSq_continuousOn 1).mono hsub).integrableOn_Icc
  set J : ℝ := ∫ x in Icc a b, hankelSq 1 x
  -- Lower bound J ≥ 2 * δ * (u0 + δ)^{-4} * ξ^{-3}
  have hJ_lb : (2 * δ / (u0 + δ) ^ 4) * ξ ^ (-(3 : ℤ)) ≤ J := by
    have hconst_int : IntegrableOn (fun _ : ℝ => b ^ (-(4 : ℤ))) (Icc a b) := integrableOn_const
    have hle : (∫ _x in Icc a b, b ^ (-(4 : ℤ))) ≤ J := by
      refine setIntegral_mono_on hconst_int hh_int_ab measurableSet_Icc fun x hx => ?_
      have hx0 : 0 < x := hsub hx
      rw [hankelSq_one_eq hx0]
      have h4 : b ^ (-(4 : ℤ)) ≤ x ^ (-(4 : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
        exact inv_anti₀ (pow_pos hx0 4) (pow_le_pow_left₀ hx0.le hx.2 4)
      linarith [zpow_nonneg hx0.le (-(2 : ℤ))]
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hle
    refine le_trans (le_of_eq ?_) hle
    have hba : b - a = 2 * δ * ξ := by simp only [a, b]; ring
    rw [hba, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    simp only [b, mul_pow]
    field_simp [hξ.ne', hu_hi.ne']
  have hJ_pos : 0 < J := lt_of_lt_of_le (by positivity) hJ_lb
  set t : ℝ := B / J
  have ht_pos : 0 < t := div_pos hB hJ_pos
  have ht_le_eta : t ≤ η := by
    have hξ_lt2 : ξ < ξ2 := lt_of_lt_of_le hξlt (min_le_right _ _)
    have hξ3 : ξ ^ 3 ≤ (η * 2 * δ) / (B * (u0 + δ) ^ 4) := by
      have hpow := pow_le_pow_left₀ hξ.le hξ_lt2.le 3
      have hξ2_3 : ξ2 ^ 3 = (η * 2 * δ) / (B * (u0 + δ) ^ 4) := by
        rw [← Real.rpow_natCast ξ2 3]
        simp only [ξ2]
        rw [← Real.rpow_mul (by positivity : 0 ≤ (η * 2 * δ) / (B * (u0 + δ) ^ 4))]
        norm_num
      rwa [hξ2_3] at hpow
    have hBJ : B ≤ η * ((2 * δ / (u0 + δ) ^ 4) * ξ ^ (-(3 : ℤ))) := by
      rw [zpow_neg, zpow_ofNat]
      rw [le_div_iff₀ (by positivity)] at hξ3
      have h1 : B * ξ ^ 3 * (u0 + δ) ^ 4 ≤ η * 2 * δ := by linarith
      have hrew : η * (2 * δ / (u0 + δ) ^ 4 * (ξ ^ 3)⁻¹) = (η * 2 * δ) / ((u0 + δ) ^ 4 * ξ ^ 3) := by
        field_simp [hξ.ne', hu_hi.ne']
      rw [hrew, le_div_iff₀ (by positivity)]
      linarith
    exact (div_le_iff₀ hJ_pos).mpr (le_trans hBJ (mul_le_mul_of_nonneg_left hJ_lb hη0.le))
  have ht_lt1 : t < 1 := by linarith
  let e : ℝ → ℝ := fun x => if x ∈ Icc a b then t * (2 - t) else 0
  have he_meas : Measurable e := Measurable.ite measurableSet_Icc measurable_const measurable_const
  have he_bounds : ∀ x : ℝ, 0 ≤ e x ∧ e x ≤ 1 := by
    intro x
    simp only [e]
    split_ifs
    · constructor <;> nlinarith
    · norm_num
  have hsqrt_e : ∀ x : ℝ, 1 - Real.sqrt (1 - e x) = if x ∈ Icc a b then t else 0 := by
    intro x
    simp only [e]
    split_ifs
    · have h1 : 1 - t * (2 - t) = (1 - t) ^ 2 := by ring
      rw [h1, Real.sqrt_sq (by linarith)]; ring
    · simp
  have hinter : Icc a b ∩ Ioi (0 : ℝ) = Icc a b := inter_eq_left.mpr hsub
  have hinter' : Ioi (0 : ℝ) ∩ Icc a b = Icc a b := inter_eq_right.mpr hsub
  have he_feas : IsFeasibleSpectrum 1 B e := by
    refine ⟨he_meas, Eventually.of_forall he_bounds, ?_, ?_⟩
    · have hrew : (fun x => hankelSq 1 x * (1 - Real.sqrt (1 - e x))) =
          (Icc a b).indicator (fun x => t * hankelSq 1 x) := by
        ext x; rw [hsqrt_e x]; by_cases hx : x ∈ Icc a b <;> simp [hx, mul_comm]
      rw [hrew, integrableOn_indicator_iff (measurableSet_Icc : MeasurableSet (Icc a b)).nullMeasurableSet, hinter]
      exact hh_int_ab.const_mul t
    · have hrew : (fun x => hankelSq 1 x * (1 - Real.sqrt (1 - e x))) =
          (Icc a b).indicator (fun x => t * hankelSq 1 x) := by
        ext x; rw [hsqrt_e x]; by_cases hx : x ∈ Icc a b <;> simp [hx, mul_comm]
      rw [hrew, setIntegral_indicator measurableSet_Icc, hinter', integral_const_mul]
      change t * J ≤ B
      simp only [t]; rw [div_mul_cancel₀ _ hJ_pos.ne']
  have hpur_int : IntegrableOn (fun x => (1 - Real.sqrt (1 - e x)) / x ^ 4) (Ioi (0 : ℝ)) := by
    have hrew : (fun x => (1 - Real.sqrt (1 - e x)) / x ^ 4) =
        (Icc a b).indicator (fun x => t / x ^ 4) := by
      ext x; rw [hsqrt_e x]; by_cases hx : x ∈ Icc a b <;> simp [hx]
    rw [hrew, integrableOn_indicator_iff (measurableSet_Icc : MeasurableSet (Icc a b)).nullMeasurableSet, hinter]
    have hcont_x4 : ContinuousOn (fun x : ℝ => t / x ^ 4) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 4) (fun x hx => pow_ne_zero 4 (hsub hx).ne')
    exact hcont_x4.integrableOn_Icc
  have hpur_le : (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e x)) / x ^ 4) ≤ B := by
    have hle : (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e x)) / x ^ 4) ≤
        ∫ x in Ioi (0 : ℝ), hankelSq 1 x * (1 - Real.sqrt (1 - e x)) := by
      refine setIntegral_mono_on hpur_int he_feas.2.2.1 measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx
      rw [hankelSq_one_eq hx0, zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_comm _ ((x ^ 4)⁻¹)]
      have h1_nn : 0 ≤ 1 - Real.sqrt (1 - e x) := by
        rw [hsqrt_e x]; split_ifs <;> linarith
      have hle_h : (x ^ 4)⁻¹ ≤ (x ^ 4)⁻¹ + x ^ (-(2 : ℤ)) := by linarith [zpow_nonneg hx0.le (-(2 : ℤ))]
      exact mul_le_mul_of_nonneg_right hle_h h1_nn
    exact le_trans hle he_feas.2.2.2
  have hw_int_e : IntegrableOn (fun x => planckConductanceWeight ξ x * e x) (Ioi (0 : ℝ)) := by
    have hrew : (fun x => planckConductanceWeight ξ x * e x) =
        (Icc a b).indicator (fun x => t * (2 - t) * planckConductanceWeight ξ x) := by
      ext x; simp only [e]; by_cases hx : x ∈ Icc a b <;> simp [hx, mul_comm]
    rw [hrew, integrableOn_indicator_iff (measurableSet_Icc : MeasurableSet (Icc a b)).nullMeasurableSet, hinter]
    exact (((planckConductanceWeight_continuousOn hξ).mono hsub).integrableOn_Icc).const_mul _
  have hb2_le : b ^ 2 ≤ η := by
    have hξ_lt1 : ξ < ξ1 := lt_of_lt_of_le hξlt (min_le_left _ _)
    have h1 : b < Real.sqrt η := by
      simp only [b]
      have := (lt_div_iff₀ hu_hi).mp hξ_lt1
      linarith
    calc b ^ 2 ≤ (Real.sqrt η) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg η]) h1.le
      _ = η := Real.sq_sqrt hη0.le
  have h1_sub_eta : 1 - η ≤ (1 + b ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) (by positivity)]
    have : (1 - η) * (1 + b ^ 2) ≤ 1 := by nlinarith
    rwa [← le_div_iff₀' (by linarith), one_div] at this
  have hint_ge : (2 - η) * (1 - η) ^ 2 * B * M6Const * ξ ^ 4 ≤
      ∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * e x := by
    have hrew : (fun x => planckConductanceWeight ξ x * e x) =
        (Icc a b).indicator (fun x => t * (2 - t) * planckConductanceWeight ξ x) := by
      ext x; simp only [e]; by_cases hx : x ∈ Icc a b <;> simp [hx, mul_comm]
    rw [hrew, setIntegral_indicator measurableSet_Icc, hinter']
    have hpt_ge : ∀ x ∈ Icc a b,
        (t * (2 - η) * (1 - η) ^ 2 * M6Const * ξ ^ 4) * hankelSq 1 x ≤
          t * (2 - t) * planckConductanceWeight ξ x := by
      intro x hx
      have hx0 : 0 < x := hsub hx
      have hu_mem : x / ξ ∈ Icc (u0 - δ) (u0 + δ) := by
        constructor
        · rw [le_div_iff₀ hξ]; linarith [hx.1]
        · rw [div_le_iff₀ hξ]; linarith [hx.2]
      have hf_ge := hf_on (x / ξ) hu_mem
      have h1η_nn : 0 ≤ 1 - η := by linarith
      have hw_ge : (1 - η) * M6Const * ξ ^ 4 * x ^ (-(4 : ℤ)) ≤ planckConductanceWeight ξ x := by
        unfold planckConductanceWeight
        have heq : (x / ξ) ^ 2 * Real.exp (x / ξ) / (Real.exp (x / ξ) - 1) ^ 2 =
            ((x / ξ) ^ 6 * Real.exp (x / ξ) / (Real.exp (x / ξ) - 1) ^ 2) * ξ ^ 4 * x ^ (-(4 : ℤ)) := by
          rw [zpow_neg, zpow_ofNat]; field_simp [hξ.ne', hx0.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf_ge (by positivity))
          (zpow_nonneg hx0.le _)
      have hH_le : hankelSq 1 x ≤ (1 + b ^ 2) * x ^ (-(4 : ℤ)) := by
        rw [hankelSq_one_eq hx0, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
        have hx2_le : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
        have hx4_pos : 0 < x ^ 4 := pow_pos hx0 4
        have : (x ^ 4)⁻¹ + (x ^ 2)⁻¹ = (1 + x ^ 2) * (x ^ 4)⁻¹ := by field_simp [hx0.ne']
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hx4_pos.le)
      have hx4_ge : (1 - η) * hankelSq 1 x ≤ x ^ (-(4 : ℤ)) := by
        calc (1 - η) * hankelSq 1 x
            ≤ (1 + b ^ 2)⁻¹ * ((1 + b ^ 2) * x ^ (-(4 : ℤ))) :=
              mul_le_mul h1_sub_eta hH_le (by unfold hankelSq; positivity) (by positivity)
          _ = x ^ (-(4 : ℤ)) := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have hw_ge_H : (1 - η) ^ 2 * M6Const * ξ ^ 4 * hankelSq 1 x ≤ planckConductanceWeight ξ x := by
        calc (1 - η) ^ 2 * M6Const * ξ ^ 4 * hankelSq 1 x
            = (1 - η) * M6Const * ξ ^ 4 * ((1 - η) * hankelSq 1 x) := by ring
          _ ≤ (1 - η) * M6Const * ξ ^ 4 * x ^ (-(4 : ℤ)) :=
              mul_le_mul_of_nonneg_left hx4_ge (by positivity)
          _ ≤ planckConductanceWeight ξ x := hw_ge
      calc (t * (2 - η) * (1 - η) ^ 2 * M6Const * ξ ^ 4) * hankelSq 1 x
          = t * (2 - η) * ((1 - η) ^ 2 * M6Const * ξ ^ 4 * hankelSq 1 x) := by ring
        _ ≤ t * (2 - t) * planckConductanceWeight ξ x :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) ht_pos.le) hw_ge_H
              (by unfold hankelSq; positivity) (by nlinarith)
    have hmono := setIntegral_mono_on (hh_int_ab.const_mul _)
      ((((planckConductanceWeight_continuousOn hξ).mono hsub).integrableOn_Icc).const_mul _)
      measurableSet_Icc hpt_ge
    rw [integral_const_mul] at hmono
    refine le_trans (le_of_eq ?_) hmono
    change (2 - η) * (1 - η) ^ 2 * B * M6Const * ξ ^ 4 =
      (t * (2 - η) * (1 - η) ^ 2 * M6Const * ξ ^ 4) * J
    simp only [t]
    field_simp [hJ_pos.ne']
  exact ⟨e, he_feas, hpur_int, hpur_le, hw_int_e, hint_ge⟩

/-- Universal ratio bound: `(2ℓ)! ≤ 2^ℓ * ((2ℓ-1)!!)^2` for all `ℓ ≥ 1`. -/
private lemma factorial_two_mul_le_pow_mul_doubleFactorial_sq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (Nat.factorial (2 * ℓ) : ℝ) ≤ (2 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h2, h1, two_mul_factorial_eq_doubleFactorial k]
  have hfac : Nat.factorial (k + 1) ≤ Nat.doubleFactorial (2 * k + 1) := by
    simpa [h2] using factorial_le_doubleFactorial (k + 1) (Nat.succ_pos k)
  push_cast
  have hfacR : (Nat.factorial (k + 1) : ℝ) ≤ (Nat.doubleFactorial (2 * k + 1) : ℝ) := by
    exact_mod_cast hfac
  calc (2 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) * (Nat.doubleFactorial (2 * k + 1) : ℝ)
      ≤ (2 : ℝ) ^ (k + 1) * (Nat.doubleFactorial (2 * k + 1) : ℝ) * (Nat.doubleFactorial (2 * k + 1) : ℝ) := by
        gcongr
    _ = (2 : ℝ) ^ (k + 1) * (Nat.doubleFactorial (2 * k + 1) : ℝ) ^ 2 := by ring

/-- Small-`ξ` higher-mode bound for `planckConductanceWeight ξ`:
for `ℓ ≥ 2` and `x > 0`, `w_ξ^{(G)}(x) / hankelSq ℓ x ≤ 128 * (ℓ+2)^4 * 4^ℓ * ξ^{2ℓ+2}`. -/
private lemma conductance_higher_mode_ratio {ξ : ℝ} (hξ : 0 < ξ) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    {x : ℝ} (hx : 0 < x) :
    planckConductanceWeight ξ x ≤
      (128 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ ℓ * ξ ^ (2 * ℓ + 2)) *
        hankelSq ℓ x := by
  have hℓ1 : 1 ≤ ℓ := by omega
  set u : ℝ := x / ξ
  have hu : 0 < u := div_pos hx hξ
  have hu_bound : u ^ (2 * ℓ + 4) * Real.exp u / (Real.exp u - 1) ^ 2 ≤
      (4 : ℝ) ^ (ℓ + 1) + 4 * (Nat.factorial (2 * ℓ + 4) : ℝ) := by
    by_cases hu2 : u ≤ 2
    · have hle1 : u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2 ≤ 1 := by
        simpa [planckConductanceWeight, div_one] using planckConductanceWeight_le_one one_pos hu
      have hpow : u ^ (2 * ℓ + 2) ≤ (4 : ℝ) ^ (ℓ + 1) := by
        calc u ^ (2 * ℓ + 2) ≤ 2 ^ (2 * ℓ + 2) := pow_le_pow_left₀ hu.le hu2 _
          _ = (2 ^ 2) ^ (ℓ + 1) := by rw [← pow_mul]; congr 1
          _ = (4 : ℝ) ^ (ℓ + 1) := by norm_num
      have heq : u ^ (2 * ℓ + 4) * Real.exp u / (Real.exp u - 1) ^ 2 =
          u ^ (2 * ℓ + 2) * (u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2) := by
        rw [show 2 * ℓ + 4 = (2 * ℓ + 2) + 2 by omega, pow_add]; ring
      rw [heq]
      have h1 : u ^ (2 * ℓ + 2) * (u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2) ≤ (4 : ℝ) ^ (ℓ + 1) :=
        le_trans (mul_le_mul_of_nonneg_left hle1 (by positivity)) (by linarith)
      linarith [show (0 : ℝ) ≤ 4 * (Nat.factorial (2 * ℓ + 4) : ℝ) by positivity]
    · push Not at hu2
      have hexp_ge : Real.exp u / 2 ≤ Real.exp u - 1 := by
        have := Real.add_one_le_exp u; linarith
      have hsq_ge : (Real.exp u / 2) ^ 2 ≤ (Real.exp u - 1) ^ 2 := by nlinarith [Real.exp_pos u]
      have hle_exp : u ^ (2 * ℓ + 4) * Real.exp u / (Real.exp u - 1) ^ 2 ≤
          4 * (u ^ (2 * ℓ + 4) * Real.exp (-u)) := by
        calc u ^ (2 * ℓ + 4) * Real.exp u / (Real.exp u - 1) ^ 2
            ≤ u ^ (2 * ℓ + 4) * Real.exp u / (Real.exp u / 2) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
          _ = 4 * (u ^ (2 * ℓ + 4) * Real.exp (-u)) := by
              rw [Real.exp_neg]; field_simp [(Real.exp_pos u).ne']; ring
      have hfac := pow_div_factorial_le_exp hu.le (2 * ℓ + 4)
      have hfac_mul : u ^ (2 * ℓ + 4) * Real.exp (-u) ≤ (Nat.factorial (2 * ℓ + 4) : ℝ) := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]
        have hfp : (0 : ℝ) < (Nat.factorial (2 * ℓ + 4) : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have h1 := (div_le_iff₀ hfp).mp hfac
        linarith
      linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (ℓ + 1) by positivity]
  have hfac_bound : (4 : ℝ) ^ (ℓ + 1) + 4 * (Nat.factorial (2 * ℓ + 4) : ℝ) ≤
      128 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
    have hstep4 : (Nat.factorial (2 * ℓ + 4) : ℝ) ≤
        16 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (Nat.factorial (2 * ℓ) : ℝ) := by
      have hnat : Nat.factorial (2 * ℓ + 4) =
          (2 * ℓ + 4) * (2 * ℓ + 3) * (2 * ℓ + 2) * (2 * ℓ + 1) * Nat.factorial (2 * ℓ) := by
        simp only [Nat.factorial_succ]; ring
      rw [hnat]; push_cast
      have h1 : (2 * (ℓ : ℝ) + 4) ≤ 2 * ((ℓ : ℝ) + 2) := by linarith
      have h2 : (2 * (ℓ : ℝ) + 3) ≤ 2 * ((ℓ : ℝ) + 2) := by linarith
      have h3 : (2 * (ℓ : ℝ) + 2) ≤ 2 * ((ℓ : ℝ) + 2) := by linarith
      have h4 : (2 * (ℓ : ℝ) + 1) ≤ 2 * ((ℓ : ℝ) + 2) := by linarith
      have hprod : (2 * (ℓ : ℝ) + 4) * (2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 2) * (2 * (ℓ : ℝ) + 1) ≤
          (2 * ((ℓ : ℝ) + 2)) ^ 4 := by
        have ha : (2 * (ℓ : ℝ) + 4) * (2 * (ℓ : ℝ) + 3) ≤ (2 * ((ℓ : ℝ) + 2)) * (2 * ((ℓ : ℝ) + 2)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        have hb : (2 * (ℓ : ℝ) + 2) * (2 * (ℓ : ℝ) + 1) ≤ (2 * ((ℓ : ℝ) + 2)) * (2 * ((ℓ : ℝ) + 2)) :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
        calc (2 * (ℓ : ℝ) + 4) * (2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 2) * (2 * (ℓ : ℝ) + 1)
            = ((2 * (ℓ : ℝ) + 4) * (2 * (ℓ : ℝ) + 3)) * ((2 * (ℓ : ℝ) + 2) * (2 * (ℓ : ℝ) + 1)) := by ring
          _ ≤ ((2 * ((ℓ : ℝ) + 2)) * (2 * ((ℓ : ℝ) + 2))) * ((2 * ((ℓ : ℝ) + 2)) * (2 * ((ℓ : ℝ) + 2))) :=
              mul_le_mul ha hb (by positivity) (by positivity)
          _ = (2 * ((ℓ : ℝ) + 2)) ^ 4 := by ring
      calc (2 * (ℓ : ℝ) + 4) * (2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 2) * (2 * (ℓ : ℝ) + 1) * (Nat.factorial (2 * ℓ) : ℝ)
          ≤ (2 * ((ℓ : ℝ) + 2)) ^ 4 * (Nat.factorial (2 * ℓ) : ℝ) :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = 16 * ((ℓ : ℝ) + 2) ^ 4 * (Nat.factorial (2 * ℓ) : ℝ) := by ring
    have hdd := factorial_two_mul_le_pow_mul_doubleFactorial_sq ℓ hℓ1
    have h2le4 : (2 : ℝ) ^ ℓ ≤ (4 : ℝ) ^ ℓ := pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ
    have hdd1 : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
      have : 1 ≤ Nat.doubleFactorial (2 * ℓ - 1) := le_trans (Nat.factorial_pos ℓ) (factorial_le_doubleFactorial ℓ hℓ1)
      have h1 : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by exact_mod_cast this
      nlinarith
    have hL1 : (1 : ℝ) ≤ ((ℓ + 2 : ℕ) : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ ((ℓ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + 2)
      exact one_le_pow₀ this
    have hp1 : (4 : ℝ) ^ (ℓ + 1) ≤ 64 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
      rw [pow_succ]
      have h4 : (4 : ℝ) ^ ℓ * 4 = 4 * (4 : ℝ) ^ ℓ := by ring
      rw [h4]
      have h4_le : (4 : ℝ) ≤ 64 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
        nlinarith [mul_le_mul hL1 hdd1 (by norm_num) (by positivity)]
      calc 4 * (4 : ℝ) ^ ℓ
          ≤ (64 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * (4 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_right h4_le (by positivity)
        _ = 64 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by ring
    have hp2 : 4 * (Nat.factorial (2 * ℓ + 4) : ℝ) ≤
        64 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
      calc 4 * (Nat.factorial (2 * ℓ + 4) : ℝ)
          ≤ 4 * (16 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (Nat.factorial (2 * ℓ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep4 (by norm_num)
        _ ≤ 4 * (16 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * ((2 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdd (by positivity)) (by norm_num)
        _ ≤ 4 * (16 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * ((4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2le4 (by positivity)) (by positivity)) (by norm_num)
        _ = 64 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by ring
    linarith
  have hlead := hankelSq_ge_leading ℓ hℓ1 x hx
  have hrew : planckConductanceWeight ξ x =
      (u ^ (2 * ℓ + 4) * Real.exp u / (Real.exp u - 1) ^ 2) * ξ ^ (2 * ℓ + 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) := by
    unfold planckConductanceWeight
    simp only [u]
    have hpow : -(2 * (ℓ : ℤ) + 2) = -((2 * ℓ + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hpow, zpow_neg, zpow_natCast, div_pow, div_pow]
    have hxpow : x ^ (2 * ℓ + 4) = x ^ 2 * x ^ (2 * ℓ + 2) := by
      rw [show 2 * ℓ + 4 = 2 + (2 * ℓ + 2) by omega, pow_add]
    have hξpow : ξ ^ (2 * ℓ + 4) = ξ ^ 2 * ξ ^ (2 * ℓ + 2) := by
      rw [show 2 * ℓ + 4 = 2 + (2 * ℓ + 2) by omega, pow_add]
    rw [hxpow, hξpow]
    field_simp [hx.ne', hξ.ne']
  rw [hrew]
  calc (u ^ (2 * ℓ + 4) * Real.exp u / (Real.exp u - 1) ^ 2) * ξ ^ (2 * ℓ + 2) * x ^ (-(2 * (ℓ : ℤ) + 2))
      ≤ (128 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) *
          ξ ^ (2 * ℓ + 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans hu_bound hfac_bound) (by positivity))
          (zpow_nonneg hx.le _)
    _ = (128 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ ℓ * ξ ^ (2 * ℓ + 2)) *
          ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 * x ^ (-(2 * (ℓ : ℤ) + 2))) := by ring
    _ ≤ (128 * ((ℓ + 2 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ ℓ * ξ ^ (2 * ℓ + 2)) * hankelSq ℓ x :=
        mul_le_mul_of_nonneg_left hlead (by positivity)

/-- Small-`ξ` exact `M_6` slope for `PsiG B`:
`PsiG B ξ / ξ → (45 * M6Const / (4 * π^4)) * (B 1 TM + B 1 TE)` as `ξ → 0⁺`. -/
private lemma PsiG_small_xi_slope {B : ℕ → Polarization → ℝ}
    (hB : B = budgetGen ∨ B = budgetNonMag) :
    Tendsto (fun ξ : ℝ => PsiG B ξ / ξ) (𝓝[>] (0 : ℝ))
      (𝓝 ((45 * M6Const / (4 * Real.pi ^ 4)) * (B 1 Polarization.TM + B 1 Polarization.TE))) := by
  set L_val : ℝ := (45 * M6Const / (4 * Real.pi ^ 4)) * (B 1 Polarization.TM + B 1 Polarization.TE)
  have hM6_pos : 0 < M6Const := M6Const_pos
  have hB1_TM : 0 < B 1 Polarization.TM := budget_pos hB 1 le_rfl Polarization.TM
  have hB1_TE : 0 < B 1 Polarization.TE := budget_pos hB 1 le_rfl Polarization.TE
  -- Convergent numeric bound for the ℓ ≥ 2 tail when ξ ≤ 1/4:
  have hsum_num : Summable (fun m : ℕ =>
      (2 * ((m + 2 : ℕ) : ℝ) + 1) * (((m + 4 : ℕ) : ℝ) ^ 4 * (1 / 4 : ℝ) ^ m)) := by
    -- Compare against geometric series (1/2)^m using (2m+5)*(m+4)^4 ≤ C * 2^m
    have hlim : Tendsto (fun m : ℕ =>
        (2 * ((m + 2 : ℕ) : ℝ) + 1) * ((m + 4 : ℕ) : ℝ) ^ 4 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      have h5 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5
      -- Even simpler: (m + 4)^5 * (1/2)^m → 0 via tendsto_pow_const_mul_const_pow_of_lt_one!
      have hpow5 := tendsto_pow_const_mul_const_pow_of_lt_one 5 (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
      have hshift : Tendsto (fun m : ℕ => ((m + 4 : ℕ) : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (m + 4)) atTop (𝓝 0) :=
        hpow5.comp (tendsto_add_atTop_nat 4)
      have hscale : Tendsto (fun m : ℕ => 32 * (((m + 4 : ℕ) : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (m + 4))) atTop (𝓝 0) := by
        simpa using hshift.const_mul 32
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun m => ?_)
      have h1 : 2 * ((m + 2 : ℕ) : ℝ) + 1 ≤ 2 * ((m + 4 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : (1 / 2 : ℝ) ^ m = 16 * (1 / 2 : ℝ) ^ (m + 4) := by rw [pow_add]; norm_num; ring
      rw [h2]
      calc (2 * ((m + 2 : ℕ) : ℝ) + 1) * ((m + 4 : ℕ) : ℝ) ^ 4 * (16 * (1 / 2 : ℝ) ^ (m + 4))
          ≤ (2 * ((m + 4 : ℕ) : ℝ)) * ((m + 4 : ℕ) : ℝ) ^ 4 * (16 * (1 / 2 : ℝ) ^ (m + 4)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
        _ = 32 * (((m + 4 : ℕ) : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (m + 4)) := by ring
    have hev := hlim.eventually (eventually_lt_nhds one_pos)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).mul_left ((1 / 2 : ℝ) ^ N))
    have hk := (hN (k + N) (Nat.le_add_left N k)).le
    have hsplit : (1 / 4 : ℝ) ^ (k + N) = (1 / 2 : ℝ) ^ (k + N) * (1 / 2 : ℝ) ^ (k + N) := by
      rw [← mul_pow]; norm_num
    rw [hsplit]
    calc (2 * ((k + N + 2 : ℕ) : ℝ) + 1) * (((k + N + 4 : ℕ) : ℝ) ^ 4 *
            ((1 / 2 : ℝ) ^ (k + N) * (1 / 2 : ℝ) ^ (k + N)))
        = ((2 * ((k + N + 2 : ℕ) : ℝ) + 1) * ((k + N + 4 : ℕ) : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (k + N)) *
            (1 / 2 : ℝ) ^ (k + N) := by ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ (k + N) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := by rw [one_mul, pow_add, mul_comm]
  set S_num : ℝ := ∑' m : ℕ, (2 * ((m + 2 : ℕ) : ℝ) + 1) * (((m + 4 : ℕ) : ℝ) ^ 4 * (1 / 4 : ℝ) ^ m)
  set C_hi : ℝ := (15 / (8 * Real.pi ^ 4)) * (4 * Real.pi * 128 * 16 * S_num)
  -- Upper bound for 0 < ξ ≤ 1/4: PsiG B ξ / ξ ≤ L_val + C_hi * ξ^2
  have hupper : ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 / 4 → PsiG B ξ / ξ ≤ L_val + C_hi * ξ ^ 2 := by
    intro ξ hξ hξ14
    have hw_meas : Measurable (planckConductanceWeight ξ) := measurable_planckConductanceWeight ξ
    have hw_nn : ∀ x, 0 < x → 0 ≤ planckConductanceWeight ξ x :=
      fun x hx => (planckConductanceWeight_pos hξ hx).le
    have hsum_opt := (summable_sqrt_and_channelOptWeight_of_exp_decay (by positivity) (by positivity) hB
      (fun _ => hw_meas.aemeasurable) (fun _ => hw_nn)
      (fun _ x hx => planckConductanceWeight_exp_bound hξ x hx)).1
    -- Dipole term n = 0 (ℓ = 1): channelOptWeight 1 w_ξ B ≤ 2 * ξ^4 * M6Const * B
    have hdip : ∀ p : Polarization,
        channelOptWeight 1 (planckConductanceWeight ξ) (B 1 p) ≤ 2 * (ξ ^ 4 * M6Const) * B 1 p := by
      intro p
      refine (channelOptWeight_global_le (budget_pos hB 1 le_rfl p).le (by positivity)
        hw_meas.aemeasurable hw_nn (fun x hx => ?_)).2.2
      have hM6 := pow_six_mul_exp_div_sq_le_M6 (div_pos hx hξ)
      have hwx : x ^ 4 * planckConductanceWeight ξ x ≤ ξ ^ 4 * M6Const := by
        unfold planckConductanceWeight
        have heq : x ^ 4 * ((x / ξ) ^ 2 * Real.exp (x / ξ) / (Real.exp (x / ξ) - 1) ^ 2) =
            ξ ^ 4 * ((x / ξ) ^ 6 * Real.exp (x / ξ) / (Real.exp (x / ξ) - 1) ^ 2) := by
          field_simp [hξ.ne']
        rw [heq]; exact mul_le_mul_of_nonneg_left hM6 (by positivity)
      have hH1 : x ^ (-(4 : ℤ)) ≤ hankelSq 1 x := by
        rw [hankelSq_one_eq hx]; linarith [zpow_nonneg hx.le (-(2 : ℤ))]
      rw [zpow_neg, zpow_ofNat] at hH1
      calc planckConductanceWeight ξ x = (x ^ 4 * planckConductanceWeight ξ x) * (x ^ 4)⁻¹ := by
            field_simp [hx.ne']
        _ ≤ (ξ ^ 4 * M6Const) * hankelSq 1 x :=
            mul_le_mul hwx hH1 (inv_nonneg.mpr (pow_nonneg hx.le 4)) (by positivity)
    -- Higher modes n = m + 1 (ℓ = m + 2 ≥ 2)
    have hhi_term : ∀ m : ℕ,
        (2 * ((m + 2 : ℕ) : ℝ) + 1) *
          (channelOptWeight (m + 2) (planckConductanceWeight ξ) (B (m + 2) Polarization.TM) +
           channelOptWeight (m + 2) (planckConductanceWeight ξ) (B (m + 2) Polarization.TE)) ≤
        (4 * Real.pi * 128 * 16 * ξ ^ 6) *
          ((2 * ((m + 2 : ℕ) : ℝ) + 1) * (((m + 4 : ℕ) : ℝ) ^ 4 * (1 / 4 : ℝ) ^ m)) := by
      intro m
      have hch : ∀ p : Polarization,
          channelOptWeight (m + 2) (planckConductanceWeight ξ) (B (m + 2) p) ≤
            2 * Real.pi * (128 * ((m + 4 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ (m + 2) * ξ ^ (2 * (m + 2) + 2)) := by
        intro p
        have hBp := (budget_pos hB (m + 2) (by omega) p).le
        have hle := (channelOptWeight_global_le hBp (by positivity) hw_meas.aemeasurable hw_nn
          (fun x hx => conductance_higher_mode_ratio hξ (m + 2) (by omega) hx)).2.2
        have hBpi : B (m + 2) p ≤ Real.pi := by
          calc B (m + 2) p ≤ Real.pi / ((m + 2 : ℕ) : ℝ) := budget_le_pi_div hB (m + 2) (by omega) p
            _ ≤ Real.pi / 1 := div_le_div_of_nonneg_left Real.pi_pos.le one_pos (by exact_mod_cast (by omega : 1 ≤ m + 2))
            _ = Real.pi := div_one _
        calc channelOptWeight (m + 2) (planckConductanceWeight ξ) (B (m + 2) p)
            ≤ 2 * (128 * ((m + 2 + 2 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ (m + 2) * ξ ^ (2 * (m + 2) + 2)) * B (m + 2) p := hle
          _ ≤ 2 * (128 * ((m + 4 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ (m + 2) * ξ ^ (2 * (m + 2) + 2)) * Real.pi :=
              mul_le_mul_of_nonneg_left hBpi (by positivity)
          _ = 2 * Real.pi * (128 * ((m + 4 : ℕ) : ℝ) ^ 4 * (4 : ℝ) ^ (m + 2) * ξ ^ (2 * (m + 2) + 2)) := by ring
      have hpow : (4 : ℝ) ^ (m + 2) * ξ ^ (2 * (m + 2) + 2) ≤ 16 * ξ ^ 6 * (1 / 4 : ℝ) ^ m := by
        have h1 : (4 : ℝ) ^ (m + 2) = 16 * (4 : ℝ) ^ m := by rw [pow_add]; norm_num; ring
        have h2 : ξ ^ (2 * (m + 2) + 2) = ξ ^ 6 * (ξ ^ 2) ^ m := by
          rw [show 2 * (m + 2) + 2 = 6 + 2 * m by omega, pow_add, pow_mul]
        rw [h1, h2]
        have h4ξ : 4 * ξ ^ 2 ≤ 1 / 4 := by nlinarith
        calc 16 * (4 : ℝ) ^ m * (ξ ^ 6 * (ξ ^ 2) ^ m)
            = 16 * ξ ^ 6 * (4 * ξ ^ 2) ^ m := by rw [mul_pow]; ring
          _ ≤ 16 * ξ ^ 6 * (1 / 4 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4ξ m) (by positivity)
      have h1 := hch Polarization.TM
      have h2 := hch Polarization.TE
      have hadd : channelOptWeight (m + 2) (planckConductanceWeight ξ) (B (m + 2) Polarization.TM) +
          channelOptWeight (m + 2) (planckConductanceWeight ξ) (B (m + 2) Polarization.TE) ≤
          4 * Real.pi * 128 * ((m + 4 : ℕ) : ℝ) ^ 4 * (16 * ξ ^ 6 * (1 / 4 : ℝ) ^ m) := by
        calc _ ≤ 4 * Real.pi * 128 * ((m + 4 : ℕ) : ℝ) ^ 4 * ((4 : ℝ) ^ (m + 2) * ξ ^ (2 * (m + 2) + 2)) := by
              linarith
          _ ≤ 4 * Real.pi * 128 * ((m + 4 : ℕ) : ℝ) ^ 4 * (16 * ξ ^ 6 * (1 / 4 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hadd (show 0 ≤ 2 * ((m + 2 : ℕ) : ℝ) + 1 by positivity)
      linarith
    have hsplit := hsum_opt.tsum_eq_zero_add
    have htail_le : (∑' m : ℕ, (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) *
        (channelOptWeight (m + 1 + 1) (planckConductanceWeight ξ) (B (m + 1 + 1) Polarization.TM) +
         channelOptWeight (m + 1 + 1) (planckConductanceWeight ξ) (B (m + 1 + 1) Polarization.TE))) ≤
        (4 * Real.pi * 128 * 16 * S_num) * ξ ^ 6 := by
      have h1 := Summable.tsum_le_tsum hhi_term ((summable_nat_add_iff 1).mpr hsum_opt)
        (hsum_num.mul_left (4 * Real.pi * 128 * 16 * ξ ^ 6))
      rw [tsum_mul_left] at h1
      simpa only [S_num] using le_trans h1 (le_of_eq (by ring))
    have h0_le : (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
        (channelOptWeight 1 (planckConductanceWeight ξ) (B 1 Polarization.TM) +
         channelOptWeight 1 (planckConductanceWeight ξ) (B 1 Polarization.TE)) ≤
        6 * M6Const * (B 1 Polarization.TM + B 1 Polarization.TE) * ξ ^ 4 := by
      have h1 := hdip Polarization.TM
      have h2 := hdip Polarization.TE
      norm_num at *
      linarith
    unfold PsiG
    rw [hsplit]
    have htot : (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
          (channelOptWeight (0 + 1) (planckConductanceWeight ξ) (B (0 + 1) Polarization.TM) +
           channelOptWeight (0 + 1) (planckConductanceWeight ξ) (B (0 + 1) Polarization.TE)) +
        ∑' m : ℕ, (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) *
          (channelOptWeight (m + 1 + 1) (planckConductanceWeight ξ) (B (m + 1 + 1) Polarization.TM) +
           channelOptWeight (m + 1 + 1) (planckConductanceWeight ξ) (B (m + 1 + 1) Polarization.TE)) ≤
        6 * M6Const * (B 1 Polarization.TM + B 1 Polarization.TE) * ξ ^ 4 +
          (4 * Real.pi * 128 * 16 * S_num) * ξ ^ 6 := add_le_add h0_le htail_le
    calc (15 / (8 * Real.pi ^ 4 * ξ ^ 3)) * _ / ξ
        = (15 / (8 * Real.pi ^ 4 * ξ ^ 4)) * _ := by field_simp [hξ.ne', Real.pi_pos.ne']
      _ ≤ (15 / (8 * Real.pi ^ 4 * ξ ^ 4)) *
            (6 * M6Const * (B 1 Polarization.TM + B 1 Polarization.TE) * ξ ^ 4 +
              (4 * Real.pi * 128 * 16 * S_num) * ξ ^ 6) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = L_val + C_hi * ξ ^ 2 := by
          simp only [L_val, C_hi]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi, hξ.ne']
          ring
  -- Combine upper and lower bounds in Metric.tendsto_nhdsWithin_nhds!
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL_pos : 0 < L_val := by simp only [L_val]; positivity
  -- Pick η ∈ (0, 1/2) such that (1 - (2 - η)*(1 - η)^2 / 2) * L_val < ε
  set η : ℝ := min (1 / 4) (ε / (8 * L_val))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_lb : L_val - ε < ((2 - η) * (1 - η) ^ 2 / 2) * L_val := by
    have hη_le : η ≤ ε / (8 * L_val) := min_le_right _ _
    have h8 : η * (8 * L_val) ≤ ε := (le_div_iff₀ (by positivity)).mp hη_le
    have hpoly : 1 - (2 - η) * (1 - η) ^ 2 / 2 ≤ 4 * η := by
      nlinarith [sq_nonneg η, mul_nonneg hη0.le (sq_nonneg η)]
    nlinarith
  obtain ⟨ξ_tm, hξ_tm, hspike_tm⟩ := dipole_conductance_spike hB1_TM hη0 hη1
  obtain ⟨ξ_te, hξ_te, hspike_te⟩ := dipole_conductance_spike hB1_TE hη0 hη1
  set ξ_hi : ℝ := Real.sqrt (ε / (2 * (C_hi + 1)))
  have hξ_hi : 0 < ξ_hi := Real.sqrt_pos.mpr (by
    have hSnn : 0 ≤ S_num := tsum_nonneg fun _ => by positivity
    have hCnn : 0 ≤ C_hi := by simp only [C_hi]; positivity
    positivity)
  set ξ_cap : ℝ := min (min (1 / 4) ξ_hi) (min ξ_tm ξ_te)
  have hξ_cap : 0 < ξ_cap := lt_min (lt_min (by norm_num) hξ_hi) (lt_min hξ_tm hξ_te)
  filter_upwards [Ioo_mem_nhdsGT hξ_cap] with ξ ⟨hξ0, hξlt⟩
  have hξ14 : ξ ≤ 1 / 4 := (lt_of_lt_of_le hξlt (le_trans (min_le_left _ _) (min_le_left _ _))).le
  have hξ_lt_hi : ξ < ξ_hi := lt_of_lt_of_le hξlt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hξ_lt_tm : ξ < ξ_tm := lt_of_lt_of_le hξlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hξ_lt_te : ξ < ξ_te := lt_of_lt_of_le hξlt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hup := hupper ξ hξ0 hξ14
  have hup_lt : PsiG B ξ / ξ < L_val + ε := by
    have hSnn : 0 ≤ S_num := tsum_nonneg fun _ => by positivity
    have hCnn : 0 ≤ C_hi := by simp only [C_hi]; positivity
    have hsq : ξ ^ 2 ≤ ε / (2 * (C_hi + 1)) := by
      calc ξ ^ 2 ≤ ξ_hi ^ 2 := sq_le_sq' (by linarith) hξ_lt_hi.le
        _ = ε / (2 * (C_hi + 1)) := Real.sq_sqrt (by positivity)
    have hCxi : C_hi * ξ ^ 2 ≤ ε / 2 := by
      calc C_hi * ξ ^ 2 ≤ (C_hi + 1) * (ε / (2 * (C_hi + 1))) :=
            mul_le_mul (by linarith) hsq (sq_nonneg ξ) (by positivity)
        _ = ε / 2 := by field_simp [show C_hi + 1 ≠ 0 by positivity]
    linarith
  -- Lower bound from dipole spikes on TM and TE
  obtain ⟨e_tm, hfeas_tm, _, _, hint_tm, hge_tm⟩ := hspike_tm ξ hξ0 hξ_lt_tm
  obtain ⟨e_te, hfeas_te, _, _, hint_te, hge_te⟩ := hspike_te ξ hξ0 hξ_lt_te
  have hw_meas : Measurable (planckConductanceWeight ξ) := measurable_planckConductanceWeight ξ
  have hw_nn : ∀ x, 0 < x → 0 ≤ planckConductanceWeight ξ x :=
    fun x hx => (planckConductanceWeight_pos hξ0 hx).le
  have hsum_opt := (summable_sqrt_and_channelOptWeight_of_exp_decay (by positivity) (by positivity) hB
    (fun _ => hw_meas.aemeasurable) (fun _ => hw_nn)
    (fun _ x hx => planckConductanceWeight_exp_bound hξ0 x hx)).1
  have hopt_tm : (2 - η) * (1 - η) ^ 2 * B 1 Polarization.TM * M6Const * ξ ^ 4 ≤
      channelOptWeight 1 (planckConductanceWeight ξ) (B 1 Polarization.TM) :=
    le_trans hge_tm ((channelOptWeight_exp_decay (by positivity) (by positivity) hw_meas.aemeasurable
      hw_nn (fun x hx => planckConductanceWeight_exp_bound hξ0 x hx) 1 le_rfl hB1_TM.le).1 e_tm hfeas_tm).2
  have hopt_te : (2 - η) * (1 - η) ^ 2 * B 1 Polarization.TE * M6Const * ξ ^ 4 ≤
      channelOptWeight 1 (planckConductanceWeight ξ) (B 1 Polarization.TE) :=
    le_trans hge_te ((channelOptWeight_exp_decay (by positivity) (by positivity) hw_meas.aemeasurable
      hw_nn (fun x hx => planckConductanceWeight_exp_bound hξ0 x hx) 1 le_rfl hB1_TE.le).1 e_te hfeas_te).2
  have hterm0_le : (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
        (channelOptWeight 1 (planckConductanceWeight ξ) (B 1 Polarization.TM) +
         channelOptWeight 1 (planckConductanceWeight ξ) (B 1 Polarization.TE)) ≤
      ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        (channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TM) +
         channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TE)) := by
    rw [hsum_opt.tsum_eq_zero_add]
    have htail_nn : 0 ≤ ∑' m : ℕ, (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) *
        (channelOptWeight (m + 1 + 1) (planckConductanceWeight ξ) (B (m + 1 + 1) Polarization.TM) +
         channelOptWeight (m + 1 + 1) (planckConductanceWeight ξ) (B (m + 1 + 1) Polarization.TE)) :=
      tsum_nonneg fun m => by
        have h1 := (channelOptWeight_exp_decay (by positivity) (by positivity) hw_meas.aemeasurable
          hw_nn (fun x hx => planckConductanceWeight_exp_bound hξ0 x hx) (m + 2) (by omega)
          (budget_pos hB (m + 2) (by omega) Polarization.TM).le).2.1
        have h2 := (channelOptWeight_exp_decay (by positivity) (by positivity) hw_meas.aemeasurable
          hw_nn (fun x hx => planckConductanceWeight_exp_bound hξ0 x hx) (m + 2) (by omega)
          (budget_pos hB (m + 2) (by omega) Polarization.TE).le).2.1
        positivity
    linarith
  have hlo : ((2 - η) * (1 - η) ^ 2 / 2) * L_val ≤ PsiG B ξ / ξ := by
    unfold PsiG
    have h0_ge : 3 * ((2 - η) * (1 - η) ^ 2 * (B 1 Polarization.TM + B 1 Polarization.TE) * M6Const * ξ ^ 4) ≤
        (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
          (channelOptWeight 1 (planckConductanceWeight ξ) (B 1 Polarization.TM) +
           channelOptWeight 1 (planckConductanceWeight ξ) (B 1 Polarization.TE)) := by
      norm_num; linarith
    calc ((2 - η) * (1 - η) ^ 2 / 2) * L_val
        = (15 / (8 * Real.pi ^ 4 * ξ ^ 4)) *
            (3 * ((2 - η) * (1 - η) ^ 2 * (B 1 Polarization.TM + B 1 Polarization.TE) * M6Const * ξ ^ 4)) := by
          simp only [L_val]; field_simp [Real.pi_pos.ne', hξ0.ne']; ring
      _ ≤ (15 / (8 * Real.pi ^ 4 * ξ ^ 4)) *
            (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
              (channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TM) +
               channelOptWeight (n + 1) (planckConductanceWeight ξ) (B (n + 1) Polarization.TE))) :=
          mul_le_mul_of_nonneg_left (le_trans h0_ge hterm0_le) (by positivity)
      _ = (15 / (8 * Real.pi ^ 4 * ξ ^ 3)) * _ / ξ := by field_simp [Real.pi_pos.ne', hξ0.ne']
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Exact small-`ξ` unified Purcell conductance slope:
`PsiGUnifDual budgetNonMag ξ (4 * π) / ξ → 15 * M6Const / (2 * π^3)` as `ξ → 0⁺`. -/
private lemma PsiGUnifDual_small_xi_slope :
    Tendsto (fun ξ : ℝ => PsiGUnifDual budgetNonMag ξ (4 * Real.pi) / ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (15 * M6Const / (2 * Real.pi ^ 3))) := by
  set L_val : ℝ := 15 * M6Const / (2 * Real.pi ^ 3)
  have hM6_pos : 0 < M6Const := M6Const_pos
  have hL_pos : 0 < L_val := by simp only [L_val]; positivity
  -- Global upper bound for ALL ξ > 0: evaluate unifDualObj at muP = 2 * ξ^4 * M6Const
  have hupper : ∀ ξ : ℝ, 0 < ξ → PsiGUnifDual budgetNonMag ξ (4 * Real.pi) / ξ ≤ L_val := by
    intro ξ hξ
    set muP : ℝ := 2 * ξ ^ 4 * M6Const
    have hmuP : 0 ≤ muP := by positivity
    have hpen_zero : ∀ (n : ℕ) (p : Polarization),
        channelOptPenalizedWeight (n + 1) (planckConductanceWeight ξ) muP (budgetNonMag (n + 1) p) = 0 := by
      intro n p
      have hBp := (budget_pos (Or.inr rfl) (n + 1) (Nat.succ_pos n) p).le
      have hle0 : ∀ f : ℝ → ℝ, IsFeasibleSpectrum (n + 1) (budgetNonMag (n + 1) p) f →
          IntegrableOn (fun x => planckConductanceWeight ξ x * f x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x))) (Ioi (0 : ℝ)) →
          (∫ x in Ioi (0 : ℝ), (planckConductanceWeight ξ x * f x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x)))) ≤ 0 := by
        intro f hf hf_int
        have hzero_int : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi (0 : ℝ)) := integrableOn_zero
        calc (∫ x in Ioi (0 : ℝ), (planckConductanceWeight ξ x * f x -
                muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x))))
            ≤ ∫ _x in Ioi (0 : ℝ), (0 : ℝ) := by
              refine setIntegral_mono_ae_restrict hf_int hzero_int ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi, hf.2.1] with x hx ⟨hf0, hf1⟩
              have hx0 : 0 < x := hx
              have hM6 := pow_six_mul_exp_div_sq_le_M6 (div_pos hx0 hξ)
              have hwx : planckConductanceWeight ξ x ≤ ξ ^ 4 * M6Const * x ^ (-(4 : ℤ)) := by
                unfold planckConductanceWeight
                rw [zpow_neg, zpow_ofNat]
                have heq : (x / ξ) ^ 2 * Real.exp (x / ξ) / (Real.exp (x / ξ) - 1) ^ 2 =
                    ξ ^ 4 * ((x / ξ) ^ 6 * Real.exp (x / ξ) / (Real.exp (x / ξ) - 1) ^ 2) * (x ^ 4)⁻¹ := by
                  field_simp [hξ.ne', hx0.ne']
                rw [heq]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM6 (by positivity)) (by positivity)
              have hf2 := le_two_mul_one_sub_sqrt_one_sub hf0 hf1
              have hprod : planckConductanceWeight ξ x * f x ≤
                  muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x)) := by
                calc planckConductanceWeight ξ x * f x
                    ≤ (ξ ^ 4 * M6Const * x ^ (-(4 : ℤ))) * (2 * (1 - Real.sqrt (1 - f x))) :=
                      mul_le_mul hwx hf2 hf0 (by positivity)
                  _ = muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x)) := by simp only [muP]; ring
              linarith
          _ = 0 := integral_zero _ _
      have hbdd : BddAbove {val : ℝ | ∃ f : ℝ → ℝ, IsFeasibleSpectrum (n + 1) (budgetNonMag (n + 1) p) f ∧
          IntegrableOn (fun x => planckConductanceWeight ξ x * f x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x))) (Ioi (0 : ℝ)) ∧
          val = ∫ x in Ioi (0 : ℝ), (planckConductanceWeight ξ x * f x -
            muP * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x)))} :=
        ⟨0, by rintro _ ⟨f, hf, hf_int, rfl⟩; exact hle0 f hf hf_int⟩
      refine le_antisymm ?_ (channelOptPenalizedWeight_nonneg (n + 1) (planckConductanceWeight ξ) muP hBp hbdd)
      unfold channelOptPenalizedWeight
      refine csSup_le ⟨0, fun _ => 0, zero_isFeasibleSpectrum (n + 1) hBp,
        by simp [mul_zero, sub_zero, Real.sqrt_one, sub_self], by simp⟩ ?_
      rintro _ ⟨f, hf, hf_int, rfl⟩
      exact hle0 f hf hf_int
    -- Also show the dual objective set is bounded below by 0 (since every channelOptPenalizedWeight ≥ 0)
    have hbdd_below : BddBelow {val : ℝ | ∃ mu : ℝ, 0 ≤ mu ∧
        val = unifDualObj (planckConductanceWeight ξ) budgetNonMag (4 * Real.pi) mu} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨mu, hmu, rfl⟩
      unfold unifDualObj
      have hnn_term : ∀ n : ℕ, 0 ≤ (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (channelOptPenalizedWeight (n + 1) (planckConductanceWeight ξ) mu (budgetNonMag (n + 1) Polarization.TM) +
           channelOptPenalizedWeight (n + 1) (planckConductanceWeight ξ) mu (budgetNonMag (n + 1) Polarization.TE)) := by
        intro n
        have hpen_nn : ∀ p : Polarization,
            0 ≤ channelOptPenalizedWeight (n + 1) (planckConductanceWeight ξ) mu (budgetNonMag (n + 1) p) := by
          intro p
          have hBp := (budget_pos (Or.inr rfl) (n + 1) (Nat.succ_pos n) p).le
          refine channelOptPenalizedWeight_nonneg (n + 1) (planckConductanceWeight ξ) mu hBp ?_
          refine ⟨channelOptWeight (n + 1) (planckConductanceWeight ξ) (budgetNonMag (n + 1) p), ?_⟩
          rintro _ ⟨f, hf, hf_int, rfl⟩
          have hfw := (channelOptWeight_exp_decay (by positivity) (by positivity)
            (measurable_planckConductanceWeight ξ).aemeasurable
            (fun x hx => (planckConductanceWeight_pos hξ hx).le)
            (fun x hx => planckConductanceWeight_exp_bound hξ x hx) (n + 1) (Nat.succ_pos n) hBp).1 f hf
          refine le_trans ?_ hfw.2
          refine setIntegral_mono_ae_restrict hf_int hfw.1 ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi, hf.2.1] with x hx ⟨hf0, _⟩
          have hsq : Real.sqrt (1 - f x) ≤ 1 := by
            calc Real.sqrt (1 - f x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
              _ = 1 := Real.sqrt_one
          have hnn : 0 ≤ mu * x ^ (-(4 : ℤ)) * (1 - Real.sqrt (1 - f x)) :=
            mul_nonneg (mul_nonneg hmu (zpow_nonneg hx.le _)) (by linarith)
          linarith
        have h1 := hpen_nn Polarization.TM
        have h2 := hpen_nn Polarization.TE
        positivity
      exact add_nonneg (by positivity) (tsum_nonneg hnn_term)
    have hraw_le : unifDualRaw (planckConductanceWeight ξ) budgetNonMag (4 * Real.pi) ≤
        muP * (4 * Real.pi) / 2 := by
      have hobj : unifDualObj (planckConductanceWeight ξ) budgetNonMag (4 * Real.pi) muP =
          muP * (4 * Real.pi) / 2 := by
        unfold unifDualObj
        simp_rw [hpen_zero, add_zero, mul_zero, tsum_zero, add_zero]
      rw [← hobj]
      unfold unifDualRaw
      exact csInf_le hbdd_below ⟨muP, hmuP, rfl⟩
    unfold PsiGUnifDual
    calc (15 / (8 * Real.pi ^ 4 * ξ ^ 3)) *
            unifDualRaw (planckConductanceWeight ξ) budgetNonMag (4 * Real.pi) / ξ
        = (15 / (8 * Real.pi ^ 4 * ξ ^ 4)) *
            unifDualRaw (planckConductanceWeight ξ) budgetNonMag (4 * Real.pi) := by
          field_simp [Real.pi_pos.ne', hξ.ne']
      _ ≤ (15 / (8 * Real.pi ^ 4 * ξ ^ 4)) * (muP * (4 * Real.pi) / 2) :=
          mul_le_mul_of_nonneg_left hraw_le (by positivity)
      _ = L_val := by
          simp only [muP, L_val]
          field_simp [Real.pi_pos.ne', hξ.ne']
          ring
  -- Lower bound via weak duality + dipole spikes on the 3 TM dipole channels (each budget 2π/3 < π)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min (1 / 4) (ε / (8 * L_val))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_lb : L_val - ε < ((2 - η) * (1 - η) ^ 2 / 2) * L_val := by
    have hη_le : η ≤ ε / (8 * L_val) := min_le_right _ _
    have h8 : η * (8 * L_val) ≤ ε := (le_div_iff₀ (by positivity)).mp hη_le
    have hpoly : 1 - (2 - η) * (1 - η) ^ 2 / 2 ≤ 4 * η := by
      nlinarith [sq_nonneg η, mul_nonneg hη0.le (sq_nonneg η)]
    nlinarith
  obtain ⟨ξ0, hξ0, hspike⟩ := dipole_conductance_spike (B := 2 * Real.pi / 3) (by positivity) hη0 hη1
  filter_upwards [Ioo_mem_nhdsGT hξ0] with ξ ⟨hξ, hξlt⟩
  obtain ⟨e0, hfeas0, hpur0_int, hpur0_le, hint0, hge0⟩ := hspike ξ hξ hξlt
  -- Construct 3-channel profile supported on (ℓ=1, m ∈ {-1,0,1}, TM)
  let cNeg : MultipoleChannel := ⟨1, le_rfl, -1, by decide, Polarization.TM⟩
  let cZero : MultipoleChannel := ⟨1, le_rfl, 0, by decide, Polarization.TM⟩
  let cPos : MultipoleChannel := ⟨1, le_rfl, 1, by decide, Polarization.TM⟩
  let S3 : Finset MultipoleChannel := {cNeg, cZero, cPos}
  have hS3_card : S3.card = 3 := by decide
  let e : MultipoleChannel → ℝ → ℝ := fun γ => if γ ∈ S3 then e0 else fun _ => 0
  have he_feas : ∀ γ : MultipoleChannel, IsFeasibleSpectrum γ.ell (budgetNonMag γ.ell γ.pol) (e γ) := by
    intro γ
    simp only [e]
    split_ifs with hγ
    · have hγ_eq : γ = cNeg ∨ γ = cZero ∨ γ = cPos := by
        simpa [S3] using hγ
      rcases hγ_eq with rfl | rfl | rfl <;>
        exact ⟨hfeas0.1, hfeas0.2.1, hfeas0.2.2.1, le_trans hfeas0.2.2.2
          (by dsimp only [cNeg, cZero, cPos, budgetNonMag]; norm_num; linarith [Real.pi_pos])⟩
    · exact zero_isFeasibleSpectrum γ.ell (budget_pos (Or.inr rfl) γ.ell γ.ell_pos γ.pol).le
  have hPurcell : HasPurcellBudget ((4 * Real.pi) / 2) e := by
    refine ⟨fun γ => ⟨(he_feas γ).1, (he_feas γ).2.1⟩, fun γ => ?_, ?_, ?_⟩
    · simp only [e]
      split_ifs
      · exact hpur0_int
      · simp
    · refine summable_of_ne_finset_zero (s := S3) fun γ hγ => ?_
      simp [e, hγ]
    · rw [tsum_eq_sum (s := S3) (fun γ hγ => by simp [e, hγ])]
      have hterm : ∀ γ ∈ S3, (∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e γ x)) / x ^ 4) ≤ 2 * Real.pi / 3 := by
        intro γ hγ; simp only [e, hγ, ↓reduceIte]; exact hpur0_le
      calc (∑ γ ∈ S3, ∫ x in Ioi (0 : ℝ), (1 - Real.sqrt (1 - e γ x)) / x ^ 4)
          ≤ ∑ _γ ∈ S3, (2 * Real.pi / 3) := Finset.sum_le_sum hterm
        _ = (S3.card : ℝ) * (2 * Real.pi / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (4 * Real.pi) / 2 := by rw [hS3_card]; norm_num; ring
  have hweak := tsum_integral_le_unifDualRaw (by positivity) (by positivity) (Or.inr rfl)
    (measurable_planckConductanceWeight ξ)
    (fun x hx => (planckConductanceWeight_pos hξ hx).le)
    (fun x hx => planckConductanceWeight_exp_bound hξ x hx) e he_feas hPurcell
  have hprimal_ge : 3 * ((2 - η) * (1 - η) ^ 2 * (2 * Real.pi / 3) * M6Const * ξ ^ 4) ≤
      ∑' γ : MultipoleChannel, ∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * e γ x := by
    rw [tsum_eq_sum (s := S3) (fun γ hγ => by simp [e, hγ])]
    have hterm : ∀ γ ∈ S3, (2 - η) * (1 - η) ^ 2 * (2 * Real.pi / 3) * M6Const * ξ ^ 4 ≤
        ∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * e γ x := by
      intro γ hγ; simp only [e, hγ, ↓reduceIte]; exact hge0
    calc 3 * ((2 - η) * (1 - η) ^ 2 * (2 * Real.pi / 3) * M6Const * ξ ^ 4)
        = ∑ _γ ∈ S3, ((2 - η) * (1 - η) ^ 2 * (2 * Real.pi / 3) * M6Const * ξ ^ 4) := by
          rw [Finset.sum_const, hS3_card, nsmul_eq_mul]; norm_num
      _ ≤ ∑ γ ∈ S3, ∫ x in Ioi (0 : ℝ), planckConductanceWeight ξ x * e γ x := Finset.sum_le_sum hterm
  have hlo : ((2 - η) * (1 - η) ^ 2 / 2) * L_val ≤
      PsiGUnifDual budgetNonMag ξ (4 * Real.pi) / ξ := by
    unfold PsiGUnifDual
    calc ((2 - η) * (1 - η) ^ 2 / 2) * L_val
        = (15 / (8 * Real.pi ^ 4 * ξ ^ 4)) *
            (3 * ((2 - η) * (1 - η) ^ 2 * (2 * Real.pi / 3) * M6Const * ξ ^ 4)) := by
          simp only [L_val]; field_simp [Real.pi_pos.ne', hξ.ne']; ring
      _ ≤ (15 / (8 * Real.pi ^ 4 * ξ ^ 4)) *
            unifDualRaw (planckConductanceWeight ξ) budgetNonMag (4 * Real.pi) :=
          mul_le_mul_of_nonneg_left (le_trans hprimal_ge hweak) (by positivity)
      _ = (15 / (8 * Real.pi ^ 4 * ξ ^ 3)) *
            unifDualRaw (planckConductanceWeight ξ) budgetNonMag (4 * Real.pi) / ξ := by
          field_simp [Real.pi_pos.ne', hξ.ne']
  have hup := hupper ξ hξ
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Section 5: Part (ii-a) Two-Body Far-Field Finiteness and Cauchy--Schwarz / Minkowski Bound -/

/-- Elementary Cauchy--Schwarz inequality for nonnegative `L²` functions on `Ioi 0`. -/
private lemma cauchy_schwarz_Ioi {f g : ℝ → ℝ}
    (hf_m : AEMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hg_m : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hf_nn : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f ω)
    (hg_nn : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g ω)
    (hf2 : IntegrableOn (fun ω => f ω ^ 2) (Ioi (0 : ℝ)))
    (hg2 : IntegrableOn (fun ω => g ω ^ 2) (Ioi (0 : ℝ))) :
    IntegrableOn (fun ω => f ω * g ω) (Ioi (0 : ℝ)) ∧
    (∫ ω in Ioi (0 : ℝ), f ω * g ω) ≤
      Real.sqrt (∫ ω in Ioi (0 : ℝ), f ω ^ 2) * Real.sqrt (∫ ω in Ioi (0 : ℝ), g ω ^ 2) := by
  have hfg_int : IntegrableOn (fun ω => f ω * g ω) (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun ω => (1 / 2 : ℝ) * (f ω ^ 2 + g ω ^ 2)) (Ioi (0 : ℝ)) :=
      (hf2.add hg2).const_mul (1 / 2 : ℝ)
    refine hdom.mono' (hf_m.mul hg_m).aestronglyMeasurable ?_
    filter_upwards [hf_nn, hg_nn] with ω hf0 hg0
    rw [Real.norm_of_nonneg (mul_nonneg hf0 hg0)]
    nlinarith [sq_nonneg (f ω - g ω)]
  refine ⟨hfg_int, ?_⟩
  set A : ℝ := ∫ ω in Ioi (0 : ℝ), f ω ^ 2
  set B : ℝ := ∫ ω in Ioi (0 : ℝ), g ω ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ => sq_nonneg _)
  have hB : 0 ≤ B := setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 < t → 2 * (∫ ω in Ioi (0 : ℝ), f ω * g ω) ≤ t * A + t⁻¹ * B := by
    intro t ht
    have hdom : IntegrableOn (fun ω => t * f ω ^ 2 + t⁻¹ * g ω ^ 2) (Ioi (0 : ℝ)) :=
      (hf2.const_mul t).add (hg2.const_mul t⁻¹)
    have hle := setIntegral_mono_ae_restrict (hfg_int.const_mul 2) hdom
      (Eventually.of_forall fun ω => by
        have hsq : 0 ≤ (Real.sqrt t * f ω - (Real.sqrt t)⁻¹ * g ω) ^ 2 := sq_nonneg _
        have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
        have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have hexp : (Real.sqrt t * f ω - (Real.sqrt t)⁻¹ * g ω) ^ 2 =
            t * f ω ^ 2 - 2 * (f ω * g ω) + t⁻¹ * g ω ^ 2 := by
          have h1 : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hst_ne
          have h2 : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hst]
          calc (Real.sqrt t * f ω - (Real.sqrt t)⁻¹ * g ω) ^ 2
              = (Real.sqrt t) ^ 2 * f ω ^ 2 - 2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (f ω * g ω) +
                  ((Real.sqrt t)⁻¹) ^ 2 * g ω ^ 2 := by ring
            _ = t * f ω ^ 2 - 2 * (f ω * g ω) + t⁻¹ * g ω ^ 2 := by rw [hst, h1, h2]; ring
        linarith)
    rw [integral_const_mul, integral_add (hf2.const_mul t) (hg2.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at hle
    exact hle
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hgt
    push Not at hgt
    set t : ℝ := (B + 1) / (∫ ω in Ioi (0 : ℝ), f ω * g ω)
    have ht : 0 < t := div_pos (by linarith) hgt
    have hq := hquad t ht
    rw [hA0, mul_zero, zero_add] at hq
    have ht_inv : t⁻¹ * B ≤ ∫ ω in Ioi (0 : ℝ), f ω * g ω := by
      simp only [t, inv_div]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hgt
      push Not at hgt
      set t : ℝ := (∫ ω in Ioi (0 : ℝ), f ω * g ω) / (A + 1)
      have ht : 0 < t := div_pos hgt (by linarith)
      have hq := hquad t ht
      rw [hB0, mul_zero, add_zero] at hq
      have ht_A : t * A ≤ ∫ ω in Ioi (0 : ℝ), f ω * g ω := by
        simp only [t]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      set t : ℝ := Real.sqrt B / Real.sqrt A
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
      have hq := hquad t ht
      have heval : t * A + t⁻¹ * B = 2 * (Real.sqrt A * Real.sqrt B) := by
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
        have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
        simp only [t, inv_div]
        field_simp [(Real.sqrt_pos.mpr hApos).ne', (Real.sqrt_pos.mpr hBpos).ne']
        nlinarith [hsqA, hsqB]
      linarith

/-- Elementary Minkowski inequality for nonnegative `L²` functions on `Ioi 0`. -/
private lemma minkowski_Ioi {f g : ℝ → ℝ}
    (hf_m : AEMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hg_m : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hf_nn : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f ω)
    (hg_nn : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g ω)
    (hf2 : IntegrableOn (fun ω => f ω ^ 2) (Ioi (0 : ℝ)))
    (hg2 : IntegrableOn (fun ω => g ω ^ 2) (Ioi (0 : ℝ))) :
    IntegrableOn (fun ω => (f ω + g ω) ^ 2) (Ioi (0 : ℝ)) ∧
    Real.sqrt (∫ ω in Ioi (0 : ℝ), (f ω + g ω) ^ 2) ≤
      Real.sqrt (∫ ω in Ioi (0 : ℝ), f ω ^ 2) + Real.sqrt (∫ ω in Ioi (0 : ℝ), g ω ^ 2) := by
  obtain ⟨hfg_int, hcs⟩ := cauchy_schwarz_Ioi hf_m hg_m hf_nn hg_nn hf2 hg2
  have hsum2 : IntegrableOn (fun ω => (f ω + g ω) ^ 2) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun ω => f ω ^ 2 + 2 * (f ω * g ω) + g ω ^ 2) (Ioi (0 : ℝ)) :=
      (hf2.add (hfg_int.const_mul 2)).add hg2
    exact IntegrableOn.congr_fun h1 (fun ω _ => by ring) measurableSet_Ioi
  refine ⟨hsum2, ?_⟩
  have hexp : (∫ ω in Ioi (0 : ℝ), (f ω + g ω) ^ 2) =
      (∫ ω in Ioi (0 : ℝ), f ω ^ 2) + 2 * (∫ ω in Ioi (0 : ℝ), f ω * g ω) +
        (∫ ω in Ioi (0 : ℝ), g ω ^ 2) := by
    have h12 : IntegrableOn (fun ω => f ω ^ 2 + 2 * (f ω * g ω)) (Ioi (0 : ℝ)) :=
      hf2.add (hfg_int.const_mul 2)
    have hrew : (∫ ω in Ioi (0 : ℝ), (f ω + g ω) ^ 2) =
        ∫ ω in Ioi (0 : ℝ), ((f ω ^ 2 + 2 * (f ω * g ω)) + g ω ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun ω _ => by ring
    rw [hrew, integral_add h12 hg2, integral_add hf2 (hfg_int.const_mul 2), integral_const_mul]
  have hA : 0 ≤ ∫ ω in Ioi (0 : ℝ), f ω ^ 2 :=
    setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ => sq_nonneg _)
  have hB : 0 ≤ ∫ ω in Ioi (0 : ℝ), g ω ^ 2 :=
    setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ => sq_nonneg _)
  have hle : (∫ ω in Ioi (0 : ℝ), (f ω + g ω) ^ 2) ≤
      (Real.sqrt (∫ ω in Ioi (0 : ℝ), f ω ^ 2) + Real.sqrt (∫ ω in Ioi (0 : ℝ), g ω ^ 2)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith
  calc Real.sqrt (∫ ω in Ioi (0 : ℝ), (f ω + g ω) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∫ ω in Ioi (0 : ℝ), f ω ^ 2) +
          Real.sqrt (∫ ω in Ioi (0 : ℝ), g ω ^ 2)) ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (∫ ω in Ioi (0 : ℝ), f ω ^ 2) + Real.sqrt (∫ ω in Ioi (0 : ℝ), g ω ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Finite-sum Minkowski inequality on `Ioi 0`. -/
private lemma minkowski_finset_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf_m : ∀ i ∈ s, AEMeasurable (f i) (volume.restrict (Ioi (0 : ℝ))))
    (hf_nn : ∀ i ∈ s, ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f i ω)
    (hf2 : ∀ i ∈ s, IntegrableOn (fun ω => f i ω ^ 2) (Ioi (0 : ℝ))) :
    IntegrableOn (fun ω => (∑ i ∈ s, f i ω) ^ 2) (Ioi (0 : ℝ)) ∧
    Real.sqrt (∫ ω in Ioi (0 : ℝ), (∑ i ∈ s, f i ω) ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (∫ ω in Ioi (0 : ℝ), f i ω ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hih := ih (fun i hi => hf_m i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf_nn i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf2 i (Finset.mem_insert_of_mem hi))
    have ha_m := hf_m a (Finset.mem_insert_self a s)
    have ha_nn := hf_nn a (Finset.mem_insert_self a s)
    have ha2 := hf2 a (Finset.mem_insert_self a s)
    have hs_m : AEMeasurable (fun ω => ∑ i ∈ s, f i ω) (volume.restrict (Ioi (0 : ℝ))) :=
      Finset.aemeasurable_fun_sum s fun i hi => hf_m i (Finset.mem_insert_of_mem hi)
    have hs_nn : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ ∑ i ∈ s, f i ω := by
      have hall : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), ∀ i ∈ s, 0 ≤ f i ω :=
        (ae_ball_iff s.countable_toSet).mpr fun i hi => hf_nn i (Finset.mem_insert_of_mem hi)
      filter_upwards [hall] with ω hω
      exact Finset.sum_nonneg hω
    obtain ⟨hadd_int, hadd_le⟩ := minkowski_Ioi ha_m hs_m ha_nn hs_nn ha2 hih.1
    have hfun_eq : (fun ω => (∑ i ∈ insert a s, f i ω) ^ 2) = (fun ω => (f a ω + ∑ i ∈ s, f i ω) ^ 2) := by
      ext ω; rw [Finset.sum_insert ha]
    rw [hfun_eq, Finset.sum_insert ha]
    exact ⟨hadd_int, le_trans hadd_le (add_le_add (le_refl _) hih.2)⟩

/-- Basic properties and uniform exponential inverse-square bound on `twoBodyDensity`. -/
private lemma twoBodyDensity_properties {hbar kB c T1 T2 : ℝ}
    (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT2 : 0 ≤ T2) (hT : T2 < T1) :
    Measurable (twoBodyDensity hbar kB c T1 T2) ∧
    (∀ ω : ℝ, 0 < ω → 0 < twoBodyDensity hbar kB c T1 T2 ω) ∧
    (∀ (R : ℝ), 0 < R → ∀ x : ℝ, 0 < x →
      (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) ≤
        (c * R * kB * T1 / Real.pi) * x ^ (-(2 : ℤ)) *
          Real.exp (-(1 / (2 * thermalSize R kB T1 hbar c)) * x)) := by
  have hT1 : 0 < T1 := lt_of_le_of_lt hT2 hT
  have hmod_meas : ∀ t : ℝ, Measurable (fun ω : ℝ => modalEnergy hbar kB t ω) := by
    intro t
    unfold modalEnergy
    by_cases ht : t ≤ 0
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      exact (measurable_const.mul measurable_id).div
        ((Real.measurable_exp.comp ((measurable_const.mul measurable_id).div_const (kB * t))).sub measurable_const)
  refine ⟨(measurable_const.mul ((hmod_meas T1).sub (hmod_meas T2))).div
      ((measurable_id.div_const c).pow_const 2), ?_, ?_⟩
  · intro ω hω
    unfold twoBodyDensity
    have hdiff : 0 < modalEnergy hbar kB T1 ω - modalEnergy hbar kB T2 ω := by
      by_cases hT20 : T2 = 0
      · subst hT20
        simp only [modalEnergy, le_refl, ↓reduceIte, not_le.mpr hT1, sub_zero]
        exact div_pos (mul_pos hhbar hω)
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hhbar hω) (mul_pos hkB hT1))))
      · exact sub_pos.mpr (modalEnergy_lt_of_lt hhbar hkB hω (lt_of_le_of_ne hT2 (Ne.symm hT20)) hT)
    positivity
  · intro R hR x hx
    set ξ1 : ℝ := thermalSize R kB T1 hbar c
    have hξ1 : 0 < ξ1 := by unfold ξ1 thermalSize; positivity
    unfold twoBodyDensity
    have hω : 0 < c * x / R := by positivity
    have hT2_nn : 0 ≤ modalEnergy hbar kB T2 (c * x / R) := by
      unfold modalEnergy
      split_ifs with hle
      · exact le_refl 0
      · have hT2' : 0 < T2 := not_le.mp hle
        exact (div_pos (mul_pos hhbar hω)
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hhbar hω) (mul_pos hkB hT2'))))).le
    have hT1_eq : modalEnergy hbar kB T1 (c * x / R) = (hbar * c / R) * planckWeight ξ1 x := by
      simp only [modalEnergy, not_le.mpr hT1, ↓reduceIte, planckWeight, ξ1, thermalSize]
      have hr : hbar * (c * x / R) / (kB * T1) = x / (R * kB * T1 / (hbar * c)) := by
        field_simp [hR.ne', hhbar.ne', hkB.ne', hc.ne', hT1.ne']
      rw [hr]; field_simp [hR.ne', hc.ne']
    have hpw := planckWeight_le_two_mul_exp hξ1 hx
    have hdiff_le : modalEnergy hbar kB T1 (c * x / R) - modalEnergy hbar kB T2 (c * x / R) ≤
        2 * kB * T1 * Real.exp (-(1 / (2 * ξ1)) * x) := by
      have hcoef : (hbar * c / R) * (2 * ξ1) = 2 * kB * T1 := by
        simp only [ξ1, thermalSize]; field_simp [hR.ne', hhbar.ne', hc.ne']
      have hexp : -x / (2 * ξ1) = -(1 / (2 * ξ1)) * x := by ring
      rw [hexp] at hpw
      calc modalEnergy hbar kB T1 (c * x / R) - modalEnergy hbar kB T2 (c * x / R)
          ≤ modalEnergy hbar kB T1 (c * x / R) := by linarith
        _ = (hbar * c / R) * planckWeight ξ1 x := hT1_eq
        _ ≤ (hbar * c / R) * (2 * ξ1 * Real.exp (-(1 / (2 * ξ1)) * x)) :=
            mul_le_mul_of_nonneg_left hpw (by positivity)
        _ = 2 * kB * T1 * Real.exp (-(1 / (2 * ξ1)) * x) := by rw [← mul_assoc, hcoef]
    have hden_eq : (c * x / R / c) ^ 2 = (x / R) ^ 2 := by
      congr 1; field_simp [hc.ne']
    rw [hden_eq]
    have hmul_le := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le (show 0 ≤ 1 / (2 * Real.pi) by positivity))
        (sq_nonneg (x / R))) (show 0 ≤ c / R by positivity)
    refine le_trans hmul_le (le_of_eq ?_)
    rw [zpow_neg, zpow_ofNat]
    field_simp [hR.ne', hc.ne', Real.pi_pos.ne', hx.ne']

/-- Single-body `L²(dμ)` finiteness and Minkowski bound: for a single body `(R, B, L, e)`,
the high-mode square-root series is summable, `ω ↦ √(twoBodyDensity ω) * ∑'_α e_α(ω R/c)` is
square-integrable on `Ioi 0`, and its `L²` norm is bounded by `twoBodyJHalf R hbar kB c T1 T2 B L`. -/
private lemma twoBody_single_L2
    (R hbar kB c T1 T2 : ℝ) (B : ℕ → Polarization → ℝ) (L : ℝ → ℕ)
    (e : MultipoleChannel → ℝ → ℝ)
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT2 : 0 ≤ T2) (hT : T2 < T1)
    (hB : B = budgetGen ∨ B = budgetNonMag)
    (hL_meas : Measurable L)
    (hL_int : IntegrableOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω *
      ((2 * (L (ω / c) : ℝ) * ((L (ω / c) : ℝ) + 2)) ^ 2)) (Ioi (0 : ℝ)))
    (he : ∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B α.ell α.pol) (e α)) :
    Summable (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (Real.sqrt (channelOptWeight (n + 1)
          (fun x : ℝ => if L (x / R) < n + 1 then
            (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
          (B (n + 1) Polarization.TM)) +
       Real.sqrt (channelOptWeight (n + 1)
          (fun x : ℝ => if L (x / R) < n + 1 then
            (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
          (B (n + 1) Polarization.TE)))) ∧
    IntegrableOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω *
      (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2) (Ioi (0 : ℝ)) ∧
    Real.sqrt (∫ ω in Ioi (0 : ℝ), twoBodyDensity hbar kB c T1 T2 ω *
      (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2) ≤
      twoBodyJHalf R hbar kB c T1 T2 B L := by
  have hT1 : 0 < T1 := lt_of_le_of_lt hT2 hT
  obtain ⟨hρ_meas, hρ_pos, hρ_bound⟩ := twoBodyDensity_properties hhbar hkB hc hT2 hT
  set ρ : ℝ → ℝ := twoBodyDensity hbar kB c T1 T2
  set ξ1 : ℝ := thermalSize R kB T1 hbar c
  have hξ1 : 0 < ξ1 := by unfold ξ1 thermalSize; positivity
  let w : ℕ → ℝ → ℝ := fun n x =>
    if L (x / R) < n + 1 then (c / R) * ρ (c * x / R) else 0
  have hw_meas : ∀ n : ℕ, Measurable (w n) := fun n =>
    Measurable.ite (measurableSet_lt (hL_meas.comp (measurable_id.div_const R)) measurable_const)
      (measurable_const.mul (hρ_meas.comp ((measurable_const.mul measurable_id).div_const R)))
      measurable_const
  have hw_nn : ∀ n x, 0 < x → 0 ≤ w n x := fun n x hx => by
    dsimp only [w]; split_ifs
    · exact mul_nonneg (by positivity) (hρ_pos _ (by positivity)).le
    · exact le_refl 0
  have hw_bound : ∀ n x, 0 < x →
      w n x ≤ (c * R * kB * T1 / Real.pi) * x ^ (-(2 : ℤ)) * Real.exp (-(1 / (2 * ξ1)) * x) := fun n x hx => by
    dsimp only [w]; split_ifs
    · exact hρ_bound R hR x hx
    · positivity
  have hsum_sqrt := (summable_sqrt_and_channelOptWeight_of_exp_decay (by positivity) (by positivity) hB
    (fun n => (hw_meas n).aemeasurable) hw_nn hw_bound).2
  refine ⟨hsum_sqrt, ?_⟩
  -- Define per-channel high-mode L^2 piece h_α(ω) := √(ρ ω) * (if L(ω/c) < α.ell then e α (ω R / c) else 0)
  let h_ch : MultipoleChannel → ℝ → ℝ := fun α ω =>
    Real.sqrt (ρ ω) * (if L (ω / c) < α.ell then e α (ω * R / c) else 0)
  let g_low : ℝ → ℝ := fun ω => Real.sqrt (ρ ω) * (2 * (L (ω / c) : ℝ) * ((L (ω / c) : ℝ) + 2))
  have hg_low_meas : Measurable g_low :=
    hρ_meas.sqrt.mul ((measurable_const.mul (measurable_from_top.comp (hL_meas.comp (measurable_id.div_const c)))).mul
      ((measurable_from_top.comp (hL_meas.comp (measurable_id.div_const c))).add measurable_const))
  have hg_low_sq : IntegrableOn (fun ω => g_low ω ^ 2) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun hL_int (fun ω hω => ?_) measurableSet_Ioi
    simp only [g_low, mul_pow, Real.sq_sqrt (hρ_pos ω hω).le]
  have hch_meas : ∀ α : MultipoleChannel, Measurable (h_ch α) := fun α =>
    hρ_meas.sqrt.mul (Measurable.ite (measurableSet_lt (hL_meas.comp (measurable_id.div_const c)) measurable_const)
      ((he α).1.comp ((measurable_id.mul_const R).div_const c)) measurable_const)
  have hch_nn : ∀ α : MultipoleChannel, ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ h_ch α ω := by
    intro α
    have h := ae_Ioi_comp_mul_left (div_pos hR hc) (he α).2.1
    filter_upwards [h] with ω hω
    dsimp only [h_ch]
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    split_ifs
    · exact (by simpa [show R / c * ω = ω * R / c by ring] using hω.1)
    · exact le_refl 0
  have hch_sq_le : ∀ α : MultipoleChannel,
      IntegrableOn (fun ω => h_ch α ω ^ 2) (Ioi (0 : ℝ)) ∧
      Real.sqrt (∫ ω in Ioi (0 : ℝ), h_ch α ω ^ 2) ≤
        Real.sqrt (channelOptWeight α.ell (w (α.ell - 1)) (B α.ell α.pol)) := by
    intro α
    have hℓ_eq : α.ell - 1 + 1 = α.ell := Nat.sub_add_cancel α.ell_pos
    have hopt := (channelOptWeight_exp_decay (by positivity) (by positivity)
      (hw_meas (α.ell - 1)).aemeasurable (hw_nn (α.ell - 1)) (hw_bound (α.ell - 1))
      α.ell α.ell_pos (budget_pos hB α.ell α.ell_pos α.pol).le).1 (e α) (he α)
    -- Pull back w (α.ell - 1) x * e α x via x = (R/c) * ω
    have hpull_int : IntegrableOn (fun ω : ℝ =>
        (R / c) * (w (α.ell - 1) ((R / c) * ω) * e α ((R / c) * ω))) (Ioi (0 : ℝ)) :=
      ((integrableOn_Ioi_comp_mul_left_iff (fun x => w (α.ell - 1) x * e α x) 0 (div_pos hR hc)).mpr
        (by simpa [mul_zero] using hopt.1)).const_mul (R / c)
    have hpull_eq : (∫ ω in Ioi (0 : ℝ), (R / c) * (w (α.ell - 1) ((R / c) * ω) * e α ((R / c) * ω))) =
        ∫ x in Ioi (0 : ℝ), w (α.ell - 1) x * e α x := by
      rw [integral_const_mul]
      have hsub := integral_comp_mul_left_Ioi (fun x => w (α.ell - 1) x * e α x) 0 (div_pos hR hc)
      rw [mul_zero, smul_eq_mul] at hsub
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ (div_pos hR hc).ne', one_mul]
    have hdom_ae : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))),
        h_ch α ω ^ 2 ≤ (R / c) * (w (α.ell - 1) ((R / c) * ω) * e α ((R / c) * ω)) := by
      have he_ae := ae_Ioi_comp_mul_left (div_pos hR hc) (he α).2.1
      filter_upwards [ae_restrict_mem measurableSet_Ioi, he_ae] with ω hω ⟨he0, he1⟩
      have hrc : R / c * ω = ω * R / c := by ring
      rw [hrc] at he0 he1
      have harg1 : (R / c * ω) / R = ω / c := by field_simp [hR.ne', hc.ne']
      have harg2 : c * (R / c * ω) / R = ω := by field_simp [hR.ne', hc.ne']
      dsimp only [h_ch, w]
      rw [harg1, harg2, hℓ_eq, mul_pow, Real.sq_sqrt (hρ_pos ω hω).le]
      split_ifs
      · have hsq : e α (ω * R / c) ^ 2 ≤ e α (ω * R / c) := by nlinarith
        have hrew : (R / c) * ((c / R) * ρ ω * e α (R / c * ω)) = ρ ω * e α (ω * R / c) := by
          rw [hrc]; field_simp [hR.ne', hc.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hsq (hρ_pos ω hω).le
      · simp
    have hsq_int : IntegrableOn (fun ω => h_ch α ω ^ 2) (Ioi (0 : ℝ)) := by
      refine hpull_int.mono' ((hch_meas α).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hdom_ae] with ω hle
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle
    refine ⟨hsq_int, Real.sqrt_le_sqrt ?_⟩
    calc (∫ ω in Ioi (0 : ℝ), h_ch α ω ^ 2)
        ≤ ∫ ω in Ioi (0 : ℝ), (R / c) * (w (α.ell - 1) ((R / c) * ω) * e α ((R / c) * ω)) :=
          setIntegral_mono_ae_restrict hsq_int hpull_int hdom_ae
      _ = ∫ x in Ioi (0 : ℝ), w (α.ell - 1) x * e α x := hpull_eq
      _ ≤ channelOptWeight α.ell (w (α.ell - 1)) (B α.ell α.pol) := hopt.2
  -- Group high-mode channels by degree n = ℓ - 1 and apply finite Minkowski + Monotone Convergence!
  let G_deg : ℕ → ℝ → ℝ := fun n ω =>
    ∑ m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
      (h_ch ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩ ω +
       h_ch ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩ ω)
  have hG_deg_meas : ∀ n : ℕ, Measurable (G_deg n) := fun n =>
    Finset.measurable_sum _ fun m _ => (hch_meas _).add (hch_meas _)
  have hG_deg_nn : ∀ n : ℕ, ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ G_deg n ω := by
    intro n
    have hall : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))),
        ∀ m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
          0 ≤ h_ch ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩ ω +
              h_ch ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩ ω := by
      refine (ae_ball_iff (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach.countable_toSet).mpr fun m _ => ?_
      filter_upwards [hch_nn _, hch_nn _] with ω h1 h2
      exact add_nonneg h1 h2
    filter_upwards [hall] with ω hω
    exact Finset.sum_nonneg hω
  have hG_deg_sq : ∀ n : ℕ,
      IntegrableOn (fun ω => G_deg n ω ^ 2) (Ioi (0 : ℝ)) ∧
      Real.sqrt (∫ ω in Ioi (0 : ℝ), G_deg n ω ^ 2) ≤
        (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TM)) +
           Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TE))) := by
    intro n
    have hpair : ∀ m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
        IntegrableOn (fun ω =>
          (h_ch ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩ ω +
           h_ch ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩ ω) ^ 2) (Ioi (0 : ℝ)) ∧
        Real.sqrt (∫ ω in Ioi (0 : ℝ),
          (h_ch ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩ ω +
           h_ch ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩ ω) ^ 2) ≤
        Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TM)) +
        Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TE)) := by
      intro m _
      set α1 : MultipoleChannel := ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩
      set α2 : MultipoleChannel := ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩
      obtain ⟨h1_int, h1_le⟩ := hch_sq_le α1
      obtain ⟨h2_int, h2_le⟩ := hch_sq_le α2
      obtain ⟨hsum_int, hsum_le⟩ := minkowski_Ioi (hch_meas α1).aemeasurable (hch_meas α2).aemeasurable
        (hch_nn α1) (hch_nn α2) h1_int h2_int
      refine ⟨hsum_int, le_trans hsum_le (add_le_add ?_ ?_)⟩
      · simpa [α1] using h1_le
      · simpa [α2] using h2_le
    obtain ⟨hfin_int, hfin_le⟩ := minkowski_finset_Ioi (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach
      (fun m ω =>
        h_ch ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩ ω +
        h_ch ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩ ω)
      (fun m _ => ((hch_meas _).add (hch_meas _)).aemeasurable)
      (fun m _ => by filter_upwards [hch_nn _, hch_nn _] with ω h1 h2; exact add_nonneg h1 h2)
      (fun m hm => (hpair m hm).1)
    refine ⟨hfin_int, le_trans hfin_le ?_⟩
    calc _ ≤ ∑ _m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
            (Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TM)) +
             Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TE))) :=
          Finset.sum_le_sum fun m hm => (hpair m hm).2
      _ = ((Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).card : ℝ) *
            (Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TM)) +
             Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TE))) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ = (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TM)) +
             Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TE))) := by
          rw [card_Icc_neg_succ]; push_cast; ring
  -- Now take Monotone Convergence over partial sums S_N(ω) = g_low ω + ∑_{n < N} G_deg n ω
  set J : ℝ := twoBodyJHalf R hbar kB c T1 T2 B L
  have hJ_nn : 0 ≤ J := add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => by positivity)
  have hpart_le : ∀ N : ℕ,
      (∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal ((g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2)) ≤
        ENNReal.ofReal (J ^ 2) := by
    intro N
    obtain ⟨hsum_int, hsum_le⟩ := minkowski_finset_Ioi (Finset.range N) G_deg
      (fun n _ => (hG_deg_meas n).aemeasurable) (fun n _ => hG_deg_nn n) (fun n _ => (hG_deg_sq n).1)
    have hs_meas : AEMeasurable (fun ω => ∑ n ∈ Finset.range N, G_deg n ω) (volume.restrict (Ioi (0 : ℝ))) :=
      Finset.aemeasurable_fun_sum _ fun n _ => (hG_deg_meas n).aemeasurable
    have hs_nn : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ ∑ n ∈ Finset.range N, G_deg n ω := by
      have hall := (ae_ball_iff (Finset.range N).countable_toSet).mpr fun n _ => hG_deg_nn n
      filter_upwards [hall] with ω hω
      exact Finset.sum_nonneg hω
    obtain ⟨htot_int, htot_le⟩ := minkowski_Ioi hg_low_meas.aemeasurable hs_meas
      (Eventually.of_forall fun _ => by dsimp only [g_low]; positivity) hs_nn hg_low_sq hsum_int
    have hle_J : Real.sqrt (∫ ω in Ioi (0 : ℝ), (g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2) ≤ J := by
      have hlow_eq : (∫ ω in Ioi (0 : ℝ), g_low ω ^ 2) =
          ∫ ω in Ioi (0 : ℝ), ρ ω * ((2 * (L (ω / c) : ℝ) * ((L (ω / c) : ℝ) + 2)) ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun ω hω => by
          simp only [g_low, mul_pow, Real.sq_sqrt (hρ_pos ω hω).le]
      have hfin_le_tsum : (∑ n ∈ Finset.range N, Real.sqrt (∫ ω in Ioi (0 : ℝ), G_deg n ω ^ 2)) ≤
          ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TM)) +
             Real.sqrt (channelOptWeight (n + 1) (w n) (B (n + 1) Polarization.TE))) :=
        le_trans (Finset.sum_le_sum fun n _ => (hG_deg_sq n).2)
          (hsum_sqrt.sum_le_tsum (Finset.range N) fun _ _ => by positivity)
      calc Real.sqrt (∫ ω in Ioi (0 : ℝ), (g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2)
          ≤ Real.sqrt (∫ ω in Ioi (0 : ℝ), g_low ω ^ 2) +
              Real.sqrt (∫ ω in Ioi (0 : ℝ), (∑ n ∈ Finset.range N, G_deg n ω) ^ 2) := htot_le
        _ ≤ Real.sqrt (∫ ω in Ioi (0 : ℝ), ρ ω * ((2 * (L (ω / c) : ℝ) * ((L (ω / c) : ℝ) + 2)) ^ 2)) +
              ∑ n ∈ Finset.range N, Real.sqrt (∫ ω in Ioi (0 : ℝ), G_deg n ω ^ 2) := by
            rw [hlow_eq]; exact add_le_add (le_refl _) hsum_le
        _ ≤ J := add_le_add (le_refl _) hfin_le_tsum
    have hsq_le : (∫ ω in Ioi (0 : ℝ), (g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2) ≤ J ^ 2 := by
      have hnn_int : 0 ≤ ∫ ω in Ioi (0 : ℝ), (g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2 :=
        setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ => sq_nonneg _)
      calc (∫ ω in Ioi (0 : ℝ), (g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2)
          = (Real.sqrt (∫ ω in Ioi (0 : ℝ), (g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2)) ^ 2 :=
            (Real.sq_sqrt hnn_int).symm
        _ ≤ J ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (∫ ω in Ioi (0 : ℝ),
            (g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2)]) hle_J
    rw [← ofReal_integral_eq_lintegral_ofReal htot_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsq_le
  -- Pointwise domination on a.e. ω > 0:
  -- ENNReal.ofReal (ρ ω * (∑' α, e α (ω R / c))^2) ≤ ⨆ N, ENNReal.ofReal ((g_low ω + ∑_{n < N} G_deg n ω)^2)
  have hpt_sup : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2) ≤
        ⨆ N : ℕ, ENNReal.ofReal ((g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2) := by
    have hae_e : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))),
        ∀ α : MultipoleChannel, 0 ≤ e α (ω * R / c) ∧ e α (ω * R / c) ≤ 1 := by
      refine ae_all_iff.mpr fun α => ?_
      have h := ae_Ioi_comp_mul_left (div_pos hR hc) (he α).2.1
      filter_upwards [h] with ω hω
      simpa [show R / c * ω = ω * R / c by ring] using hω
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_e] with ω hω hα
    have hρ0 : 0 < ρ ω := hρ_pos ω hω
    by_cases hsum_e : Summable (fun α : MultipoleChannel => e α (ω * R / c))
    · -- Split ENNReal tsum of √(ρ ω) * e α (ω R / c) into α.ell ≤ L(ω/c) and α.ell > L(ω/c)
      have hbound_enn : ENNReal.ofReal (Real.sqrt (ρ ω) * ∑' α : MultipoleChannel, e α (ω * R / c)) ≤
          ⨆ N : ℕ, ENNReal.ofReal (g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) := by
        have hsum_se : Summable (fun α : MultipoleChannel => Real.sqrt (ρ ω) * e α (ω * R / c)) :=
          hsum_e.mul_left _
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun α => mul_nonneg (Real.sqrt_nonneg _) (hα α).1) hsum_se,
          tsum_multipole_ennreal, ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun N => ?_
        refine le_trans ?_ (le_iSup (fun M : ℕ => ENNReal.ofReal (g_low ω + ∑ n ∈ Finset.range M, G_deg n ω)) N)
        have hfin_eq : (∑ n ∈ Finset.range N,
            ∑ m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
              (ENNReal.ofReal (Real.sqrt (ρ ω) * e ⟨n + 1, Nat.succ_pos n, m.1,
                  by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩ (ω * R / c)) +
               ENNReal.ofReal (Real.sqrt (ρ ω) * e ⟨n + 1, Nat.succ_pos n, m.1,
                  by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩ (ω * R / c)))) =
            ENNReal.ofReal (∑ n ∈ Finset.range N,
              ∑ m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
                (Real.sqrt (ρ ω) * e ⟨n + 1, Nat.succ_pos n, m.1,
                    by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩ (ω * R / c) +
                 Real.sqrt (ρ ω) * e ⟨n + 1, Nat.succ_pos n, m.1,
                    by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩ (ω * R / c))) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => Finset.sum_nonneg fun m _ =>
            add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hα _).1) (mul_nonneg (Real.sqrt_nonneg _) (hα _).1))]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun m _ =>
            add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hα _).1) (mul_nonneg (Real.sqrt_nonneg _) (hα _).1))]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (hα _).1)
            (mul_nonneg (Real.sqrt_nonneg _) (hα _).1)]
        rw [hfin_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        -- Split n ∈ range N into n < L(ω/c) (bounded by g_low ω) and n ≥ L(ω/c) (equals G_deg n ω)
        have hterm_le : ∀ n ∈ Finset.range N,
            (∑ m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
              (Real.sqrt (ρ ω) * e ⟨n + 1, Nat.succ_pos n, m.1,
                  by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩ (ω * R / c) +
               Real.sqrt (ρ ω) * e ⟨n + 1, Nat.succ_pos n, m.1,
                  by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩ (ω * R / c))) ≤
            (if n < L (ω / c) then Real.sqrt (ρ ω) * (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)) else 0) + G_deg n ω := by
          intro n _
          by_cases hnL : n < L (ω / c)
          · have hnot : ¬ L (ω / c) < n + 1 := by omega
            have hG0 : G_deg n ω = 0 := by
              dsimp only [G_deg, h_ch]
              refine Finset.sum_eq_zero fun m _ => ?_
              simp [hnot]
            rw [ite_eq_left_iff.mpr fun h => (h hnL).elim, hG0, add_zero]
            calc _ ≤ ∑ _m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach, (2 * Real.sqrt (ρ ω)) := by
                  refine Finset.sum_le_sum fun m _ => ?_
                  let cTM : MultipoleChannel := ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩
                  let cTE : MultipoleChannel := ⟨n + 1, Nat.succ_pos n, m.1, by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩
                  have h1 : Real.sqrt (ρ ω) * e cTM (ω * R / c) ≤ Real.sqrt (ρ ω) * 1 :=
                    mul_le_mul_of_nonneg_left (hα cTM).2 (Real.sqrt_nonneg _)
                  have h2 : Real.sqrt (ρ ω) * e cTE (ω * R / c) ≤ Real.sqrt (ρ ω) * 1 :=
                    mul_le_mul_of_nonneg_left (hα cTE).2 (Real.sqrt_nonneg _)
                  linarith
              _ = ((Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).card : ℝ) * (2 * Real.sqrt (ρ ω)) := by
                  rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
              _ = Real.sqrt (ρ ω) * (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
                  rw [card_Icc_neg_succ]; push_cast; ring
          · have hlt : L (ω / c) < n + 1 := by omega
            have hGeq : G_deg n ω = ∑ m ∈ (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).attach,
                (Real.sqrt (ρ ω) * e ⟨n + 1, Nat.succ_pos n, m.1,
                    by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TM⟩ (ω * R / c) +
                 Real.sqrt (ρ ω) * e ⟨n + 1, Nat.succ_pos n, m.1,
                    by have h := Finset.mem_Icc.mp m.2; omega, Polarization.TE⟩ (ω * R / c)) := by
              dsimp only [G_deg, h_ch]
              refine Finset.sum_congr rfl fun m _ => ?_
              simp [hlt]
            rw [ite_eq_right_iff.mpr fun h => (hnL h).elim, zero_add, hGeq]
        have hsum_le := Finset.sum_le_sum hterm_le
        rw [Finset.sum_add_distrib] at hsum_le
        refine le_trans hsum_le (add_le_add ?_ (le_refl _))
        have hlow_sum : (∑ n ∈ Finset.range N,
            if n < L (ω / c) then Real.sqrt (ρ ω) * (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)) else 0) ≤
            ∑ n ∈ Finset.range (L (ω / c)), Real.sqrt (ρ ω) * (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
          have hsub : (Finset.range N).filter (fun n => n < L (ω / c)) ⊆ Finset.range (L (ω / c)) := by
            intro n hn; exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        rw [← Finset.mul_sum, sum_two_mul_two_ell_add_one] at hlow_sum
        exact hlow_sum
      -- Square both sides in ℝ≥0∞:
      have hsq_enn : ENNReal.ofReal (ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2) =
          (ENNReal.ofReal (Real.sqrt (ρ ω) * ∑' α : MultipoleChannel, e α (ω * R / c))) ^ 2 := by
        rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun α => (hα α).1)),
          mul_pow, Real.sq_sqrt hρ0.le]
      rw [hsq_enn]
      have hmono_sq : (⨆ N : ℕ, ENNReal.ofReal (g_low ω + ∑ n ∈ Finset.range N, G_deg n ω)) ^ 2 ≤
          ⨆ N : ℕ, ENNReal.ofReal ((g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2) := by
        -- (⨆ a_N)^2 = (⨆ a_N) * (⨆ a_M) = ⨆ N, ⨆ M, a_N * a_M ≤ ⨆ K, a_K^2
        rw [sq, ENNReal.iSup_mul]
        refine iSup_le fun N => ?_
        rw [ENNReal.mul_iSup]
        refine iSup_le fun M => ?_
        set K := max N M
        have hmono_a : ∀ i j : ℕ, i ≤ j →
            ENNReal.ofReal (g_low ω + ∑ n ∈ Finset.range i, G_deg n ω) ≤
              ENNReal.ofReal (g_low ω + ∑ n ∈ Finset.range j, G_deg n ω) := by
          intro i j hij
          refine ENNReal.ofReal_le_ofReal (add_le_add (le_refl _)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun n _ _ => by
              dsimp only [G_deg, h_ch]
              exact Finset.sum_nonneg fun m _ => add_nonneg
                (mul_nonneg (Real.sqrt_nonneg _) (by split_ifs <;> [exact (hα _).1; exact le_refl 0]))
                (mul_nonneg (Real.sqrt_nonneg _) (by split_ifs <;> [exact (hα _).1; exact le_refl 0]))))
        have hleK : ENNReal.ofReal (g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) *
            ENNReal.ofReal (g_low ω + ∑ n ∈ Finset.range M, G_deg n ω) ≤
            ENNReal.ofReal ((g_low ω + ∑ n ∈ Finset.range K, G_deg n ω) ^ 2) := by
          rw [sq, ENNReal.ofReal_mul (add_nonneg (by dsimp only [g_low]; positivity)
            (Finset.sum_nonneg fun n _ => by
              dsimp only [G_deg, h_ch]
              exact Finset.sum_nonneg fun m _ => add_nonneg
                (mul_nonneg (Real.sqrt_nonneg _) (by split_ifs <;> [exact (hα _).1; exact le_refl 0]))
                (mul_nonneg (Real.sqrt_nonneg _) (by split_ifs <;> [exact (hα _).1; exact le_refl 0]))))]
          exact mul_le_mul' (hmono_a N K (le_max_left _ _)) (hmono_a M K (le_max_right _ _))
        exact le_trans hleK (le_iSup (fun K => ENNReal.ofReal ((g_low ω + ∑ n ∈ Finset.range K, G_deg n ω) ^ 2)) K)
      exact le_trans (pow_le_pow_left hbound_enn 2) hmono_sq
    · rw [tsum_eq_zero_of_not_summable hsum_e]
      simp
  -- Apply Monotone Convergence (lintegral_iSup_ae) to bound ∫⁻ ENNReal.ofReal (ρ * (∑' e)^2) ≤ ENNReal.ofReal (J^2)
  have hseq_meas : ∀ N : ℕ, Measurable
      (fun ω : ℝ => ENNReal.ofReal ((g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2)) := fun N =>
    ((hg_low_meas.add (Finset.measurable_sum _ fun n _ => hG_deg_meas n)).pow_const 2).ennreal_ofReal
  have hseq_mono : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))),
      Monotone (fun N : ℕ => ENNReal.ofReal ((g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2)) := by
    have hall : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), ∀ n : ℕ, 0 ≤ G_deg n ω :=
      ae_all_iff.mpr hG_deg_nn
    filter_upwards [hall] with ω hω N M hNM
    have hlow_nn : 0 ≤ g_low ω := by dsimp only [g_low]; positivity
    have hsum_N : 0 ≤ ∑ n ∈ Finset.range N, G_deg n ω := Finset.sum_nonneg fun n _ => hω n
    have hsum_le : (∑ n ∈ Finset.range N, G_deg n ω) ≤ ∑ n ∈ Finset.range M, G_deg n ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun n _ _ => hω n
    refine ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith) (by linarith))
  have hlint_le : (∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal (ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2)) ≤
      ENNReal.ofReal (J ^ 2) := by
    calc (∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal (ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2))
        ≤ ∫⁻ ω in Ioi (0 : ℝ), ⨆ N : ℕ, ENNReal.ofReal ((g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2) :=
          lintegral_mono_ae hpt_sup
      _ = ⨆ N : ℕ, ∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal ((g_low ω + ∑ n ∈ Finset.range N, G_deg n ω) ^ 2) :=
          lintegral_iSup_ae hseq_meas (fun N => hseq_mono.mono fun ω h => h (Nat.le_succ N))
      _ ≤ ENNReal.ofReal (J ^ 2) := iSup_le hpart_le
  have hsq_meas : AEMeasurable (fun ω : ℝ => ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hρ_meas.aemeasurable.mul
      ((aemeasurable_tsum_real_of_nonneg (fun α => (he α).1.comp ((measurable_id.mul_const R).div_const c))
        (fun α => (ae_Ioi_comp_mul_left (div_pos hR hc) ((he α).2.1.mono fun _ h => h.1)).mono fun ω hω => by
          simpa [show R / c * ω = ω * R / c by ring] using hω)).pow_const 2)
  have hsq_nn : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
    exact mul_nonneg (hρ_pos ω hω).le (sq_nonneg _)
  have hsq_int : IntegrableOn (fun ω : ℝ => ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2) (Ioi (0 : ℝ)) := by
    refine ⟨hsq_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (∫⁻ ω in Ioi (0 : ℝ), ‖ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2‖ₑ) =
        ∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal (ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hsq_nn] with ω hω; exact Real.eNorm_eq_ofReal hω
    rw [hnorm]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hsq_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hsq_int hsq_nn] at hlint_le
  have hint_le : (∫ ω in Ioi (0 : ℝ), ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2) ≤ J ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg J)).mp hlint_le
  calc Real.sqrt (∫ ω in Ioi (0 : ℝ), ρ ω * (∑' α : MultipoleChannel, e α (ω * R / c)) ^ 2)
      ≤ Real.sqrt (J ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = J := Real.sqrt_sq hJ_nn

/-- Part (ii-a): Two-body far-field finiteness, summability, and Cauchy--Schwarz / Minkowski bound. -/
private lemma theorem_5_iia
    (R1 R2 d hbar kB c T1 T2 : ℝ) (B1 B2 : ℕ → Polarization → ℝ)
    (L1 L2 : ℝ → ℕ) (e1 a2 : MultipoleChannel → ℝ → ℝ)
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hd : 0 < d) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c)
    (hT2 : 0 ≤ T2) (hT : T2 < T1)
    (hB1 : B1 = budgetGen ∨ B1 = budgetNonMag) (hB2 : B2 = budgetGen ∨ B2 = budgetNonMag)
    (hL1_meas : Measurable L1) (hL2_meas : Measurable L2)
    (hL1_int : IntegrableOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω *
      ((2 * (L1 (ω / c) : ℝ) * ((L1 (ω / c) : ℝ) + 2)) ^ 2)) (Ioi (0 : ℝ)))
    (hL2_int : IntegrableOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω *
      ((2 * (L2 (ω / c) : ℝ) * ((L2 (ω / c) : ℝ) + 2)) ^ 2)) (Ioi (0 : ℝ)))
    (he1 : ∀ α : MultipoleChannel, IsFeasibleSpectrum α.ell (B1 α.ell α.pol) (e1 α))
    (ha2 : ∀ β : MultipoleChannel, IsFeasibleSpectrum β.ell (B2 β.ell β.pol) (a2 β)) :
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
        twoBodyJHalf R2 hbar kB c T1 T2 B2 L2 := by
  obtain ⟨hρ_meas, hρ_pos, _⟩ := twoBodyDensity_properties hhbar hkB hc hT2 hT
  obtain ⟨hsum1, hint1, hle1⟩ := twoBody_single_L2 R1 hbar kB c T1 T2 B1 L1 e1
    hR1 hhbar hkB hc hT2 hT hB1 hL1_meas hL1_int he1
  obtain ⟨_, hint2, hle2⟩ := twoBody_single_L2 R2 hbar kB c T1 T2 B2 L2 a2
    hR2 hhbar hkB hc hT2 hT hB2 hL2_meas hL2_int ha2
  let f1 : ℝ → ℝ := fun ω => Real.sqrt (twoBodyDensity hbar kB c T1 T2 ω) *
    (∑' α : MultipoleChannel, e1 α (ω * R1 / c))
  let f2 : ℝ → ℝ := fun ω => Real.sqrt (twoBodyDensity hbar kB c T1 T2 ω) *
    (∑' β : MultipoleChannel, a2 β (ω * R2 / c))
  have hf1_m : AEMeasurable f1 (volume.restrict (Ioi (0 : ℝ))) :=
    hρ_meas.sqrt.aemeasurable.mul
      (aemeasurable_tsum_real_of_nonneg (fun α => (he1 α).1.comp ((measurable_id.mul_const R1).div_const c))
        (fun α => (ae_Ioi_comp_mul_left (div_pos hR1 hc) ((he1 α).2.1.mono fun _ h => h.1)).mono fun ω hω => by
          simpa [show R1 / c * ω = ω * R1 / c by ring] using hω))
  have hf2_m : AEMeasurable f2 (volume.restrict (Ioi (0 : ℝ))) :=
    hρ_meas.sqrt.aemeasurable.mul
      (aemeasurable_tsum_real_of_nonneg (fun β => (ha2 β).1.comp ((measurable_id.mul_const R2).div_const c))
        (fun β => (ae_Ioi_comp_mul_left (div_pos hR2 hc) ((ha2 β).2.1.mono fun _ h => h.1)).mono fun ω hω => by
          simpa [show R2 / c * ω = ω * R2 / c by ring] using hω))
  have hf1_nn : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f1 ω := by
    have hall : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), ∀ α : MultipoleChannel, 0 ≤ e1 α (ω * R1 / c) :=
      ae_all_iff.mpr fun α => (ae_Ioi_comp_mul_left (div_pos hR1 hc) ((he1 α).2.1.mono fun _ h => h.1)).mono
        fun ω hω => by simpa [show R1 / c * ω = ω * R1 / c by ring] using hω
    filter_upwards [hall] with ω hω
    exact mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg hω)
  have hf2_nn : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f2 ω := by
    have hall : ∀ᵐ ω ∂(volume.restrict (Ioi (0 : ℝ))), ∀ β : MultipoleChannel, 0 ≤ a2 β (ω * R2 / c) :=
      ae_all_iff.mpr fun β => (ae_Ioi_comp_mul_left (div_pos hR2 hc) ((ha2 β).2.1.mono fun _ h => h.1)).mono
        fun ω hω => by simpa [show R2 / c * ω = ω * R2 / c by ring] using hω
    filter_upwards [hall] with ω hω
    exact mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg hω)
  have hf1_sq : IntegrableOn (fun ω => f1 ω ^ 2) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun hint1 (fun ω hω => by
      simp only [f1, mul_pow, Real.sq_sqrt (hρ_pos ω hω).le]) measurableSet_Ioi
  have hf2_sq : IntegrableOn (fun ω => f2 ω ^ 2) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun hint2 (fun ω hω => by
      simp only [f2, mul_pow, Real.sq_sqrt (hρ_pos ω hω).le]) measurableSet_Ioi
  obtain ⟨hprod_int, hcs⟩ := cauchy_schwarz_Ioi hf1_m hf2_m hf1_nn hf2_nn hf1_sq hf2_sq
  have hprod_eq : EqOn (fun ω => f1 ω * f2 ω)
      (fun ω => twoBodyDensity hbar kB c T1 T2 ω *
        (∑' α : MultipoleChannel, e1 α (ω * R1 / c)) *
        (∑' β : MultipoleChannel, a2 β (ω * R2 / c))) (Ioi (0 : ℝ)) := by
    intro ω hω
    simp only [f1, f2]
    have hsq := Real.mul_self_sqrt (hρ_pos ω hω).le
    calc (Real.sqrt (twoBodyDensity hbar kB c T1 T2 ω) * ∑' α, e1 α (ω * R1 / c)) *
          (Real.sqrt (twoBodyDensity hbar kB c T1 T2 ω) * ∑' β, a2 β (ω * R2 / c))
        = (Real.sqrt (twoBodyDensity hbar kB c T1 T2 ω) * Real.sqrt (twoBodyDensity hbar kB c T1 T2 ω)) *
            (∑' α, e1 α (ω * R1 / c)) * (∑' β, a2 β (ω * R2 / c)) := by ring
      _ = twoBodyDensity hbar kB c T1 T2 ω *
            (∑' α, e1 α (ω * R1 / c)) * (∑' β, a2 β (ω * R2 / c)) := by rw [hsq]
  refine ⟨IntegrableOn.congr_fun hprod_int hprod_eq measurableSet_Ioi, hsum1, ?_⟩
  unfold twoBodyExchangeFF
  rw [← setIntegral_congr_fun measurableSet_Ioi hprod_eq]
  have hsq1_eq : (∫ ω in Ioi (0 : ℝ), f1 ω ^ 2) =
      ∫ ω in Ioi (0 : ℝ), twoBodyDensity hbar kB c T1 T2 ω * (∑' α, e1 α (ω * R1 / c)) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun ω hω => by
      simp only [f1, mul_pow, Real.sq_sqrt (hρ_pos ω hω).le]
  have hsq2_eq : (∫ ω in Ioi (0 : ℝ), f2 ω ^ 2) =
      ∫ ω in Ioi (0 : ℝ), twoBodyDensity hbar kB c T1 T2 ω * (∑' β, a2 β (ω * R2 / c)) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun ω hω => by
      simp only [f2, mul_pow, Real.sq_sqrt (hρ_pos ω hω).le]
  rw [hsq1_eq, hsq2_eq] at hcs
  have hprod_le := le_trans hcs (mul_le_mul hle1 hle2 (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => by positivity)))
  calc (1 / (8 * d ^ 2)) * (∫ ω in Ioi (0 : ℝ), f1 ω * f2 ω)
      ≤ (1 / (8 * d ^ 2)) * (twoBodyJHalf R1 hbar kB c T1 T2 B1 L1 *
          twoBodyJHalf R2 hbar kB c T1 T2 B2 L2) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (1 / (8 * d ^ 2)) * twoBodyJHalf R1 hbar kB c T1 T2 B1 L1 *
          twoBodyJHalf R2 hbar kB c T1 T2 B2 L2 := by ring

/-! ### Section 6: Parts (ii-b) Macroscopic Recovery, (ii-c) Subwavelength Co-Resonant Ceilings,
and Final Assembly of Theorem 5 -/

/-- Exact Stefan--Boltzmann integral: `∫_0^∞ ω^2 Θ(ω, T) dω = (π^4 / 15) k_B^4 T^4 / ℏ^3` for `T ≥ 0`. -/
private lemma integral_sq_mul_modalEnergy {hbar kB T : ℝ}
    (hhbar : 0 < hbar) (hkB : 0 < kB) (hT : 0 ≤ T) :
    IntegrableOn (fun ω : ℝ => ω ^ 2 * modalEnergy hbar kB T ω) (Ioi (0 : ℝ)) ∧
    (∫ ω in Ioi (0 : ℝ), ω ^ 2 * modalEnergy hbar kB T ω) =
      (Real.pi ^ 4 / 15) * (kB ^ 4 * T ^ 4 / hbar ^ 3) := by
  by_cases hT0 : T = 0
  · subst hT0
    simp [modalEnergy]
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    set α : ℝ := kB * T / hbar
    have hα : 0 < α := by positivity
    have heq : EqOn (fun ω : ℝ => ω ^ 2 * modalEnergy hbar kB T ω)
        (fun ω : ℝ => hbar * (ω ^ 2 * planckWeight α ω)) (Ioi (0 : ℝ)) := by
      intro ω _
      simp only [modalEnergy, not_le.mpr hTpos, ↓reduceIte, planckWeight, α]
      have hr : hbar * ω / (kB * T) = ω / (kB * T / hbar) := by field_simp [hhbar.ne', hkB.ne', hTpos.ne']
      rw [hr]; ring
    have hint := (integrableOn_planckWeight_mul_sq α hα).const_mul hbar
    refine ⟨IntegrableOn.congr_fun hint heq.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, integral_planckWeight_mul_sq α hα]
    simp only [α]
    field_simp [hhbar.ne']

/-- Part (ii-b1): Admissibility of the floor cutoff `L(k) = ⌊k R⌋`. -/
private lemma twoBody_floor_admissible
    (R hbar kB c T1 T2 : ℝ)
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT2 : 0 ≤ T2) (hT : T2 < T1) :
    IntegrableOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω *
      ((2 * ((Nat.floor ((ω / c) * R) : ℕ) : ℝ) *
        (((Nat.floor ((ω / c) * R) : ℕ) : ℝ) + 2)) ^ 2)) (Ioi (0 : ℝ)) := by
  have hT1 : 0 < T1 := lt_of_le_of_lt hT2 hT
  obtain ⟨hρ_meas, hρ_pos, _⟩ := twoBodyDensity_properties hhbar hkB hc hT2 hT
  have hfl_meas : Measurable (Nat.floor : ℝ → ℕ) := Monotone.measurable Nat.floor_mono
  have hL_meas : Measurable (fun ω : ℝ => ((Nat.floor ((ω / c) * R) : ℕ) : ℝ)) :=
    measurable_from_top.comp (hfl_meas.comp ((measurable_id.div_const c).mul_const R))
  have hf_meas : Measurable (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω *
      ((2 * ((Nat.floor ((ω / c) * R) : ℕ) : ℝ) *
        (((Nat.floor ((ω / c) * R) : ℕ) : ℝ) + 2)) ^ 2)) :=
    hρ_meas.mul (((measurable_const.mul hL_meas).mul (hL_meas.add measurable_const)).pow_const 2)
  have hdom : IntegrableOn (fun ω : ℝ => (18 * R ^ 4 / (Real.pi * c ^ 2)) * (ω ^ 2 * modalEnergy hbar kB T1 ω))
      (Ioi (0 : ℝ)) := (integral_sq_mul_modalEnergy hhbar hkB hT1.le).1.const_mul _
  refine hdom.mono' hf_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
  have hω0 : 0 < ω := hω
  have hf_nn : 0 ≤ twoBodyDensity hbar kB c T1 T2 ω *
      ((2 * ((Nat.floor ((ω / c) * R) : ℕ) : ℝ) *
        (((Nat.floor ((ω / c) * R) : ℕ) : ℝ) + 2)) ^ 2) :=
    mul_nonneg (hρ_pos ω hω0).le (sq_nonneg _)
  rw [Real.norm_of_nonneg hf_nn]
  have hmod2_nn : 0 ≤ modalEnergy hbar kB T2 ω := by
    unfold modalEnergy; split_ifs with hle
    · exact le_refl 0
    · have hT2' : 0 < T2 := not_le.mp hle
      exact (div_pos (mul_pos hhbar hω0)
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hhbar hω0) (mul_pos hkB hT2'))))).le
  have hmod1_nn : 0 ≤ modalEnergy hbar kB T1 ω := by
    simp only [modalEnergy, not_le.mpr hT1, ↓reduceIte]
    exact (div_pos (mul_pos hhbar hω0)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hhbar hω0) (mul_pos hkB hT1))))).le
  by_cases hx1 : (ω / c) * R < 1
  · have hfl0 : Nat.floor ((ω / c) * R) = 0 := Nat.floor_eq_zero.mpr hx1
    rw [hfl0]; simp only [Nat.cast_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  · push Not at hx1
    set x : ℝ := (ω / c) * R
    have hfl_le : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hfl_nn : (0 : ℝ) ≤ ((Nat.floor x : ℕ) : ℝ) := Nat.cast_nonneg _
    have hquad : 2 * ((Nat.floor x : ℕ) : ℝ) * (((Nat.floor x : ℕ) : ℝ) + 2) ≤ 6 * x ^ 2 := by
      nlinarith
    have hq_nn : 0 ≤ 2 * ((Nat.floor x : ℕ) : ℝ) * (((Nat.floor x : ℕ) : ℝ) + 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hfl_nn) (by linarith)
    have hsq : (2 * ((Nat.floor x : ℕ) : ℝ) * (((Nat.floor x : ℕ) : ℝ) + 2)) ^ 2 ≤ 36 * x ^ 4 := by
      nlinarith [sq_nonneg x]
    have hρ_le : twoBodyDensity hbar kB c T1 T2 ω ≤
        (1 / (2 * Real.pi)) * modalEnergy hbar kB T1 ω / (ω / c) ^ 2 := by
      unfold twoBodyDensity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (sq_nonneg _)
    calc twoBodyDensity hbar kB c T1 T2 ω *
            (2 * ((Nat.floor x : ℕ) : ℝ) * (((Nat.floor x : ℕ) : ℝ) + 2)) ^ 2
        ≤ ((1 / (2 * Real.pi)) * modalEnergy hbar kB T1 ω / (ω / c) ^ 2) * (36 * x ^ 4) :=
          mul_le_mul hρ_le hsq (sq_nonneg _) (by positivity)
      _ = (18 * R ^ 4 / (Real.pi * c ^ 2)) * (ω ^ 2 * modalEnergy hbar kB T1 ω) := by
          simp only [x]; field_simp [hω0.ne', hc.ne', Real.pi_pos.ne']; ring

/-- Uniform MVT density ratio against `J0_sq = 8 π R^4 σ (T1^4 - T2^4)`. -/
private lemma twoBodyDensity_div_J0_sq
    {R hbar kB c T1 T2 : ℝ}
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT2 : 0 ≤ T2) (hT : T2 < T1)
    {x : ℝ} (hx : 0 < x) :
    ((c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R)) /
      (8 * Real.pi * R ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) ≤
      (15 / (4 * Real.pi ^ 4 * thermalSize R kB T1 hbar c ^ 3)) *
        (planckConductanceWeight (thermalSize R kB T1 hbar c) x / x ^ 2) := by
  have hT1 : 0 < T1 := lt_of_le_of_lt hT2 hT
  have hT4_ge : (T1 - T2) * T1 ^ 3 ≤ T1 ^ 4 - T2 ^ 4 := by
    have hfac : T1 ^ 4 - T2 ^ 4 = (T1 - T2) * (T1 ^ 3 + T1 ^ 2 * T2 + T1 * T2 ^ 2 + T2 ^ 3) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg T2, mul_nonneg hT1.le hT2]) (by linarith)
  have hT4_pos : 0 < T1 ^ 4 - T2 ^ 4 := lt_of_lt_of_le (mul_pos (by linarith) (pow_pos hT1 3)) hT4_ge
  have hω : 0 < c * x / R := by positivity
  have hmvt := modalEnergy_sub_le_conductance hR hhbar hkB hc hT2 hT hω
  have harg : c * x / R * R / c = x := by field_simp [hR.ne', hc.ne']
  rw [harg] at hmvt
  have hrat : (modalEnergy hbar kB T1 (c * x / R) - modalEnergy hbar kB T2 (c * x / R)) / (T1 ^ 4 - T2 ^ 4) ≤
      (kB / T1 ^ 3) * planckConductanceWeight (thermalSize R kB T1 hbar c) x := by
    rw [div_le_iff₀ hT4_pos]
    calc modalEnergy hbar kB T1 (c * x / R) - modalEnergy hbar kB T2 (c * x / R)
        ≤ (T1 - T2) * (kB * planckConductanceWeight (thermalSize R kB T1 hbar c) x) := hmvt
      _ = (kB / T1 ^ 3) * planckConductanceWeight (thermalSize R kB T1 hbar c) x * ((T1 - T2) * T1 ^ 3) := by
          field_simp [hT1.ne']
      _ ≤ (kB / T1 ^ 3) * planckConductanceWeight (thermalSize R kB T1 hbar c) x * (T1 ^ 4 - T2 ^ 4) :=
          mul_le_mul_of_nonneg_left hT4_ge
            (mul_nonneg (by positivity) (planckConductanceWeight_pos (by unfold thermalSize; positivity) hx).le)
  unfold twoBodyDensity stefanBoltzmannConst thermalSize
  have hden_eq : (c * x / R / c) ^ 2 = x ^ 2 / R ^ 2 := by
    rw [show c * x / R / c = x / R by field_simp [hc.ne'], div_pow]
  rw [hden_eq]
  have hrew :
      c / R * (1 / (2 * Real.pi) * (modalEnergy hbar kB T1 (c * x / R) - modalEnergy hbar kB T2 (c * x / R)) / (x ^ 2 / R ^ 2)) /
        (8 * Real.pi * R ^ 4 * (Real.pi ^ 2 * kB ^ 4 / (60 * hbar ^ 3 * c ^ 2)) * (T1 ^ 4 - T2 ^ 4)) =
      (15 * hbar ^ 3 * c ^ 3 / (4 * Real.pi ^ 4 * R ^ 3 * kB ^ 4 * x ^ 2)) *
        ((modalEnergy hbar kB T1 (c * x / R) - modalEnergy hbar kB T2 (c * x / R)) / (T1 ^ 4 - T2 ^ 4)) := by
    field_simp [hR.ne', hhbar.ne', hkB.ne', hc.ne', Real.pi_pos.ne', hx.ne', hT4_pos.ne']
    ring
  rw [hrew]
  calc (15 * hbar ^ 3 * c ^ 3 / (4 * Real.pi ^ 4 * R ^ 3 * kB ^ 4 * x ^ 2)) *
          ((modalEnergy hbar kB T1 (c * x / R) - modalEnergy hbar kB T2 (c * x / R)) / (T1 ^ 4 - T2 ^ 4))
      ≤ (15 * hbar ^ 3 * c ^ 3 / (4 * Real.pi ^ 4 * R ^ 3 * kB ^ 4 * x ^ 2)) *
          ((kB / T1 ^ 3) * planckConductanceWeight (R * kB * T1 / (hbar * c)) x) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = 15 / (4 * Real.pi ^ 4 * (R * kB * T1 / (hbar * c)) ^ 3) *
          (planckConductanceWeight (R * kB * T1 / (hbar * c)) x / x ^ 2) := by
        field_simp [hR.ne', hhbar.ne', hkB.ne', hc.ne', Real.pi_pos.ne', hx.ne', hT1.ne']

/-- Per-mode large-`ℓ` split bound for `(ii-b)` high-mode tail sum. -/
private lemma twoBody_floor_large_mode_split
    {C0 ξ : ℝ} (hC0 : 0 < C0) (hξ2 : 2 ≤ ξ)
    {n : ℕ} (hℓ4 : 4 ≤ n + 1)
    (hOlv_n :
      let ν : ℝ := ((n + 1 : ℕ) : ℝ) + 1 / 2
      let tPlus : ℝ := ((1 + (1 / 8 : ℝ)) / 4 * Real.log ν) ^ (2 / 3 : ℝ)
      let x0 : ℝ := ν - (ν / 2) ^ (1 / 3 : ℝ) * tPlus
      ν / 2 ≤ x0 ∧ 1 ≤ tPlus ∧
      (∀ x y : ℝ, 0 < x → x ≤ y → y ≤ x0 →
        ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (y - x) ≤
          Real.log (hankelSq (n + 1) x) - Real.log (hankelSq (n + 1) y)) ∧
      (hankelSq (n + 1) x0)⁻¹ ≤ C0 * ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ) * tPlus ^ (1 / 2 : ℝ)) :
    let ℓ : ℕ := n + 1
    let ν : ℝ := (ℓ : ℝ) + 1 / 2
    let v : ℝ → ℝ := fun x => if x < (ℓ : ℝ) then planckConductanceWeight ξ x / x ^ 2 else 0
    channelOptWeight ℓ v (Real.pi / (ℓ : ℝ)) ≤
      2 * Real.pi * (Real.exp 1 / 4) ^ ℓ +
      (1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ)) *
        Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) +
      (1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ)) *
        Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) +
      36 * ν ^ (-(5 / 3 : ℝ)) * (Real.log ν) ^ (2 / 3 : ℝ) *
        Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) := by
  intro ℓ ν v
  have hξ : 0 < ξ := by linarith
  have hw_meas : Measurable (planckConductanceWeight ξ) := measurable_planckConductanceWeight ξ
  have hv_meas : Measurable v :=
    Measurable.ite measurableSet_Iio (hw_meas.div (measurable_id.pow_const 2)) measurable_const
  have hv_nn : ∀ x, 0 < x → 0 ≤ v x := fun x hx => by
    dsimp only [v]; split_ifs
    · exact div_nonneg (planckConductanceWeight_pos hξ hx).le (sq_nonneg x)
    · exact le_refl 0
  have hv_bound : ∀ x, 0 < x → v x ≤ 9 * x ^ (-(2 : ℤ)) * Real.exp (-(1 / (3 * ξ)) * x) := fun x hx => by
    dsimp only [v]; split_ifs
    · have h9 := planckConductanceWeight_le_nine_mul_exp hξ hx
      rw [show -x / (3 * ξ) = -(1 / (3 * ξ)) * x by ring] at h9
      rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right h9 (inv_nonneg.mpr (sq_nonneg x))
      linarith
    · positivity
  have hℓ_pos : 1 ≤ ℓ := by omega
  have hℓR : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  set tPlus : ℝ := ((1 + (1 / 8 : ℝ)) / 4 * Real.log ν) ^ (2 / 3 : ℝ)
  set x0 : ℝ := ν - (ν / 2) ^ (1 / 3 : ℝ) * tPlus
  obtain ⟨hx0_half, ht1, hslope, hinv⟩ := hOlv_n
  change ν / 2 ≤ x0 at hx0_half
  change 1 ≤ tPlus at ht1
  have hν_def : ν = (ℓ : ℝ) + 1 / 2 := rfl
  have hν0 : 0 < ν := by linarith
  have hx0_pos : 0 < x0 := by linarith
  have hlogν_ge1 : 1 ≤ Real.log ν := by
    have h3 : Real.exp 1 ≤ ν := by have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le hν0).mpr h3
  have ht_le_log : tPlus ≤ (Real.log ν) ^ (2 / 3 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    linarith
  have ht_sqrt_log : tPlus ^ (1 / 2 : ℝ) ≤ (Real.log ν) ^ (1 / 3 : ℝ) := by
    calc tPlus ^ (1 / 2 : ℝ)
        ≤ ((Real.log ν) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) ht_le_log (by norm_num)
      _ = (Real.log ν) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul (by linarith)]; norm_num
  set M1 : ℝ := (Real.exp 1 / 4) ^ ℓ
  set M2 : ℝ := 324 * C0 * ν ^ (-(17 / 24 : ℝ)) * tPlus ^ (1 / 2 : ℝ) *
      (Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν))
  have hv_low : ∀ x : ℝ, 0 < x → x ≤ x0 → v x ≤ (M1 + M2) * hankelSq ℓ x := by
    intro x hx hxx0
    by_cases hxa : x ≤ (ℓ : ℝ) / 4
    · have hfac : (Nat.factorial ℓ : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by
        exact_mod_cast factorial_le_doubleFactorial ℓ hℓ_pos
      have hfac_pos : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
      have ha : (0 : ℝ) < (ℓ : ℝ) / 4 := by positivity
      have hexp_le := pow_div_factorial_le_exp (show 0 ≤ 2 * ((ℓ : ℝ) / 4) by positivity) ℓ
      have ha_fac : ((ℓ : ℝ) / 4) ^ ℓ / (Nat.factorial ℓ : ℝ) ≤ (Real.exp (1 / 2) / 2) ^ ℓ := by
        have h2a : (2 * ((ℓ : ℝ) / 4)) ^ ℓ = 2 ^ ℓ * ((ℓ : ℝ) / 4) ^ ℓ := mul_pow 2 _ ℓ
        have hexp2a : Real.exp (2 * ((ℓ : ℝ) / 4)) = (Real.exp (1 / 2)) ^ ℓ := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
        rw [h2a, hexp2a] at hexp_le
        rw [div_pow (Real.exp (1 / 2)) 2 ℓ, div_le_div_iff₀ hfac_pos (by positivity)]
        rw [div_le_iff₀ hfac_pos] at hexp_le
        linarith
      have hsq : ((ℓ : ℝ) / 4) ^ (2 * ℓ) / (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 ≤ M1 := by
        have h1 : ((ℓ : ℝ) / 4) ^ (2 * ℓ) / (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 ≤
            (((ℓ : ℝ) / 4) ^ ℓ / (Nat.factorial ℓ : ℝ)) ^ 2 := by
          rw [div_pow (((ℓ : ℝ) / 4) ^ ℓ) (Nat.factorial ℓ : ℝ) 2,
            show (((ℓ : ℝ) / 4) ^ ℓ) ^ 2 = ((ℓ : ℝ) / 4) ^ (2 * ℓ) by rw [← pow_mul, mul_comm]]
          exact div_le_div_of_nonneg_left (pow_nonneg ha.le _) (sq_pos_of_pos hfac_pos)
            (sq_le_sq' (by linarith) hfac)
        have h2 : ((Real.exp (1 / 2) / 2) ^ ℓ) ^ 2 = M1 := by
          simp only [M1]; rw [← pow_mul, mul_comm ℓ 2, pow_mul, div_pow, ← Real.exp_natCast_mul]; norm_num
        calc _ ≤ (((ℓ : ℝ) / 4) ^ ℓ / (Nat.factorial ℓ : ℝ)) ^ 2 := h1
          _ ≤ ((Real.exp (1 / 2) / 2) ^ ℓ) ^ 2 :=
              sq_le_sq' (by linarith [div_nonneg (pow_nonneg ha.le ℓ) hfac_pos.le]) ha_fac
          _ = M1 := h2
      have hlead := hankelSq_ge_leading ℓ hℓ_pos x hx
      have hdd_pos : (0 : ℝ) < (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 :=
        sq_pos_of_pos (lt_of_lt_of_le hfac_pos hfac)
      have hinv_x : (x ^ 2)⁻¹ = x ^ (2 * ℓ) * x ^ (-(2 * (ℓ : ℤ) + 2)) := by
        conv_rhs => rw [← zpow_natCast, ← zpow_add₀ hx.ne']
        rw [show ((2 * ℓ : ℕ) : ℤ) + -(2 * (ℓ : ℤ) + 2) = -(2 : ℤ) by push_cast; ring,
          zpow_neg, zpow_ofNat]
      have hv_le1 : v x ≤ (x ^ 2)⁻¹ := by
        dsimp only [v]; split_ifs
        · rw [div_eq_mul_inv]; exact le_trans (mul_le_mul_of_nonneg_right (planckConductanceWeight_le_one hξ hx)
            (inv_nonneg.mpr (sq_nonneg x))) (by rw [one_mul])
        · exact inv_nonneg.mpr (sq_nonneg x)
      have hM1_le : v x ≤ M1 * hankelSq ℓ x := by
        calc v x ≤ (x ^ 2)⁻¹ := hv_le1
          _ = (x ^ (2 * ℓ) / (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) *
                ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 * x ^ (-(2 * (ℓ : ℤ) + 2))) := by
              rw [hinv_x]; field_simp [hdd_pos.ne']
          _ ≤ (((ℓ : ℝ) / 4) ^ (2 * ℓ) / (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * hankelSq ℓ x :=
              mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le hxa _) hdd_pos.le)
                hlead (mul_nonneg hdd_pos.le (zpow_nonneg hx.le _)) (by positivity)
          _ ≤ M1 * hankelSq ℓ x := mul_le_mul_of_nonneg_right hsq (by unfold hankelSq; positivity)
      have hM2_nn : 0 ≤ M2 := by simp only [M2]; positivity
      exact le_trans hM1_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM2_nn)
        (by unfold hankelSq; positivity))
    · push Not at hxa
      have hH_pos : 0 < hankelSq ℓ x := (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 x hx
      have hH0_pos : 0 < hankelSq ℓ x0 := (lemma_1_hankel_properties_proof ℓ hℓ_pos).2.2.1 x0 hx0_pos
      have hlog_sl := hslope x x0 hx hxx0 (le_refl x0)
      have hH_ratio : (hankelSq ℓ x)⁻¹ ≤
          (hankelSq ℓ x0)⁻¹ * Real.exp (-(ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x))) := by
        have hlog_div : Real.log (hankelSq ℓ x / hankelSq ℓ x0) ≥
            ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x) := by
          rw [Real.log_div hH_pos.ne' hH0_pos.ne']; exact hlog_sl
        have hexp_ge := Real.exp_le_exp.mpr hlog_div
        rw [Real.exp_log (div_pos hH_pos hH0_pos)] at hexp_ge
        rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hH_pos (Real.exp_pos _)]
        rw [le_div_iff₀ hH0_pos] at hexp_ge
        have h1 := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hH0_pos.le)
        rw [mul_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ hH0_pos.ne', one_mul] at h1
        linarith
      have hx2_le : (x ^ 2)⁻¹ ≤ 36 / ν ^ 2 := by
        have hν_le6x : ν ≤ 6 * x := by linarith
        rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hx) (sq_pos_of_pos hν0)]
        have hsq := sq_le_sq' (by linarith) hν_le6x
        linarith [show (6 * x) ^ 2 = 36 * x ^ 2 by ring]
      have hv_le : v x ≤ (36 / ν ^ 2) * (9 * Real.exp (-x / (3 * ξ))) := by
        dsimp only [v]; split_ifs
        · rw [div_eq_mul_inv, mul_comm]
          exact mul_le_mul hx2_le (planckConductanceWeight_le_nine_mul_exp hξ hx)
            (planckConductanceWeight_pos hξ hx).le (by positivity)
        · positivity
      have hexp_sum : Real.exp (-x / (3 * ξ)) *
          Real.exp (-(ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x))) ≤
          Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν) := by
        rw [← Real.exp_add]
        have hs_nn : 0 ≤ ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) := by positivity
        have hx0_sub : ν / 4 ≤ x0 - (ℓ : ℝ) / 4 := by linarith
        have hs_x0 : (1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ) ≤
            (ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (x0 - (ℓ : ℝ) / 4) := by
          have ht_ge1 : (1 : ℝ) ≤ tPlus ^ (1 / 2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
          have hν_pow : ν ^ (-(1 / 3 : ℝ)) * (ν / 4) = (1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ) := by
            rw [show ν / 4 = (1 / 4 : ℝ) * ν by ring, ← mul_assoc, mul_comm (ν ^ _), mul_assoc]
            congr 1; nth_rw 2 [← Real.rpow_one ν]; rw [← Real.rpow_add hν0]; norm_num
          have hprod_le : ν / 4 ≤ tPlus ^ (1 / 2 : ℝ) * (x0 - (ℓ : ℝ) / 4) :=
            le_trans hx0_sub (le_mul_of_one_le_left (by linarith) ht_ge1)
          calc (1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)
              = ν ^ (-(1 / 3 : ℝ)) * (ν / 4) := hν_pow.symm
            _ ≤ ν ^ (-(1 / 3 : ℝ)) * (tPlus ^ (1 / 2 : ℝ) * (x0 - (ℓ : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_left hprod_le (by positivity)
            _ = (ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (x0 - (ℓ : ℝ) / 4) := by ring
        have hx0_xi : (1 / (6 * ξ)) * ν ≤ x0 / (3 * ξ) := by
          rw [show (1 / (6 * ξ)) * ν = (ν / 2) / (3 * ξ) by ring]
          exact div_le_div_of_nonneg_right hx0_half (by positivity)
        have hlin : min ((ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (x0 - (ℓ : ℝ) / 4)) (x0 / (3 * ξ)) ≤
            (ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (x0 - x) + x / (3 * ξ) := by
          by_cases hcmp : ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) ≤ 1 / (3 * ξ)
          · have hsub_le : x0 - (ℓ : ℝ) / 4 ≤ x0 := sub_le_self x0 (by positivity)
            calc min _ (x0 / (3 * ξ))
                ≤ (ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (x0 - (ℓ : ℝ) / 4) := min_le_left _ _
              _ ≤ (ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * x0 := mul_le_mul_of_nonneg_left hsub_le hs_nn
              _ = (ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (x0 - x) +
                    (ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * x := by ring
              _ ≤ (ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (x0 - x) + (1 / (3 * ξ)) * x :=
                  add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hcmp hx.le)
              _ = (ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (x0 - x) + x / (3 * ξ) := by ring
          · push Not at hcmp
            calc min _ (x0 / (3 * ξ)) ≤ x0 / (3 * ξ) := min_le_right _ _
              _ = (1 / (3 * ξ)) * (x0 - x) + x / (3 * ξ) := by ring
              _ ≤ (ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (x0 - x) + x / (3 * ξ) :=
                  add_le_add (mul_le_mul_of_nonneg_right hcmp.le (sub_nonneg.mpr hxx0)) (le_refl _)
        have hmin := le_trans (min_le_min hs_x0 hx0_xi) hlin
        have hneg : -x / (3 * ξ) + -(ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x)) ≤
            -min ((1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) ((1 / (6 * ξ)) * ν) := by
          rw [neg_div, add_comm, ← neg_add]
          exact neg_le_neg hmin
        calc Real.exp (-x / (3 * ξ) + -(ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x)))
            ≤ Real.exp (-min ((1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) ((1 / (6 * ξ)) * ν)) :=
              Real.exp_le_exp.mpr hneg
          _ ≤ Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν) := by
              rcases min_cases ((1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) ((1 / (6 * ξ)) * ν) with ⟨h, _⟩ | ⟨h, _⟩
              · rw [h, show -(1 / 4 * ν ^ (2 / 3 : ℝ)) = -(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ) by ring]
                exact le_add_of_nonneg_right (Real.exp_pos _).le
              · rw [h, show -(1 / (6 * ξ) * ν) = -(1 / (6 * ξ)) * ν by ring]
                exact le_add_of_nonneg_left (Real.exp_pos _).le
      have hν_exp : (ν ^ 2)⁻¹ * ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ) = ν ^ (-(17 / 24 : ℝ)) := by
        rw [← Real.rpow_natCast ν 2, ← Real.rpow_neg hν0.le, ← Real.rpow_add hν0]; congr 1; norm_num
      have hM2_le : v x * (hankelSq ℓ x)⁻¹ ≤ M2 := by
        calc v x * (hankelSq ℓ x)⁻¹
            ≤ ((36 / ν ^ 2) * (9 * Real.exp (-x / (3 * ξ)))) *
                ((hankelSq ℓ x0)⁻¹ * Real.exp (-(ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x)))) :=
              mul_le_mul hv_le hH_ratio (inv_nonneg.mpr hH_pos.le) (by positivity)
          _ = (324 * (ν ^ 2)⁻¹) * (hankelSq ℓ x0)⁻¹ *
                (Real.exp (-x / (3 * ξ)) * Real.exp (-(ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (x0 - x)))) := by
              rw [div_eq_mul_inv]; ring
          _ ≤ (324 * (ν ^ 2)⁻¹) * (C0 * ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ) * tPlus ^ (1 / 2 : ℝ)) *
                (Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity)) hexp_sum (by positivity) (by positivity)
          _ = 324 * C0 * ((ν ^ 2)⁻¹ * ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) *
                (Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν)) := by ring
          _ = M2 := by rw [hν_exp]
      have hM1_nn : 0 ≤ M1 := by simp only [M1]; positivity
      have hv_M2 : v x ≤ M2 * hankelSq ℓ x := by
        calc v x = (v x * (hankelSq ℓ x)⁻¹) * hankelSq ℓ x := by field_simp [hH_pos.ne']
          _ ≤ M2 * hankelSq ℓ x := mul_le_mul_of_nonneg_right hM2_le hH_pos.le
      exact le_trans hv_M2 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM1_nn) hH_pos.le)
  have hv_hi_int : IntegrableOn v (Ioi x0) := by
    have hdom : IntegrableOn (fun x => (9 / x0 ^ 2) * Real.exp (-(1 / (3 * ξ)) * x)) (Ioi x0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : (0 : ℝ) < 1 / (3 * ξ))) x0).const_mul _
    refine hdom.mono' hv_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans hx0_pos hx
    rw [Real.norm_of_nonneg (hv_nn x hx0)]
    have hinv : x ^ (-(2 : ℤ)) ≤ (x0 ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
      exact inv_anti₀ (sq_pos_of_pos hx0_pos) (sq_le_sq' (by linarith) hx.le)
    calc v x ≤ 9 * x ^ (-(2 : ℤ)) * Real.exp (-(1 / (3 * ξ)) * x) := hv_bound x hx0
      _ ≤ 9 * (x0 ^ 2)⁻¹ * Real.exp (-(1 / (3 * ξ)) * x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num)) (Real.exp_pos _).le
      _ = (9 / x0 ^ 2) * Real.exp (-(1 / (3 * ξ)) * x) := by
          rw [show 9 * (x0 ^ 2)⁻¹ = 9 / x0 ^ 2 by rw [div_eq_mul_inv]]
  have hhi_int_le : (∫ x in Ioi x0, v x) ≤
      36 * ν ^ (-(5 / 3 : ℝ)) * (Real.log ν) ^ (2 / 3 : ℝ) * Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) := by
    by_cases hlt_x0 : x0 < (ℓ : ℝ)
    · have hsplit : Ioi x0 = Ioo x0 (ℓ : ℝ) ∪ Ici (ℓ : ℝ) := (Ioo_union_Ici_eq_Ioi hlt_x0).symm
      have hdisj : Disjoint (Ioo x0 (ℓ : ℝ)) (Ici (ℓ : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2
      have hzero : (∫ x in Ici (ℓ : ℝ), v x) = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ici (fun x hx => by
          change (if x < ((n + 1 : ℕ) : ℝ) then planckConductanceWeight ξ x / x ^ 2 else 0) = 0
          exact ite_eq_right_iff.mpr fun h => (not_lt.mpr hx h).elim), integral_zero]
      rw [hsplit, setIntegral_union hdisj measurableSet_Ici (hv_hi_int.mono_set Ioo_subset_Ioi_self)
        (hv_hi_int.mono_set (Ici_subset_Ioi.mpr hlt_x0)), hzero, add_zero]
      have hconst_le : ∀ x ∈ Ioo x0 (ℓ : ℝ),
          v x ≤ (36 / ν ^ 2) * Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) := by
        intro x hx
        have hx_pos : 0 < x := lt_trans hx0_pos hx.1
        have hx_ge : ν / 2 ≤ x := le_trans hx0_half hx.1.le
        have h2x : ν ≤ 2 * x := by linarith
        have hx_ge_l : (ℓ : ℝ) / 2 ≤ x := by linarith
        have hinv : (x ^ 2)⁻¹ ≤ 4 / ν ^ 2 := by
          rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hx_pos) (sq_pos_of_pos hν0)]
          have hsq : ν ^ 2 ≤ (2 * x) ^ 2 := sq_le_sq' (by linarith) h2x
          linarith [show (2 * x) ^ 2 = 4 * x ^ 2 by ring]
        have hexp : Real.exp (-x / (3 * ξ)) ≤ Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hmul : (1 / (6 * ξ)) * (ℓ : ℝ) ≤ (1 / (3 * ξ)) * x := by
            rw [show (1 / (6 * ξ)) * (ℓ : ℝ) = (1 / (3 * ξ)) * ((ℓ : ℝ) / 2) by ring]
            exact mul_le_mul_of_nonneg_left hx_ge_l (by positivity)
          rw [show -x / (3 * ξ) = -((1 / (3 * ξ)) * x) by ring,
            show -(1 / (6 * ξ)) * (ℓ : ℝ) = -((1 / (6 * ξ)) * (ℓ : ℝ)) by ring]
          exact neg_le_neg hmul
        change (if x < ((n + 1 : ℕ) : ℝ) then planckConductanceWeight ξ x / x ^ 2 else 0) ≤ _
        rw [ite_eq_left_iff.mpr fun h => (h hx.2).elim, div_eq_mul_inv, mul_comm]
        calc (x ^ 2)⁻¹ * planckConductanceWeight ξ x
            ≤ (4 / ν ^ 2) * (9 * Real.exp (-x / (3 * ξ))) :=
              mul_le_mul hinv (planckConductanceWeight_le_nine_mul_exp hξ hx_pos)
                (planckConductanceWeight_pos hξ hx_pos).le (by positivity)
          _ ≤ (4 / ν ^ 2) * (9 * Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity)
          _ = (36 / ν ^ 2) * Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) := by ring
      have hmono := setIntegral_mono_on (hv_hi_int.mono_set Ioo_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hconst_le
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hmono
      have hlen : (ℓ : ℝ) - x0 ≤ ν ^ (1 / 3 : ℝ) * (Real.log ν) ^ (2 / 3 : ℝ) := by
        have hx0_def : x0 = ν - (ν / 2) ^ (1 / 3 : ℝ) * tPlus := rfl
        have h1 : (ℓ : ℝ) - x0 ≤ (ν / 2) ^ (1 / 3 : ℝ) * tPlus := by linarith
        have h2 : (ν / 2) ^ (1 / 3 : ℝ) ≤ ν ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        exact le_trans h1 (mul_le_mul h2 ht_le_log (by linarith) (by positivity))
      have hν_exp : ν ^ (1 / 3 : ℝ) / ν ^ 2 = ν ^ (-(5 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast ν 2, ← Real.rpow_sub hν0]; congr 1; norm_num
      calc (∫ x in Ioo x0 (ℓ : ℝ), v x)
          ≤ ((ℓ : ℝ) - x0) * ((36 / ν ^ 2) * Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ))) := hmono
        _ ≤ (ν ^ (1 / 3 : ℝ) * (Real.log ν) ^ (2 / 3 : ℝ)) *
              ((36 / ν ^ 2) * Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ))) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = 36 * (ν ^ (1 / 3 : ℝ) / ν ^ 2) * (Real.log ν) ^ (2 / 3 : ℝ) *
              Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) := by ring
        _ = 36 * ν ^ (-(5 / 3 : ℝ)) * (Real.log ν) ^ (2 / 3 : ℝ) *
              Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) := by rw [hν_exp]
    · push Not at hlt_x0
      have hzero : (∫ x in Ioi x0, v x) = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
          change (if x < ((n + 1 : ℕ) : ℝ) then planckConductanceWeight ξ x / x ^ 2 else 0) = 0
          exact ite_eq_right_iff.mpr fun h => (not_lt.mpr (le_trans hlt_x0 hx.le) h).elim), integral_zero]
      rw [hzero]; positivity
  have hsp := (channelOptWeight_split_le (show 0 ≤ Real.pi / (ℓ : ℝ) by positivity)
    hx0_pos (by simp only [M1, M2]; positivity) hv_meas.aemeasurable hv_nn hv_low hv_hi_int).2.2
  have h1_le : 2 * M1 * (Real.pi / (ℓ : ℝ)) ≤ 2 * Real.pi * M1 := by
    have hdiv : Real.pi / (ℓ : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
    have := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2 * M1 by simp only [M1]; positivity)
    linarith
  have hℓ_ge_ν2 : ν / 2 ≤ (ℓ : ℝ) := by linarith
  have hM2_split : 2 * M2 * (Real.pi / (ℓ : ℝ)) ≤
      (1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ)) *
        Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) +
      (1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ)) *
        Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) := by
    have hpi_l : Real.pi / (ℓ : ℝ) ≤ 2 * Real.pi / ν := by
      rw [div_le_div_iff₀ (by positivity) hν0]; nlinarith [Real.pi_pos, hℓ_ge_ν2]
    have hexp_l : Real.exp (-(1 / (6 * ξ)) * ν) ≤ Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hle : (ℓ : ℝ) ≤ ν := by linarith
      rw [show -(1 / (6 * ξ)) * ν = -((1 / (6 * ξ)) * ν) by ring,
        show -(1 / (6 * ξ)) * (ℓ : ℝ) = -((1 / (6 * ξ)) * (ℓ : ℝ)) by ring]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hle (by positivity))
    have hν_comb : ν ^ (-(17 / 24 : ℝ)) / ν = ν ^ (-(41 / 24 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one ν, ← Real.rpow_add hν0]; congr 1; norm_num
    have hcoeff : 2 * (324 * C0 * ν ^ (-(17 / 24 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (Real.pi / (ℓ : ℝ)) ≤
        1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ) := by
      calc 2 * (324 * C0 * ν ^ (-(17 / 24 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (Real.pi / (ℓ : ℝ))
          ≤ 2 * (324 * C0 * ν ^ (-(17 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ)) * (2 * Real.pi / ν) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_sqrt_log (by positivity)) (by positivity))
              hpi_l (by positivity) (by positivity)
        _ = 1296 * Real.pi * C0 * (ν ^ (-(17 / 24 : ℝ)) / ν) * (Real.log ν) ^ (1 / 3 : ℝ) := by ring
        _ = 1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ) := by rw [hν_comb]
    have h1' : 2 * M2 * (Real.pi / (ℓ : ℝ)) =
        (2 * (324 * C0 * ν ^ (-(17 / 24 : ℝ)) * tPlus ^ (1 / 2 : ℝ)) * (Real.pi / (ℓ : ℝ))) *
          (Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * ν)) := by
      simp only [M2]; ring
    rw [h1']
    calc _ ≤ (1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ)) *
            (Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) + Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ))) :=
          mul_le_mul hcoeff (add_le_add (le_refl _) hexp_l) (by positivity) (by positivity)
      _ = _ := by ring
  have hrew : 2 * (M1 + M2) * (Real.pi / (ℓ : ℝ)) = 2 * M1 * (Real.pi / (ℓ : ℝ)) + 2 * M2 * (Real.pi / (ℓ : ℝ)) := by ring
  rw [hrew] at hsp
  have h12 : 2 * M1 * (Real.pi / (ℓ : ℝ)) + 2 * M2 * (Real.pi / (ℓ : ℝ)) + ∫ x in Ioi x0, v x ≤
      2 * Real.pi * M1 +
      ((1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ)) *
        Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ)) +
       (1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ)) *
        Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ))) +
      36 * ν ^ (-(5 / 3 : ℝ)) * (Real.log ν) ^ (2 / 3 : ℝ) *
        Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ)) :=
    add_le_add (add_le_add h1_le hM2_split) hhi_int_le
  linarith [hsp, h12]

/-- Per-mode large-`ℓ` bound for `(ii-b)` high-mode tail sum (extracted for clean elaboration). -/
private lemma twoBody_floor_large_mode_bound
    {C0 ξ : ℝ} (hC0 : 0 < C0) (hξ2 : 2 ≤ ξ)
    {n : ℕ} (hℓ4 : 4 ≤ n + 1)
    (hOlv_n :
      let ν : ℝ := ((n + 1 : ℕ) : ℝ) + 1 / 2
      let tPlus : ℝ := ((1 + (1 / 8 : ℝ)) / 4 * Real.log ν) ^ (2 / 3 : ℝ)
      let x0 : ℝ := ν - (ν / 2) ^ (1 / 3 : ℝ) * tPlus
      ν / 2 ≤ x0 ∧ 1 ≤ tPlus ∧
      (∀ x y : ℝ, 0 < x → x ≤ y → y ≤ x0 →
        ν ^ (-(1 / 3 : ℝ)) * tPlus ^ (1 / 2 : ℝ) * (y - x) ≤
          Real.log (hankelSq (n + 1) x) - Real.log (hankelSq (n + 1) y)) ∧
      (hankelSq (n + 1) x0)⁻¹ ≤ C0 * ν ^ ((4 - (1 / 8 : ℝ)) / 3 : ℝ) * tPlus ^ (1 / 2 : ℝ))
    (hlog_split : (Real.log (((n + 1 : ℕ) : ℝ) + 1 / 2)) ^ (1 / 3 : ℝ) ≤
      (Real.log ξ) ^ (1 / 3 : ℝ) * (2 + 2 * (((n + 1 : ℕ) : ℝ) / ξ))) :
    let v : ℝ → ℝ := fun x => if x < ((n + 1 : ℕ) : ℝ) then planckConductanceWeight ξ x / x ^ 2 else 0
    let K_main_coef : ℝ := 72 * Real.sqrt (Real.pi * C0) * 2 ^ (1 / 6 : ℝ) + 12 * 2 ^ (1 / 6 : ℝ)
    (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      Real.sqrt (channelOptWeight (n + 1) v (Real.pi / ((n + 1 : ℕ) : ℝ))) ≤
    Real.sqrt (2 * Real.pi) * (2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.sqrt (Real.exp 1 / 4)) ^ (n + 1) +
    72 * Real.sqrt (Real.pi * C0) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) *
      Real.exp (-(1 / 8 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)) +
    K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) *
      (2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))) +
       (2 / ξ) * (((n + 1 : ℕ) : ℝ) ^ (7 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ)))) := by
  intro v K_main_coef
  have hξ : 0 < ξ := by linarith
  set ℓ : ℕ := n + 1
  have hℓR : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  set ν : ℝ := (ℓ : ℝ) + 1 / 2
  have hν_def : ν = (ℓ : ℝ) + 1 / 2 := rfl
  have hν0 : 0 < ν := by linarith
  have hlogν_ge1 : 1 ≤ Real.log ν := by
    have h3 : Real.exp 1 ≤ ν := by have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le hν0).mpr h3
  have h2l_le : 2 * (ℓ : ℝ) + 1 = 2 * ν := by linarith
  have hsqrt_add4 : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      Real.sqrt (a + b + c + d) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by
    intro a b c d ha hb hc hd
    have h2 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
      intro u v hu hv
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
      linarith [mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
    calc Real.sqrt (a + b + c + d)
        ≤ Real.sqrt (a + b + c) + Real.sqrt d := h2 (a + b + c) d (by linarith) hd
      _ ≤ (Real.sqrt (a + b) + Real.sqrt c) + Real.sqrt d := add_le_add (h2 (a + b) c (by linarith) hc) (le_refl _)
      _ ≤ (Real.sqrt a + Real.sqrt b) + Real.sqrt c + Real.sqrt d :=
          add_le_add (add_le_add (h2 a b ha hb) (le_refl _)) (le_refl _)
  let A : ℝ := 2 * Real.pi * (Real.exp 1 / 4) ^ ℓ
  let B_t : ℝ := (1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ)) *
      Real.exp (-(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ))
  let C_t : ℝ := (1296 * Real.pi * C0 * ν ^ (-(41 / 24 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ)) *
      Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ))
  let D_t : ℝ := 36 * ν ^ (-(5 / 3 : ℝ)) * (Real.log ν) ^ (2 / 3 : ℝ) * Real.exp (-(1 / (6 * ξ)) * (ℓ : ℝ))
  have hopt_le4 : channelOptWeight ℓ v (Real.pi / (ℓ : ℝ)) ≤ A + B_t + C_t + D_t :=
    twoBody_floor_large_mode_split hC0 hξ2 hℓ4 hOlv_n
  have hsqrt_4 := le_trans (Real.sqrt_le_sqrt hopt_le4)
    (hsqrt_add4 A B_t C_t D_t (by dsimp only [A]; positivity) (by dsimp only [B_t]; positivity)
      (by dsimp only [C_t]; positivity) (by dsimp only [D_t]; positivity))
  have hA_term : (2 * (ℓ : ℝ) + 1) * Real.sqrt A =
      Real.sqrt (2 * Real.pi) * (2 * (ℓ : ℝ) + 1) * (Real.sqrt (Real.exp 1 / 4)) ^ ℓ := by
    dsimp only [A]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hspow : Real.sqrt ((Real.exp 1 / 4) ^ ℓ) = (Real.sqrt (Real.exp 1 / 4)) ^ ℓ := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
    rw [hspow]; ring
  have hsqrt_1296 : Real.sqrt (1296 * Real.pi * C0) = 36 * Real.sqrt (Real.pi * C0) := by
    rw [show (1296 : ℝ) * Real.pi * C0 = 36 ^ 2 * (Real.pi * C0) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrt_exp_half : ∀ a : ℝ, Real.sqrt (Real.exp a) = Real.exp (a / 2) := fun a => by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]; congr 1; ring
  have hν_le_2l : ν ^ (1 / 6 : ℝ) ≤ 2 ^ (1 / 6 : ℝ) * (ℓ : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow hν0.le (by linarith) (by norm_num)
  have hB_term : (2 * (ℓ : ℝ) + 1) * Real.sqrt B_t ≤
      72 * Real.sqrt (Real.pi * C0) * ν ^ (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)) := by
    have hsqB : Real.sqrt B_t = 36 * Real.sqrt (Real.pi * C0) *
        ν ^ (-(41 / 48 : ℝ)) * (Real.log ν) ^ (1 / 6 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)) := by
      dsimp only [B_t]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        hsqrt_1296, hsqrt_exp_half, Real.sqrt_eq_rpow (ν ^ _), ← Real.rpow_mul hν0.le,
        Real.sqrt_eq_rpow ((Real.log ν) ^ _), ← Real.rpow_mul (by linarith),
        show (-(41 / 24 : ℝ)) * (1 / 2 : ℝ) = -(41 / 48 : ℝ) by norm_num,
        show (1 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 6 by norm_num,
        show -(1 / 4 : ℝ) * ν ^ (2 / 3 : ℝ) / 2 = -(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ) by ring]
    rw [h2l_le, hsqB]
    have hlog_pow : (Real.log ν) ^ (1 / 6 : ℝ) ≤ ν ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith [Real.log_le_sub_one_of_pos hν0]) (by norm_num)
    have hν_comb : ν * (ν ^ (-(41 / 48 : ℝ)) * ν ^ (1 / 6 : ℝ)) ≤ ν ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one ν]
      rw [← Real.rpow_add hν0, ← Real.rpow_add hν0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc 2 * ν * (36 * Real.sqrt (Real.pi * C0) * ν ^ (-(41 / 48 : ℝ)) *
            (Real.log ν) ^ (1 / 6 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)))
        = 72 * Real.sqrt (Real.pi * C0) * (ν * (ν ^ (-(41 / 48 : ℝ)) * (Real.log ν) ^ (1 / 6 : ℝ))) *
            Real.exp (-(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)) := by ring
      _ ≤ 72 * Real.sqrt (Real.pi * C0) * (ν * (ν ^ (-(41 / 48 : ℝ)) * ν ^ (1 / 6 : ℝ))) *
            Real.exp (-(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_pow (by positivity)) hν0.le)
            (by positivity)) (Real.exp_pos _).le
      _ ≤ 72 * Real.sqrt (Real.pi * C0) * ν ^ (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν_comb (by positivity)) (Real.exp_pos _).le
  have hC_term : (2 * (ℓ : ℝ) + 1) * Real.sqrt C_t ≤
      72 * Real.sqrt (Real.pi * C0) * 2 ^ (1 / 6 : ℝ) * (ℓ : ℝ) ^ (1 / 6 : ℝ) *
        (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) := by
    have hsqC : Real.sqrt C_t = 36 * Real.sqrt (Real.pi * C0) *
        ν ^ (-(41 / 48 : ℝ)) * (Real.log ν) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) := by
      dsimp only [C_t]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        hsqrt_1296, hsqrt_exp_half, Real.sqrt_eq_rpow (ν ^ _), ← Real.rpow_mul hν0.le,
        Real.sqrt_eq_rpow ((Real.log ν) ^ _), ← Real.rpow_mul (by linarith),
        show (-(41 / 24 : ℝ)) * (1 / 2 : ℝ) = -(41 / 48 : ℝ) by norm_num,
        show (1 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 6 by norm_num,
        show -(1 / (6 * ξ)) * (ℓ : ℝ) / 2 = -(1 / (12 * ξ)) * (ℓ : ℝ) by ring]
    rw [h2l_le, hsqC]
    have hν_p : ν * ν ^ (-(41 / 48 : ℝ)) ≤ ν ^ (1 / 6 : ℝ) := by
      nth_rw 1 [← Real.rpow_one ν]; rw [← Real.rpow_add hν0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hlog_p : (Real.log ν) ^ (1 / 6 : ℝ) ≤ (Real.log ν) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlogν_ge1 (by norm_num)
    calc 2 * ν * (36 * Real.sqrt (Real.pi * C0) * ν ^ (-(41 / 48 : ℝ)) *
            (Real.log ν) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)))
        = 72 * Real.sqrt (Real.pi * C0) * (ν * ν ^ (-(41 / 48 : ℝ))) *
            (Real.log ν) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) := by ring
      _ ≤ 72 * Real.sqrt (Real.pi * C0) * ν ^ (1 / 6 : ℝ) *
            (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hν_p (by positivity))
            hlog_p (by positivity) (by positivity)) (Real.exp_pos _).le
      _ ≤ 72 * Real.sqrt (Real.pi * C0) * (2 ^ (1 / 6 : ℝ) * (ℓ : ℝ) ^ (1 / 6 : ℝ)) *
            (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hν_le_2l (by positivity)) (by positivity)) (Real.exp_pos _).le
      _ = 72 * Real.sqrt (Real.pi * C0) * 2 ^ (1 / 6 : ℝ) * (ℓ : ℝ) ^ (1 / 6 : ℝ) *
            (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) := by ring
  have hD_term : (2 * (ℓ : ℝ) + 1) * Real.sqrt D_t ≤
      12 * 2 ^ (1 / 6 : ℝ) * (ℓ : ℝ) ^ (1 / 6 : ℝ) *
        (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) := by
    have hsqD : Real.sqrt D_t = 6 * ν ^ (-(5 / 6 : ℝ)) *
        (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) := by
      dsimp only [D_t]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show Real.sqrt 36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        hsqrt_exp_half, Real.sqrt_eq_rpow (ν ^ _), ← Real.rpow_mul hν0.le,
        Real.sqrt_eq_rpow ((Real.log ν) ^ _), ← Real.rpow_mul (by linarith),
        show (-(5 / 3 : ℝ)) * (1 / 2 : ℝ) = -(5 / 6 : ℝ) by norm_num,
        show (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 by norm_num,
        show -(1 / (6 * ξ)) * (ℓ : ℝ) / 2 = -(1 / (12 * ξ)) * (ℓ : ℝ) by ring]
    rw [h2l_le, hsqD]
    have hν_p : ν * ν ^ (-(5 / 6 : ℝ)) = ν ^ (1 / 6 : ℝ) := by
      nth_rw 1 [← Real.rpow_one ν]; rw [← Real.rpow_add hν0]; congr 1; norm_num
    calc 2 * ν * (6 * ν ^ (-(5 / 6 : ℝ)) * (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)))
        = 12 * (ν * ν ^ (-(5 / 6 : ℝ))) * (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) := by ring
      _ = 12 * ν ^ (1 / 6 : ℝ) * (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) := by rw [hν_p]
      _ ≤ 12 * (2 ^ (1 / 6 : ℝ) * (ℓ : ℝ) ^ (1 / 6 : ℝ)) *
            (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hν_le_2l (by norm_num)) (by positivity)) (Real.exp_pos _).le
      _ = 12 * 2 ^ (1 / 6 : ℝ) * (ℓ : ℝ) ^ (1 / 6 : ℝ) *
            (Real.log ν) ^ (1 / 3 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) := by ring
  have hCD : (2 * (ℓ : ℝ) + 1) * Real.sqrt C_t + (2 * (ℓ : ℝ) + 1) * Real.sqrt D_t ≤
      K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) *
        (2 * ((ℓ : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ))) +
         (2 / ξ) * ((ℓ : ℝ) ^ (7 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)))) := by
    have hℓ_p : (ℓ : ℝ) ^ (1 / 6 : ℝ) * ((ℓ : ℝ) / ξ) = (1 / ξ) * (ℓ : ℝ) ^ (7 / 6 : ℝ) := by
      have h1 : (ℓ : ℝ) ^ (1 / 6 : ℝ) * (ℓ : ℝ) = (ℓ : ℝ) ^ (7 / 6 : ℝ) := by
        nth_rw 2 [← Real.rpow_one (ℓ : ℝ)]; rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      calc (ℓ : ℝ) ^ (1 / 6 : ℝ) * ((ℓ : ℝ) / ξ) = (1 / ξ) * ((ℓ : ℝ) ^ (1 / 6 : ℝ) * (ℓ : ℝ)) := by ring
        _ = (1 / ξ) * (ℓ : ℝ) ^ (7 / 6 : ℝ) := by rw [h1]
    have hsumCD : (2 * (ℓ : ℝ) + 1) * Real.sqrt C_t + (2 * (ℓ : ℝ) + 1) * Real.sqrt D_t ≤
        K_main_coef * (ℓ : ℝ) ^ (1 / 6 : ℝ) * (Real.log ν) ^ (1 / 3 : ℝ) *
          Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) := by
      dsimp only [K_main_coef]; linarith [hC_term, hD_term]
    calc _ ≤ K_main_coef * (ℓ : ℝ) ^ (1 / 6 : ℝ) *
            ((Real.log ξ) ^ (1 / 3 : ℝ) * (2 + 2 * ((ℓ : ℝ) / ξ))) *
            Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)) :=
          le_trans hsumCD (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_split (by dsimp only [K_main_coef]; positivity)) (Real.exp_pos _).le)
      _ = K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) *
            (2 * ((ℓ : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ))) +
             2 * ((ℓ : ℝ) ^ (1 / 6 : ℝ) * ((ℓ : ℝ) / ξ)) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ))) := by ring
      _ = K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) *
            (2 * ((ℓ : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ))) +
             (2 / ξ) * ((ℓ : ℝ) ^ (7 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * (ℓ : ℝ)))) := by
          rw [hℓ_p]; ring
  have hmul4 := mul_le_mul_of_nonneg_left hsqrt_4 (show 0 ≤ 2 * (ℓ : ℝ) + 1 by positivity)
  calc (2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.sqrt (channelOptWeight (n + 1) v (Real.pi / ((n + 1 : ℕ) : ℝ)))
      ≤ (2 * (ℓ : ℝ) + 1) * Real.sqrt A + (2 * (ℓ : ℝ) + 1) * Real.sqrt B_t +
          ((2 * (ℓ : ℝ) + 1) * Real.sqrt C_t + (2 * (ℓ : ℝ) + 1) * Real.sqrt D_t) := by linarith
    _ ≤ _ := add_le_add (add_le_add (le_of_eq hA_term) hB_term) hCD

/-- Helper for `(ii-b)`: uniform bound on the dimensionless high-mode tail sum
`ξ^{-3/2} * ∑' n, (2*(n+1)+1) * √(channelOptWeight (n+1) v_{n+1} (π/(n+1))) ≤ C * ξ^{-1/3} * (log ξ)^{1/3}`
for all `ξ ≥ 2`, where `v_ℓ(x) = if x < ℓ then w_ξ^{(G)}(x) / x^2 else 0`. -/
private lemma twoBody_floor_high_tail_bound (hOlver : OlverAiryInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 2 ≤ ξ →
      let v : ℕ → ℝ → ℝ := fun n x =>
        if x < ((n + 1 : ℕ) : ℝ) then planckConductanceWeight ξ x / x ^ 2 else 0
      ξ ^ (-(3 / 2 : ℝ)) *
        (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ)))) ≤
        C * ξ ^ (-(1 / 3 : ℝ)) * (Real.log ξ) ^ (1 / 3 : ℝ) := by
  obtain ⟨L0, C0, hL0, hC0, hOlv⟩ := olver_upper_from_input hOlver (1 / 8) (by norm_num) (by norm_num)
  set L1 : ℕ := max L0 4
  -- Auxiliary summable series independent of ξ:
  have hsum_e4 : Summable (fun n : ℕ =>
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.sqrt (Real.exp 1 / 4)) ^ (n + 1)) := by
    have hr1 : Real.exp 1 / 4 < 1 := by have := Real.exp_one_lt_d9; linarith
    have hsr : Real.sqrt (Real.exp 1 / 4) < 1 := by
      calc Real.sqrt (Real.exp 1 / 4) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hr1
        _ = 1 := Real.sqrt_one
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)])).summable
    have h2 := summable_geometric_of_lt_one (Real.sqrt_nonneg _) hsr
    refine (((h1.mul_left 2).add (h2.mul_left 3)).mul_right (Real.sqrt (Real.exp 1 / 4))).congr fun n => ?_
    rw [pow_succ]; push_cast; ring
  have hsum_sub_exp : Summable (fun n : ℕ =>
      let ν : ℝ := ((n + 1 : ℕ) : ℝ) + 1 / 2
      ν ^ (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_realZeta 2 (by norm_num)).mul_left ((8 ^ 4 : ℝ) * (Nat.factorial 4 : ℝ)))
    set ν : ℝ := ((n + 1 : ℕ) : ℝ) + 1 / 2
    have hν1 : (1 : ℝ) ≤ ν := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; simp only [ν]; push_cast; linarith
    have hν0 : 0 < ν := by linarith
    have hexp := pow_div_factorial_le_exp (show 0 ≤ (1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ) by positivity) 4
    have hpow4 : ((1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)) ^ 4 = (1 / (8 ^ 4 : ℝ)) * ν ^ (8 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (ν ^ (2 / 3 : ℝ)) 4, ← Real.rpow_mul hν0.le]; norm_num
    rw [hpow4] at hexp
    have hfac_pos : (0 : ℝ) < (Nat.factorial 4 : ℝ) := by positivity
    have hexp_inv : Real.exp (-(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)) ≤
        ((8 ^ 4 : ℝ) * (Nat.factorial 4 : ℝ)) * ν ^ (-(8 / 3 : ℝ)) := by
      rw [show -(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ) = -((1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)) by ring,
        Real.exp_neg, Real.rpow_neg hν0.le, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have h1 : ν ^ (8 / 3 : ℝ) ≤ (8 ^ 4 : ℝ) * (Nat.factorial 4 : ℝ) * Real.exp ((1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)) := by
        rw [div_le_iff₀ hfac_pos] at hexp; linarith
      have hne : ν ^ (8 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hν0 _).ne'
      calc (1 : ℝ) = ν ^ (8 / 3 : ℝ) * (ν ^ (8 / 3 : ℝ))⁻¹ := (mul_inv_cancel₀ hne).symm
        _ ≤ ((8 ^ 4 : ℝ) * (Nat.factorial 4 : ℝ) * Real.exp ((1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ))) * (ν ^ (8 / 3 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (8 ^ 4 : ℝ) * (Nat.factorial 4 : ℝ) * (ν ^ (8 / 3 : ℝ))⁻¹ * Real.exp ((1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ)) := by ring
    have hmul : ν ^ (1 / 2 : ℝ) * ν ^ (-(8 / 3 : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hν0]
      calc ν ^ ((1 / 2 : ℝ) + -(8 / 3 : ℝ))
          ≤ ν ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by simp only [ν]; linarith) (by norm_num)
    calc ν ^ (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ν ^ (2 / 3 : ℝ))
        ≤ ν ^ (1 / 2 : ℝ) * (((8 ^ 4 : ℝ) * (Nat.factorial 4 : ℝ)) * ν ^ (-(8 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = (8 ^ 4 : ℝ) * (Nat.factorial 4 : ℝ) * (ν ^ (1 / 2 : ℝ) * ν ^ (-(8 / 3 : ℝ))) := by ring
      _ ≤ (8 ^ 4 : ℝ) * (Nat.factorial 4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  -- Constants for all 4 pieces:
  let K_small : ℝ := ∑ n ∈ Finset.range L1,
    (2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1)))
  let K_e4 : ℝ := Real.sqrt (2 * Real.pi) *
    ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.sqrt (Real.exp 1 / 4)) ^ (n + 1)
  let K_sub1 : ℝ := 72 * Real.sqrt (Real.pi * C0) *
    ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) *
      Real.exp (-(1 / 8 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ))
  let K_main_coef : ℝ := 72 * Real.sqrt (Real.pi * C0) * 2 ^ (1 / 6 : ℝ) + 12 * 2 ^ (1 / 6 : ℝ)
  let G1 : ℝ := Real.exp (1 / 24) * (12 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (7 / 6 : ℝ)
  let G2 : ℝ := Real.exp (1 / 24) * (12 : ℝ) ^ (13 / 6 : ℝ) * Real.Gamma (13 / 6 : ℝ)
  let C_total : ℝ := 2 * (K_small + K_e4 + K_sub1) + K_main_coef * (2 * G1 + 2 * G2) + 1
  have hC_pos : 0 < C_total := by
    have h1 : 0 ≤ K_small := Finset.sum_nonneg fun _ _ => by positivity
    have h2 : 0 ≤ K_e4 := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
    have h3 : 0 ≤ K_sub1 := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
    have h4 : 0 < Real.Gamma (7 / 6 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have h5 : 0 < Real.Gamma (13 / 6 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hG1 : 0 ≤ G1 := by dsimp only [G1]; positivity
    have hG2 : 0 ≤ G2 := by dsimp only [G2]; positivity
    have hKm : 0 ≤ K_main_coef := by dsimp only [K_main_coef]; positivity
    dsimp only [C_total]; nlinarith
  refine ⟨C_total, hC_pos, fun ξ hξ2 => ?_⟩
  intro v
  have hξ : 0 < ξ := by linarith
  have hw_meas : Measurable (planckConductanceWeight ξ) := measurable_planckConductanceWeight ξ
  have hv_meas : ∀ n : ℕ, Measurable (v n) := fun n =>
    Measurable.ite measurableSet_Iio (hw_meas.div (measurable_id.pow_const 2)) measurable_const
  have hv_nn : ∀ n x, 0 < x → 0 ≤ v n x := fun n x hx => by
    dsimp only [v]; split_ifs
    · exact div_nonneg (planckConductanceWeight_pos hξ hx).le (sq_nonneg x)
    · exact le_refl 0
  have hv_bound : ∀ n x, 0 < x → v n x ≤ 9 * x ^ (-(2 : ℤ)) * Real.exp (-(1 / (3 * ξ)) * x) := fun n x hx => by
    dsimp only [v]; split_ifs
    · have h9 := planckConductanceWeight_le_nine_mul_exp hξ hx
      rw [show -x / (3 * ξ) = -(1 / (3 * ξ)) * x by ring] at h9
      rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right h9 (inv_nonneg.mpr (sq_nonneg x))
      linarith
    · positivity
  have hsum_v := (summable_sqrt_and_channelOptWeight_of_exp_decay (by norm_num) (by positivity)
    (Or.inl rfl) (fun n => (hv_meas n).aemeasurable) hv_nn hv_bound).2
  -- Extract Summable of single-polarization sqrt series
  have hsum_v1 : Summable (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ)))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsum_v
    dsimp only [budgetGen]
    have hnn : 0 ≤ Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ))) := Real.sqrt_nonneg _
    have hmul : 0 ≤ (2 * ((n + 1 : ℕ) : ℝ) + 1) := by positivity
    nlinarith
  -- Step A: Small modes n < L1
  have hsmall_n : ∀ n ∈ Finset.range L1,
      (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ))) ≤
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1))) := by
    intro n _
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have hopt := (channelOptWeight_global_le (show 0 ≤ Real.pi / ((n + 1 : ℕ) : ℝ) by positivity)
      (show 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) by positivity)
      (hv_meas n).aemeasurable (hv_nn n) (fun x hx => by
        dsimp only [v]; split_ifs with hlt
        · have h1 := planckConductanceWeight_le_one hξ hx
          have hlead := hankelSq_ge_leading (n + 1) (Nat.succ_pos n) x hx
          have hdd1 : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * (n + 1) - 1) : ℝ) ^ 2 := by
            have : 1 ≤ Nat.doubleFactorial (2 * (n + 1) - 1) :=
              le_trans (Nat.factorial_pos (n + 1)) (factorial_le_doubleFactorial (n + 1) (Nat.succ_pos n))
            have h1' : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * (n + 1) - 1) : ℝ) := by exact_mod_cast this
            nlinarith
          have hH_ge : x ^ (-(2 * ((n + 1 : ℕ) : ℤ) + 2)) ≤ hankelSq (n + 1) x := by
            calc x ^ (-(2 * ((n + 1 : ℕ) : ℤ) + 2))
                = 1 * x ^ (-(2 * ((n + 1 : ℕ) : ℤ) + 2)) := (one_mul _).symm
              _ ≤ (Nat.doubleFactorial (2 * (n + 1) - 1) : ℝ) ^ 2 * x ^ (-(2 * ((n + 1 : ℕ) : ℤ) + 2)) :=
                  mul_le_mul_of_nonneg_right hdd1 (zpow_nonneg hx.le _)
              _ ≤ hankelSq (n + 1) x := hlead
          have hinv_x : (x ^ 2)⁻¹ = x ^ (2 * (n + 1)) * x ^ (-(2 * ((n + 1 : ℕ) : ℤ) + 2)) := by
            conv_rhs => rw [← zpow_natCast, ← zpow_add₀ hx.ne']
            rw [show ((2 * (n + 1) : ℕ) : ℤ) + -(2 * ((n + 1 : ℕ) : ℤ) + 2) = -(2 : ℤ) by push_cast; ring,
              zpow_neg, zpow_ofNat]
          calc planckConductanceWeight ξ x / x ^ 2
              ≤ 1 / x ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg x)
            _ = x ^ (2 * (n + 1)) * x ^ (-(2 * ((n + 1 : ℕ) : ℤ) + 2)) := by rw [one_div, hinv_x]
            _ ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) * hankelSq (n + 1) x :=
                mul_le_mul (pow_le_pow_left₀ hx.le hlt.le _) hH_ge (zpow_nonneg hx.le _) (by positivity)
        · exact mul_nonneg (by positivity) (by unfold hankelSq; positivity))).2.2
    have hdiv : Real.pi / ((n + 1 : ℕ) : ℝ) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by exact_mod_cast Nat.succ_pos n)
    calc channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ))
        ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) * (Real.pi / ((n + 1 : ℕ) : ℝ)) := hopt
      _ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) * Real.pi :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) := by ring
  -- Step B: Large modes n ≥ L1 (so ℓ = n + 1 ≥ max L0 4 ≥ 4)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog_xi_ge : (1 / 2 : ℝ) ≤ Real.log ξ :=
    le_trans hlog2_ge (Real.log_le_log (by norm_num) hξ2)
  have hlog_xi_pos : 0 < Real.log ξ := by linarith
  -- Bound log(ℓ + 1/2)^{1/3} ≤ (log ξ)^{1/3} * (2 + 2 * ℓ / ξ) for all ℓ ≥ 1 and ξ ≥ 2
  have hlog_split : ∀ ℓ : ℕ, 1 ≤ ℓ →
      (Real.log ((ℓ : ℝ) + 1 / 2)) ^ (1 / 3 : ℝ) ≤
        (Real.log ξ) ^ (1 / 3 : ℝ) * (2 + 2 * ((ℓ : ℝ) / ξ)) := by
    intro ℓ hℓ
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hν_le : (ℓ : ℝ) + 1 / 2 ≤ 2 * (ℓ : ℝ) := by linarith
    have hlog_le : Real.log ((ℓ : ℝ) + 1 / 2) ≤ Real.log ξ * (2 + 2 * ((ℓ : ℝ) / ξ)) := by
      have h1 : Real.log ((ℓ : ℝ) + 1 / 2) ≤ Real.log (2 * (ℓ : ℝ)) :=
        Real.log_le_log (by linarith) hν_le
      have h2 : Real.log (2 * (ℓ : ℝ)) = Real.log 2 + Real.log ξ + Real.log ((ℓ : ℝ) / ξ) := by
        rw [Real.log_mul (by norm_num) (by linarith), Real.log_div (by linarith) hξ.ne']; ring
      have h3 : Real.log 2 ≤ Real.log ξ := Real.log_le_log (by norm_num) hξ2
      have h4 : Real.log ((ℓ : ℝ) / ξ) ≤ (ℓ : ℝ) / ξ := by
        linarith [Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (ℓ : ℝ)) hξ)]
      have h5 : (ℓ : ℝ) / ξ ≤ Real.log ξ * (2 * ((ℓ : ℝ) / ξ)) := by nlinarith [div_nonneg (by linarith : (0 : ℝ) ≤ (ℓ : ℝ)) hξ.le]
      linarith
    have hfac_ge1 : (1 : ℝ) ≤ 2 + 2 * ((ℓ : ℝ) / ξ) := by
      have : (0 : ℝ) ≤ (ℓ : ℝ) / ξ := div_nonneg (by linarith) hξ.le
      linarith
    have hpow_le : (2 + 2 * ((ℓ : ℝ) / ξ)) ^ (1 / 3 : ℝ) ≤ 2 + 2 * ((ℓ : ℝ) / ξ) := by
      calc (2 + 2 * ((ℓ : ℝ) / ξ)) ^ (1 / 3 : ℝ)
          ≤ (2 + 2 * ((ℓ : ℝ) / ξ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hfac_ge1 (by norm_num)
        _ = 2 + 2 * ((ℓ : ℝ) / ξ) := Real.rpow_one _
    calc (Real.log ((ℓ : ℝ) + 1 / 2)) ^ (1 / 3 : ℝ)
        ≤ (Real.log ξ * (2 + 2 * ((ℓ : ℝ) / ξ))) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_le (by norm_num)
      _ = (Real.log ξ) ^ (1 / 3 : ℝ) * (2 + 2 * ((ℓ : ℝ) / ξ)) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow hlog_xi_pos.le (by linarith)
      _ ≤ (Real.log ξ) ^ (1 / 3 : ℝ) * (2 + 2 * ((ℓ : ℝ) / ξ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hlarge_n : ∀ n : ℕ, L1 ≤ n →
      (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ))) ≤
      Real.sqrt (2 * Real.pi) * (2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.sqrt (Real.exp 1 / 4)) ^ (n + 1) +
      72 * Real.sqrt (Real.pi * C0) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) *
        Real.exp (-(1 / 8 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)) +
      K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) *
        (2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))) +
         (2 / ξ) * (((n + 1 : ℕ) : ℝ) ^ (7 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ)))) := fun n hn =>
    twoBody_floor_large_mode_bound hC0 hξ2
      (le_trans (le_max_right _ _) (le_trans hn (Nat.le_succ n)))
      (hOlv (n + 1) (le_trans (le_max_left _ _) (le_trans hn (Nat.le_succ n))))
      (hlog_split (n + 1) (Nat.succ_pos n))
  -- Now sum over all n : ℕ (range L1 + tail n + L1)!
  obtain ⟨hsum_g1, hval_g1⟩ := tsum_rpow_mul_exp_neg_le (p := 1 / 6) (β := 1 / (12 * ξ)) (by norm_num) (by positivity)
  obtain ⟨hsum_g2, hval_g2⟩ := tsum_rpow_mul_exp_neg_le (p := 7 / 6) (β := 1 / (12 * ξ)) (by norm_num) (by positivity)
  have hsum_A : Summable (fun n : ℕ => Real.sqrt (2 * Real.pi) * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      (Real.sqrt (Real.exp 1 / 4)) ^ (n + 1)) :=
    (hsum_e4.mul_left (Real.sqrt (2 * Real.pi))).congr fun n => by ring
  have hsum_B : Summable (fun n : ℕ => 72 * Real.sqrt (Real.pi * C0) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) *
      Real.exp (-(1 / 8 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ))) :=
    (hsum_sub_exp.mul_left (72 * Real.sqrt (Real.pi * C0))).congr fun n => by ring
  have hsum_M : Summable (fun n : ℕ => K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) *
      (2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))) +
       (2 / ξ) * (((n + 1 : ℕ) : ℝ) ^ (7 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))))) :=
    ((hsum_g1.mul_left 2).add (hsum_g2.mul_left (2 / ξ))).mul_left (K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ))
  have htsum_M_le : (∑' n : ℕ, K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) *
      (2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))) +
       (2 / ξ) * (((n + 1 : ℕ) : ℝ) ^ (7 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))))) ≤
      K_main_coef * (2 * G1 + 2 * G2) * ξ ^ (7 / 6 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ) := by
    rw [tsum_mul_left, Summable.tsum_add (hsum_g1.mul_left 2) (hsum_g2.mul_left (2 / ξ)),
      tsum_mul_left, tsum_mul_left]
    have hexp24 : Real.exp (1 / (12 * ξ)) ≤ Real.exp (1 / 24) :=
      Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hp76 : (1 / (12 * ξ)) ^ (-((1 / 6 : ℝ) + 1)) = (12 : ℝ) ^ (7 / 6 : ℝ) * ξ ^ (7 / 6 : ℝ) := by
      rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num, Real.rpow_neg (by positivity),
        one_div, Real.inv_rpow (by positivity), inv_inv, Real.mul_rpow (by norm_num) hξ.le]
    have hp136 : (1 / (12 * ξ)) ^ (-((7 / 6 : ℝ) + 1)) = (12 : ℝ) ^ (13 / 6 : ℝ) * ξ ^ (13 / 6 : ℝ) := by
      rw [show (7 / 6 : ℝ) + 1 = 13 / 6 by norm_num, Real.rpow_neg (by positivity),
        one_div, Real.inv_rpow (by positivity), inv_inv, Real.mul_rpow (by norm_num) hξ.le]
    have hξ_div : (2 / ξ) * ξ ^ (13 / 6 : ℝ) = 2 * ξ ^ (7 / 6 : ℝ) := by
      rw [show (2 / ξ) * ξ ^ (13 / 6 : ℝ) = 2 * (ξ ^ (13 / 6 : ℝ) / ξ) by ring]
      congr 1; nth_rw 2 [← Real.rpow_one ξ]; rw [← Real.rpow_sub hξ]; congr 1; norm_num
    have hG1_le : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))) ≤
        G1 * ξ ^ (7 / 6 : ℝ) := by
      have hg_pos : 0 < Real.Gamma (7 / 6 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      calc _ ≤ Real.exp (1 / (12 * ξ)) * (1 / (12 * ξ)) ^ (-((1 / 6 : ℝ) + 1)) * Real.Gamma ((1 / 6 : ℝ) + 1) := hval_g1
        _ ≤ Real.exp (1 / 24) * ((12 : ℝ) ^ (7 / 6 : ℝ) * ξ ^ (7 / 6 : ℝ)) * Real.Gamma (7 / 6 : ℝ) := by
            rw [hp76, show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp24 (by positivity)) hg_pos.le
        _ = G1 * ξ ^ (7 / 6 : ℝ) := by dsimp only [G1]; ring
    have hG2_le : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (7 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))) ≤
        G2 * ξ ^ (13 / 6 : ℝ) := by
      have hg_pos : 0 < Real.Gamma (13 / 6 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      calc _ ≤ Real.exp (1 / (12 * ξ)) * (1 / (12 * ξ)) ^ (-((7 / 6 : ℝ) + 1)) * Real.Gamma ((7 / 6 : ℝ) + 1) := hval_g2
        _ ≤ Real.exp (1 / 24) * ((12 : ℝ) ^ (13 / 6 : ℝ) * ξ ^ (13 / 6 : ℝ)) * Real.Gamma (13 / 6 : ℝ) := by
            rw [hp136, show (7 / 6 : ℝ) + 1 = 13 / 6 by norm_num]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp24 (by positivity)) hg_pos.le
        _ = G2 * ξ ^ (13 / 6 : ℝ) := by dsimp only [G2]; ring
    have hinner : 2 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))) +
        (2 / ξ) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (7 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))) ≤
        (2 * G1 + 2 * G2) * ξ ^ (7 / 6 : ℝ) := by
      calc _ ≤ 2 * (G1 * ξ ^ (7 / 6 : ℝ)) + (2 / ξ) * (G2 * ξ ^ (13 / 6 : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hG1_le (by norm_num))
              (mul_le_mul_of_nonneg_left hG2_le (by positivity))
        _ = 2 * G1 * ξ ^ (7 / 6 : ℝ) + G2 * ((2 / ξ) * ξ ^ (13 / 6 : ℝ)) := by ring
        _ = (2 * G1 + 2 * G2) * ξ ^ (7 / 6 : ℝ) := by rw [hξ_div]; ring
    calc K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) * _
        ≤ K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) * ((2 * G1 + 2 * G2) * ξ ^ (7 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner (by dsimp only [K_main_coef]; positivity)
      _ = K_main_coef * (2 * G1 + 2 * G2) * ξ ^ (7 / 6 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ) := by ring
  have htsum_all : (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
      Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ)))) ≤
      (K_small + K_e4 + K_sub1) + K_main_coef * (2 * G1 + 2 * G2) * ξ ^ (7 / 6 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ) := by
    rw [← hsum_v1.sum_add_tsum_nat_add L1]
    have hsm : (∑ n ∈ Finset.range L1, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ)))) ≤ K_small :=
      Finset.sum_le_sum hsmall_n
    have htail : (∑' n : ℕ, (2 * ((n + L1 + 1 : ℕ) : ℝ) + 1) *
        Real.sqrt (channelOptWeight (n + L1 + 1) (v (n + L1)) (Real.pi / ((n + L1 + 1 : ℕ) : ℝ)))) ≤
        K_e4 + K_sub1 + K_main_coef * (2 * G1 + 2 * G2) * ξ ^ (7 / 6 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ) := by
      have hA' := (summable_nat_add_iff L1).mpr hsum_A
      have hB' := (summable_nat_add_iff L1).mpr hsum_B
      have hM' := (summable_nat_add_iff L1).mpr hsum_M
      have hle := Summable.tsum_le_tsum (fun n => hlarge_n (n + L1) (Nat.le_add_left L1 n))
        ((summable_nat_add_iff L1).mpr hsum_v1) ((hA'.add hB').add hM')
      rw [Summable.tsum_add (hA'.add hB') hM', Summable.tsum_add hA' hB'] at hle
      have hA_le : (∑' n : ℕ, Real.sqrt (2 * Real.pi) * (2 * ((n + L1 + 1 : ℕ) : ℝ) + 1) *
          (Real.sqrt (Real.exp 1 / 4)) ^ (n + L1 + 1)) ≤ K_e4 := by
        have h := hsum_A.sum_add_tsum_nat_add L1
        have hnn : 0 ≤ ∑ n ∈ Finset.range L1, Real.sqrt (2 * Real.pi) * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (Real.exp 1 / 4)) ^ (n + 1) := Finset.sum_nonneg fun _ _ => by positivity
        have heq : (∑' n : ℕ, Real.sqrt (2 * Real.pi) * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (Real.exp 1 / 4)) ^ (n + 1)) = K_e4 := by
          dsimp only [K_e4]; rw [← tsum_mul_left]; exact tsum_congr fun n => by ring
        linarith
      have hB_le : (∑' n : ℕ, 72 * Real.sqrt (Real.pi * C0) * (((n + L1 + 1 : ℕ) : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) *
          Real.exp (-(1 / 8 : ℝ) * (((n + L1 + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ))) ≤ K_sub1 := by
        have h := hsum_B.sum_add_tsum_nat_add L1
        have hnn : 0 ≤ ∑ n ∈ Finset.range L1, 72 * Real.sqrt (Real.pi * C0) *
            (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) *
            Real.exp (-(1 / 8 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have heq : (∑' n : ℕ, 72 * Real.sqrt (Real.pi * C0) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) *
            Real.exp (-(1 / 8 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ (2 / 3 : ℝ))) = K_sub1 := by
          dsimp only [K_sub1]; rw [← tsum_mul_left]; exact tsum_congr fun n => by ring
        linarith
      have hM_le : (∑' n : ℕ, K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) *
          (2 * (((n + L1 + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + L1 + 1 : ℕ) : ℝ))) +
           (2 / ξ) * (((n + L1 + 1 : ℕ) : ℝ) ^ (7 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + L1 + 1 : ℕ) : ℝ))))) ≤
          K_main_coef * (2 * G1 + 2 * G2) * ξ ^ (7 / 6 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ) := by
        have h := hsum_M.sum_add_tsum_nat_add L1
        have hnn : 0 ≤ ∑ n ∈ Finset.range L1, K_main_coef * (Real.log ξ) ^ (1 / 3 : ℝ) *
            (2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ))) +
             (2 / ξ) * (((n + 1 : ℕ) : ℝ) ^ (7 / 6 : ℝ) * Real.exp (-(1 / (12 * ξ)) * ((n + 1 : ℕ) : ℝ)))) :=
          Finset.sum_nonneg fun _ _ => by dsimp only [K_main_coef]; positivity
        linarith [htsum_M_le]
      linarith
    linarith
  -- Multiply by ξ^{-3/2} and absorb constant term into ξ^{-1/3} * (log ξ)^{1/3} (since ξ ≥ 2 → 1 ≤ 2 * ξ^{7/6} * (log ξ)^{1/3})
  have h1_le : (1 : ℝ) ≤ 2 * ξ ^ (7 / 6 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ) := by
    have hξ76 : (2 : ℝ) ≤ ξ ^ (7 / 6 : ℝ) := by
      calc (2 : ℝ) ≤ ξ := hξ2
        _ = ξ ^ (1 : ℝ) := (Real.rpow_one ξ).symm
        _ ≤ ξ ^ (7 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hlog13 : (1 / 2 : ℝ) ≤ (Real.log ξ) ^ (1 / 3 : ℝ) := by
      have h1 : (1 / 8 : ℝ) ≤ Real.log ξ := by linarith
      calc (1 / 2 : ℝ) = (1 / 8 : ℝ) ^ (1 / 3 : ℝ) := by
            rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (Real.log ξ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    nlinarith
  have hξ_comb : ξ ^ (-(3 / 2 : ℝ)) * ξ ^ (7 / 6 : ℝ) = ξ ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hξ]; congr 1; norm_num
  have hKnn : 0 ≤ K_small + K_e4 + K_sub1 := by
    have h1 : 0 ≤ K_small := Finset.sum_nonneg fun _ _ => by positivity
    have h2 : 0 ≤ K_e4 := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
    have h3 : 0 ≤ K_sub1 := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
    linarith
  calc ξ ^ (-(3 / 2 : ℝ)) *
          (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ))))
      ≤ ξ ^ (-(3 / 2 : ℝ)) *
          ((K_small + K_e4 + K_sub1) * (2 * ξ ^ (7 / 6 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ)) +
            K_main_coef * (2 * G1 + 2 * G2) * ξ ^ (7 / 6 : ℝ) * (Real.log ξ) ^ (1 / 3 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (le_trans htsum_all (add_le_add ?_ (le_refl _))) (by positivity)
        nlinarith
    _ = (2 * (K_small + K_e4 + K_sub1) + K_main_coef * (2 * G1 + 2 * G2)) *
          (ξ ^ (-(3 / 2 : ℝ)) * ξ ^ (7 / 6 : ℝ)) * (Real.log ξ) ^ (1 / 3 : ℝ) := by ring
    _ ≤ C_total * ξ ^ (-(1 / 3 : ℝ)) * (Real.log ξ) ^ (1 / 3 : ℝ) := by
        rw [hξ_comb]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
        dsimp only [C_total]; nlinarith

/-- Helper: `(log b / b)^{1/3} ≤ 2^{1/3} * (log a / a)^{1/3}` for all `2 ≤ a ≤ b`. -/
private lemma rpow_log_div_le_of_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b ^ (-(1 / 3 : ℝ)) * (Real.log b) ^ (1 / 3 : ℝ) ≤
      2 ^ (1 / 3 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  -- First show Real.log b / b ≤ 2 * (Real.log a / a)
  have hlog_div : Real.log b / b ≤ 2 * (Real.log a / a) := by
    by_cases hae : Real.exp 1 ≤ a
    · -- On [e, ∞), x ↦ log x / x is antitone
      have hanti : AntitoneOn (fun x : ℝ => Real.log x / x) (Ici (Real.exp 1)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 1)) ?_ ?_ ?_
        · exact (Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hx)).div
            continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hx))
        · intro x hx
          rw [interior_Ici] at hx
          have hx0 : 0 < x := lt_trans (Real.exp_pos 1) hx
          have hd : HasDerivAt (fun t : ℝ => Real.log t / t) ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x :=
            (Real.hasDerivAt_log hx0.ne').div (hasDerivAt_id' x) hx0.ne'
          exact hd.differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hx0 : 0 < x := lt_trans (Real.exp_pos 1) hx
          have hd : HasDerivAt (fun t : ℝ => Real.log t / t) ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x :=
            (Real.hasDerivAt_log hx0.ne').div (hasDerivAt_id' x) hx0.ne'
          rw [hd.deriv, inv_mul_cancel₀ hx0.ne', mul_one]
          have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx.le
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)
      have hle := hanti hae (le_trans hae hab) hab
      have hnn : 0 ≤ Real.log a / a := div_nonneg (Real.log_nonneg (by linarith)) ha0.le
      linarith
    · -- When 2 ≤ a < e: log b / b ≤ 1 / e (since log(b/e) ≤ b/e - 1 → log b ≤ b/e)
      -- while 2 * (log a / a) ≥ 2 * (log 2 / e) ≥ 1 / e (since 2 * log 2 > 1)!
      push Not at hae
      have hbe : Real.log b / b ≤ (Real.exp 1)⁻¹ := by
        have h1 : Real.log (b / Real.exp 1) ≤ b / Real.exp 1 - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hb0 (Real.exp_pos 1))
        rw [Real.log_div hb0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
        rw [div_le_iff₀ hb0]
        have : Real.log b ≤ b * (Real.exp 1)⁻¹ := by
          rw [← div_eq_mul_inv]; linarith
        linarith
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hlog_a : (1 / 2 : ℝ) < Real.log a := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) ha)
      have h2a : (Real.exp 1)⁻¹ ≤ 2 * (Real.log a / a) := by
        rw [show 2 * (Real.log a / a) = (2 * Real.log a) / a by ring, inv_eq_one_div,
          div_le_div_iff₀ (Real.exp_pos 1) ha0]
        nlinarith [Real.exp_pos 1]
      linarith
  have hrew_a : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) = (Real.log a / a) ^ (1 / 3 : ℝ) := by
    rw [Real.div_rpow (Real.log_nonneg (by linarith)) ha0.le, Real.rpow_neg ha0.le, inv_mul_eq_div]
  have hrew_b : b ^ (-(1 / 3 : ℝ)) * (Real.log b) ^ (1 / 3 : ℝ) = (Real.log b / b) ^ (1 / 3 : ℝ) := by
    rw [Real.div_rpow (Real.log_nonneg (by linarith)) hb0.le, Real.rpow_neg hb0.le, inv_mul_eq_div]
  rw [hrew_a, hrew_b, ← Real.mul_rpow (by norm_num) (div_nonneg (Real.log_nonneg (by linarith)) ha0.le)]
  exact Real.rpow_le_rpow (div_nonneg (Real.log_nonneg (by linarith)) hb0.le) hlog_div (by norm_num)

/-- Part (ii-b2): Uniform macroscopic recovery at `L_j(k) = ⌊k R_j⌋`. -/
private lemma theorem_5_iib_recovery (hOlver : OlverAiryInput) :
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
            1 + C * ξmin ^ (-(1 / 3 : ℝ)) * (Real.log ξmin) ^ (1 / 3 : ℝ) := by
  obtain ⟨C_tail, hC_tail, htail_bound⟩ := twoBody_floor_high_tail_bound hOlver
  -- Single-body constant: low-mode remainder ≤ √(120 * 243 / π^4) * ξ^{-1/2}, high-mode tail ≤ 2 * √(15/(4π^4)) * C_tail * ξ^{-1/3} (log ξ)^{1/3}
  let C_low : ℝ := 2 * Real.sqrt (120 * 243 / Real.pi ^ 4)
  let C_hi : ℝ := 2 * Real.sqrt (15 / (4 * Real.pi ^ 4)) * C_tail
  let C_single : ℝ := C_low + C_hi
  let C_1 : ℝ := 2 ^ (1 / 3 : ℝ) * C_single
  let C_final : ℝ := 2 * C_1 + C_1 ^ 2 + 1
  have hC_single_pos : 0 < C_single := by
    dsimp only [C_single, C_low, C_hi]; positivity
  have hC_final_pos : 0 < C_final := by
    dsimp only [C_final, C_1]; positivity
  -- Single-body recovery lemma: twoBodyJHalf ≤ J0 * (1 + C_single * ξ^{-1/3} * (log ξ)^{1/3})
  have hsingle : ∀ (R hbar kB c T1 T2 : ℝ) (B : ℕ → Polarization → ℝ),
      0 < R → 0 < hbar → 0 < kB → 0 < c → 0 ≤ T2 → T2 < T1 →
      (B = budgetGen ∨ B = budgetNonMag) →
      2 ≤ thermalSize R kB T1 hbar c →
      twoBodyJHalf R hbar kB c T1 T2 B (fun k : ℝ => Nat.floor (k * R)) ≤
        Real.sqrt (8 * Real.pi * R ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) *
          (1 + C_single * thermalSize R kB T1 hbar c ^ (-(1 / 3 : ℝ)) *
            (Real.log (thermalSize R kB T1 hbar c)) ^ (1 / 3 : ℝ)) := by
    intro R hbar kB c T1 T2 B hR hhbar hkB hc hT2 hT hB hξ2
    have hT1 : 0 < T1 := lt_of_le_of_lt hT2 hT
    set ξ : ℝ := thermalSize R kB T1 hbar c
    have hξ : 0 < ξ := by linarith
    set J0_sq : ℝ := 8 * Real.pi * R ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)
    have hT4_pos : 0 < T1 ^ 4 - T2 ^ 4 := by
      have : T1 ^ 4 - T2 ^ 4 = (T1 - T2) * (T1 ^ 3 + T1 ^ 2 * T2 + T1 * T2 ^ 2 + T2 ^ 3) := by ring
      rw [this]; exact mul_pos (by linarith) (by positivity)
    have hσ_pos : 0 < stefanBoltzmannConst kB hbar c := by unfold stefanBoltzmannConst; positivity
    have hJ0_sq_pos : 0 < J0_sq := by simp only [J0_sq]; positivity
    have hJ0_pos : 0 < Real.sqrt J0_sq := Real.sqrt_pos.mpr hJ0_sq_pos
    -- 1. Low-mode integral bound: I_low ≤ J0_sq * (1 + (120 * 243 / π^4) / ξ)
    have hIlow_le : Real.sqrt (∫ ω in Ioi (0 : ℝ), twoBodyDensity hbar kB c T1 T2 ω *
        ((2 * ((Nat.floor ((ω / c) * R) : ℕ) : ℝ) * (((Nat.floor ((ω / c) * R) : ℕ) : ℝ) + 2)) ^ 2)) ≤
        Real.sqrt J0_sq * (1 + C_low * ξ ^ (-(1 / 3 : ℝ)) * (Real.log ξ) ^ (1 / 3 : ℝ)) := by
      have hlead_int : IntegrableOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω * (4 * ((ω / c) * R) ^ 4)) (Ioi (0 : ℝ)) ∧
          (∫ ω in Ioi (0 : ℝ), twoBodyDensity hbar kB c T1 T2 ω * (4 * ((ω / c) * R) ^ 4)) = J0_sq := by
        obtain ⟨hi1, he1⟩ := integral_sq_mul_modalEnergy hhbar hkB hT1.le
        obtain ⟨hi2, he2⟩ := integral_sq_mul_modalEnergy hhbar hkB hT2
        have hrew : EqOn (fun ω : ℝ => twoBodyDensity hbar kB c T1 T2 ω * (4 * ((ω / c) * R) ^ 4))
            (fun ω : ℝ => (2 * R ^ 4 / (Real.pi * c ^ 2)) *
              (ω ^ 2 * modalEnergy hbar kB T1 ω - ω ^ 2 * modalEnergy hbar kB T2 ω)) (Ioi (0 : ℝ)) := by
          intro ω hω
          unfold twoBodyDensity
          field_simp [(Set.mem_Ioi.mp hω).ne', hc.ne', Real.pi_pos.ne']
          ring
        have hsub_int : IntegrableOn (fun ω : ℝ => ω ^ 2 * modalEnergy hbar kB T1 ω - ω ^ 2 * modalEnergy hbar kB T2 ω) (Ioi (0 : ℝ)) :=
          hi1.sub hi2
        refine ⟨IntegrableOn.congr_fun (hsub_int.const_mul _) hrew.symm measurableSet_Ioi, ?_⟩
        rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, integral_sub hi1 hi2, he1, he2]
        simp only [J0_sq, stefanBoltzmannConst]
        field_simp [hhbar.ne', hc.ne', Real.pi_pos.ne']
        ring
      -- Remainder term: for (ω/c)*R ≥ 1, (2*⌊x⌋*(⌊x⌋+2))^2 ≤ 4*x^4 + 32*x^3
      have hrem_int : IntegrableOn (fun ω : ℝ =>
          (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) * ((R / c) * (((R / c) * ω) * planckConductanceWeight ξ ((R / c) * ω))))
          (Ioi (0 : ℝ)) := by
        have hcomp := (integrableOn_Ioi_comp_mul_left_iff
          (fun x : ℝ => x * planckConductanceWeight ξ x) 0 (div_pos hR hc)).mpr
          (by simpa [mul_zero] using (integral_planckConductanceWeight_mul_id hξ).1)
        exact (hcomp.const_mul (R / c)).const_mul (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3))
      have hrem_le : (∫ ω in Ioi (0 : ℝ),
          (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) * ((R / c) * (((R / c) * ω) * planckConductanceWeight ξ ((R / c) * ω)))) ≤
          J0_sq * ((120 * 243 / Real.pi ^ 4) / ξ) := by
        rw [integral_const_mul, integral_const_mul]
        have hsub := integral_comp_mul_left_Ioi (fun x : ℝ => x * planckConductanceWeight ξ x) 0 (div_pos hR hc)
        rw [mul_zero, smul_eq_mul] at hsub
        rw [hsub]
        have hrc_cancel : (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) * ((R / c) * ((R / c)⁻¹ * ∫ x in Ioi (0 : ℝ), x * planckConductanceWeight ξ x)) =
            (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) * ∫ x in Ioi (0 : ℝ), x * planckConductanceWeight ξ x := by
          rw [← mul_assoc (R / c), mul_inv_cancel₀ (div_pos hR hc).ne', one_mul]
        rw [hrc_cancel]
        have h1 := (integral_planckConductanceWeight_mul_id hξ).2
        calc (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) * ∫ x in Ioi (0 : ℝ), x * planckConductanceWeight ξ x
            ≤ (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) * (243 * ξ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = J0_sq * ((120 * 243 / Real.pi ^ 4) / ξ) := by
              field_simp [Real.pi_pos.ne', hξ.ne']
      have hpt_low : ∀ ω ∈ Ioi (0 : ℝ),
          twoBodyDensity hbar kB c T1 T2 ω *
            ((2 * ((Nat.floor ((ω / c) * R) : ℕ) : ℝ) * (((Nat.floor ((ω / c) * R) : ℕ) : ℝ) + 2)) ^ 2) ≤
          twoBodyDensity hbar kB c T1 T2 ω * (4 * ((ω / c) * R) ^ 4) +
            (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) * ((R / c) * (((R / c) * ω) * planckConductanceWeight ξ ((R / c) * ω))) := by
        intro ω hω
        have hω0 : 0 < ω := hω
        have hρ0 := (twoBodyDensity_properties hhbar hkB hc hT2 hT).2.1 ω hω0
        set x : ℝ := (ω / c) * R
        have hx0 : 0 < x := by simp only [x]; positivity
        by_cases hx1 : x < 1
        · have hfl0 : Nat.floor x = 0 := Nat.floor_eq_zero.mpr hx1
          rw [hfl0]; simp only [Nat.cast_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          have h1 : 0 ≤ twoBodyDensity hbar kB c T1 T2 ω * (4 * x ^ 4) := by positivity
          have h2 : 0 ≤ (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) *
              ((R / c) * (((R / c) * ω) * planckConductanceWeight ξ ((R / c) * ω))) :=
            mul_nonneg (by positivity) (mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (planckConductanceWeight_pos hξ (by positivity)).le))
          linarith
        · push Not at hx1
          have hfl_le : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith)
          have hfl_nn : (0 : ℝ) ≤ ((Nat.floor x : ℕ) : ℝ) := Nat.cast_nonneg _
          have hsq : (2 * ((Nat.floor x : ℕ) : ℝ) * (((Nat.floor x : ℕ) : ℝ) + 2)) ^ 2 ≤ 4 * x ^ 4 + 32 * x ^ 3 := by
            have h1 : 2 * ((Nat.floor x : ℕ) : ℝ) * (((Nat.floor x : ℕ) : ℝ) + 2) ≤ 2 * x ^ 2 + 4 * x := by nlinarith
            have h1_nn : 0 ≤ 2 * ((Nat.floor x : ℕ) : ℝ) * (((Nat.floor x : ℕ) : ℝ) + 2) :=
              mul_nonneg (mul_nonneg (by norm_num) hfl_nn) (by linarith)
            have h2 : (2 * x ^ 2 + 4 * x) ^ 2 = 4 * x ^ 4 + 16 * x ^ 3 + 16 * x ^ 2 := by ring
            have h3 : 16 * x ^ 2 ≤ 16 * x ^ 3 := by nlinarith
            nlinarith
          have hrat := twoBodyDensity_div_J0_sq hR hhbar hkB hc hT2 hT hx0
          have harg_w : c * x / R = ω := by simp only [x]; field_simp [hR.ne', hc.ne']
          rw [harg_w] at hrat
          have hρ_le : twoBodyDensity hbar kB c T1 T2 ω * (32 * x ^ 3) ≤
              (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) * ((R / c) * (((R / c) * ω) * planckConductanceWeight ξ ((R / c) * ω))) := by
            have h1 : (c / R) * twoBodyDensity hbar kB c T1 T2 ω ≤
                J0_sq * (15 / (4 * Real.pi ^ 4 * ξ ^ 3) * (planckConductanceWeight ξ x / x ^ 2)) := by
              have h' := (div_le_iff₀ hJ0_sq_pos).mp hrat
              conv_rhs at h' => rw [mul_comm]
              exact h'
            have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (R / c) * (32 * x ^ 3) by positivity)
            have hLHS : (c / R) * twoBodyDensity hbar kB c T1 T2 ω * ((R / c) * (32 * x ^ 3)) =
                twoBodyDensity hbar kB c T1 T2 ω * (32 * x ^ 3) := by field_simp [hR.ne', hc.ne']
            have hRHS : J0_sq * (15 / (4 * Real.pi ^ 4 * ξ ^ 3) * (planckConductanceWeight ξ x / x ^ 2)) *
                ((R / c) * (32 * x ^ 3)) =
                (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) * ((R / c) * (((R / c) * ω) * planckConductanceWeight ξ ((R / c) * ω))) := by
              have hx_eq : (R / c) * ω = x := by simp only [x]; ring
              rw [hx_eq]
              field_simp [hR.ne', hc.ne', Real.pi_pos.ne', hξ.ne', hx0.ne']
              ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left hsq hρ0.le
          linarith
      have hsum_int : IntegrableOn (fun ω : ℝ =>
          twoBodyDensity hbar kB c T1 T2 ω * (4 * ((ω / c) * R) ^ 4) +
            (120 * J0_sq / (Real.pi ^ 4 * ξ ^ 3)) * ((R / c) * (((R / c) * ω) * planckConductanceWeight ξ ((R / c) * ω))))
          (Ioi (0 : ℝ)) := hlead_int.1.add hrem_int
      have hmono := setIntegral_mono_on (twoBody_floor_admissible R hbar kB c T1 T2 hR hhbar hkB hc hT2 hT)
        hsum_int measurableSet_Ioi hpt_low
      rw [integral_add hlead_int.1 hrem_int, hlead_int.2] at hmono
      have hIlow_sq : (∫ ω in Ioi (0 : ℝ), twoBodyDensity hbar kB c T1 T2 ω *
          ((2 * ((Nat.floor ((ω / c) * R) : ℕ) : ℝ) * (((Nat.floor ((ω / c) * R) : ℕ) : ℝ) + 2)) ^ 2)) ≤
          J0_sq * (1 + (120 * 243 / Real.pi ^ 4) / ξ) := by linarith
      have hsqrt_1 : Real.sqrt (1 + (120 * 243 / Real.pi ^ 4) / ξ) ≤
          1 + Real.sqrt ((120 * 243 / Real.pi ^ 4) / ξ) := by
        rw [← Real.sqrt_sq (add_nonneg zero_le_one (Real.sqrt_nonneg _))]
        refine Real.sqrt_le_sqrt ?_
        rw [add_sq, one_pow, Real.sq_sqrt (by positivity)]
        linarith [Real.sqrt_nonneg ((120 * 243 / Real.pi ^ 4) / ξ)]
      have hξ_half : Real.sqrt (1 / ξ) ≤ 2 * ξ ^ (-(1 / 3 : ℝ)) * (Real.log ξ) ^ (1 / 3 : ℝ) := by
        have h1 : Real.sqrt (1 / ξ) = ξ ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hξ.le, ← Real.rpow_neg hξ.le]
        have h2 : ξ ^ (-(1 / 2 : ℝ)) ≤ ξ ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hlog13 : (1 / 2 : ℝ) ≤ (Real.log ξ) ^ (1 / 3 : ℝ) := by
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
          have hlogξ : (1 / 8 : ℝ) ≤ Real.log ξ := le_trans (by norm_num) (le_trans hlog2 (Real.log_le_log (by norm_num) hξ2))
          calc (1 / 2 : ℝ) = (1 / 8 : ℝ) ^ (1 / 3 : ℝ) := by
                rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (Real.log ξ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hlogξ (by norm_num)
        rw [h1]; nlinarith [Real.rpow_pos_of_pos hξ (-(1 / 3 : ℝ))]
      calc Real.sqrt (∫ ω in Ioi (0 : ℝ), twoBodyDensity hbar kB c T1 T2 ω *
              ((2 * ((Nat.floor ((ω / c) * R) : ℕ) : ℝ) * (((Nat.floor ((ω / c) * R) : ℕ) : ℝ) + 2)) ^ 2))
          ≤ Real.sqrt (J0_sq * (1 + (120 * 243 / Real.pi ^ 4) / ξ)) := Real.sqrt_le_sqrt hIlow_sq
        _ = Real.sqrt J0_sq * Real.sqrt (1 + (120 * 243 / Real.pi ^ 4) / ξ) := Real.sqrt_mul hJ0_sq_pos.le _
        _ ≤ Real.sqrt J0_sq * (1 + Real.sqrt ((120 * 243 / Real.pi ^ 4) / ξ)) :=
            mul_le_mul_of_nonneg_left hsqrt_1 hJ0_pos.le
        _ ≤ Real.sqrt J0_sq * (1 + C_low * ξ ^ (-(1 / 3 : ℝ)) * (Real.log ξ) ^ (1 / 3 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) ?_) hJ0_pos.le
            rw [div_eq_mul_one_div, Real.sqrt_mul (by positivity)]
            have := mul_le_mul_of_nonneg_left hξ_half (Real.sqrt_nonneg (120 * 243 / Real.pi ^ 4))
            dsimp only [C_low]; linarith
    -- 2. High-mode tail bound via twoBody_floor_high_tail_bound!
    let v : ℕ → ℝ → ℝ := fun n x =>
      if x < ((n + 1 : ℕ) : ℝ) then planckConductanceWeight ξ x / x ^ 2 else 0
    have hch_cmp : ∀ (n : ℕ) (p : Polarization),
        channelOptWeight (n + 1)
          (fun x : ℝ => if Nat.floor (x / R * R) < n + 1 then
            (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
          (B (n + 1) p) ≤
        (J0_sq * (15 / (4 * Real.pi ^ 4 * ξ ^ 3))) *
          channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ)) := by
      intro n p
      have hBp := (budget_pos hB (n + 1) (Nat.succ_pos n) p).le
      have hB_le := budget_le_pi_div hB (n + 1) (Nat.succ_pos n) p
      set sc : ℝ := J0_sq * (15 / (4 * Real.pi ^ 4 * ξ ^ 3))
      have hsc_pos : 0 < sc := by simp only [sc]; positivity
      unfold channelOptWeight
      refine csSup_le ⟨0, fun _ => 0, zero_isFeasibleSpectrum (n + 1) hBp, by simp, by simp⟩ ?_
      rintro _ ⟨e, he, hint_e, rfl⟩
      have he_pi : IsFeasibleSpectrum (n + 1) (Real.pi / ((n + 1 : ℕ) : ℝ)) e :=
        ⟨he.1, he.2.1, he.2.2.1, le_trans he.2.2.2 hB_le⟩
      have hv_meas_n : Measurable (v n) :=
        Measurable.ite measurableSet_Iio ((measurable_planckConductanceWeight ξ).div (measurable_id.pow_const 2))
          measurable_const
      have hv_nn_n : ∀ x, 0 < x → 0 ≤ v n x := fun x hx => by
        dsimp only [v]; split_ifs
        · exact div_nonneg (planckConductanceWeight_pos hξ hx).le (sq_nonneg x)
        · exact le_refl 0
      have hv_bd_n : ∀ x, 0 < x → v n x ≤ 9 * x ^ (-(2 : ℤ)) * Real.exp (-(1 / (3 * ξ)) * x) := fun x hx => by
        dsimp only [v]; split_ifs
        · have h9 := planckConductanceWeight_le_nine_mul_exp hξ hx
          rw [show -x / (3 * ξ) = -(1 / (3 * ξ)) * x by ring] at h9
          rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
          have := mul_le_mul_of_nonneg_right h9 (inv_nonneg.mpr (sq_nonneg x))
          linarith
        · positivity
      have hv_opt := (channelOptWeight_exp_decay (by norm_num) (by positivity) hv_meas_n.aemeasurable
        hv_nn_n hv_bd_n (n + 1) (Nat.succ_pos n) (by positivity)).1 e he_pi
      have hle_int : (∫ x in Ioi (0 : ℝ), (if Nat.floor (x / R * R) < n + 1 then
            (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0) * e x) ≤
          sc * (∫ x in Ioi (0 : ℝ), v n x * e x) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_ae_restrict hint_e (hv_opt.1.const_mul sc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi, he.2.1] with x hx ⟨he0, _⟩
        have hx0 : 0 < x := hx
        rw [div_mul_cancel₀ x hR.ne']
        have hfl_iff : Nat.floor x < n + 1 ↔ x < ((n + 1 : ℕ) : ℝ) := Nat.floor_lt hx0.le
        dsimp only [v]
        by_cases hlt : x < ((n + 1 : ℕ) : ℝ)
        · have hfl : Nat.floor x < n + 1 := hfl_iff.mpr hlt
          rw [ite_eq_left_iff.mpr fun h => (h hfl).elim, ite_eq_left_iff.mpr fun h => (h hlt).elim]
          have hrat := (div_le_iff₀ hJ0_sq_pos).mp (twoBodyDensity_div_J0_sq hR hhbar hkB hc hT2 hT hx0)
          have hle_w : (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) ≤
              sc * (planckConductanceWeight ξ x / x ^ 2) := by
            simp only [sc, ξ]; linarith
          calc (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) * e x
              ≤ sc * (planckConductanceWeight ξ x / x ^ 2) * e x := mul_le_mul_of_nonneg_right hle_w he0
            _ = sc * (planckConductanceWeight ξ x / x ^ 2 * e x) := by ring
        · have hnfl : ¬ Nat.floor x < n + 1 := fun h => hlt (hfl_iff.mp h)
          rw [ite_eq_right_iff.mpr fun h => (hnfl h).elim, ite_eq_right_iff.mpr fun h => (hlt h).elim]
          simp
      exact le_trans hle_int (mul_le_mul_of_nonneg_left hv_opt.2 hsc_pos.le)
    have htail_sum_le :
        (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (Real.sqrt (channelOptWeight (n + 1)
              (fun x : ℝ => if Nat.floor (x / R * R) < n + 1 then
                (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
              (B (n + 1) Polarization.TM)) +
           Real.sqrt (channelOptWeight (n + 1)
              (fun x : ℝ => if Nat.floor (x / R * R) < n + 1 then
                (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
              (B (n + 1) Polarization.TE)))) ≤
        Real.sqrt J0_sq * (C_hi * ξ ^ (-(1 / 3 : ℝ)) * (Real.log ξ) ^ (1 / 3 : ℝ)) := by
      have hterm_le : ∀ n : ℕ,
          (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (n + 1)
                (fun x : ℝ => if Nat.floor (x / R * R) < n + 1 then
                  (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
                (B (n + 1) Polarization.TM)) +
             Real.sqrt (channelOptWeight (n + 1)
                (fun x : ℝ => if Nat.floor (x / R * R) < n + 1 then
                  (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
                (B (n + 1) Polarization.TE))) ≤
          (Real.sqrt J0_sq * (2 * Real.sqrt (15 / (4 * Real.pi ^ 4))) * ξ ^ (-(3 / 2 : ℝ))) *
            ((2 * ((n + 1 : ℕ) : ℝ) + 1) *
              Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ)))) := by
        intro n
        have h1 := Real.sqrt_le_sqrt (hch_cmp n Polarization.TM)
        have h2 := Real.sqrt_le_sqrt (hch_cmp n Polarization.TE)
        have hsq_sc : Real.sqrt (J0_sq * (15 / (4 * Real.pi ^ 4 * ξ ^ 3))) =
            Real.sqrt J0_sq * Real.sqrt (15 / (4 * Real.pi ^ 4)) * ξ ^ (-(3 / 2 : ℝ)) := by
          rw [show 15 / (4 * Real.pi ^ 4 * ξ ^ 3) = (15 / (4 * Real.pi ^ 4)) * (ξ ^ 3)⁻¹ by
              field_simp [Real.pi_pos.ne', hξ.ne'],
            Real.sqrt_mul hJ0_sq_pos.le ((15 / (4 * Real.pi ^ 4)) * (ξ ^ 3)⁻¹),
            Real.sqrt_mul (show 0 ≤ 15 / (4 * Real.pi ^ 4) by positivity) (ξ ^ 3)⁻¹,
            Real.sqrt_eq_rpow ((ξ ^ 3)⁻¹), ← Real.rpow_natCast ξ 3, ← Real.rpow_neg hξ.le,
            ← Real.rpow_mul hξ.le]
          rw [mul_assoc]; congr 2; norm_num
        rw [Real.sqrt_mul (by positivity), hsq_sc] at h1 h2
        have hmul := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 by positivity)
        linarith
      -- Need Summable of RHS (and LHS via twoBody_single_L2 or direct comparison!)
      have hv_sum : Summable (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ)))) := by
        have h2 := (summable_sqrt_and_channelOptWeight_of_exp_decay (C0 := 9) (α := 1 / (3 * ξ))
          (by norm_num) (by positivity) (Or.inl rfl)
          (fun n => (Measurable.ite measurableSet_Iio ((measurable_planckConductanceWeight ξ).div (measurable_id.pow_const 2))
            measurable_const).aemeasurable)
          (fun n x hx => by
            change 0 ≤ if x < ((n + 1 : ℕ) : ℝ) then planckConductanceWeight ξ x / x ^ 2 else 0
            split_ifs
            · exact div_nonneg (planckConductanceWeight_pos hξ hx).le (sq_nonneg x)
            · exact le_refl 0)
          (fun n x hx => by
            change (if x < ((n + 1 : ℕ) : ℝ) then planckConductanceWeight ξ x / x ^ 2 else 0) ≤ _
            split_ifs
            · have h9 := planckConductanceWeight_le_nine_mul_exp hξ hx
              rw [show -x / (3 * ξ) = -(1 / (3 * ξ)) * x by ring] at h9
              rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
              have := mul_le_mul_of_nonneg_right h9 (inv_nonneg.mpr (sq_nonneg x))
              linarith
            · positivity)).2
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h2
        change (2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ))) ≤
          (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ))) +
             Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ))))
        nlinarith [Real.sqrt_nonneg (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ)))]
      have hLHS_sum : Summable (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          (Real.sqrt (channelOptWeight (n + 1)
              (fun x : ℝ => if Nat.floor (x / R * R) < n + 1 then
                (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
              (B (n + 1) Polarization.TM)) +
           Real.sqrt (channelOptWeight (n + 1)
              (fun x : ℝ => if Nat.floor (x / R * R) < n + 1 then
                (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R) else 0)
              (B (n + 1) Polarization.TE)))) :=
        Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le (hv_sum.mul_left _)
      have hle_tsum := Summable.tsum_le_tsum hterm_le hLHS_sum (hv_sum.mul_left _)
      rw [tsum_mul_left] at hle_tsum
      have htb := htail_bound ξ hξ2
      calc _ ≤ (Real.sqrt J0_sq * (2 * Real.sqrt (15 / (4 * Real.pi ^ 4)))) *
              (ξ ^ (-(3 / 2 : ℝ)) * ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
                Real.sqrt (channelOptWeight (n + 1) (v n) (Real.pi / ((n + 1 : ℕ) : ℝ)))) := by
            linarith
        _ ≤ (Real.sqrt J0_sq * (2 * Real.sqrt (15 / (4 * Real.pi ^ 4)))) *
              (C_tail * ξ ^ (-(1 / 3 : ℝ)) * (Real.log ξ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left htb (by positivity)
        _ = Real.sqrt J0_sq * (C_hi * ξ ^ (-(1 / 3 : ℝ)) * (Real.log ξ) ^ (1 / 3 : ℝ)) := by
            dsimp only [C_hi]; ring
    unfold twoBodyJHalf
    have hadd := add_le_add hIlow_le htail_sum_le
    dsimp only [C_single]
    linarith
  refine ⟨C_final, hC_final_pos, fun R1 R2 d hbar kB c T1 T2 B1 B2 hR1 hR2 hd hhbar hkB hc hT2 hT hB1 hB2 hξmin => ?_⟩
  set ξmin : ℝ := min (thermalSize R1 kB T1 hbar c) (thermalSize R2 kB T1 hbar c)
  set ξ1 : ℝ := thermalSize R1 kB T1 hbar c
  set ξ2 : ℝ := thermalSize R2 kB T1 hbar c
  have hξ1_ge : 2 ≤ ξ1 := le_trans hξmin (min_le_left _ _)
  have hξ2_ge : 2 ≤ ξ2 := le_trans hξmin (min_le_right _ _)
  have h1 := hsingle R1 hbar kB c T1 T2 B1 hR1 hhbar hkB hc hT2 hT hB1 hξ1_ge
  have h2 := hsingle R2 hbar kB c T1 T2 B2 hR2 hhbar hkB hc hT2 hT hB2 hξ2_ge
  set δ : ℝ := ξmin ^ (-(1 / 3 : ℝ)) * (Real.log ξmin) ^ (1 / 3 : ℝ)
  have hδ_nn : 0 ≤ δ := mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hδ_le1 : δ ≤ 1 := by
    have hlog : Real.log ξmin ≤ ξmin := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < ξmin)]
    have hdiv : Real.log ξmin / ξmin ≤ 1 := (div_le_one (by linarith)).mpr hlog
    have hrew : δ = (Real.log ξmin / ξmin) ^ (1 / 3 : ℝ) := by
      simp only [δ]
      rw [Real.div_rpow (Real.log_nonneg (by linarith)) (by linarith), Real.rpow_neg (by linarith), inv_mul_eq_div]
    rw [hrew]
    calc (Real.log ξmin / ξmin) ^ (1 / 3 : ℝ) ≤ (1 : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (div_nonneg (Real.log_nonneg (by linarith)) (by linarith)) hdiv (by norm_num)
      _ = 1 := Real.one_rpow _
  have h1' : twoBodyJHalf R1 hbar kB c T1 T2 B1 (fun k => Nat.floor (k * R1)) ≤
      Real.sqrt (8 * Real.pi * R1 ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) * (1 + C_1 * δ) := by
    have hr := rpow_log_div_le_of_le hξmin (min_le_left ξ1 ξ2)
    refine le_trans h1 (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) ?_) (Real.sqrt_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hr hC_single_pos.le
    dsimp only [C_1, δ]; linarith
  have h2' : twoBodyJHalf R2 hbar kB c T1 T2 B2 (fun k => Nat.floor (k * R2)) ≤
      Real.sqrt (8 * Real.pi * R2 ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) * (1 + C_1 * δ) := by
    have hr := rpow_log_div_le_of_le hξmin (min_le_right ξ1 ξ2)
    refine le_trans h2 (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) ?_) (Real.sqrt_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hr hC_single_pos.le
    dsimp only [C_1, δ]; linarith
  have hT1 : 0 < T1 := lt_of_le_of_lt hT2 hT
  have hT4_pos : 0 < T1 ^ 4 - T2 ^ 4 := by
    have : T1 ^ 4 - T2 ^ 4 = (T1 - T2) * (T1 ^ 3 + T1 ^ 2 * T2 + T1 * T2 ^ 2 + T2 ^ 3) := by ring
    rw [this]; exact mul_pos (by linarith) (by positivity)
  have hσ_pos : 0 < stefanBoltzmannConst kB hbar c := by unfold stefanBoltzmannConst; positivity
  have hBB_pos : 0 < twoBodyBlackbodyFF R1 R2 d hbar kB c T1 T2 := by
    unfold twoBodyBlackbodyFF; positivity
  have hBB_eq : (1 / (8 * d ^ 2)) *
      Real.sqrt (8 * Real.pi * R1 ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) *
      Real.sqrt (8 * Real.pi * R2 ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) =
      twoBodyBlackbodyFF R1 R2 d hbar kB c T1 T2 := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hsq : (8 * Real.pi * R1 ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) *
        (8 * Real.pi * R2 ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) =
        (8 * Real.pi * R1 ^ 2 * R2 ^ 2 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    unfold twoBodyBlackbodyFF; field_simp [hd.ne']
  have hJ1_nn : 0 ≤ twoBodyJHalf R1 hbar kB c T1 T2 B1 (fun k => Nat.floor (k * R1)) :=
    add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => by positivity)
  have hJ2_nn : 0 ≤ twoBodyJHalf R2 hbar kB c T1 T2 B2 (fun k => Nat.floor (k * R2)) :=
    add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => by positivity)
  have hprod : (1 / (8 * d ^ 2)) *
      twoBodyJHalf R1 hbar kB c T1 T2 B1 (fun k => Nat.floor (k * R1)) *
      twoBodyJHalf R2 hbar kB c T1 T2 B2 (fun k => Nat.floor (k * R2)) ≤
      twoBodyBlackbodyFF R1 R2 d hbar kB c T1 T2 * (1 + C_1 * δ) ^ 2 := by
    have hm := mul_le_mul h1' h2' hJ2_nn (by positivity)
    have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 / (8 * d ^ 2) by positivity)
    calc (1 / (8 * d ^ 2)) *
            twoBodyJHalf R1 hbar kB c T1 T2 B1 (fun k => Nat.floor (k * R1)) *
            twoBodyJHalf R2 hbar kB c T1 T2 B2 (fun k => Nat.floor (k * R2))
        = (1 / (8 * d ^ 2)) *
            (twoBodyJHalf R1 hbar kB c T1 T2 B1 (fun k => Nat.floor (k * R1)) *
             twoBodyJHalf R2 hbar kB c T1 T2 B2 (fun k => Nat.floor (k * R2))) := by ring
      _ ≤ (1 / (8 * d ^ 2)) *
            ((Real.sqrt (8 * Real.pi * R1 ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) * (1 + C_1 * δ)) *
             (Real.sqrt (8 * Real.pi * R2 ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) * (1 + C_1 * δ))) := hm'
      _ = ((1 / (8 * d ^ 2)) *
            Real.sqrt (8 * Real.pi * R1 ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4)) *
            Real.sqrt (8 * Real.pi * R2 ^ 4 * stefanBoltzmannConst kB hbar c * (T1 ^ 4 - T2 ^ 4))) *
            (1 + C_1 * δ) ^ 2 := by ring
      _ = twoBodyBlackbodyFF R1 R2 d hbar kB c T1 T2 * (1 + C_1 * δ) ^ 2 := by rw [hBB_eq]
  rw [div_le_iff₀ hBB_pos]
  rw [mul_comm (twoBodyBlackbodyFF R1 R2 d hbar kB c T1 T2)] at hprod
  refine le_trans hprod (mul_le_mul_of_nonneg_right ?_ hBB_pos.le)
  have hC1_nn : 0 ≤ C_1 := by dsimp only [C_1]; positivity
  have hδ2 : δ ^ 2 ≤ δ := by
    have := mul_le_mul_of_nonneg_left hδ_le1 hδ_nn
    simpa [sq] using this
  have hsq_le : (1 + C_1 * δ) ^ 2 ≤ 1 + C_final * δ := by
    have hexp : (1 + C_1 * δ) ^ 2 = 1 + 2 * C_1 * δ + C_1 ^ 2 * δ ^ 2 := by ring
    have hmul : C_1 ^ 2 * δ ^ 2 ≤ C_1 ^ 2 * δ := mul_le_mul_of_nonneg_left hδ2 (sq_nonneg C_1)
    have hCf : C_final = 2 * C_1 + C_1 ^ 2 + 1 := rfl
    rw [hexp, hCf]
    linarith [hδ_nn]
  simpa only [δ, mul_assoc] using hsq_le

/-- Pointwise MVT bound for `(ii-c)` general temperatures (`M_4'` for `ℓ = 1`, polynomial×`4^ℓ` for `ℓ ≥ 2`). -/
private lemma modalEnergy_sub_le_pow_cube {hbar kB T1 T2 ω : ℝ}
    (hhbar : 0 < hbar) (hkB : 0 < kB) (hT2 : 0 ≤ T2) (hT : T2 < T1) (hω : 0 < ω)
    {M : ℝ} (_hM_nn : 0 ≤ M)
    (hderiv_le : ∀ t : ℝ, 0 < t → t < T1 →
      kB * planckConductanceWeight (kB * t / hbar) ω ≤ M * t ^ 2) :
    modalEnergy hbar kB T1 ω - modalEnergy hbar kB T2 ω ≤ (M / 3) * (T1 ^ 3 - T2 ^ 3) := by
  let g : ℝ → ℝ := fun t => (M / 3) * t ^ 3 - modalEnergy hbar kB t ω
  have hcont_m : ContinuousOn (fun t : ℝ => modalEnergy hbar kB t ω) (Icc T2 T1) := by
    intro t ht
    by_cases ht0 : 0 < t
    · exact (modalEnergy_hasDerivAt_T hhbar hkB ht0 hω).continuousAt.continuousWithinAt
    · have hteq : t = 0 := le_antisymm (not_lt.mp ht0) (le_trans hT2 ht.1)
      subst hteq
      rw [ContinuousWithinAt, show modalEnergy hbar kB 0 ω = 0 by simp [modalEnergy]]
      have hlim_hi : Tendsto (fun s : ℝ => kB * s) (𝓝[Icc T2 T1] 0) (𝓝 0) := by
        have h : Tendsto (fun s : ℝ => kB * s) (𝓝 0) (𝓝 (kB * 0)) :=
          (continuous_id.tendsto 0).const_mul kB
        rw [mul_zero] at h
        exact h.mono_left (nhdsWithin_le_nhds (s := Icc T2 T1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
        (Eventually.of_forall fun s => by
          unfold modalEnergy; split_ifs with hs
          · exact le_refl 0
          · have hs' : 0 < s := not_le.mp hs
            exact (div_pos (mul_pos hhbar hω)
              (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hhbar hω) (mul_pos hkB hs'))))).le)
        (eventually_nhdsWithin_of_forall fun s hs => by
          have hs_nn : 0 ≤ s := le_trans hT2 hs.1
          unfold modalEnergy; split_ifs with hle
          · exact mul_nonneg hkB.le hs_nn
          · have hs' : 0 < s := not_le.mp hle
            have hu : 0 < hbar * ω / (kB * s) := div_pos (mul_pos hhbar hω) (mul_pos hkB hs')
            have hexp : hbar * ω / (kB * s) ≤ Real.exp (hbar * ω / (kB * s)) - 1 := by
              linarith [Real.add_one_le_exp (hbar * ω / (kB * s))]
            calc hbar * ω / (Real.exp (hbar * ω / (kB * s)) - 1)
                ≤ hbar * ω / (hbar * ω / (kB * s)) :=
                  div_le_div_of_nonneg_left (mul_pos hhbar hω).le hu hexp
              _ = kB * s := by field_simp [hhbar.ne', hω.ne', hkB.ne', hs'.ne'])
  have hg_mono : MonotoneOn g (Icc T2 T1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc T2 T1)
      ((continuous_const.mul (continuous_pow 3)).continuousOn.sub hcont_m) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_of_le_of_lt hT2 ht.1
      have hd1 : HasDerivAt (fun s : ℝ => (M / 3) * s ^ 3) (M * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul (M / 3) using 1; ring
      exact (hd1.sub (modalEnergy_hasDerivAt_T hhbar hkB ht0 hω)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_of_le_of_lt hT2 ht.1
      have hd1 : HasDerivAt (fun s : ℝ => (M / 3) * s ^ 3) (M * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul (M / 3) using 1; ring
      have hd : HasDerivAt g (M * t ^ 2 - kB * planckConductanceWeight (kB * t / hbar) ω) t :=
        hd1.sub (modalEnergy_hasDerivAt_T hhbar hkB ht0 hω)
      rw [hd.deriv]
      linarith [hderiv_le t ht0 ht.2]
  have hle := hg_mono ⟨le_refl T2, hT.le⟩ ⟨hT.le, le_refl T1⟩ hT.le
  dsimp only [g] at hle
  linarith

/-- Helper: convergent numeric series for `(ii-c)` higher-mode tails. -/
private lemma summable_iic_tail :
    Summable (fun m : ℕ =>
      (2 * ((m + 2 : ℕ) : ℝ) + 1) * (((m + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m)) := by
  have hpow2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 (show 0 ≤ (2 / 3 : ℝ) by norm_num) (by norm_num)
  have hshift : Tendsto (fun m : ℕ => ((m + 3 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ (m + 3)) atTop (𝓝 0) :=
    hpow2.comp (tendsto_add_atTop_nat 3)
  have hlim : Tendsto (fun m : ℕ => (2 * ((m + 2 : ℕ) : ℝ) + 1) * ((m + 3 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hshift.const_mul (27 / 4 : ℝ))
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun m => ?_)
    have h1 : 2 * ((m + 2 : ℕ) : ℝ) + 1 ≤ 2 * ((m + 3 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : (2 / 3 : ℝ) ^ m = (27 / 8 : ℝ) * (2 / 3 : ℝ) ^ (m + 3) := by rw [pow_add]; norm_num; ring
    rw [h2]
    calc (2 * ((m + 2 : ℕ) : ℝ) + 1) * ((m + 3 : ℕ) : ℝ) * ((27 / 8 : ℝ) * (2 / 3 : ℝ) ^ (m + 3))
        ≤ (2 * ((m + 3 : ℕ) : ℝ)) * ((m + 3 : ℕ) : ℝ) * ((27 / 8 : ℝ) * (2 / 3 : ℝ) ^ (m + 3)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _ = (27 / 4 : ℝ) * (((m + 3 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ (m + 3)) := by ring
      _ = (27 / 4 : ℝ) * (((m : ℝ) + 3) ^ 2 * (2 / 3 : ℝ) ^ (m + 3)) := by push_cast; ring
  have hev := hlim.eventually (eventually_lt_nhds one_pos)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (show 0 ≤ (3 / 4 : ℝ) by norm_num) (by norm_num)).mul_left ((3 / 4 : ℝ) ^ N))
  have hk := (hN (k + N) (Nat.le_add_left N k)).le
  have hsplit : (1 / 2 : ℝ) ^ (k + N) = (2 / 3 : ℝ) ^ (k + N) * (3 / 4 : ℝ) ^ (k + N) := by
    rw [← mul_pow]; norm_num
  rw [hsplit]
  calc (2 * ((k + N + 2 : ℕ) : ℝ) + 1) * (((k + N + 3 : ℕ) : ℝ) * ((2 / 3 : ℝ) ^ (k + N) * (3 / 4 : ℝ) ^ (k + N)))
      = ((2 * ((k + N + 2 : ℕ) : ℝ) + 1) * ((k + N + 3 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (k + N)) * (3 / 4 : ℝ) ^ (k + N) := by ring
    _ ≤ 1 * (3 / 4 : ℝ) ^ (k + N) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = (3 / 4 : ℝ) ^ N * (3 / 4 : ℝ) ^ k := by rw [one_mul, pow_add, mul_comm]

/-- Helper: bound `4^ℓ + 4 * (2ℓ + 2)! ≤ 64 * (ℓ + 1)^2 * 4^ℓ * ((2ℓ - 1)!!)^2` for `ℓ ≥ 1`. -/
private lemma iic_fac2_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (4 : ℝ) ^ ℓ + 4 * (Nat.factorial (2 * ℓ + 2) : ℝ) ≤
      64 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
  have hnat : Nat.factorial (2 * ℓ + 2) = (2 * ℓ + 2) * (2 * ℓ + 1) * Nat.factorial (2 * ℓ) := by
    simp only [Nat.factorial_succ]; ring
  have hstep2 : (Nat.factorial (2 * ℓ + 2) : ℝ) ≤ 4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Nat.factorial (2 * ℓ) : ℝ) := by
    rw [hnat]; push_cast
    have h1 : (2 * (ℓ : ℝ) + 2) * (2 * (ℓ : ℝ) + 1) ≤ 4 * ((ℓ : ℝ) + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hdd := factorial_two_mul_le_pow_mul_doubleFactorial_sq ℓ hℓ
  have h2le4 : (2 : ℝ) ^ ℓ ≤ (4 : ℝ) ^ ℓ := pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ
  have hdd1 : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
    have : 1 ≤ Nat.doubleFactorial (2 * ℓ - 1) := le_trans (Nat.factorial_pos ℓ) (factorial_le_doubleFactorial ℓ hℓ)
    have h1 : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by exact_mod_cast this
    nlinarith
  have hL1 : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ℓ
    exact one_le_pow₀ this
  have hp1 : (4 : ℝ) ^ ℓ ≤ 48 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 48 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
      nlinarith [mul_le_mul hL1 hdd1 (by norm_num) (by positivity)]
    calc (4 : ℝ) ^ ℓ = 1 * (4 : ℝ) ^ ℓ := (one_mul _).symm
      _ ≤ (48 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * (4 : ℝ) ^ ℓ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 48 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by ring
  have hp2 : 4 * (Nat.factorial (2 * ℓ + 2) : ℝ) ≤
      16 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
    calc 4 * (Nat.factorial (2 * ℓ + 2) : ℝ)
        ≤ 4 * (4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Nat.factorial (2 * ℓ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep2 (by norm_num)
      _ ≤ 4 * (4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdd (by positivity)) (by norm_num)
      _ ≤ 4 * (4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * ((4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2le4 (by positivity)) (by positivity)) (by norm_num)
      _ = 16 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ ℓ * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by ring
  linarith

/-- Single-body subwavelength bound for `(ii-c1)` (`M_4'`). -/
private lemma twoBodyJHalf_zero_single_M4Prime
    (R hbar kB c T1 T2 : ℝ) (B : ℕ → Polarization → ℝ)
    (hR : 0 < R) (hhbar : 0 < hbar) (hkB : 0 < kB) (hc : 0 < c) (hT2 : 0 ≤ T2) (hT : T2 < T1)
    (hB : B = budgetGen ∨ B = budgetNonMag)
    (hξ14 : thermalSize R kB T1 hbar c ≤ 1 / 4) :
    let S_tail : ℝ := ∑' m : ℕ, (2 * ((m + 2 : ℕ) : ℝ) + 1) * (((m + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m)
    let C_s : ℝ := 64 * S_tail / Real.sqrt M4PrimeConst
    twoBodyJHalf R hbar kB c T1 T2 B (fun _ : ℝ => 0) ≤
      (3 * (Real.sqrt (B 1 Polarization.TM / (3 * Real.pi)) + Real.sqrt (B 1 Polarization.TE / (3 * Real.pi)))) *
        Real.sqrt (M4PrimeConst * R ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) *
        (1 + C_s * thermalSize R kB T1 hbar c) := by
  intro S_tail C_s
  have hsum_tail := summable_iic_tail
  have hS_tail_nn : 0 ≤ S_tail := tsum_nonneg fun _ => by positivity
  have hfac2 := iic_fac2_bound
  have hM4_pos : 0 < M4PrimeConst := M4PrimeConst_pos
  have hCs_nn : 0 ≤ C_s := by dsimp only [C_s]; positivity
  ·   have hT1 : 0 < T1 := lt_of_le_of_lt hT2 hT
      have hT3_pos : 0 < T1 ^ 3 - T2 ^ 3 := by
        have : T1 ^ 3 - T2 ^ 3 = (T1 - T2) * (T1 ^ 2 + T1 * T2 + T2 ^ 2) := by ring
        rw [this]; exact mul_pos (by linarith) (by nlinarith [mul_nonneg hT1.le hT2])
      set ξ : ℝ := thermalSize R kB T1 hbar c
      have hξ : 0 < ξ := by unfold ξ thermalSize; positivity
      set Q : ℝ := R ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))
      have hQ_pos : 0 < Q := by simp only [Q]; positivity
      obtain ⟨hρ_meas, hρ_pos, hρ_bound⟩ := twoBodyDensity_properties hhbar hkB hc hT2 hT
      let w0 : ℝ → ℝ := fun x => (c / R) * twoBodyDensity hbar kB c T1 T2 (c * x / R)
      have hw0_meas : Measurable w0 :=
        measurable_const.mul (hρ_meas.comp ((measurable_const.mul measurable_id).div_const R))
      have hw0_nn : ∀ x, 0 < x → 0 ≤ w0 x := fun x hx =>
        mul_nonneg (by positivity) (hρ_pos _ (by positivity)).le
      have hsum_0 := (summable_sqrt_and_channelOptWeight_of_exp_decay (by positivity) (by positivity) hB
        (fun _ => hw0_meas.aemeasurable) (fun _ => hw0_nn) (fun _ x hx => hρ_bound R hR x hx)).2
      -- Simplify twoBodyJHalf at L ≡ 0: low-mode term is 0, and `if 0 < n + 1` is always true!
      have hJ_eq : twoBodyJHalf R hbar kB c T1 T2 B (fun _ : ℝ => 0) =
          ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (n + 1) w0 (B (n + 1) Polarization.TM)) +
             Real.sqrt (channelOptWeight (n + 1) w0 (B (n + 1) Polarization.TE))) := by
        unfold twoBodyJHalf
        simp only [Nat.cast_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, integral_zero, Real.sqrt_zero, zero_add, Nat.succ_pos, ↓reduceIte]
        rfl
      -- Dipole bound (ℓ = 1): w0 x ≤ (M4PrimeConst * Q / (6 * π)) * hankelSq 1 x
      have hdip_w : ∀ x : ℝ, 0 < x → w0 x ≤ (M4PrimeConst * Q / (6 * Real.pi)) * hankelSq 1 x := by
        intro x hx
        have hω : 0 < c * x / R := by positivity
        have hmvt : modalEnergy hbar kB T1 (c * x / R) - modalEnergy hbar kB T2 (c * x / R) ≤
            (M4PrimeConst * kB ^ 3 / (hbar ^ 2 * (c * x / R) ^ 2) / 3) * (T1 ^ 3 - T2 ^ 3) := by
          refine modalEnergy_sub_le_pow_cube hhbar hkB hT2 hT hω (by positivity) fun t ht _ => ?_
          have hu : 0 < hbar * (c * x / R) / (kB * t) := by positivity
          have hM4 := pow_four_mul_exp_div_sq_le_M4Prime hu
          unfold planckConductanceWeight
          have hr : c * x / R / (kB * t / hbar) = hbar * (c * x / R) / (kB * t) := by
            field_simp [hhbar.ne', hkB.ne', ht.ne']
          rw [hr]
          have hrew : kB * ((hbar * (c * x / R) / (kB * t)) ^ 2 * Real.exp (hbar * (c * x / R) / (kB * t)) /
              (Real.exp (hbar * (c * x / R) / (kB * t)) - 1) ^ 2) =
              (kB ^ 3 * t ^ 2 / (hbar ^ 2 * (c * x / R) ^ 2)) *
                ((hbar * (c * x / R) / (kB * t)) ^ 4 * Real.exp (hbar * (c * x / R) / (kB * t)) /
                  (Real.exp (hbar * (c * x / R) / (kB * t)) - 1) ^ 2) := by
            field_simp [hhbar.ne', hkB.ne', ht.ne', hω.ne']
          rw [hrew]
          calc _ ≤ (kB ^ 3 * t ^ 2 / (hbar ^ 2 * (c * x / R) ^ 2)) * M4PrimeConst :=
                mul_le_mul_of_nonneg_left hM4 (by positivity)
            _ = M4PrimeConst * kB ^ 3 / (hbar ^ 2 * (c * x / R) ^ 2) * t ^ 2 := by ring
        have hH1 : (x ^ 4)⁻¹ ≤ hankelSq 1 x := by
          rw [hankelSq_one_eq hx, zpow_neg, zpow_ofNat]; linarith [zpow_nonneg hx.le (-(2 : ℤ))]
        have hw_le : w0 x ≤ (M4PrimeConst * Q / (6 * Real.pi)) * (x ^ 4)⁻¹ := by
          dsimp only [w0, twoBodyDensity, Q]
          have hden : (c * x / R / c) ^ 2 = x ^ 2 / R ^ 2 := by
            rw [show c * x / R / c = x / R by field_simp [hc.ne'], div_pow]
          rw [hden]
          have h1 := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmvt (show 0 ≤ 1 / (2 * Real.pi) by positivity))
              (div_nonneg (sq_nonneg x) (sq_nonneg R))) (show 0 ≤ c / R by positivity)
          refine le_trans h1 (le_of_eq ?_)
          field_simp [hR.ne', hc.ne', hhbar.ne', Real.pi_pos.ne', hx.ne']
          ring
        exact le_trans hw_le (mul_le_mul_of_nonneg_left hH1 (by positivity))
      have hdip_opt : ∀ p : Polarization,
          channelOptWeight 1 w0 (B 1 p) ≤ (B 1 p / (3 * Real.pi)) * (M4PrimeConst * Q) := by
        intro p
        have h := (channelOptWeight_global_le (budget_pos hB 1 le_rfl p).le (by positivity)
          hw0_meas.aemeasurable hw0_nn hdip_w).2.2
        refine le_trans h (le_of_eq ?_)
        field_simp [Real.pi_pos.ne']
        ring
      -- Higher modes ℓ = m + 2 ≥ 2: w0 x ≤ (64 * (m+3)^2 * (4*ξ^2)^{m+1} * (4 * Q / (6 * π))) * hankelSq (m+2) x
      have hhi_w : ∀ m : ℕ, ∀ x : ℝ, 0 < x →
          w0 x ≤ (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 * ξ ^ 2) ^ (m + 1) * (2 * Q / (3 * Real.pi))) *
            hankelSq (m + 2) x := by
        intro m x hx
        set ℓ : ℕ := m + 2
        have hℓ1 : 1 ≤ ℓ := by omega
        have hω : 0 < c * x / R := by positivity
        -- Bound modalEnergy difference via MVT with u^{2ℓ+2} e^u / (e^u-1)^2 ≤ 4^ℓ + 4*(2ℓ+2)!
        have hM_deriv : ∀ t : ℝ, 0 < t → t < T1 →
            kB * planckConductanceWeight (kB * t / hbar) (c * x / R) ≤
              (((4 : ℝ) ^ ℓ + 4 * (Nat.factorial (2 * ℓ + 2) : ℝ)) *
                (R * kB / (hbar * c)) ^ (2 * ℓ) * T1 ^ (2 * ℓ - 2) * kB / x ^ (2 * ℓ)) * t ^ 2 := by
          intro t ht ht1
          set u : ℝ := hbar * (c * x / R) / (kB * t)
          have hu : 0 < u := by positivity
          have hu_bd : u ^ (2 * ℓ + 2) * Real.exp u / (Real.exp u - 1) ^ 2 ≤
              (4 : ℝ) ^ ℓ + 4 * (Nat.factorial (2 * ℓ + 2) : ℝ) := by
            by_cases hu2 : u ≤ 2
            · have hle1 : u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2 ≤ 1 := by
                simpa [planckConductanceWeight, div_one] using planckConductanceWeight_le_one one_pos hu
              have hpow : u ^ (2 * ℓ) ≤ (4 : ℝ) ^ ℓ := by
                calc u ^ (2 * ℓ) ≤ 2 ^ (2 * ℓ) := pow_le_pow_left₀ hu.le hu2 _
                  _ = (2 ^ 2) ^ ℓ := by rw [← pow_mul]
                  _ = (4 : ℝ) ^ ℓ := by norm_num
              have heq : u ^ (2 * ℓ + 2) * Real.exp u / (Real.exp u - 1) ^ 2 =
                  u ^ (2 * ℓ) * (u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2) := by
                rw [pow_add]; ring
              rw [heq]
              have h1 : u ^ (2 * ℓ) * (u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2) ≤ (4 : ℝ) ^ ℓ :=
                le_trans (mul_le_mul_of_nonneg_left hle1 (by positivity)) (by linarith)
              linarith [show (0 : ℝ) ≤ 4 * (Nat.factorial (2 * ℓ + 2) : ℝ) by positivity]
            · push Not at hu2
              have hexp_ge : Real.exp u / 2 ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
              have hsq_ge : (Real.exp u / 2) ^ 2 ≤ (Real.exp u - 1) ^ 2 := by nlinarith [Real.exp_pos u]
              have hle_exp : u ^ (2 * ℓ + 2) * Real.exp u / (Real.exp u - 1) ^ 2 ≤
                  4 * (u ^ (2 * ℓ + 2) * Real.exp (-u)) := by
                calc u ^ (2 * ℓ + 2) * Real.exp u / (Real.exp u - 1) ^ 2
                    ≤ u ^ (2 * ℓ + 2) * Real.exp u / (Real.exp u / 2) ^ 2 :=
                      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
                  _ = 4 * (u ^ (2 * ℓ + 2) * Real.exp (-u)) := by
                      rw [Real.exp_neg]; field_simp [(Real.exp_pos u).ne']; ring
              have hfac := pow_div_factorial_le_exp hu.le (2 * ℓ + 2)
              have hfac_mul : u ^ (2 * ℓ + 2) * Real.exp (-u) ≤ (Nat.factorial (2 * ℓ + 2) : ℝ) := by
                rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]
                have hfp : (0 : ℝ) < (Nat.factorial (2 * ℓ + 2) : ℝ) := by exact_mod_cast Nat.factorial_pos _
                have h1 := (div_le_iff₀ hfp).mp hfac
                linarith
              linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ ℓ by positivity]
          have hrew : planckConductanceWeight (kB * t / hbar) (c * x / R) =
              ((R * kB * t / (hbar * c)) ^ (2 * ℓ) / x ^ (2 * ℓ)) *
                (u ^ (2 * ℓ + 2) * Real.exp u / (Real.exp u - 1) ^ 2) := by
            unfold planckConductanceWeight
            have hr : c * x / R / (kB * t / hbar) = u := by
              simp only [u]; field_simp [hhbar.ne', hkB.ne', ht.ne', hR.ne', hc.ne']
            rw [hr, pow_add u (2 * ℓ) 2]
            have hu2l : (R * kB * t / (hbar * c)) ^ (2 * ℓ) / x ^ (2 * ℓ) * u ^ (2 * ℓ) = 1 := by
              rw [← div_pow, ← mul_pow]
              have : R * kB * t / (hbar * c) / x * u = 1 := by
                simp only [u]; field_simp [hR.ne', hkB.ne', ht.ne', hhbar.ne', hc.ne', hx.ne']
              rw [this, one_pow]
            calc u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2
                = 1 * (u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2) := (one_mul _).symm
              _ = ((R * kB * t / (hbar * c)) ^ (2 * ℓ) / x ^ (2 * ℓ) * u ^ (2 * ℓ)) *
                    (u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2) := by rw [hu2l]
              _ = (R * kB * t / (hbar * c)) ^ (2 * ℓ) / x ^ (2 * ℓ) *
                    (u ^ (2 * ℓ) * u ^ 2 * Real.exp u / (Real.exp u - 1) ^ 2) := by ring
          have ht_pow : t ^ (2 * ℓ) ≤ T1 ^ (2 * ℓ - 2) * t ^ 2 := by
            have h1 : t ^ (2 * ℓ) = t ^ (2 * ℓ - 2) * t ^ 2 := by
              rw [← pow_add, show 2 * ℓ - 2 + 2 = 2 * ℓ by omega]
            rw [h1]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le ht1.le _) (sq_nonneg t)
          have hfact : (R * kB * t / (hbar * c)) ^ (2 * ℓ) = (R * kB / (hbar * c)) ^ (2 * ℓ) * t ^ (2 * ℓ) := by
            rw [← mul_pow]; congr 1; ring
          rw [hrew, hfact]
          calc kB * ((R * kB / (hbar * c)) ^ (2 * ℓ) * t ^ (2 * ℓ) / x ^ (2 * ℓ) *
                (u ^ (2 * ℓ + 2) * Real.exp u / (Real.exp u - 1) ^ 2))
              ≤ kB * ((R * kB / (hbar * c)) ^ (2 * ℓ) * (T1 ^ (2 * ℓ - 2) * t ^ 2) / x ^ (2 * ℓ) *
                  ((4 : ℝ) ^ ℓ + 4 * (Nat.factorial (2 * ℓ + 2) : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ht_pow (by positivity)) (by positivity))
                  hu_bd (by positivity) (by positivity)) hkB.le
            _ = (((4 : ℝ) ^ ℓ + 4 * (Nat.factorial (2 * ℓ + 2) : ℝ)) *
                  (R * kB / (hbar * c)) ^ (2 * ℓ) * T1 ^ (2 * ℓ - 2) * kB / x ^ (2 * ℓ)) * t ^ 2 := by ring
        have hmvt := modalEnergy_sub_le_pow_cube hhbar hkB hT2 hT hω (by positivity) hM_deriv
        have hlead := hankelSq_ge_leading ℓ hℓ1 x hx
        have hfac_b := hfac2 ℓ hℓ1
        have hdd_pos : (0 : ℝ) < (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
          have : 1 ≤ Nat.doubleFactorial (2 * ℓ - 1) := le_trans (Nat.factorial_pos ℓ) (factorial_le_doubleFactorial ℓ hℓ1)
          have h1 : (0 : ℝ) < (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by exact_mod_cast (by omega : 0 < Nat.doubleFactorial (2 * ℓ - 1))
          exact sq_pos_of_pos h1
        have hξ_eq : (R * kB / (hbar * c)) ^ (2 * ℓ) * T1 ^ (2 * ℓ - 2) * kB * (T1 ^ 3 - T2 ^ 3) * (c * R) =
            (ξ ^ 2) ^ (m + 1) * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c) * R ^ 3) := by
          have h2 : 2 * ℓ - 2 = 2 * (m + 1) := by omega
          have h1 : 2 * ℓ = 2 + (2 * (m + 1)) := by omega
          rw [h2, h1, pow_add]
          have h3 : (R * kB / (hbar * c)) ^ (2 * (m + 1)) * T1 ^ (2 * (m + 1)) = (ξ ^ 2) ^ (m + 1) := by
            rw [← mul_pow, pow_mul]
            congr 1
            simp only [ξ, thermalSize]
            ring
          have h4 : (R * kB / (hbar * c)) ^ 2 * kB * (T1 ^ 3 - T2 ^ 3) * (c * R) =
              kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c) * R ^ 3 := by
            field_simp [hR.ne', hhbar.ne', hc.ne']
          calc (R * kB / (hbar * c)) ^ 2 * (R * kB / (hbar * c)) ^ (2 * (m + 1)) * T1 ^ (2 * (m + 1)) *
                kB * (T1 ^ 3 - T2 ^ 3) * (c * R)
              = ((R * kB / (hbar * c)) ^ (2 * (m + 1)) * T1 ^ (2 * (m + 1))) *
                  ((R * kB / (hbar * c)) ^ 2 * kB * (T1 ^ 3 - T2 ^ 3) * (c * R)) := by ring
            _ = (ξ ^ 2) ^ (m + 1) * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c) * R ^ 3) := by
                rw [h3, h4]
        have h4pow : (4 : ℝ) ^ ℓ * (ξ ^ 2) ^ (m + 1) = 4 * (4 * ξ ^ 2) ^ (m + 1) := by
          rw [show ℓ = (m + 1) + 1 by omega, pow_succ, mul_pow]; ring
        have hx_pow : (x ^ 2)⁻¹ * (x ^ (2 * ℓ))⁻¹ = x ^ (-(2 * (ℓ : ℤ) + 2)) := by
          rw [show -(2 * (ℓ : ℤ) + 2) = -((2 * ℓ + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
            pow_add, mul_inv, mul_comm]
        have hw_step : w0 x ≤ (((4 : ℝ) ^ ℓ + 4 * (Nat.factorial (2 * ℓ + 2) : ℝ)) /
            (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) *
            ((ξ ^ 2) ^ (m + 1) * Q / (6 * Real.pi)) *
            ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 * x ^ (-(2 * (ℓ : ℤ) + 2))) := by
          dsimp only [w0, twoBodyDensity]
          have hden : (c * x / R / c) ^ 2 = x ^ 2 / R ^ 2 := by
            rw [show c * x / R / c = x / R by field_simp [hc.ne'], div_pow]
          rw [hden]
          have h1 := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmvt (show 0 ≤ 1 / (2 * Real.pi) by positivity))
              (div_nonneg (sq_nonneg x) (sq_nonneg R))) (show 0 ≤ c / R by positivity)
          refine le_trans h1 (le_of_eq ?_)
          rw [← hx_pow]
          have hQ_def : Q = kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c) * R ^ 3 := by simp only [Q]; ring
          rw [hQ_def, ← hξ_eq]
          field_simp [hR.ne', hc.ne', Real.pi_pos.ne', hx.ne', hdd_pos.ne']
          ring
        have hfac_div : ((4 : ℝ) ^ ℓ + 4 * (Nat.factorial (2 * ℓ + 2) : ℝ)) /
            (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 ≤ 64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ ℓ := by
          rw [div_le_iff₀ hdd_pos]
          simpa only [show ℓ + 1 = m + 3 by omega] using hfac_b
        calc w0 x ≤ (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ ℓ) *
              ((ξ ^ 2) ^ (m + 1) * Q / (6 * Real.pi)) * hankelSq ℓ x :=
              le_trans hw_step (mul_le_mul (mul_le_mul_of_nonneg_right hfac_div (by positivity))
                hlead (mul_nonneg hdd_pos.le (zpow_nonneg hx.le _)) (by positivity))
          _ = 64 * ((m + 3 : ℕ) : ℝ) ^ 2 * ((4 : ℝ) ^ ℓ * (ξ ^ 2) ^ (m + 1)) * (Q / (6 * Real.pi)) * hankelSq ℓ x := by ring
          _ = (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 * ξ ^ 2) ^ (m + 1) * (2 * Q / (3 * Real.pi))) * hankelSq ℓ x := by
              rw [h4pow]; ring
      -- Bound higher-mode tail sum by 64 * S_tail * √Q * ξ
      have hhi_term : ∀ m : ℕ,
          (2 * ((m + 2 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (m + 2) w0 (B (m + 2) Polarization.TM)) +
             Real.sqrt (channelOptWeight (m + 2) w0 (B (m + 2) Polarization.TE))) ≤
          (64 * Real.sqrt Q * ξ) *
            ((2 * ((m + 2 : ℕ) : ℝ) + 1) * (((m + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m)) := by
        intro m
        have hch : ∀ p : Polarization,
            Real.sqrt (channelOptWeight (m + 2) w0 (B (m + 2) p)) ≤
              32 * ((m + 3 : ℕ) : ℝ) * Real.sqrt Q * ξ * (1 / 2 : ℝ) ^ m := by
          intro p
          have hBp := (budget_pos hB (m + 2) (by omega) p).le
          have hBpi : B (m + 2) p ≤ Real.pi := le_trans (budget_le_pi_div hB (m + 2) (by omega) p)
            (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m + 2)))
          have hle := (channelOptWeight_global_le hBp (by positivity) hw0_meas.aemeasurable hw0_nn (hhi_w m)).2.2
          have h4ξ : 4 * ξ ^ 2 ≤ 1 / 4 := by nlinarith
          have hpow : (4 * ξ ^ 2) ^ (m + 1) ≤ (4 * ξ ^ 2) * (1 / 4 : ℝ) ^ m := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4ξ m) (by positivity)
          have hle_sq : channelOptWeight (m + 2) w0 (B (m + 2) p) ≤
              (32 * ((m + 3 : ℕ) : ℝ) * Real.sqrt Q * ξ * (1 / 2 : ℝ) ^ m) ^ 2 := by
            have h1 : 2 * (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 * ξ ^ 2) ^ (m + 1) * (2 * Q / (3 * Real.pi))) * B (m + 2) p ≤
                2 * (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * ((4 * ξ ^ 2) * (1 / 4 : ℝ) ^ m) * (2 * Q / (3 * Real.pi))) * Real.pi :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)) (by norm_num))
                hBpi hBp (by positivity)
            have h2 : 2 * (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * ((4 * ξ ^ 2) * (1 / 4 : ℝ) ^ m) * (2 * Q / (3 * Real.pi))) * Real.pi =
                (1024 / 3 : ℝ) * ((m + 3 : ℕ) : ℝ) ^ 2 * Q * ξ ^ 2 * (1 / 4 : ℝ) ^ m := by
              field_simp [Real.pi_pos.ne']; ring
            have h3 : (32 * ((m + 3 : ℕ) : ℝ) * Real.sqrt Q * ξ * (1 / 2 : ℝ) ^ m) ^ 2 =
                1024 * ((m + 3 : ℕ) : ℝ) ^ 2 * Q * ξ ^ 2 * (1 / 4 : ℝ) ^ m := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hQ_pos.le,
                ← pow_mul, mul_comm m 2, pow_mul]; norm_num
            have h4 : (1024 / 3 : ℝ) * ((m + 3 : ℕ) : ℝ) ^ 2 * Q * ξ ^ 2 * (1 / 4 : ℝ) ^ m ≤
                1024 * ((m + 3 : ℕ) : ℝ) ^ 2 * Q * ξ ^ 2 * (1 / 4 : ℝ) ^ m := by
              have hnn : 0 ≤ ((m + 3 : ℕ) : ℝ) ^ 2 * Q * ξ ^ 2 * (1 / 4 : ℝ) ^ m := by positivity
              linarith
            linarith
          calc Real.sqrt (channelOptWeight (m + 2) w0 (B (m + 2) p))
              ≤ Real.sqrt ((32 * ((m + 3 : ℕ) : ℝ) * Real.sqrt Q * ξ * (1 / 2 : ℝ) ^ m) ^ 2) :=
                Real.sqrt_le_sqrt hle_sq
            _ = 32 * ((m + 3 : ℕ) : ℝ) * Real.sqrt Q * ξ * (1 / 2 : ℝ) ^ m :=
                Real.sqrt_sq (by positivity)
        have h1 := hch Polarization.TM
        have h2 := hch Polarization.TE
        have hmul := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 2 * ((m + 2 : ℕ) : ℝ) + 1 by positivity)
        linarith
      -- Assemble n = 0 (dipole) + tail (m ≥ 0, ℓ = m + 2)
      rw [hJ_eq, hsum_0.tsum_eq_zero_add]
      have hdip_sum : (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TM)) +
             Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TE))) ≤
          (3 * (Real.sqrt (B 1 Polarization.TM / (3 * Real.pi)) + Real.sqrt (B 1 Polarization.TE / (3 * Real.pi)))) *
            Real.sqrt (M4PrimeConst * Q) := by
        have h1 : Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TM)) ≤
            Real.sqrt (B 1 Polarization.TM / (3 * Real.pi)) * Real.sqrt (M4PrimeConst * Q) := by
          rw [← Real.sqrt_mul (by have := budget_pos hB 1 le_rfl Polarization.TM; positivity)]
          exact Real.sqrt_le_sqrt (hdip_opt Polarization.TM)
        have h2 : Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TE)) ≤
            Real.sqrt (B 1 Polarization.TE / (3 * Real.pi)) * Real.sqrt (M4PrimeConst * Q) := by
          rw [← Real.sqrt_mul (by have := budget_pos hB 1 le_rfl Polarization.TE; positivity)]
          exact Real.sqrt_le_sqrt (hdip_opt Polarization.TE)
        have h3 : (2 * ((0 + 1 : ℕ) : ℝ) + 1) = 3 := by norm_num
        rw [h3]; linarith
      have htail_sum : (∑' m : ℕ, (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (m + 1 + 1) w0 (B (m + 1 + 1) Polarization.TM)) +
             Real.sqrt (channelOptWeight (m + 1 + 1) w0 (B (m + 1 + 1) Polarization.TE)))) ≤
          64 * S_tail * Real.sqrt Q * ξ := by
        have h1 := Summable.tsum_le_tsum hhi_term ((summable_nat_add_iff 1).mpr hsum_0)
          (hsum_tail.mul_left (64 * Real.sqrt Q * ξ))
        rw [tsum_mul_left] at h1
        simpa only [S_tail] using le_trans h1 (le_of_eq (by ring))
      -- Note: 3 * (√(B 1 TM / (3π)) + √(B 1 TE / (3π))) ≥ 1 (for both gen and nonMag!)
      have hcB_ge1 : (1 : ℝ) ≤ 3 * (Real.sqrt (B 1 Polarization.TM / (3 * Real.pi)) +
          Real.sqrt (B 1 Polarization.TE / (3 * Real.pi))) := by
        have hTM_eq : B 1 Polarization.TM = Real.pi := by
          rcases hB with rfl | rfl <;> simp [budgetGen, budgetNonMag]
        have h1 : B 1 Polarization.TM / (3 * Real.pi) = 1 / 3 := by
          rw [hTM_eq]; field_simp [Real.pi_pos.ne']
        have hsq3 : (1 / 3 : ℝ) ≤ Real.sqrt (1 / 3) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
          exact Real.sqrt_le_sqrt (by norm_num)
        rw [h1]
        linarith [Real.sqrt_nonneg (B 1 Polarization.TE / (3 * Real.pi))]
      have htail_abs : 64 * S_tail * Real.sqrt Q * ξ ≤
          (3 * (Real.sqrt (B 1 Polarization.TM / (3 * Real.pi)) + Real.sqrt (B 1 Polarization.TE / (3 * Real.pi)))) *
            Real.sqrt (M4PrimeConst * Q) * (C_s * ξ) := by
        have hrew : Real.sqrt (M4PrimeConst * Q) * (C_s * ξ) = 64 * S_tail * Real.sqrt Q * ξ := by
          rw [Real.sqrt_mul hM4_pos.le]
          dsimp only [C_s]
          field_simp [(Real.sqrt_pos.mpr hM4_pos).ne']
        conv_rhs => rw [mul_assoc, hrew]
        exact le_mul_of_one_le_left (by positivity) hcB_ge1
      calc (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
              (Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TM)) +
               Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TE))) +
            ∑' m : ℕ, (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) *
              (Real.sqrt (channelOptWeight (m + 1 + 1) w0 (B (m + 1 + 1) Polarization.TM)) +
               Real.sqrt (channelOptWeight (m + 1 + 1) w0 (B (m + 1 + 1) Polarization.TE)))
          ≤ (3 * (Real.sqrt (B 1 Polarization.TM / (3 * Real.pi)) + Real.sqrt (B 1 Polarization.TE / (3 * Real.pi)))) *
              Real.sqrt (M4PrimeConst * Q) + 64 * S_tail * Real.sqrt Q * ξ := add_le_add hdip_sum htail_sum
        _ ≤ (3 * (Real.sqrt (B 1 Polarization.TM / (3 * Real.pi)) + Real.sqrt (B 1 Polarization.TE / (3 * Real.pi)))) *
              Real.sqrt (M4PrimeConst * Q) +
            (3 * (Real.sqrt (B 1 Polarization.TM / (3 * Real.pi)) + Real.sqrt (B 1 Polarization.TE / (3 * Real.pi)))) *
              Real.sqrt (M4PrimeConst * Q) * (C_s * ξ) := add_le_add (le_refl _) htail_abs
        _ = (3 * (Real.sqrt (B 1 Polarization.TM / (3 * Real.pi)) + Real.sqrt (B 1 Polarization.TE / (3 * Real.pi)))) *
              Real.sqrt (M4PrimeConst * Q) * (1 + C_s * ξ) := by ring
        _ = (3 * (Real.sqrt (B 1 Polarization.TM / (3 * Real.pi)) + Real.sqrt (B 1 Polarization.TE / (3 * Real.pi)))) *
              Real.sqrt (M4PrimeConst * R ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) * (1 + C_s * ξ) := by
            simp only [Q, mul_assoc]

/-- Part (ii-c1): Subwavelength co-resonant ceiling at `L_j ≡ 0` for general `0 ≤ T2 < T1` (`M_4'`). -/
private lemma theorem_5_iic_general :
    ∃ C : ℝ, 0 < C ∧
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
                (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c)) * (1 + C * ξmax) := by
  let S_tail : ℝ := ∑' m : ℕ, (2 * ((m + 2 : ℕ) : ℝ) + 1) * (((m + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m)
  have hS_tail_nn : 0 ≤ S_tail := tsum_nonneg fun _ => by positivity
  have hM4_pos : 0 < M4PrimeConst := M4PrimeConst_pos
  let C_s : ℝ := 64 * S_tail / Real.sqrt M4PrimeConst
  let C_all : ℝ := 2 * C_s + C_s ^ 2 + 1
  have hCs_nn : 0 ≤ C_s := by dsimp only [C_s]; positivity
  have hsingle4 := twoBodyJHalf_zero_single_M4Prime
  · refine ⟨C_all, by dsimp only [C_all]; positivity, fun R1 R2 d hbar kB c T1 T2 hR1 hR2 hd hhbar hkB hc hT2 hT hξmax => ?_⟩
    set ξmax : ℝ := max (thermalSize R1 kB T1 hbar c) (thermalSize R2 kB T1 hbar c)
    have hT1 : 0 < T1 := lt_of_le_of_lt hT2 hT
    have hT3_pos : 0 < T1 ^ 3 - T2 ^ 3 := by
      have : T1 ^ 3 - T2 ^ 3 = (T1 - T2) * (T1 ^ 2 + T1 * T2 + T2 ^ 2) := by ring
      rw [this]; exact mul_pos (by linarith) (by nlinarith [mul_nonneg hT1.le hT2])
    have hξ1_le : thermalSize R1 kB T1 hbar c ≤ 1 / 4 := le_trans (le_max_left _ _) hξmax
    have hξ2_le : thermalSize R2 kB T1 hbar c ≤ 1 / 4 := le_trans (le_max_right _ _) hξmax
    have hξmax_nn : 0 ≤ ξmax := le_trans (by unfold thermalSize; positivity) (le_max_left _ _)
    have hsq_factor : (1 + C_s * thermalSize R1 kB T1 hbar c) * (1 + C_s * thermalSize R2 kB T1 hbar c) ≤
        1 + C_all * ξmax := by
      have h1 : 1 + C_s * thermalSize R1 kB T1 hbar c ≤ 1 + C_s * ξmax :=
        add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left (le_max_left _ _) hCs_nn)
      have h2 : 1 + C_s * thermalSize R2 kB T1 hbar c ≤ 1 + C_s * ξmax :=
        add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left (le_max_right _ _) hCs_nn)
      have hprod := mul_le_mul h1 h2 (by unfold thermalSize; positivity) (by positivity)
      have hξ2 : ξmax ^ 2 ≤ ξmax := by nlinarith
      dsimp only [C_all]
      nlinarith [sq_nonneg C_s]
    have hRprod : Real.sqrt (M4PrimeConst * R1 ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) *
        Real.sqrt (M4PrimeConst * R2 ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) =
        M4PrimeConst * (R1 * R2) ^ (3 / 2 : ℝ) * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hsq : (M4PrimeConst * R1 ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) *
          (M4PrimeConst * R2 ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) =
          (M4PrimeConst * (R1 * R2) ^ (3 / 2 : ℝ) * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((R1 * R2) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
        norm_num
        ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hCall_nn : 0 ≤ C_all := by dsimp only [C_all]; positivity
    have hξ1_nn : 0 ≤ thermalSize R1 kB T1 hbar c := by unfold thermalSize; positivity
    have hξ2_nn : 0 ≤ thermalSize R2 kB T1 hbar c := by unfold thermalSize; positivity
    have hc_gen : (3 * (Real.sqrt (budgetGen 1 Polarization.TM / (3 * Real.pi)) +
        Real.sqrt (budgetGen 1 Polarization.TE / (3 * Real.pi)))) ^ 2 = 12 := by
      simp only [budgetGen, Nat.cast_one, div_one]
      rw [show Real.pi / (3 * Real.pi) = 1 / 3 by field_simp [Real.pi_pos.ne']]
      have hsq : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hc_nm : (3 * (Real.sqrt (budgetNonMag 1 Polarization.TM / (3 * Real.pi)) +
        Real.sqrt (budgetNonMag 1 Polarization.TE / (3 * Real.pi)))) ^ 2 =
        12 * ((2 + Real.sqrt 3) / 6) := by
      simp only [budgetNonMag, Nat.cast_one, div_one]
      rw [show Real.pi / (3 * Real.pi) = 1 / 3 by field_simp [Real.pi_pos.ne'],
        show Real.pi / (2 * 1 + 1) / (3 * Real.pi) = (1 / 3) ^ 2 by field_simp [Real.pi_pos.ne']; ring,
        Real.sqrt_sq (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h3ne]
      nlinarith [h3]
    have hd12 : (1 / (8 * d ^ 2)) * 12 = 3 / (2 * d ^ 2) := by field_simp [hd.ne']; ring
    constructor
    · have h1 := hsingle4 R1 hbar kB c T1 T2 budgetGen hR1 hhbar hkB hc hT2 hT (Or.inl rfl) hξ1_le
      have h2 := hsingle4 R2 hbar kB c T1 T2 budgetGen hR2 hhbar hkB hc hT2 hT (Or.inl rfl) hξ2_le
      have hJ2_nn : 0 ≤ twoBodyJHalf R2 hbar kB c T1 T2 budgetGen (fun _ => 0) :=
        add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => by positivity)
      have hm := mul_le_mul h1 h2 hJ2_nn (by positivity)
      calc (1 / (8 * d ^ 2)) * twoBodyJHalf R1 hbar kB c T1 T2 budgetGen (fun _ => 0) *
              twoBodyJHalf R2 hbar kB c T1 T2 budgetGen (fun _ => 0)
          = (1 / (8 * d ^ 2)) * (twoBodyJHalf R1 hbar kB c T1 T2 budgetGen (fun _ => 0) *
              twoBodyJHalf R2 hbar kB c T1 T2 budgetGen (fun _ => 0)) := by ring
        _ ≤ (1 / (8 * d ^ 2)) *
              ((3 * (Real.sqrt (budgetGen 1 Polarization.TM / (3 * Real.pi)) +
                Real.sqrt (budgetGen 1 Polarization.TE / (3 * Real.pi)))) ^ 2 *
                (Real.sqrt (M4PrimeConst * R1 ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) *
                 Real.sqrt (M4PrimeConst * R2 ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c)))) *
                ((1 + C_s * thermalSize R1 kB T1 hbar c) * (1 + C_s * thermalSize R2 kB T1 hbar c))) := by
            refine mul_le_mul_of_nonneg_left (le_trans hm (le_of_eq (by ring))) (by positivity)
        _ ≤ (1 / (8 * d ^ 2)) *
              (12 * (M4PrimeConst * (R1 * R2) ^ (3 / 2 : ℝ) * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) *
                (1 + C_all * ξmax)) := by
            rw [hc_gen, hRprod]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_factor (by positivity)) (by positivity)
        _ = ((1 / (8 * d ^ 2)) * 12) * M4PrimeConst * (R1 * R2) ^ (3 / 2 : ℝ) *
              (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c)) * (1 + C_all * ξmax) := by ring
        _ = (3 * M4PrimeConst / (2 * d ^ 2)) * (R1 * R2) ^ (3 / 2 : ℝ) *
              (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c)) * (1 + C_all * ξmax) := by rw [hd12]; ring
    · have h1 := hsingle4 R1 hbar kB c T1 T2 budgetNonMag hR1 hhbar hkB hc hT2 hT (Or.inr rfl) hξ1_le
      have h2 := hsingle4 R2 hbar kB c T1 T2 budgetNonMag hR2 hhbar hkB hc hT2 hT (Or.inr rfl) hξ2_le
      have hJ2_nn : 0 ≤ twoBodyJHalf R2 hbar kB c T1 T2 budgetNonMag (fun _ => 0) :=
        add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => by positivity)
      have hm := mul_le_mul h1 h2 hJ2_nn (by positivity)
      calc (1 / (8 * d ^ 2)) * twoBodyJHalf R1 hbar kB c T1 T2 budgetNonMag (fun _ => 0) *
              twoBodyJHalf R2 hbar kB c T1 T2 budgetNonMag (fun _ => 0)
          = (1 / (8 * d ^ 2)) * (twoBodyJHalf R1 hbar kB c T1 T2 budgetNonMag (fun _ => 0) *
              twoBodyJHalf R2 hbar kB c T1 T2 budgetNonMag (fun _ => 0)) := by ring
        _ ≤ (1 / (8 * d ^ 2)) *
              ((3 * (Real.sqrt (budgetNonMag 1 Polarization.TM / (3 * Real.pi)) +
                Real.sqrt (budgetNonMag 1 Polarization.TE / (3 * Real.pi)))) ^ 2 *
                (Real.sqrt (M4PrimeConst * R1 ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) *
                 Real.sqrt (M4PrimeConst * R2 ^ 3 * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c)))) *
                ((1 + C_s * thermalSize R1 kB T1 hbar c) * (1 + C_s * thermalSize R2 kB T1 hbar c))) := by
            refine mul_le_mul_of_nonneg_left (le_trans hm (le_of_eq (by ring))) (by positivity)
        _ ≤ (1 / (8 * d ^ 2)) *
              ((12 * ((2 + Real.sqrt 3) / 6)) *
                (M4PrimeConst * (R1 * R2) ^ (3 / 2 : ℝ) * (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c))) *
                (1 + C_all * ξmax)) := by
            rw [hc_nm, hRprod]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_factor (by positivity)) (by positivity)
        _ = ((2 + Real.sqrt 3) / 6) * (((1 / (8 * d ^ 2)) * 12) * M4PrimeConst) * (R1 * R2) ^ (3 / 2 : ℝ) *
              (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c)) * (1 + C_all * ξmax) := by ring
        _ = ((2 + Real.sqrt 3) / 6) * (3 * M4PrimeConst / (2 * d ^ 2)) * (R1 * R2) ^ (3 / 2 : ℝ) *
              (kB ^ 3 * (T1 ^ 3 - T2 ^ 3) / (hbar ^ 2 * c)) * (1 + C_all * ξmax) := by rw [hd12]; ring

/-- Part (ii-c2): Subwavelength co-resonant ceiling at `L_j ≡ 0` for cold receiver `T2 = 0` (`M_3`). -/
private lemma theorem_5_iic_cold :
    ∃ C : ℝ, 0 < C ∧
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
                (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c)) * (1 + C * ξmax) := by
  have hsum_tail := summable_iic_tail
  set S_tail : ℝ := ∑' m : ℕ, (2 * ((m + 2 : ℕ) : ℝ) + 1) * (((m + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m)
  have hS_tail_nn : 0 ≤ S_tail := tsum_nonneg fun _ => by positivity
  have hfac2 := iic_fac2_bound
  · have hM3_pos : 0 < M3Const := M3Const_pos
    let C_s : ℝ := 128 * S_tail / Real.sqrt (3 * M3Const)
    let C_all : ℝ := 2 * C_s + C_s ^ 2 + 1
    have hCs_nn : 0 ≤ C_s := by dsimp only [C_s]; positivity
    have hsingle3 : ∀ (R hbar kB c T1 : ℝ) (B : ℕ → Polarization → ℝ),
        0 < R → 0 < hbar → 0 < kB → 0 < c → 0 < T1 →
        (B = budgetGen ∨ B = budgetNonMag) →
        thermalSize R kB T1 hbar c ≤ 1 / 4 →
        twoBodyJHalf R hbar kB c T1 0 B (fun _ : ℝ => 0) ≤
          (3 * (Real.sqrt (B 1 Polarization.TM / Real.pi) + Real.sqrt (B 1 Polarization.TE / Real.pi))) *
            Real.sqrt (M3Const * R ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) *
            (1 + C_s * thermalSize R kB T1 hbar c) := by
      intro R hbar kB c T1 B hR hhbar hkB hc hT1 hB hξ14
      set ξ : ℝ := thermalSize R kB T1 hbar c
      have hξ : 0 < ξ := by unfold ξ thermalSize; positivity
      set Q : ℝ := R ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))
      have hQ_pos : 0 < Q := by simp only [Q]; positivity
      obtain ⟨hρ_meas, hρ_pos, hρ_bound⟩ := twoBodyDensity_properties hhbar hkB hc (le_refl 0) hT1
      let w0 : ℝ → ℝ := fun x => (c / R) * twoBodyDensity hbar kB c T1 0 (c * x / R)
      have hw0_meas : Measurable w0 :=
        measurable_const.mul (hρ_meas.comp ((measurable_const.mul measurable_id).div_const R))
      have hw0_nn : ∀ x, 0 < x → 0 ≤ w0 x := fun x hx =>
        mul_nonneg (by positivity) (hρ_pos _ (by positivity)).le
      have hsum_0 := (summable_sqrt_and_channelOptWeight_of_exp_decay (by positivity) (by positivity) hB
        (fun _ => hw0_meas.aemeasurable) (fun _ => hw0_nn) (fun _ x hx => hρ_bound R hR x hx)).2
      have hJ_eq : twoBodyJHalf R hbar kB c T1 0 B (fun _ : ℝ => 0) =
          ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (n + 1) w0 (B (n + 1) Polarization.TM)) +
             Real.sqrt (channelOptWeight (n + 1) w0 (B (n + 1) Polarization.TE))) := by
        unfold twoBodyJHalf
        simp only [Nat.cast_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, integral_zero, Real.sqrt_zero, zero_add, Nat.succ_pos, ↓reduceIte]
        rfl
      -- Exact formula for w0 x at T2 = 0: w0 x = (Q / (2π)) * (u^3 / (e^u - 1)) * x^{-4} where u = x / ξ
      have hw0_eq : ∀ x : ℝ, 0 < x →
          w0 x = (Q / (2 * Real.pi)) * ((x / ξ) ^ 3 / (Real.exp (x / ξ) - 1)) * (x ^ 4)⁻¹ := by
        intro x hx
        dsimp only [w0, twoBodyDensity, modalEnergy, Q]
        simp only [not_le.mpr hT1, le_refl, ↓reduceIte, sub_zero]
        have hr : hbar * (c * x / R) / (kB * T1) = x / ξ := by
          simp only [ξ, thermalSize]; field_simp [hR.ne', hhbar.ne', hkB.ne', hc.ne', hT1.ne']
        have hden : (c * x / R / c) ^ 2 = x ^ 2 / R ^ 2 := by
          rw [show c * x / R / c = x / R by field_simp [hc.ne'], div_pow]
        rw [hr, hden]
        simp only [ξ, thermalSize]
        field_simp [hR.ne', hhbar.ne', hkB.ne', hc.ne', hT1.ne', Real.pi_pos.ne', hx.ne']
      -- Dipole bound (ℓ = 1): w0 x ≤ (M3Const * Q / (2π)) * hankelSq 1 x
      have hdip_w : ∀ x : ℝ, 0 < x → w0 x ≤ (M3Const * Q / (2 * Real.pi)) * hankelSq 1 x := by
        intro x hx
        rw [hw0_eq x hx]
        have hM3 := pow_three_div_exp_sub_one_le_M3 (div_pos hx hξ)
        have hH1 : (x ^ 4)⁻¹ ≤ hankelSq 1 x := by
          rw [hankelSq_one_eq hx, zpow_neg, zpow_ofNat]; linarith [zpow_nonneg hx.le (-(2 : ℤ))]
        calc (Q / (2 * Real.pi)) * ((x / ξ) ^ 3 / (Real.exp (x / ξ) - 1)) * (x ^ 4)⁻¹
            ≤ (Q / (2 * Real.pi)) * M3Const * hankelSq 1 x :=
              mul_le_mul (mul_le_mul_of_nonneg_left hM3 (by positivity)) hH1 (by positivity) (by positivity)
          _ = (M3Const * Q / (2 * Real.pi)) * hankelSq 1 x := by ring
      have hdip_opt : ∀ p : Polarization,
          channelOptWeight 1 w0 (B 1 p) ≤ (B 1 p / Real.pi) * (M3Const * Q) := by
        intro p
        have h := (channelOptWeight_global_le (budget_pos hB 1 le_rfl p).le (by positivity)
          hw0_meas.aemeasurable hw0_nn hdip_w).2.2
        refine le_trans h (le_of_eq ?_)
        field_simp [Real.pi_pos.ne']
      -- Higher modes ℓ = m + 2 ≥ 2: w0 x ≤ (64 * (m+3)^2 * (4*ξ^2)^{m+1} * (2*Q / π)) * hankelSq (m+2) x
      have hhi_w : ∀ m : ℕ, ∀ x : ℝ, 0 < x →
          w0 x ≤ (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 * ξ ^ 2) ^ (m + 1) * (2 * Q / Real.pi)) *
            hankelSq (m + 2) x := by
        intro m x hx
        set ℓ : ℕ := m + 2
        have hℓ1 : 1 ≤ ℓ := by omega
        set u : ℝ := x / ξ
        have hu : 0 < u := div_pos hx hξ
        have hu_bd : u ^ (2 * ℓ + 1) / (Real.exp u - 1) ≤ (4 : ℝ) ^ ℓ + 4 * (Nat.factorial (2 * ℓ + 2) : ℝ) := by
          by_cases hu2 : u ≤ 2
          · have h1 : u / (Real.exp u - 1) ≤ 1 := by
              rw [div_le_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))]
              linarith [Real.add_one_le_exp u]
            have hpow : u ^ (2 * ℓ) ≤ (4 : ℝ) ^ ℓ := by
              calc u ^ (2 * ℓ) ≤ 2 ^ (2 * ℓ) := pow_le_pow_left₀ hu.le hu2 _
                _ = (2 ^ 2) ^ ℓ := by rw [← pow_mul]
                _ = (4 : ℝ) ^ ℓ := by norm_num
            have heq : u ^ (2 * ℓ + 1) / (Real.exp u - 1) = u ^ (2 * ℓ) * (u / (Real.exp u - 1)) := by
              rw [pow_succ]; ring
            rw [heq]
            have hle := le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith : u ^ (2 * ℓ) * 1 ≤ (4 : ℝ) ^ ℓ)
            linarith [show (0 : ℝ) ≤ 4 * (Nat.factorial (2 * ℓ + 2) : ℝ) by positivity]
          · push Not at hu2
            have hexp_ge : Real.exp u / 2 ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
            have hle_exp : u ^ (2 * ℓ + 1) / (Real.exp u - 1) ≤ 2 * (u ^ (2 * ℓ + 1) * Real.exp (-u)) := by
              calc u ^ (2 * ℓ + 1) / (Real.exp u - 1)
                  ≤ u ^ (2 * ℓ + 1) / (Real.exp u / 2) :=
                    div_le_div_of_nonneg_left (by positivity) (half_pos (Real.exp_pos u)) hexp_ge
                _ = 2 * (u ^ (2 * ℓ + 1) * Real.exp (-u)) := by rw [Real.exp_neg]; ring
            have hfac := pow_div_factorial_le_exp hu.le (2 * ℓ + 1)
            have hfac_mul : u ^ (2 * ℓ + 1) * Real.exp (-u) ≤ (Nat.factorial (2 * ℓ + 1) : ℝ) := by
              rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]
              have hfp : (0 : ℝ) < (Nat.factorial (2 * ℓ + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
              have h1 := (div_le_iff₀ hfp).mp hfac
              linarith
            have hfac_le : (Nat.factorial (2 * ℓ + 1) : ℝ) ≤ (Nat.factorial (2 * ℓ + 2) : ℝ) := by
              exact_mod_cast Nat.factorial_le (by omega)
            linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ ℓ by positivity]
        have hrew : w0 x = (Q / (2 * Real.pi)) * (ξ ^ 2) ^ (m + 1) *
            (u ^ (2 * ℓ + 1) / (Real.exp u - 1)) * x ^ (-(2 * (ℓ : ℤ) + 2)) := by
          rw [hw0_eq x hx]
          have h1 : -(2 * (ℓ : ℤ) + 2) = -((2 * ℓ + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [h1, zpow_neg, zpow_natCast]
          have hxp : x ^ (2 * ℓ + 2) = x ^ 4 * x ^ (2 * (m + 1)) := by
            rw [← pow_add]; congr 1; omega
          have hup : u ^ (2 * ℓ + 1) = u ^ 3 * (x ^ (2 * (m + 1)) / (ξ ^ 2) ^ (m + 1)) := by
            simp only [u, ← pow_mul, mul_comm 2 (m + 1)]
            rw [← div_pow, ← pow_add, show 3 + (m + 1) * 2 = 2 * ℓ + 1 by omega]
          rw [hxp, hup]
          simp only [u]
          field_simp [hξ.ne', hx.ne', Real.pi_pos.ne']
        have hlead := hankelSq_ge_leading ℓ hℓ1 x hx
        have hfac_b := hfac2 ℓ hℓ1
        have hdd_pos : (0 : ℝ) < (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
          have : 1 ≤ Nat.doubleFactorial (2 * ℓ - 1) := le_trans (Nat.factorial_pos ℓ) (factorial_le_doubleFactorial ℓ hℓ1)
          have h1 : (0 : ℝ) < (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) := by exact_mod_cast (by omega : 0 < Nat.doubleFactorial (2 * ℓ - 1))
          exact sq_pos_of_pos h1
        have h4pow : (4 : ℝ) ^ ℓ * (ξ ^ 2) ^ (m + 1) = 4 * (4 * ξ ^ 2) ^ (m + 1) := by
          rw [show ℓ = (m + 1) + 1 by omega, pow_succ, mul_pow]; ring
        have hfac_div : ((4 : ℝ) ^ ℓ + 4 * (Nat.factorial (2 * ℓ + 2) : ℝ)) /
            (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 ≤ 64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ ℓ := by
          rw [div_le_iff₀ hdd_pos]
          simpa only [show ℓ + 1 = m + 3 by omega] using hfac_b
        rw [hrew]
        calc (Q / (2 * Real.pi)) * (ξ ^ 2) ^ (m + 1) * (u ^ (2 * ℓ + 1) / (Real.exp u - 1)) * x ^ (-(2 * (ℓ : ℤ) + 2))
            = (Q / (2 * Real.pi)) * (ξ ^ 2) ^ (m + 1) *
                ((u ^ (2 * ℓ + 1) / (Real.exp u - 1)) / (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) *
                ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 * x ^ (-(2 * (ℓ : ℤ) + 2))) := by
              field_simp [hdd_pos.ne']
          _ ≤ (Q / (2 * Real.pi)) * (ξ ^ 2) ^ (m + 1) * (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ ℓ) * hankelSq ℓ x := by
              have hdiv_le : (u ^ (2 * ℓ + 1) / (Real.exp u - 1)) / (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 ≤
                  64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ ℓ :=
                le_trans (div_le_div_of_nonneg_right hu_bd hdd_pos.le) hfac_div
              exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) hlead
                (mul_nonneg hdd_pos.le (zpow_nonneg hx.le _)) (by positivity)
          _ = 64 * ((m + 3 : ℕ) : ℝ) ^ 2 * ((4 : ℝ) ^ ℓ * (ξ ^ 2) ^ (m + 1)) * (Q / (2 * Real.pi)) * hankelSq ℓ x := by ring
          _ = (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 * ξ ^ 2) ^ (m + 1) * (2 * Q / Real.pi)) * hankelSq ℓ x := by
              rw [h4pow]; ring
      have hhi_term : ∀ m : ℕ,
          (2 * ((m + 2 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (m + 2) w0 (B (m + 2) Polarization.TM)) +
             Real.sqrt (channelOptWeight (m + 2) w0 (B (m + 2) Polarization.TE))) ≤
          (128 * Real.sqrt Q * ξ) *
            ((2 * ((m + 2 : ℕ) : ℝ) + 1) * (((m + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m)) := by
        intro m
        have hch : ∀ p : Polarization,
            Real.sqrt (channelOptWeight (m + 2) w0 (B (m + 2) p)) ≤
              64 * ((m + 3 : ℕ) : ℝ) * Real.sqrt Q * ξ * (1 / 2 : ℝ) ^ m := by
          intro p
          have hBp := (budget_pos hB (m + 2) (by omega) p).le
          have hBpi : B (m + 2) p ≤ Real.pi := le_trans (budget_le_pi_div hB (m + 2) (by omega) p)
            (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m + 2)))
          have hle := (channelOptWeight_global_le hBp (by positivity) hw0_meas.aemeasurable hw0_nn (hhi_w m)).2.2
          have h4ξ : 4 * ξ ^ 2 ≤ 1 / 4 := by nlinarith
          have hpow : (4 * ξ ^ 2) ^ (m + 1) ≤ (4 * ξ ^ 2) * (1 / 4 : ℝ) ^ m := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4ξ m) (by positivity)
          have hle_sq : channelOptWeight (m + 2) w0 (B (m + 2) p) ≤
              (64 * ((m + 3 : ℕ) : ℝ) * Real.sqrt Q * ξ * (1 / 2 : ℝ) ^ m) ^ 2 := by
            have h1 : 2 * (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * (4 * ξ ^ 2) ^ (m + 1) * (2 * Q / Real.pi)) * B (m + 2) p ≤
                2 * (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * ((4 * ξ ^ 2) * (1 / 4 : ℝ) ^ m) * (2 * Q / Real.pi)) * Real.pi :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)) (by norm_num))
                hBpi hBp (by positivity)
            have h2 : 2 * (64 * ((m + 3 : ℕ) : ℝ) ^ 2 * ((4 * ξ ^ 2) * (1 / 4 : ℝ) ^ m) * (2 * Q / Real.pi)) * Real.pi =
                1024 * ((m + 3 : ℕ) : ℝ) ^ 2 * Q * ξ ^ 2 * (1 / 4 : ℝ) ^ m := by
              field_simp [Real.pi_pos.ne']; ring
            have h3 : (64 * ((m + 3 : ℕ) : ℝ) * Real.sqrt Q * ξ * (1 / 2 : ℝ) ^ m) ^ 2 =
                4096 * ((m + 3 : ℕ) : ℝ) ^ 2 * Q * ξ ^ 2 * (1 / 4 : ℝ) ^ m := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hQ_pos.le,
                ← pow_mul, mul_comm m 2, pow_mul]; norm_num
            have h4 : 1024 * ((m + 3 : ℕ) : ℝ) ^ 2 * Q * ξ ^ 2 * (1 / 4 : ℝ) ^ m ≤
                4096 * ((m + 3 : ℕ) : ℝ) ^ 2 * Q * ξ ^ 2 * (1 / 4 : ℝ) ^ m := by
              have hnn : 0 ≤ ((m + 3 : ℕ) : ℝ) ^ 2 * Q * ξ ^ 2 * (1 / 4 : ℝ) ^ m := by positivity
              linarith
            linarith
          calc Real.sqrt (channelOptWeight (m + 2) w0 (B (m + 2) p))
              ≤ Real.sqrt ((64 * ((m + 3 : ℕ) : ℝ) * Real.sqrt Q * ξ * (1 / 2 : ℝ) ^ m) ^ 2) :=
                Real.sqrt_le_sqrt hle_sq
            _ = 64 * ((m + 3 : ℕ) : ℝ) * Real.sqrt Q * ξ * (1 / 2 : ℝ) ^ m :=
                Real.sqrt_sq (by positivity)
        have h1 := hch Polarization.TM
        have h2 := hch Polarization.TE
        have hmul := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 2 * ((m + 2 : ℕ) : ℝ) + 1 by positivity)
        linarith
      rw [hJ_eq, hsum_0.tsum_eq_zero_add]
      have hdip_sum : (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TM)) +
             Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TE))) ≤
          (3 * (Real.sqrt (B 1 Polarization.TM / Real.pi) + Real.sqrt (B 1 Polarization.TE / Real.pi))) *
            Real.sqrt (M3Const * Q) := by
        have h1 : Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TM)) ≤
            Real.sqrt (B 1 Polarization.TM / Real.pi) * Real.sqrt (M3Const * Q) := by
          rw [← Real.sqrt_mul (by have := budget_pos hB 1 le_rfl Polarization.TM; positivity)]
          exact Real.sqrt_le_sqrt (hdip_opt Polarization.TM)
        have h2 : Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TE)) ≤
            Real.sqrt (B 1 Polarization.TE / Real.pi) * Real.sqrt (M3Const * Q) := by
          rw [← Real.sqrt_mul (by have := budget_pos hB 1 le_rfl Polarization.TE; positivity)]
          exact Real.sqrt_le_sqrt (hdip_opt Polarization.TE)
        have h3 : (2 * ((0 + 1 : ℕ) : ℝ) + 1) = 3 := by norm_num
        rw [h3]; linarith
      have htail_sum : (∑' m : ℕ, (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) *
            (Real.sqrt (channelOptWeight (m + 1 + 1) w0 (B (m + 1 + 1) Polarization.TM)) +
             Real.sqrt (channelOptWeight (m + 1 + 1) w0 (B (m + 1 + 1) Polarization.TE)))) ≤
          128 * S_tail * Real.sqrt Q * ξ := by
        have h1 := Summable.tsum_le_tsum hhi_term ((summable_nat_add_iff 1).mpr hsum_0)
          (hsum_tail.mul_left (128 * Real.sqrt Q * ξ))
        rw [tsum_mul_left] at h1
        simpa only [S_tail] using le_trans h1 (le_of_eq (by ring))
      have hcB_ge : Real.sqrt 3 ≤ 3 * (Real.sqrt (B 1 Polarization.TM / Real.pi) +
          Real.sqrt (B 1 Polarization.TE / Real.pi)) := by
        have hTM_eq : B 1 Polarization.TM = Real.pi := by
          rcases hB with rfl | rfl <;> simp [budgetGen, budgetNonMag]
        rw [hTM_eq, div_self Real.pi_pos.ne', Real.sqrt_one]
        have hsq3 : Real.sqrt 3 ≤ 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith [Real.sqrt_nonneg (B 1 Polarization.TE / Real.pi)]
      have htail_abs : 128 * S_tail * Real.sqrt Q * ξ ≤
          (3 * (Real.sqrt (B 1 Polarization.TM / Real.pi) + Real.sqrt (B 1 Polarization.TE / Real.pi))) *
            Real.sqrt (M3Const * Q) * (C_s * ξ) := by
        have hrew : Real.sqrt 3 * (Real.sqrt (M3Const * Q) * (C_s * ξ)) = 128 * S_tail * Real.sqrt Q * ξ := by
          have hsq3M : Real.sqrt 3 * Real.sqrt (M3Const * Q) = Real.sqrt (3 * M3Const) * Real.sqrt Q := by
            rw [Real.sqrt_mul hM3_pos.le, ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
          calc Real.sqrt 3 * (Real.sqrt (M3Const * Q) * (C_s * ξ))
              = (Real.sqrt 3 * Real.sqrt (M3Const * Q)) * (C_s * ξ) := by ring
            _ = (Real.sqrt (3 * M3Const) * Real.sqrt Q) * ((128 * S_tail / Real.sqrt (3 * M3Const)) * ξ) := by
                rw [hsq3M]
            _ = 128 * S_tail * Real.sqrt Q * ξ := by
                field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3 * M3Const)).ne']
        conv_rhs => rw [mul_assoc]
        rw [← hrew]
        exact mul_le_mul_of_nonneg_right hcB_ge (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hCs_nn hξ.le))
      calc (2 * ((0 + 1 : ℕ) : ℝ) + 1) *
              (Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TM)) +
               Real.sqrt (channelOptWeight 1 w0 (B 1 Polarization.TE))) +
            ∑' m : ℕ, (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) *
              (Real.sqrt (channelOptWeight (m + 1 + 1) w0 (B (m + 1 + 1) Polarization.TM)) +
               Real.sqrt (channelOptWeight (m + 1 + 1) w0 (B (m + 1 + 1) Polarization.TE)))
          ≤ (3 * (Real.sqrt (B 1 Polarization.TM / Real.pi) + Real.sqrt (B 1 Polarization.TE / Real.pi))) *
              Real.sqrt (M3Const * Q) + 128 * S_tail * Real.sqrt Q * ξ := add_le_add hdip_sum htail_sum
        _ ≤ (3 * (Real.sqrt (B 1 Polarization.TM / Real.pi) + Real.sqrt (B 1 Polarization.TE / Real.pi))) *
              Real.sqrt (M3Const * Q) +
            (3 * (Real.sqrt (B 1 Polarization.TM / Real.pi) + Real.sqrt (B 1 Polarization.TE / Real.pi))) *
              Real.sqrt (M3Const * Q) * (C_s * ξ) := add_le_add (le_refl _) htail_abs
        _ = (3 * (Real.sqrt (B 1 Polarization.TM / Real.pi) + Real.sqrt (B 1 Polarization.TE / Real.pi))) *
              Real.sqrt (M3Const * Q) * (1 + C_s * ξ) := by ring
        _ = (3 * (Real.sqrt (B 1 Polarization.TM / Real.pi) + Real.sqrt (B 1 Polarization.TE / Real.pi))) *
              Real.sqrt (M3Const * R ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) * (1 + C_s * ξ) := by
            simp only [Q, mul_assoc]
    refine ⟨C_all, by dsimp only [C_all]; positivity, fun R1 R2 d hbar kB c T1 hR1 hR2 hd hhbar hkB hc hT1 hξmax => ?_⟩
    set ξmax : ℝ := max (thermalSize R1 kB T1 hbar c) (thermalSize R2 kB T1 hbar c)
    have hξ1_le : thermalSize R1 kB T1 hbar c ≤ 1 / 4 := le_trans (le_max_left _ _) hξmax
    have hξ2_le : thermalSize R2 kB T1 hbar c ≤ 1 / 4 := le_trans (le_max_right _ _) hξmax
    have hξmax_nn : 0 ≤ ξmax := le_trans (by unfold thermalSize; positivity) (le_max_left _ _)
    have hsq_factor : (1 + C_s * thermalSize R1 kB T1 hbar c) * (1 + C_s * thermalSize R2 kB T1 hbar c) ≤
        1 + C_all * ξmax := by
      have h1 : 1 + C_s * thermalSize R1 kB T1 hbar c ≤ 1 + C_s * ξmax :=
        add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left (le_max_left _ _) hCs_nn)
      have h2 : 1 + C_s * thermalSize R2 kB T1 hbar c ≤ 1 + C_s * ξmax :=
        add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left (le_max_right _ _) hCs_nn)
      have hprod := mul_le_mul h1 h2 (by unfold thermalSize; positivity) (by positivity)
      have hξ2 : ξmax ^ 2 ≤ ξmax := by nlinarith
      dsimp only [C_all]
      nlinarith [sq_nonneg C_s]
    have hRprod : Real.sqrt (M3Const * R1 ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) *
        Real.sqrt (M3Const * R2 ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) =
        M3Const * (R1 * R2) ^ (3 / 2 : ℝ) * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hsq : (M3Const * R1 ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) *
          (M3Const * R2 ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) =
          (M3Const * (R1 * R2) ^ (3 / 2 : ℝ) * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((R1 * R2) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
        norm_num
        ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hCall_nn : 0 ≤ C_all := by dsimp only [C_all]; positivity
    have hξ1_nn : 0 ≤ thermalSize R1 kB T1 hbar c := by unfold thermalSize; positivity
    have hξ2_nn : 0 ≤ thermalSize R2 kB T1 hbar c := by unfold thermalSize; positivity
    have hc_gen : (3 * (Real.sqrt (budgetGen 1 Polarization.TM / Real.pi) +
        Real.sqrt (budgetGen 1 Polarization.TE / Real.pi))) ^ 2 = 36 := by
      simp only [budgetGen, Nat.cast_one, div_one, div_self Real.pi_pos.ne', Real.sqrt_one]; norm_num
    have hc_nm : (3 * (Real.sqrt (budgetNonMag 1 Polarization.TM / Real.pi) +
        Real.sqrt (budgetNonMag 1 Polarization.TE / Real.pi))) ^ 2 =
        36 * ((2 + Real.sqrt 3) / 6) := by
      simp only [budgetNonMag, Nat.cast_one, div_one, div_self Real.pi_pos.ne', Real.sqrt_one]
      rw [show Real.pi / (2 * 1 + 1) / Real.pi = 1 / 3 by field_simp [Real.pi_pos.ne']; ring,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h3ne]
      nlinarith [h3]
    constructor
    · have h1 := hsingle3 R1 hbar kB c T1 budgetGen hR1 hhbar hkB hc hT1 (Or.inl rfl) hξ1_le
      have h2 := hsingle3 R2 hbar kB c T1 budgetGen hR2 hhbar hkB hc hT1 (Or.inl rfl) hξ2_le
      have hJ2_nn : 0 ≤ twoBodyJHalf R2 hbar kB c T1 0 budgetGen (fun _ => 0) :=
        add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => by positivity)
      have hm := mul_le_mul h1 h2 hJ2_nn (by positivity)
      calc (1 / (8 * d ^ 2)) * twoBodyJHalf R1 hbar kB c T1 0 budgetGen (fun _ => 0) *
              twoBodyJHalf R2 hbar kB c T1 0 budgetGen (fun _ => 0)
          = (1 / (8 * d ^ 2)) * (twoBodyJHalf R1 hbar kB c T1 0 budgetGen (fun _ => 0) *
              twoBodyJHalf R2 hbar kB c T1 0 budgetGen (fun _ => 0)) := by ring
        _ ≤ (1 / (8 * d ^ 2)) *
              ((3 * (Real.sqrt (budgetGen 1 Polarization.TM / Real.pi) +
                Real.sqrt (budgetGen 1 Polarization.TE / Real.pi))) ^ 2 *
                (Real.sqrt (M3Const * R1 ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) *
                 Real.sqrt (M3Const * R2 ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c)))) *
                ((1 + C_s * thermalSize R1 kB T1 hbar c) * (1 + C_s * thermalSize R2 kB T1 hbar c))) := by
            refine mul_le_mul_of_nonneg_left (le_trans hm (le_of_eq (by ring))) (by positivity)
        _ ≤ (1 / (8 * d ^ 2)) *
              (36 * (M3Const * (R1 * R2) ^ (3 / 2 : ℝ) * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) *
                (1 + C_all * ξmax)) := by
            rw [hc_gen, hRprod]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_factor (by positivity)) (by positivity)
        _ = (9 * M3Const / (2 * d ^ 2)) * (R1 * R2) ^ (3 / 2 : ℝ) *
              (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c)) * (1 + C_all * ξmax) := by
            field_simp [hd.ne']; ring
    · have h1 := hsingle3 R1 hbar kB c T1 budgetNonMag hR1 hhbar hkB hc hT1 (Or.inr rfl) hξ1_le
      have h2 := hsingle3 R2 hbar kB c T1 budgetNonMag hR2 hhbar hkB hc hT1 (Or.inr rfl) hξ2_le
      have hJ2_nn : 0 ≤ twoBodyJHalf R2 hbar kB c T1 0 budgetNonMag (fun _ => 0) :=
        add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => by positivity)
      have hm := mul_le_mul h1 h2 hJ2_nn (by positivity)
      calc (1 / (8 * d ^ 2)) * twoBodyJHalf R1 hbar kB c T1 0 budgetNonMag (fun _ => 0) *
              twoBodyJHalf R2 hbar kB c T1 0 budgetNonMag (fun _ => 0)
          = (1 / (8 * d ^ 2)) * (twoBodyJHalf R1 hbar kB c T1 0 budgetNonMag (fun _ => 0) *
              twoBodyJHalf R2 hbar kB c T1 0 budgetNonMag (fun _ => 0)) := by ring
        _ ≤ (1 / (8 * d ^ 2)) *
              ((3 * (Real.sqrt (budgetNonMag 1 Polarization.TM / Real.pi) +
                Real.sqrt (budgetNonMag 1 Polarization.TE / Real.pi))) ^ 2 *
                (Real.sqrt (M3Const * R1 ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) *
                 Real.sqrt (M3Const * R2 ^ 3 * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c)))) *
                ((1 + C_s * thermalSize R1 kB T1 hbar c) * (1 + C_s * thermalSize R2 kB T1 hbar c))) := by
            refine mul_le_mul_of_nonneg_left (le_trans hm (le_of_eq (by ring))) (by positivity)
        _ ≤ (1 / (8 * d ^ 2)) *
              ((36 * ((2 + Real.sqrt 3) / 6)) *
                (M3Const * (R1 * R2) ^ (3 / 2 : ℝ) * (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c))) *
                (1 + C_all * ξmax)) := by
            rw [hc_nm, hRprod]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_factor (by positivity)) (by positivity)
        _ = ((2 + Real.sqrt 3) / 6) * (9 * M3Const / (2 * d ^ 2)) * (R1 * R2) ^ (3 / 2 : ℝ) *
              (kB ^ 3 * T1 ^ 3 / (hbar ^ 2 * c)) * (1 + C_all * ξmax) := by
            field_simp [hd.ne']; ring

private lemma theorem_5_iic_alg :
    (1 + 1 / Real.sqrt 3) ^ 2 / 4 = (2 + Real.sqrt 3) / 6 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h3ne]
  nlinarith [h3]

/-- **Theorem 5 (`thm:twobody`, Nonequilibrium Radiative Exchange and Two-Body Far-Field Ceiling).**
Complete proof of Parts (i) and (ii) matching `theorem_5_nonequilibrium_and_twobody` in
`Statements.lean` verbatim, depending only on `hOlver : OlverAiryInput`. -/
theorem theorem_5_nonequilibrium_and_twobody_proof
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
      ((1 + 1 / Real.sqrt 3) ^ 2 / 4 = (2 + Real.sqrt 3) / 6)) := by
  have hslope_gen : Tendsto (fun ξ : ℝ => PsiG budgetGen ξ / ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (45 * M6Const / (2 * Real.pi ^ 3))) := by
    have h := PsiG_small_xi_slope (B := budgetGen) (Or.inl rfl)
    have hval : (45 * M6Const / (4 * Real.pi ^ 4)) * (budgetGen 1 Polarization.TM + budgetGen 1 Polarization.TE) =
        45 * M6Const / (2 * Real.pi ^ 3) := by
      simp only [budgetGen, Nat.cast_one, div_one]
      field_simp [Real.pi_pos.ne']
      ring
    rwa [hval] at h
  have hslope_nm : Tendsto (fun ξ : ℝ => PsiG budgetNonMag ξ / ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (15 * M6Const / Real.pi ^ 3)) := by
    have h := PsiG_small_xi_slope (B := budgetNonMag) (Or.inr rfl)
    have hval : (45 * M6Const / (4 * Real.pi ^ 4)) * (budgetNonMag 1 Polarization.TM + budgetNonMag 1 Polarization.TE) =
        15 * M6Const / Real.pi ^ 3 := by
      simp only [budgetNonMag, Nat.cast_one, div_one]
      field_simp [Real.pi_pos.ne']
      ring
    rwa [hval] at h
  exact ⟨theorem_5_ia_eq, theorem_5_ia_neq, theorem_5_ib_deriv,
    ⟨PsiG_tendsto_one hOlver (Or.inl rfl), PsiG_tendsto_one hOlver (Or.inr rfl),
      hslope_gen, hslope_nm, PsiGUnifDual_small_xi_slope⟩,
    theorem_5_ic, theorem_5_iia,
    ⟨twoBody_floor_admissible, theorem_5_iib_recovery hOlver⟩,
    ⟨theorem_5_iic_general, theorem_5_iic_cold, theorem_5_iic_alg⟩⟩

end FiniteStefanBoltzmann
