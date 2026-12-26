-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FiniteStefanBoltzmann.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

/-!
# Proof of Lemma 1 (`lem:hankel`), Chu–Grosswald Theorem, and Hankel/Impedance Helpers

This file proves:
1. `lemma_1_hankel_properties_proof` — full unconditional proof of Lemma 1 (`lem:hankel`),
   including Rayleigh's finite positive expansion `x^2 |h_ℓ^{(1)}(x)|^2 = rayleighSum ℓ x`
   via the polynomial Bessel ODE and Appell 3rd-order ODE for `P_ℓ(w) P_ℓ(-w)`.
2. The Chu (1948) / Grosswald (1978) Hurwitz and positive-realness theorems
   (`chu_grosswald_hurwitz`, `chu_grosswald_exterior_pr`),
   proved unconditionally from scratch in Lean.
3. Key Hankel and exterior-impedance helper lemmas (conjugate symmetry, Wronskian real part on
   the imaginary axis, low/high-frequency limits, holomorphicity on `ℂ_+`, continuity on
   `{Re s ≥ 0, s ≠ 0}`, log-convexity and continuity of `hankelSq`).
-/

@[expose] public section

namespace FiniteStefanBoltzmann

open scoped Topology
open Filter Set Asymptotics Polynomial

/-! ### Section 1: Reverse Bessel Polynomials and Recurrences -/

/-- The `k`-th coefficient of the reverse Bessel polynomial `P_ℓ(w)`. -/
noncomputable def besselCoeff (ℓ k : ℕ) : ℂ :=
  (Nat.factorial (ℓ + k) : ℂ) /
    ((2 : ℂ) ^ k * (Nat.factorial k : ℂ) * (Nat.factorial (ℓ - k) : ℂ))

/-- The `k`-th coefficient of Rayleigh's expansion `rayleighSum ℓ x`. -/
noncomputable def rayleighCoeff (ℓ k : ℕ) : ℝ :=
  ((Nat.factorial (2 * k) * Nat.factorial (ℓ + k) : ℕ) : ℝ) /
    ((2 : ℝ) ^ (2 * k) * ((Nat.factorial k : ℝ) ^ 2) * (Nat.factorial (ℓ - k) : ℝ))

/-- Homogenized reverse Bessel function `θ_ℓ(s) = s^ℓ P_ℓ(1/s)`. -/
noncomputable def theta (ℓ : ℕ) (s : ℂ) : ℂ :=
  s ^ ℓ * reverseBesselPoly ℓ (1 / s)

/-- Polynomial form of `θ_ℓ(s) = ∑_{k=0}^ℓ a_{ℓ,k} s^{ℓ-k}`, agreeing with `theta ℓ s` for `s ≠ 0`. -/
noncomputable def thetaPoly (ℓ : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (ℓ + 1), besselCoeff ℓ k * s ^ (ℓ - k)

lemma reverseBesselPoly_eq_sum (ℓ : ℕ) (w : ℂ) :
    reverseBesselPoly ℓ w = ∑ k ∈ Finset.range (ℓ + 1), besselCoeff ℓ k * w ^ k := rfl

lemma reverseBesselPolyDeriv_eq_sum (ℓ : ℕ) (w : ℂ) :
    reverseBesselPolyDeriv ℓ w =
      ∑ k ∈ Finset.range ℓ, (((k + 1 : ℕ) : ℂ) * besselCoeff ℓ (k + 1)) * w ^ k := by
  unfold reverseBesselPolyDeriv besselCoeff
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_div_assoc, Nat.add_assoc]

lemma besselCoeff_zero (ℓ : ℕ) : besselCoeff ℓ 0 = 1 := by
  unfold besselCoeff
  have h : (Nat.factorial ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  simp [h]

lemma besselCoeff_rec (ℓ k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ ℓ) :
    besselCoeff (ℓ + 2) k = (2 * (ℓ : ℂ) + 3) * besselCoeff (ℓ + 1) (k - 1) + besselCoeff ℓ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hj : j + 1 ≤ ℓ := hk2
  have hsub1 : ℓ + 2 - (j + 1) = (ℓ - (j + 1)) + 2 := by omega
  have hsub2 : ℓ + 1 - j = (ℓ - (j + 1)) + 2 := by omega
  have hadd1 : ℓ + 2 + (j + 1) = (ℓ + (j + 1)) + 2 := by omega
  have hadd2 : ℓ + 1 + j = ℓ + (j + 1) := by omega
  unfold besselCoeff
  simp only [Nat.add_sub_cancel, hsub1, hsub2, hadd1, hadd2]
  set m := ℓ + (j + 1)
  set r := ℓ - (j + 1)
  have hfac_m : (Nat.factorial (m + 2) : ℂ) =
      ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (Nat.factorial m : ℂ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hfac_r : (Nat.factorial (r + 2) : ℂ) =
      ((r + 2 : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ) * (Nat.factorial r : ℂ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hfac_j : (Nat.factorial (j + 1) : ℂ) = ((j + 1 : ℕ) : ℂ) * (Nat.factorial j : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2j : (2 : ℂ) ^ (j + 1) = 2 * (2 : ℂ) ^ j := by rw [pow_succ]; ring
  rw [hfac_m, hfac_r, hfac_j, h2j]
  have hne1 : (2 : ℂ) ^ j ≠ 0 := by positivity
  have hne2 : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hne3 : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hne4 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hne5 : ((r + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hne6 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp
  have hℓ_eq : (ℓ : ℂ) = (r : ℂ) + (j : ℂ) + 1 := by
    exact_mod_cast (show ℓ = r + j + 1 by omega)
  have hm_eq : (m : ℂ) = (r : ℂ) + 2 * (j : ℂ) + 2 := by
    exact_mod_cast (show m = r + 2 * j + 2 by omega)
  push_cast
  rw [hℓ_eq, hm_eq]
  ring

lemma besselCoeff_top (ℓ : ℕ) :
    besselCoeff (ℓ + 2) (ℓ + 2) = (2 * (ℓ : ℂ) + 3) * besselCoeff (ℓ + 1) (ℓ + 1) := by
  unfold besselCoeff
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
  have h1 : ℓ + 2 + (ℓ + 2) = (ℓ + 1 + (ℓ + 1)) + 2 := by omega
  rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ (ℓ + 1), pow_succ]
  have hne1 : (2 : ℂ) ^ (ℓ + 1) ≠ 0 := by positivity
  have hne2 : (Nat.factorial (ℓ + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : ((ℓ + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp
  push_cast
  ring

lemma besselCoeff_subtop (ℓ : ℕ) :
    besselCoeff (ℓ + 2) (ℓ + 1) = (2 * (ℓ : ℂ) + 3) * besselCoeff (ℓ + 1) ℓ := by
  unfold besselCoeff
  have hs1 : ℓ + 2 - (ℓ + 1) = 1 := by omega
  have hs2 : ℓ + 1 - ℓ = 1 := by omega
  have ha1 : ℓ + 2 + (ℓ + 1) = (ℓ + 1 + ℓ) + 2 := by omega
  rw [hs1, hs2, ha1, Nat.factorial_one, Nat.cast_one, mul_one,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ ℓ, pow_succ]
  have hne1 : (2 : ℂ) ^ ℓ ≠ 0 := by positivity
  have hne2 : (Nat.factorial ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : ((ℓ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp
  push_cast
  ring

lemma reverseBesselPoly_zero (w : ℂ) : reverseBesselPoly 0 w = 1 := by
  simp [reverseBesselPoly]

lemma reverseBesselPoly_one (w : ℂ) : reverseBesselPoly 1 w = 1 + w := by
  rw [reverseBesselPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  unfold besselCoeff
  norm_num [Nat.factorial]

/-- Three-term recurrence for `reverseBesselPoly`:
`P_{ℓ+2}(w) = (2ℓ + 3) w P_{ℓ+1}(w) + P_ℓ(w)`. -/
theorem reverseBesselPoly_succ_succ (ℓ : ℕ) (w : ℂ) :
    reverseBesselPoly (ℓ + 2) w =
      (2 * (ℓ : ℂ) + 3) * w * reverseBesselPoly (ℓ + 1) w + reverseBesselPoly ℓ w := by
  simp only [reverseBesselPoly_eq_sum]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
  rw [Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, besselCoeff_zero]
  rw [besselCoeff_top, besselCoeff_subtop]
  have hmid : ∑ k ∈ Finset.range ℓ, besselCoeff (ℓ + 2) (k + 1) * w ^ (k + 1) =
      ∑ k ∈ Finset.range ℓ,
        ((2 * (ℓ : ℂ) + 3) * w * (besselCoeff (ℓ + 1) k * w ^ k) +
          besselCoeff ℓ (k + 1) * w ^ (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k + 1 ≤ ℓ := Finset.mem_range.mp hk
    rw [besselCoeff_rec ℓ (k + 1) (Nat.succ_pos k) hk']
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    ring
  rw [hmid, Finset.sum_add_distrib]
  ring

lemma besselCoeff_deriv_rec (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    besselCoeff (n + 1) k - ((n + 2 - k : ℕ) : ℂ) * besselCoeff (n + 1) (k - 1) =
      besselCoeff n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hs1 : n + 1 - (j + 1) = n - (j + 1) + 1 := by omega
  have hs2 : n + 1 - j = n - (j + 1) + 2 := by omega
  have hs3 : n + 2 - (j + 1) = n - (j + 1) + 2 := by omega
  have ha1 : n + 1 + (j + 1) = (n + (j + 1)) + 1 := by omega
  have ha2 : n + 1 + j = n + (j + 1) := by omega
  unfold besselCoeff
  simp only [Nat.add_sub_cancel, hs1, hs2, hs3, ha1, ha2]
  set m := n + (j + 1)
  set r := n - (j + 1)
  rw [Nat.factorial_succ m, Nat.factorial_succ (r + 1), Nat.factorial_succ r,
      Nat.factorial_succ j, pow_succ (2 : ℂ) j]
  have hne1 : (2 : ℂ) ^ j ≠ 0 := by positivity
  have hne2 : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hne3 : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hne4 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hne5 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hne6 : ((r + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp
  have hm_eq : (m : ℂ) = (r : ℂ) + 2 * (j : ℂ) + 2 := by
    exact_mod_cast (show m = r + 2 * j + 2 by omega)
  push_cast
  rw [hm_eq]
  ring

lemma besselCoeff_deriv_top (n : ℕ) :
    besselCoeff (n + 1) (n + 1) = besselCoeff (n + 1) n := by
  unfold besselCoeff
  have hs1 : n + 1 - (n + 1) = 0 := by omega
  have hs2 : n + 1 - n = 1 := by omega
  have ha1 : n + 1 + (n + 1) = (n + 1 + n) + 1 := by omega
  rw [hs1, hs2, ha1, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, mul_one,
      Nat.factorial_succ (n + 1 + n), Nat.factorial_succ n, pow_succ]
  have hne1 : (2 : ℂ) ^ n ≠ 0 := by positivity
  have hne2 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hne3 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp
  push_cast
  ring

/-- Exact derivative identity relating `P_{n+1}'`, `P_{n+1}`, and `P_n`:
`P_{n+1}(w) + w^2 P_{n+1}'(w) - (n + 1) w P_{n+1}(w) = P_n(w)`. -/
theorem reverseBesselPoly_deriv_identity (n : ℕ) (w : ℂ) :
    reverseBesselPoly (n + 1) w + w ^ 2 * reverseBesselPolyDeriv (n + 1) w -
      ((n + 1 : ℕ) : ℂ) * w * reverseBesselPoly (n + 1) w =
      reverseBesselPoly n w := by
  rw [reverseBesselPoly_eq_sum (n + 1), reverseBesselPolyDeriv_eq_sum (n + 1),
      reverseBesselPoly_eq_sum n]
  rw [Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range (n + 2), besselCoeff (n + 1) k * w ^ k =
      1 + (∑ j ∈ Finset.range n, besselCoeff (n + 1) (j + 1) * w ^ (j + 1)) +
        besselCoeff (n + 1) (n + 1) * w ^ (n + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, besselCoeff_zero]
    ring
  have h2 : ∑ k ∈ Finset.range (n + 1),
      w ^ 2 * (((k + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (k + 1) * w ^ k) =
      (∑ j ∈ Finset.range n,
        ((j + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (j + 1) * w ^ (j + 2)) +
      ((n + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (n + 1) * w ^ (n + 2) := by
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl; intro j _; ring
    · ring
  have h3 : ∑ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : ℂ) * w * (besselCoeff (n + 1) k * w ^ k) =
      ((n + 1 : ℕ) : ℂ) * w +
      (∑ j ∈ Finset.range n,
        ((n + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (j + 1) * w ^ (j + 2)) +
      ((n + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (n + 1) * w ^ (n + 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, besselCoeff_zero]
    have hmid : ∑ j ∈ Finset.range n,
        ((n + 1 : ℕ) : ℂ) * w * (besselCoeff (n + 1) (j + 1) * w ^ (j + 1)) =
        ∑ j ∈ Finset.range n,
          ((n + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (j + 1) * w ^ (j + 2) := by
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hmid]; ring
  rw [h1, h2, h3]
  have h4 : (∑ j ∈ Finset.range n,
        ((j + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (j + 1) * w ^ (j + 2)) -
      (∑ j ∈ Finset.range n,
        ((n + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (j + 1) * w ^ (j + 2)) =
      -(∑ j ∈ Finset.range n,
        ((n - j : ℕ) : ℂ) * besselCoeff (n + 1) (j + 1) * w ^ (j + 2)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt (Finset.mem_range.mp hj)
    have hcast : ((n - j : ℕ) : ℂ) = (n : ℂ) - (j : ℂ) := Nat.cast_sub hjn
    rw [hcast]; push_cast; ring
  have hcombine :
      1 + (∑ j ∈ Finset.range n, besselCoeff (n + 1) (j + 1) * w ^ (j + 1)) +
        besselCoeff (n + 1) (n + 1) * w ^ (n + 1) +
        ((∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (j + 1) * w ^ (j + 2)) +
          ((n + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (n + 1) * w ^ (n + 2)) -
        (((n + 1 : ℕ) : ℂ) * w +
          (∑ j ∈ Finset.range n, ((n + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (j + 1) * w ^ (j + 2)) +
          ((n + 1 : ℕ) : ℂ) * besselCoeff (n + 1) (n + 1) * w ^ (n + 2)) =
      1 + (∑ j ∈ Finset.range n, besselCoeff (n + 1) (j + 1) * w ^ (j + 1)) +
        besselCoeff (n + 1) (n + 1) * w ^ (n + 1) -
        ((n + 1 : ℕ) : ℂ) * w -
        (∑ j ∈ Finset.range n, ((n - j : ℕ) : ℂ) * besselCoeff (n + 1) (j + 1) * w ^ (j + 2)) := by
    linear_combination h4
  rw [hcombine]
  have hsub_sum :
      ((n + 1 : ℕ) : ℂ) * w +
        (∑ j ∈ Finset.range n, ((n - j : ℕ) : ℂ) * besselCoeff (n + 1) (j + 1) * w ^ (j + 2)) =
      (∑ k ∈ Finset.range n, ((n + 1 - k : ℕ) : ℂ) * besselCoeff (n + 1) k * w ^ (k + 1)) +
        besselCoeff (n + 1) n * w ^ (n + 1) := by
    cases n with
    | zero =>
      simp [besselCoeff_zero]
    | succ m =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, besselCoeff_zero, mul_one, Nat.add_sub_cancel_left]
      have hsub_eq : ∑ j ∈ Finset.range m,
          ((m + 1 - j : ℕ) : ℂ) * besselCoeff (m + 2) (j + 1) * w ^ (j + 2) =
          ∑ k ∈ Finset.range m,
            ((m + 1 + 1 - (k + 1) : ℕ) : ℂ) * besselCoeff (m + 1 + 1) (k + 1) * w ^ (k + 1 + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        have : m + 1 + 1 - (j + 1) = m + 1 - j := by omega
        rw [this]
      rw [hsub_eq]
      simp only [Nat.cast_one, one_mul, zero_add, pow_one]
      ring
  have hRHS : ∑ k ∈ Finset.range (n + 1), besselCoeff n k * w ^ k =
      1 + ∑ k ∈ Finset.range n, besselCoeff n (k + 1) * w ^ (k + 1) := by
    rw [Finset.sum_range_succ']
    simp [besselCoeff_zero, add_comm]
  rw [hRHS]
  have hstep :
      (∑ j ∈ Finset.range n, besselCoeff (n + 1) (j + 1) * w ^ (j + 1)) -
        (∑ k ∈ Finset.range n, ((n + 1 - k : ℕ) : ℂ) * besselCoeff (n + 1) k * w ^ (k + 1)) =
      ∑ k ∈ Finset.range n, besselCoeff n (k + 1) * w ^ (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k + 1 ≤ n := Finset.mem_range.mp hk
    have hrec := besselCoeff_deriv_rec n (k + 1) (Nat.succ_pos k) hk'
    have hsub : n + 2 - (k + 1) = n + 1 - k := by omega
    rw [hsub, Nat.add_sub_cancel] at hrec
    rw [← hrec]; ring
  rw [besselCoeff_deriv_top n]
  linear_combination -hsub_sum + hstep

lemma theta_eq_thetaPoly (ℓ : ℕ) {s : ℂ} (hs : s ≠ 0) :
    theta ℓ s = thetaPoly ℓ s := by
  unfold theta thetaPoly reverseBesselPoly besselCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkl : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [one_div, inv_pow, ← mul_assoc, mul_comm (s ^ ℓ), mul_assoc]
  congr 1
  have hpow : s ^ ℓ = s ^ (ℓ - k) * s ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkl]
  rw [hpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hs), mul_one]

lemma thetaPoly_zero (s : ℂ) : thetaPoly 0 s = 1 := by
  simp [thetaPoly, besselCoeff_zero]

lemma thetaPoly_one (s : ℂ) : thetaPoly 1 s = s + 1 := by
  rw [thetaPoly, Finset.sum_range_succ, Finset.sum_range_one]
  unfold besselCoeff
  norm_num [Nat.factorial]

lemma thetaPoly_succ_succ (ℓ : ℕ) (s : ℂ) :
    thetaPoly (ℓ + 2) s = (2 * (ℓ : ℂ) + 3) * thetaPoly (ℓ + 1) s + s ^ 2 * thetaPoly ℓ s := by
  by_cases hs : s = 0
  · subst hs
    have hval : ∀ m : ℕ, thetaPoly m 0 = besselCoeff m m := by
      intro m
      unfold thetaPoly
      rw [Finset.sum_range_succ]
      have h0 : ∑ k ∈ Finset.range m, besselCoeff m k * (0 : ℂ) ^ (m - k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hne : m - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
        simp [zero_pow hne]
      rw [h0, zero_add, Nat.sub_self, pow_zero, mul_one]
    rw [hval (ℓ + 2), hval (ℓ + 1), zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero,
        besselCoeff_top]
  · rw [← theta_eq_thetaPoly (ℓ + 2) hs, ← theta_eq_thetaPoly (ℓ + 1) hs,
        ← theta_eq_thetaPoly ℓ hs]
    unfold theta
    rw [reverseBesselPoly_succ_succ ℓ (1 / s)]
    field_simp
    ring

lemma theta_zero (s : ℂ) : theta 0 s = 1 := by
  simp [theta, reverseBesselPoly_zero]

lemma theta_one {s : ℂ} (hs : s ≠ 0) : theta 1 s = s + 1 := by
  rw [theta_eq_thetaPoly 1 hs, thetaPoly_one]

lemma theta_succ_succ (ℓ : ℕ) {s : ℂ} (hs : s ≠ 0) :
    theta (ℓ + 2) s = (2 * (ℓ : ℂ) + 3) * theta (ℓ + 1) s + s ^ 2 * theta ℓ s := by
  rw [theta_eq_thetaPoly _ hs, theta_eq_thetaPoly _ hs, theta_eq_thetaPoly _ hs]
  exact thetaPoly_succ_succ ℓ s

lemma exteriorImpedance_eq_theta_ratio (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {s : ℂ} (hs : s ≠ 0)
    (ht : theta ℓ s ≠ 0) :
    exteriorImpedance ℓ s = (ℓ : ℂ) / s + s * theta (ℓ - 1) s / theta ℓ s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simp only [Nat.add_sub_cancel]
  have hPne : reverseBesselPoly (n + 1) (1 / s) ≠ 0 := by
    intro hP
    apply ht
    rw [theta, hP, mul_zero]
  have hid := reverseBesselPoly_deriv_identity n (1 / s)
  unfold exteriorImpedance theta
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hsn : s ^ n ≠ 0 := pow_ne_zero n hs
  have hsn1 : s ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hs
  rw [pow_succ s n]
  field_simp [hs, hs2, hsn, hsn1, hPne]
  have hid' : s ^ 2 * reverseBesselPoly (n + 1) (1 / s) + reverseBesselPolyDeriv (n + 1) (1 / s) -
      ((n + 1 : ℕ) : ℂ) * s * reverseBesselPoly (n + 1) (1 / s) =
      s ^ 2 * reverseBesselPoly n (1 / s) := by
    have hmul := congrArg (s ^ 2 * ·) hid
    field_simp [hs] at hmul
    linear_combination hmul
  linear_combination hid'

/-- Bundled recurrence and impedance-ratio identity for `theta ℓ s = s^ℓ P_ℓ(1/s)`. -/
theorem reverseBesselPoly_recurrence :
    (∀ s : ℂ, theta 0 s = 1) ∧
    (∀ s : ℂ, s ≠ 0 → theta 1 s = s + 1) ∧
    (∀ (ℓ : ℕ) (s : ℂ), s ≠ 0 →
      theta (ℓ + 2) s = (2 * (ℓ : ℂ) + 3) * theta (ℓ + 1) s + s ^ 2 * theta ℓ s) ∧
    (∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ s : ℂ, s ≠ 0 → theta ℓ s ≠ 0 →
      exteriorImpedance ℓ s = (ℓ : ℂ) / s + s * theta (ℓ - 1) s / theta ℓ s) :=
  ⟨theta_zero, fun _ hs => theta_one hs, fun ℓ _ hs => theta_succ_succ ℓ hs,
   fun ℓ hℓ _ hs ht => exteriorImpedance_eq_theta_ratio ℓ hℓ hs ht⟩

/-! ### Section 2: Chu–Grosswald Hurwitz and Positive-Realness Theorem -/

private lemma inv_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

private lemma inv_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ (z⁻¹).re := by
  rw [Complex.inv_re]
  exact div_nonneg hz (Complex.normSq_nonneg z)

/-- Inductive core of Chu–Grosswald: for `Re s ≥ 0`, `s ≠ 0`, and every `ℓ ≥ 1`,
`θ_ℓ(s) ≠ 0` and `Re (θ_ℓ(s) / (s θ_{ℓ-1}(s))) > 0`. -/
lemma theta_ratio_re_pos (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    theta ℓ s ≠ 0 ∧ 0 < (theta ℓ s / (s * theta (ℓ - 1) s)).re := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  clear hℓ
  induction n with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, theta_zero, mul_one, theta_one hs0]
    have hre : 0 < ((s + 1) / s).re := by
      have heq : (s + 1) / s = 1 + s⁻¹ := by field_simp [hs0]
      rw [heq, Complex.add_re, Complex.one_re]
      linarith [inv_re_nonneg hs]
    have hne : s + 1 ≠ 0 := by
      intro h
      have : (s + 1).re = 0 := by simp [h]
      simp only [Complex.add_re, Complex.one_re] at this
      linarith
    exact ⟨hne, hre⟩
  | succ k ih =>
    obtain ⟨htk, hW⟩ := ih
    simp only [Nat.add_sub_cancel] at hW ⊢
    set W := theta (k + 1) s / (s * theta k s)
    have hW0 : W ≠ 0 := by intro h; simp [h] at hW
    have htk0 : theta k s ≠ 0 := by
      intro h
      apply hW0
      simp [W, h]
    have hsplit : theta (k + 2) s / (s * theta (k + 1) s) =
        ((2 * (k : ℂ) + 3) * s⁻¹) + W⁻¹ := by
      rw [theta_succ_succ k hs0]
      simp only [W]
      field_simp [hs0, htk, htk0]
    have hre1 : 0 ≤ (((2 * (k : ℂ) + 3) * s⁻¹)).re := by
      have hreal : ((2 * (k : ℂ) + 3) * s⁻¹).re = (2 * (k : ℝ) + 3) * (s⁻¹).re := by
        have : (2 * (k : ℂ) + 3) = ((2 * (k : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.re_ofReal_mul]
      rw [hreal]
      exact mul_nonneg (by positivity) (inv_re_nonneg hs)
    have hre2 : 0 < (W⁻¹).re := inv_re_pos hW
    have hre : 0 < (theta (k + 2) s / (s * theta (k + 1) s)).re := by
      rw [hsplit, Complex.add_re]
      linarith
    have hne : theta (k + 2) s ≠ 0 := by
      intro h
      simp [h] at hre
    exact ⟨hne, hre⟩

/-- **Chu (1948) / Grosswald (1978) Hurwitz Theorem**:
For every `ℓ ≥ 1` and `s ∈ ℂ` with `Re s ≥ 0` and `s ≠ 0`, `P_ℓ(1/s) ≠ 0`. -/
theorem chu_grosswald_hurwitz (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (s : ℂ) (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    reverseBesselPoly ℓ (1 / s) ≠ 0 := by
  have ht := (theta_ratio_re_pos ℓ hℓ hs hs0).1
  intro hP
  apply ht
  rw [theta, hP, mul_zero]

/-- **Chu (1948) / Grosswald (1978) Exterior Positive-Realness Theorem**:
For every `ℓ ≥ 1` and `s ∈ ℂ` with `Re s ≥ 0` and `s ≠ 0`,
`0 < Re(Z_ℓ^{TM}(s) - ℓ / s)`. -/
theorem chu_grosswald_exterior_pr (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (s : ℂ) (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    0 < (exteriorImpedance ℓ s - (ℓ : ℂ) / s).re := by
  obtain ⟨ht, hW⟩ := theta_ratio_re_pos ℓ hℓ hs hs0
  rw [exteriorImpedance_eq_theta_ratio ℓ hℓ hs0 ht]
  have hsub : (ℓ : ℂ) / s + s * theta (ℓ - 1) s / theta ℓ s - (ℓ : ℂ) / s =
      (theta ℓ s / (s * theta (ℓ - 1) s))⁻¹ := by
    rw [inv_div]
    ring
  rw [hsub]
  exact inv_re_pos hW

/-! ### Section 3: Rayleigh's Identity via the Polynomial Bessel & Appell 3rd-Order ODE -/

/-- `reverseBesselPoly ℓ` as a formal polynomial in `Polynomial ℂ`. -/
private noncomputable def besselPoly (ℓ : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (ℓ + 1), Polynomial.C (besselCoeff ℓ k) * Polynomial.X ^ k

private lemma eval_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (w : ℂ) :
    (∑ i ∈ s, f i).eval w = ∑ i ∈ s, (f i).eval w :=
  map_sum (Polynomial.evalRingHom w) f s

private lemma coeff_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℂ k) f s

private lemma besselPoly_eval (ℓ : ℕ) (w : ℂ) :
    (besselPoly ℓ).eval w = reverseBesselPoly ℓ w := by
  unfold besselPoly
  rw [reverseBesselPoly_eq_sum, eval_finset_sum']
  apply Finset.sum_congr rfl
  intro k _
  simp

private lemma besselPoly_coeff (ℓ k : ℕ) :
    (besselPoly ℓ).coeff k = if k ≤ ℓ then besselCoeff ℓ k else 0 := by
  unfold besselPoly
  rw [coeff_finset_sum']
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private lemma coeff_X_mul_deriv (p : Polynomial ℂ) (k : ℕ) :
    (X * derivative p).coeff k = (k : ℂ) * p.coeff k := by
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_derivative]; ring

private lemma coeff_X_sq_mul_deriv2 (p : Polynomial ℂ) (k : ℕ) :
    (X ^ 2 * derivative (derivative p)).coeff k =
      (k : ℂ) * ((k : ℂ) - 1) * p.coeff k := by
  rcases k with _ | _ | k
  · simp
  · simp [pow_two, mul_assoc]
  · rw [Polynomial.coeff_X_pow_mul']
    simp only [show 2 ≤ k + 1 + 1 by omega, ↓reduceIte,
      show k + 1 + 1 - 2 = k by omega, Polynomial.coeff_derivative]
    push_cast; ring

private lemma coeff_X_pow_4_mul_deriv3 (p : Polynomial ℂ) (m : ℕ) :
    (X ^ 4 * derivative (derivative (derivative p))).coeff (m + 1) =
      (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) * p.coeff m := by
  rcases m with _ | _ | _ | m
  · rw [Polynomial.coeff_X_pow_mul']; simp
  · rw [Polynomial.coeff_X_pow_mul']; simp
  · rw [Polynomial.coeff_X_pow_mul']; simp
  · rw [Polynomial.coeff_X_pow_mul']
    simp only [show 4 ≤ m + 1 + 1 + 1 + 1 by omega, ↓reduceIte,
      show m + 1 + 1 + 1 + 1 - 4 = m by omega, Polynomial.coeff_derivative]
    push_cast; ring

private lemma coeff_X_pow_3_mul_deriv2 (p : Polynomial ℂ) (m : ℕ) :
    (X ^ 3 * derivative (derivative p)).coeff (m + 1) =
      (m : ℂ) * ((m : ℂ) - 1) * p.coeff m := by
  rcases m with _ | _ | m
  · rw [Polynomial.coeff_X_pow_mul']; simp
  · rw [Polynomial.coeff_X_pow_mul']; simp
  · rw [Polynomial.coeff_X_pow_mul']
    simp only [show 3 ≤ m + 1 + 1 + 1 by omega, ↓reduceIte,
      show m + 1 + 1 + 1 - 3 = m by omega, Polynomial.coeff_derivative]
    push_cast; ring

private lemma coeff_X_sq_mul_deriv (p : Polynomial ℂ) (m : ℕ) :
    (X ^ 2 * derivative p).coeff (m + 1) = (m : ℂ) * p.coeff m := by
  rcases m with _ | m
  · rw [Polynomial.coeff_X_pow_mul']; simp
  · rw [Polynomial.coeff_X_pow_mul']
    simp only [show 2 ≤ m + 1 + 1 by omega, ↓reduceIte,
      show m + 1 + 1 - 2 = m by omega, Polynomial.coeff_derivative]
    push_cast; ring

private lemma coeff_comp_neg_X' (p : Polynomial ℂ) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1 : ℂ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
    ring
  | monomial k a =>
    rw [Polynomial.monomial_comp, Polynomial.C_mul_X_pow_eq_monomial.symm]
    have hneg : (-X : Polynomial ℂ) ^ k = C ((-1 : ℂ) ^ k) * X ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
    rw [hneg, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

/-- The classical 2nd-order Bessel polynomial ODE:
`X^2 P_ℓ'' + 2(X + 1) P_ℓ' - ℓ(ℓ + 1) P_ℓ = 0`. -/
private lemma besselPoly_ode (ℓ : ℕ) :
    X ^ 2 * derivative (derivative (besselPoly ℓ)) +
      2 * (X + 1) * derivative (besselPoly ℓ) -
      C ((ℓ * (ℓ + 1) : ℕ) : ℂ) * besselPoly ℓ = 0 := by
  ext k
  have hrewrite :
      X ^ 2 * derivative (derivative (besselPoly ℓ)) +
        2 * (X + 1) * derivative (besselPoly ℓ) -
        C ((ℓ * (ℓ + 1) : ℕ) : ℂ) * besselPoly ℓ =
      X ^ 2 * derivative (derivative (besselPoly ℓ)) +
        C 2 * (X * derivative (besselPoly ℓ)) +
        C 2 * derivative (besselPoly ℓ) -
        C ((ℓ * (ℓ + 1) : ℕ) : ℂ) * besselPoly ℓ := by
    simp only [map_ofNat]; ring
  rw [hrewrite]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero, coeff_X_sq_mul_deriv2, coeff_X_mul_deriv,
    Polynomial.coeff_derivative, besselPoly_coeff]
  by_cases hkl : k ≤ ℓ
  · by_cases hkl1 : k + 1 ≤ ℓ
    · simp only [hkl, hkl1, ↓reduceIte]
      have hsub : ℓ - k = (ℓ - (k + 1)) + 1 := by omega
      have hadd : ℓ + (k + 1) = (ℓ + k) + 1 := by omega
      unfold besselCoeff
      rw [hsub, hadd, Nat.factorial_succ (ℓ + k), Nat.factorial_succ (ℓ - (k + 1)),
          Nat.factorial_succ k, pow_succ (2 : ℂ) k]
      have hne1 : (2 : ℂ) ^ k ≠ 0 := by positivity
      have hne2 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hne3 : (Nat.factorial (ℓ - (k + 1)) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne4 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hne5 : ((ℓ - (k + 1) + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hℓ_eq : (ℓ : ℂ) = ((ℓ - (k + 1) : ℕ) : ℂ) + (k : ℂ) + 1 := by
        exact_mod_cast (show ℓ = ℓ - (k + 1) + k + 1 by omega)
      field_simp
      push_cast
      rw [hℓ_eq]
      ring
    · have hk_eq : k = ℓ := by omega
      subst hk_eq
      simp only [le_refl, hkl1, ↓reduceIte]
      push_cast; ring
  · have hkl1 : ¬ (k + 1 ≤ ℓ) := by omega
    simp [hkl, hkl1]

/-- Appell's 3rd-order polynomial ODE for `u(X) = P_ℓ(X) P_ℓ(-X)`:
`X^4 u''' + 6 X^3 u'' + (6 X^2 - 4 L X^2 - 4) u' - 4 L X u = 0` where `L = ℓ(ℓ + 1)`. -/
private lemma besselPoly_prod_ode (ℓ : ℕ) :
    let f := besselPoly ℓ
    let g := (besselPoly ℓ).comp (-X)
    let u := f * g
    let L : ℂ := ((ℓ * (ℓ + 1) : ℕ) : ℂ)
    X ^ 4 * derivative (derivative (derivative u)) +
      6 * X ^ 3 * derivative (derivative u) +
      (6 * X ^ 2 - 4 * C L * X ^ 2 - 4) * derivative u -
      4 * C L * X * u = 0 := by
  intro f g u L
  have hf : X ^ 2 * derivative (derivative f) + 2 * (X + 1) * derivative f - C L * f = 0 :=
    besselPoly_ode ℓ
  have hdg : derivative g = -(derivative f).comp (-X) := by
    change derivative (f.comp (-X)) = -(derivative f).comp (-X)
    rw [Polynomial.derivative_comp]
    simp
  have hddg : derivative (derivative g) = (derivative (derivative f)).comp (-X) := by
    rw [hdg, derivative_neg, Polynomial.derivative_comp]
    simp
  have hg : X ^ 2 * derivative (derivative g) + 2 * (X - 1) * derivative g - C L * g = 0 := by
    have hcomp := congrArg (fun p : Polynomial ℂ => p.comp (-X)) hf
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.ofNat_comp,
      Polynomial.one_comp, Polynomial.zero_comp] at hcomp
    have hneg2 : (-X : Polynomial ℂ) ^ 2 = X ^ 2 := by ring
    rw [hneg2, ← hddg] at hcomp
    have hfg : (derivative f).comp (-X) = -derivative g := by rw [hdg]; ring
    rw [hfg] at hcomp
    change X ^ 2 * derivative (derivative g) + 2 * (-X + 1) * -derivative g - C L * g = 0 at hcomp
    linear_combination hcomp
  set v := derivative f * g - f * derivative g
  have hu1 : derivative u = derivative f * g + f * derivative g := by
    simp [u, Polynomial.derivative_mul]
  have hu2 : derivative (derivative u) =
      derivative (derivative f) * g + 2 * derivative f * derivative g +
        f * derivative (derivative g) := by
    rw [hu1, derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul]
    ring
  have hv1 : derivative v = derivative (derivative f) * g - f * derivative (derivative g) := by
    simp only [v, derivative_sub, Polynomial.derivative_mul]
    ring
  have hE1 : X ^ 2 * derivative v + 2 * X * v + 2 * derivative u = 0 := by
    rw [hv1, hu1]
    simp only [v]
    linear_combination g * hf - f * hg
  have hE2 : X ^ 2 * derivative (derivative u) + 2 * X * derivative u - 2 * C L * u -
      2 * X ^ 2 * derivative f * derivative g + 2 * v = 0 := by
    rw [hu2, hu1]
    simp only [u, v]
    linear_combination g * hf + f * hg
  have hE3 : derivative (X ^ 2 * derivative f * derivative g) +
      2 * X * derivative f * derivative g - C L * derivative u = 0 := by
    have hd : derivative (X ^ 2 * derivative f * derivative g) =
        2 * X * derivative f * derivative g +
          X ^ 2 * derivative (derivative f) * derivative g +
          X ^ 2 * derivative f * derivative (derivative g) := by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      simp only [Nat.cast_ofNat, map_ofNat]
      ring
    rw [hd, hu1]
    linear_combination derivative g * hf + derivative f * hg
  have hE2' : derivative (X ^ 2 * derivative (derivative u) + 2 * X * derivative u -
      2 * C L * u - 2 * X ^ 2 * derivative f * derivative g + 2 * v) = 0 := by
    rw [hE2, derivative_zero]
  have hE2'_exp :
      X ^ 2 * derivative (derivative (derivative u)) + 4 * X * derivative (derivative u) +
        2 * derivative u - 2 * C L * derivative u -
        2 * derivative (X ^ 2 * derivative f * derivative g) + 2 * derivative v = 0 := by
    have h1 : derivative (X ^ 2 * derivative (derivative u)) =
        2 * X * derivative (derivative u) + X ^ 2 * derivative (derivative (derivative u)) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      simp only [Nat.cast_ofNat, map_ofNat]
      ring
    have h2 : derivative (2 * X * derivative u) =
        2 * derivative u + 2 * X * derivative (derivative u) := by
      have heq : (2 : Polynomial ℂ) * X * derivative u = C (2 : ℂ) * (X * derivative u) := by
        simp only [map_ofNat]; ring
      rw [heq, Polynomial.derivative_C_mul, Polynomial.derivative_mul, derivative_X]
      simp only [map_ofNat]; ring
    have h3 : derivative (2 * C L * u) = 2 * C L * derivative u := by
      have heq : (2 : Polynomial ℂ) * C L * u = C (2 * L) * u := by
        simp only [map_mul, map_ofNat]
      rw [heq, Polynomial.derivative_C_mul]
      simp only [map_mul, map_ofNat]
    have h4 : derivative (2 * X ^ 2 * derivative f * derivative g) =
        2 * derivative (X ^ 2 * derivative f * derivative g) := by
      have heq : (2 : Polynomial ℂ) * X ^ 2 * derivative f * derivative g =
          C (2 : ℂ) * (X ^ 2 * derivative f * derivative g) := by
        simp only [map_ofNat]; ring
      rw [heq, Polynomial.derivative_C_mul]
      simp only [map_ofNat]
    have h5 : derivative (2 * v) = 2 * derivative v := by
      have heq : (2 : Polynomial ℂ) * v = C (2 : ℂ) * v := by simp only [map_ofNat]
      rw [heq, Polynomial.derivative_C_mul]
      simp only [map_ofNat]
    simp only [derivative_add, derivative_sub] at hE2'
    rw [h1, h2, h3, h4, h5] at hE2'
    linear_combination hE2'
  linear_combination X ^ 2 * hE2'_exp + 2 * X * hE2 + 2 * X ^ 2 * hE3 - 2 * hE1

/-- Two-term coefficient recurrence for `u(X) = P_ℓ(X) P_ℓ(-X)`. -/
private lemma besselPoly_prod_coeff_rec (ℓ m : ℕ) :
    4 * ((m + 2 : ℕ) : ℂ) * (besselPoly ℓ * (besselPoly ℓ).comp (-X)).coeff (m + 2) =
      (((m + 1 : ℕ) : ℂ) * ((m : ℂ) * ((m : ℂ) + 2) - 4 * ((ℓ * (ℓ + 1) : ℕ) : ℂ))) *
        (besselPoly ℓ * (besselPoly ℓ).comp (-X)).coeff m := by
  set u := besselPoly ℓ * (besselPoly ℓ).comp (-X)
  set L : ℂ := ((ℓ * (ℓ + 1) : ℕ) : ℂ)
  have hode : X ^ 4 * derivative (derivative (derivative u)) +
      6 * X ^ 3 * derivative (derivative u) +
      (6 * X ^ 2 - 4 * C L * X ^ 2 - 4) * derivative u -
      4 * C L * X * u = 0 := besselPoly_prod_ode ℓ
  have hrew :
      X ^ 4 * derivative (derivative (derivative u)) +
        6 * X ^ 3 * derivative (derivative u) +
        (6 * X ^ 2 - 4 * C L * X ^ 2 - 4) * derivative u -
        4 * C L * X * u =
      X ^ 4 * derivative (derivative (derivative u)) +
        C 6 * (X ^ 3 * derivative (derivative u)) +
        C (6 - 4 * L) * (X ^ 2 * derivative u) -
        C 4 * derivative u -
        C (4 * L) * (X * u) := by
    simp only [map_sub, map_mul, map_ofNat]
    ring
  rw [hrew] at hode
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (m + 1)) hode
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero, coeff_X_pow_4_mul_deriv3, coeff_X_pow_3_mul_deriv2,
    coeff_X_sq_mul_deriv, Polynomial.coeff_derivative, Polynomial.coeff_X_mul] at hcoeff
  push_cast at hcoeff ⊢
  linear_combination -hcoeff

private lemma besselPoly_prod_coeff_zero (ℓ : ℕ) :
    (besselPoly ℓ * (besselPoly ℓ).comp (-X)).coeff 0 = 1 := by
  rw [Polynomial.mul_coeff_zero, coeff_comp_neg_X', pow_zero, one_mul, besselPoly_coeff]
  simp [besselCoeff_zero]

private lemma besselPoly_prod_coeff_odd (ℓ k : ℕ) :
    (besselPoly ℓ * (besselPoly ℓ).comp (-X)).coeff (2 * k + 1) = 0 := by
  have heven : (besselPoly ℓ * (besselPoly ℓ).comp (-X)).comp (-X) =
      besselPoly ℓ * (besselPoly ℓ).comp (-X) := by
    rw [Polynomial.mul_comp, Polynomial.comp_assoc]
    simp [mul_comm]
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff (2 * k + 1)) heven
  rw [coeff_comp_neg_X'] at hc
  simp only [pow_add, pow_mul, neg_sq, one_pow, pow_one, one_mul, neg_one_mul] at hc
  have h2 : (2 : ℂ) * (besselPoly ℓ * (besselPoly ℓ).comp (-X)).coeff (2 * k + 1) = 0 := by
    linear_combination -hc
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma rayleighCoeff_zero (ℓ : ℕ) : rayleighCoeff ℓ 0 = 1 := by
  unfold rayleighCoeff
  have h : (Nat.factorial ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  simp [h]

lemma rayleighCoeff_pos (ℓ k : ℕ) : 0 < rayleighCoeff ℓ k := by
  unfold rayleighCoeff
  positivity

lemma rayleighCoeff_rec (ℓ k : ℕ) (hk : k < ℓ) :
    rayleighCoeff ℓ (k + 1) =
      ((2 * (k : ℝ) + 1) * ((ℓ : ℝ) - (k : ℝ)) * ((ℓ : ℝ) + (k : ℝ) + 1) /
        (2 * ((k : ℝ) + 1))) * rayleighCoeff ℓ k := by
  unfold rayleighCoeff
  have hs : ℓ - k = (ℓ - (k + 1)) + 1 := by omega
  have ha1 : 2 * (k + 1) = 2 * k + 2 := by omega
  have ha2 : ℓ + (k + 1) = (ℓ + k) + 1 := by omega
  rw [hs, ha1, ha2]
  push_cast
  rw [Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k),
      Nat.factorial_succ (ℓ + k), Nat.factorial_succ k, Nat.factorial_succ (ℓ - (k + 1)),
      pow_add (2 : ℝ) (2 * k) 2]
  have hne1 : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hne2 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne3 : (Nat.factorial (ℓ - (k + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hne5 : ((ℓ - (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hℓ_eq : (ℓ : ℝ) = ((ℓ - (k + 1) : ℕ) : ℝ) + (k : ℝ) + 1 := by
    exact_mod_cast (show ℓ = ℓ - (k + 1) + k + 1 by omega)
  field_simp
  push_cast
  rw [hℓ_eq]
  ring

private lemma besselPoly_prod_coeff_even (ℓ k : ℕ) :
    (besselPoly ℓ * (besselPoly ℓ).comp (-X)).coeff (2 * k) =
      if k ≤ ℓ then (-1 : ℂ) ^ k * (rayleighCoeff ℓ k : ℂ) else 0 := by
  induction k with
  | zero =>
    rw [mul_zero, besselPoly_prod_coeff_zero, rayleighCoeff_zero]
    simp
  | succ k ih =>
    have hrec := besselPoly_prod_coeff_rec ℓ (2 * k)
    have h4ne : (4 * ((2 * k + 2 : ℕ) : ℂ)) ≠ 0 := by positivity
    rw [ih] at hrec
    have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k]
    by_cases hk : k + 1 ≤ ℓ
    · have hklt : k < ℓ := by omega
      have hkle : k ≤ ℓ := Nat.le_of_lt hklt
      simp only [hk, hkle, ↓reduceIte] at hrec ⊢
      have hr := rayleighCoeff_rec ℓ k hklt
      have hrC : (rayleighCoeff ℓ (k + 1) : ℂ) =
          ((2 * (k : ℂ) + 1) * ((ℓ : ℂ) - (k : ℂ)) * ((ℓ : ℂ) + (k : ℂ) + 1) /
            (2 * ((k : ℂ) + 1))) * (rayleighCoeff ℓ k : ℂ) := by
        have h := congrArg Complex.ofReal hr
        push_cast at h
        exact h
      rw [hrC]
      apply mul_left_cancel₀ h4ne
      rw [hrec]
      have hk1ne : (2 * ((k : ℂ) + 1)) ≠ 0 := by
        have : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        push_cast at this; exact mul_ne_zero (by norm_num) this
      field_simp [hk1ne]
      push_cast
      rw [pow_succ]
      ring
    · simp only [hk, ↓reduceIte]
      by_cases hkle : k ≤ ℓ
      · have hkeq : k = ℓ := by omega
        subst hkeq
        simp only [le_refl, ↓reduceIte] at hrec
        apply mul_left_cancel₀ h4ne
        rw [hrec, mul_zero]
        push_cast; ring
      · simp only [hkle, ↓reduceIte, mul_zero] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left h4ne

private lemma besselPoly_prod_eq_sum (ℓ : ℕ) :
    besselPoly ℓ * (besselPoly ℓ).comp (-X) =
      ∑ k ∈ Finset.range (ℓ + 1),
        C ((-1 : ℂ) ^ k * (rayleighCoeff ℓ k : ℂ)) * X ^ (2 * k) := by
  ext n
  rw [coeff_finset_sum']
  simp only [Polynomial.coeff_C_mul_X_pow]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [besselPoly_prod_coeff_even]
    have hsum : ∑ x ∈ Finset.range (ℓ + 1),
        (if 2 * k = 2 * x then (-1 : ℂ) ^ x * (rayleighCoeff ℓ x : ℂ) else 0) =
        ∑ x ∈ Finset.range (ℓ + 1),
        (if k = x then (-1 : ℂ) ^ x * (rayleighCoeff ℓ x : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      have : 2 * k = 2 * x ↔ k = x := by omega
      simp [this]
    rw [hsum, Finset.sum_ite_eq]
    simp
  · rw [besselPoly_prod_coeff_odd]
    symm
    apply Finset.sum_eq_zero
    intro x _
    have : 2 * k + 1 ≠ 2 * x := by omega
    simp [this]

/-- Conjugate symmetry of `reverseBesselPoly`: `P_ℓ(star w) = star (P_ℓ(w))`. -/
lemma reverseBesselPoly_conj (ℓ : ℕ) (w : ℂ) :
    reverseBesselPoly ℓ (star w) = star (reverseBesselPoly ℓ w) := by
  simp only [reverseBesselPoly_eq_sum, besselCoeff, star_sum, star_mul', star_pow, star_div₀,
    star_natCast, star_ofNat]

/-- Conjugate symmetry of `reverseBesselPolyDeriv`: `P_ℓ'(star w) = star (P_ℓ'(w))`. -/
lemma reverseBesselPolyDeriv_conj (ℓ : ℕ) (w : ℂ) :
    reverseBesselPolyDeriv ℓ (star w) = star (reverseBesselPolyDeriv ℓ w) := by
  simp only [reverseBesselPolyDeriv_eq_sum, besselCoeff, star_sum, star_mul', star_pow, star_div₀,
    star_natCast, star_ofNat]

lemma x_sq_mul_hankelSq_eq_normSq (ℓ : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * hankelSq ℓ x = ‖reverseBesselPoly ℓ (Complex.I / (x : ℂ))‖ ^ 2 := by
  unfold hankelSq sphericalHankel1
  have hxne : x ≠ 0 := ne_of_gt hx
  have hnormI : ‖(-Complex.I : ℂ) ^ (ℓ + 1)‖ = 1 := by simp
  have hnormExp : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hnormx : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx)]
  rw [norm_div, norm_mul, norm_mul, hnormI, hnormExp, hnormx, one_mul, one_mul, div_pow]
  field_simp [hxne]

/-- **Rayleigh's Finite Positive Expansion** (holds for all `ℓ : ℕ` and `x > 0`):
`x^2 |h_ℓ^{(1)}(x)|^2 = rayleighSum ℓ x`. -/
theorem x_sq_mul_hankelSq_eq_rayleighSum (ℓ : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * hankelSq ℓ x = rayleighSum ℓ x := by
  rw [x_sq_mul_hankelSq_eq_normSq ℓ hx]
  set w : ℂ := Complex.I / (x : ℂ)
  have hstarw : star w = -w := by
    simp only [w, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_div]
  have heval := congrArg (fun p : Polynomial ℂ => p.eval w) (besselPoly_prod_eq_sum ℓ)
  rw [eval_finset_sum'] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    besselPoly_eval, Polynomial.eval_C, Polynomial.eval_pow] at heval
  have hLHS : reverseBesselPoly ℓ w * reverseBesselPoly ℓ (-w) =
      ((‖reverseBesselPoly ℓ w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hstarw, reverseBesselPoly_conj, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
  have hRHS : (∑ k ∈ Finset.range (ℓ + 1),
      (-1 : ℂ) ^ k * (rayleighCoeff ℓ k : ℂ) * w ^ (2 * k)) =
      ((rayleighSum ℓ x : ℝ) : ℂ) := by
    unfold rayleighSum
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    have hw2k : w ^ (2 * k) = (-1 : ℂ) ^ k * (x : ℂ) ^ (-(2 * (k : ℤ))) := by
      rw [pow_mul]
      have hw2 : w ^ 2 = -((x : ℂ) ^ (-(2 : ℤ))) := by
        simp only [w, div_pow, Complex.I_sq, zpow_neg, zpow_ofNat]
        ring
      rw [hw2, neg_eq_neg_one_mul, mul_pow]
      congr 1
      rw [← zpow_natCast, ← zpow_mul, neg_mul]
    rw [hw2k]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    unfold rayleighCoeff
    push_cast
    calc
      (-1 : ℂ) ^ k *
          ((Nat.factorial (2 * k) : ℂ) * (Nat.factorial (ℓ + k) : ℂ) /
            ((2 : ℂ) ^ (2 * k) * (Nat.factorial k : ℂ) ^ 2 * (Nat.factorial (ℓ - k) : ℂ))) *
          ((-1 : ℂ) ^ k * (x : ℂ) ^ (-(2 * (k : ℤ))))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
          ((Nat.factorial (2 * k) : ℂ) * (Nat.factorial (ℓ + k) : ℂ) /
            ((2 : ℂ) ^ (2 * k) * (Nat.factorial k : ℂ) ^ 2 * (Nat.factorial (ℓ - k) : ℂ))) *
          (x : ℂ) ^ (-(2 * (k : ℤ))) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [hLHS, hRHS] at heval
  exact Complex.ofReal_injective heval

lemma hankelSq_eq_sum (ℓ : ℕ) {x : ℝ} (hx : 0 < x) :
    hankelSq ℓ x =
      ∑ k ∈ Finset.range (ℓ + 1), rayleighCoeff ℓ k * x ^ (-(2 * (k : ℤ) + 2)) := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have h := x_sq_mul_hankelSq_eq_rayleighSum ℓ hx
  have hdiv : hankelSq ℓ x = x ^ (-(2 : ℤ)) * rayleighSum ℓ x := by
    rw [← h]
    rw [zpow_neg, zpow_ofNat]
    field_simp [hxne]
  rw [hdiv, rayleighSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold rayleighCoeff
  rw [← mul_assoc, mul_comm (x ^ (-(2 : ℤ))), mul_assoc, ← zpow_add₀ hxne]
  congr 2
  ring

/-! ### Section 4: Leading Double-Factorial Identity & Proof of Lemma 1 -/

lemma two_mul_factorial_eq_doubleFactorial (n : ℕ) :
    Nat.factorial (2 * n + 2) =
      2 ^ (n + 1) * Nat.factorial (n + 1) * Nat.doubleFactorial (2 * n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, h2, Nat.factorial_succ, Nat.factorial_succ, ih,
        Nat.doubleFactorial_add_two, Nat.factorial_succ (k + 1), pow_succ]
    ring

lemma rayleighCoeff_top (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    rayleighCoeff ℓ ℓ = (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  have h2 : (n + 1) + (n + 1) = 2 * n + 2 := by omega
  have h3 : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [h1]
  unfold rayleighCoeff
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, h2, h3]
  rw [two_mul_factorial_eq_doubleFactorial n]
  push_cast
  have hne1 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hne2 : (Nat.factorial (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2pow : (2 : ℝ) ^ (2 * n + 2) = ((2 : ℝ) ^ (n + 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  rw [h2pow]
  field_simp [hne1, hne2]

/-- Leading low-frequency lower bound `((2ℓ-1)!!)^2 x^{-(2ℓ+2)} ≤ |h_ℓ^{(1)}(x)|^2`. -/
theorem hankelSq_ge_leading (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : ℝ) (hx : 0 < x) :
    ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2)) ≤
      hankelSq ℓ x := by
  rw [hankelSq_eq_sum ℓ hx, ← rayleighCoeff_top ℓ hℓ]
  exact Finset.single_le_sum
    (f := fun k : ℕ => rayleighCoeff ℓ k * x ^ (-(2 * (k : ℤ) + 2)))
    (fun k _ => mul_nonneg (le_of_lt (rayleighCoeff_pos ℓ k)) (zpow_nonneg (le_of_lt hx) _))
    (Finset.mem_range.mpr (Nat.lt_succ_self ℓ))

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

private lemma continuousOn_finset_sum' {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (t : Set α) (f : ι → α → β) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Continuity of `hankelSq ℓ` on `(0, ∞)`. -/
theorem hankelSq_continuousOn (ℓ : ℕ) : ContinuousOn (hankelSq ℓ) (Ioi (0 : ℝ)) := by
  have hcongr : Set.EqOn (hankelSq ℓ)
      (fun x => ∑ k ∈ Finset.range (ℓ + 1), rayleighCoeff ℓ k * x ^ (-(2 * (k : ℤ) + 2)))
      (Ioi (0 : ℝ)) :=
    fun x hx => hankelSq_eq_sum ℓ hx
  refine ContinuousOn.congr ?_ hcongr
  refine continuousOn_finset_sum' _ _ _ (fun k _ => ?_)
  exact continuousOn_const.mul
    (ContinuousOn.zpow₀ continuousOn_id _ (fun x hx => Or.inl (ne_of_gt hx)))

/-- **Lemma 1 (`lem:hankel`, Properties of `|h_ℓ^{(1)}(x)|^2`).**
Complete unconditional proof matching `lemma_1_hankel_properties` in `Statements.lean`. -/
theorem lemma_1_hankel_properties_proof (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (∀ x : ℝ, 0 < x → x ^ 2 * hankelSq ℓ x = rayleighSum ℓ x) ∧
    (∀ x : ℝ, 0 < x → 1 ≤ x ^ 2 * hankelSq ℓ x) ∧
    (∀ x : ℝ, 0 < x → 0 < hankelSq ℓ x) ∧
    StrictAntiOn (hankelSq ℓ) (Ioi (0 : ℝ)) ∧
    ((fun x : ℝ => hankelSq ℓ x -
        ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2)))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(2 * (ℓ : ℤ))))) ∧
    ((fun x : ℝ => hankelSq ℓ x - x ^ (-(2 : ℤ)))
      =O[atTop] (fun x : ℝ => x ^ (-(4 : ℤ)))) := by
  have hray : ∀ x : ℝ, 0 < x → x ^ 2 * hankelSq ℓ x = rayleighSum ℓ x :=
    fun x hx => x_sq_mul_hankelSq_eq_rayleighSum ℓ hx
  have hge1 : ∀ x : ℝ, 0 < x → 1 ≤ x ^ 2 * hankelSq ℓ x := by
    intro x hx
    rw [hray x hx]
    have hsum : rayleighSum ℓ x =
        ∑ k ∈ Finset.range (ℓ + 1), rayleighCoeff ℓ k * x ^ (-(2 * (k : ℤ))) := rfl
    rw [hsum]
    have h0 : (1 : ℝ) = rayleighCoeff ℓ 0 * x ^ (-(2 * ((0 : ℕ) : ℤ))) := by
      simp [rayleighCoeff_zero]
    rw [h0]
    exact Finset.single_le_sum
      (f := fun k : ℕ => rayleighCoeff ℓ k * x ^ (-(2 * (k : ℤ))))
      (fun k _ => mul_nonneg (le_of_lt (rayleighCoeff_pos ℓ k)) (zpow_nonneg (le_of_lt hx) _))
      (Finset.mem_range.mpr (Nat.succ_pos ℓ))
  have hpos : ∀ x : ℝ, 0 < x → 0 < hankelSq ℓ x := by
    intro x hx
    have h1 := hge1 x hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    nlinarith
  have hanti : StrictAntiOn (hankelSq ℓ) (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    rw [hankelSq_eq_sum ℓ hx, hankelSq_eq_sum ℓ hy]
    apply Finset.sum_lt_sum
    · intro k _
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (rayleighCoeff_pos ℓ k))
      have hexp : -(2 * (k : ℤ) + 2) = -((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hx _) (le_of_lt (pow_lt_pow_left₀ hxy (le_of_lt hx) (by omega)))
    · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos ℓ), ?_⟩
      apply mul_lt_mul_of_pos_left _ (rayleighCoeff_pos ℓ 0)
      have hexp : -(2 * (0 : ℤ) + 2) = -((2 : ℕ) : ℤ) := by norm_num
      simp only [Nat.cast_zero, hexp, zpow_neg, zpow_natCast]
      exact inv_strictAnti₀ (pow_pos hx 2) (pow_lt_pow_left₀ hxy (le_of_lt hx) (by norm_num))
  have hsmall :
      ((fun x : ℝ => hankelSq ℓ x -
          ((Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2) * x ^ (-(2 * (ℓ : ℤ) + 2)))
        =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(2 * (ℓ : ℤ))))) := by
    refine IsBigO.of_bound (∑ k ∈ Finset.range ℓ, rayleighCoeff ℓ k) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := le_of_lt hx.2
    rw [hankelSq_eq_sum ℓ hx0, Finset.sum_range_succ, rayleighCoeff_top ℓ hℓ, add_sub_cancel_right]
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range ℓ, rayleighCoeff ℓ k * x ^ (-(2 * (k : ℤ) + 2)) :=
      Finset.sum_nonneg (fun k _ =>
        mul_nonneg (le_of_lt (rayleighCoeff_pos ℓ k)) (zpow_nonneg (le_of_lt hx0) _))
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (zpow_nonneg (le_of_lt hx0) _),
        Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have hkl : k < ℓ := Finset.mem_range.mp hk
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (rayleighCoeff_pos ℓ k))
    have h1 : -(2 * (k : ℤ) + 2) = -((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
    have h2 : -(2 * (ℓ : ℤ)) = -((2 * ℓ : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hx0 _) (pow_le_pow_of_le_one (le_of_lt hx0) hx1 (by omega))
  have hlarge :
      ((fun x : ℝ => hankelSq ℓ x - x ^ (-(2 : ℤ)))
        =O[atTop] (fun x : ℝ => x ^ (-(4 : ℤ)))) := by
    refine IsBigO.of_bound (∑ k ∈ Finset.range ℓ, rayleighCoeff ℓ (k + 1)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    rw [hankelSq_eq_sum ℓ hx0, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_add, rayleighCoeff_zero, one_mul, add_sub_cancel_right]
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range ℓ,
        rayleighCoeff ℓ (k + 1) * x ^ (-(2 * ((k + 1 : ℕ) : ℤ) + 2)) :=
      Finset.sum_nonneg (fun k _ =>
        mul_nonneg (le_of_lt (rayleighCoeff_pos ℓ (k + 1))) (zpow_nonneg (le_of_lt hx0) _))
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (zpow_nonneg (le_of_lt hx0) _),
        Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (rayleighCoeff_pos ℓ (k + 1)))
    have h1 : -(2 * ((k + 1 : ℕ) : ℤ) + 2) = -((2 * (k + 1) + 2 : ℕ) : ℤ) := by push_cast; ring
    have h2 : -(4 : ℤ) = -((4 : ℕ) : ℤ) := by norm_num
    rw [h1, h2, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hx0 4) (pow_le_pow_right₀ hx1 (by omega))
  exact ⟨hray, hge1, hpos, hanti, hsmall, hlarge⟩

/-! ### Section 5: Log-Convexity of `hankelSq ℓ` on `(0, ∞)` -/

/-- A positive finite sum of log-convex functions is log-convex (via weighted AM-GM). -/
private lemma convexOn_log_finset_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ → ℝ)
    (hg_pos : ∀ i ∈ s, ∀ x ∈ Ioi (0 : ℝ), 0 < g i x)
    (hg_conv : ∀ i ∈ s, ConvexOn ℝ (Ioi (0 : ℝ)) (fun x => Real.log (g i x))) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x => Real.log (∑ i ∈ s, g i x)) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hAx : 0 < ∑ i ∈ s, g i x := Finset.sum_pos (fun i hi => hg_pos i hi x hx) hs
  have hAy : 0 < ∑ i ∈ s, g i y := Finset.sum_pos (fun i hi => hg_pos i hi y hy) hs
  have hAxy : 0 < ∑ i ∈ s, g i (a • x + b • y) :=
    Finset.sum_pos (fun i hi => hg_pos i hi _ (convex_Ioi 0 hx hy ha hb hab)) hs
  set A := ∑ i ∈ s, g i x
  set B := ∑ i ∈ s, g i y
  have hstep : ∀ i ∈ s, g i (a • x + b • y) ≤ (g i x) ^ a * (g i y) ^ b := by
    intro i hi
    have hlog := (hg_conv i hi).2 hx hy ha hb hab
    have hgi_xy := hg_pos i hi (a • x + b • y) (convex_Ioi 0 hx hy ha hb hab)
    have hgi_x := hg_pos i hi x hx
    have hgi_y := hg_pos i hi y hy
    calc g i (a • x + b • y)
        = Real.exp (Real.log (g i (a • x + b • y))) := (Real.exp_log hgi_xy).symm
      _ ≤ Real.exp (a * Real.log (g i x) + b * Real.log (g i y)) :=
          Real.exp_le_exp.mpr hlog
      _ = Real.exp (Real.log (g i x) * a) * Real.exp (Real.log (g i y) * b) := by
          rw [Real.exp_add]; ring_nf
      _ = (g i x) ^ a * (g i y) ^ b := by
          rw [Real.rpow_def_of_pos hgi_x, Real.rpow_def_of_pos hgi_y]
  have hholder : ∑ i ∈ s, (g i x) ^ a * (g i y) ^ b ≤ A ^ a * B ^ b := by
    have hAB : 0 < A ^ a * B ^ b := mul_pos (Real.rpow_pos_of_pos hAx a) (Real.rpow_pos_of_pos hAy b)
    rw [← div_le_one hAB, Finset.sum_div]
    calc ∑ i ∈ s, (g i x) ^ a * (g i y) ^ b / (A ^ a * B ^ b)
        = ∑ i ∈ s, (g i x / A) ^ a * (g i y / B) ^ b := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Real.div_rpow (le_of_lt (hg_pos i hi x hx)) (le_of_lt hAx),
              Real.div_rpow (le_of_lt (hg_pos i hi y hy)) (le_of_lt hAy)]
          ring
      _ ≤ ∑ i ∈ s, (a * (g i x / A) + b * (g i y / B)) := by
          apply Finset.sum_le_sum
          intro i hi
          exact Real.geom_mean_le_arith_mean2_weighted ha hb
            (div_nonneg (le_of_lt (hg_pos i hi x hx)) (le_of_lt hAx))
            (div_nonneg (le_of_lt (hg_pos i hi y hy)) (le_of_lt hAy)) hab
      _ = a * ((∑ i ∈ s, g i x) / A) + b * ((∑ i ∈ s, g i y) / B) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.sum_div, ← Finset.sum_div]
      _ = 1 := by
          rw [div_self (ne_of_gt hAx), div_self (ne_of_gt hAy), mul_one, mul_one, hab]
  have hsum_le : ∑ i ∈ s, g i (a • x + b • y) ≤ A ^ a * B ^ b :=
    (Finset.sum_le_sum hstep).trans hholder
  calc Real.log (∑ i ∈ s, g i (a • x + b • y))
      ≤ Real.log (A ^ a * B ^ b) := Real.log_le_log hAxy hsum_le
    _ = a • Real.log A + b • Real.log B := by
        rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hAx a))
            (ne_of_gt (Real.rpow_pos_of_pos hAy b)),
            Real.log_rpow hAx, Real.log_rpow hAy, smul_eq_mul, smul_eq_mul]

/-- `x ↦ log |h_ℓ^{(1)}(x)|^2` is convex on `(0, ∞)` for every `ℓ ≥ 1`. -/
theorem log_hankelSq_convex (ℓ : ℕ) (_hℓ : 1 ≤ ℓ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x => Real.log (hankelSq ℓ x)) := by
  let g : ℕ → ℝ → ℝ := fun k x => rayleighCoeff ℓ k * x ^ (-(2 * (k : ℤ) + 2))
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x => Real.log (∑ k ∈ Finset.range (ℓ + 1), g k x)) := by
    refine convexOn_log_finset_sum (Finset.range (ℓ + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos ℓ)⟩ g
      (fun k _ x hx => mul_pos (rayleighCoeff_pos ℓ k) (zpow_pos hx _)) ?_
    intro k _
    have hlog_eq : Set.EqOn (fun x => Real.log (g k x))
        (fun x => Real.log (rayleighCoeff ℓ k) + (-((2 * k + 2 : ℕ) : ℝ)) * Real.log x)
        (Ioi (0 : ℝ)) := by
      intro x hx
      simp only [g]
      have hexp : -(2 * (k : ℤ) + 2) = -((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, Real.log_mul (ne_of_gt (rayleighCoeff_pos ℓ k)) (ne_of_gt (zpow_pos hx _)),
          Real.log_zpow]
      push_cast; ring
    have hbase : ConvexOn ℝ (Ioi (0 : ℝ))
        (fun x => Real.log (rayleighCoeff ℓ k) + (-((2 * k + 2 : ℕ) : ℝ)) * Real.log x) := by
      refine (convexOn_const _ (convex_Ioi 0)).add ?_
      have hneglog : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x => -Real.log x) := by
        refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
        have hgm := Real.geom_mean_le_arith_mean2_weighted ha hb (le_of_lt hx) (le_of_lt hy) hab
        have hpos : 0 < x ^ a * y ^ b :=
          mul_pos (Real.rpow_pos_of_pos hx a) (Real.rpow_pos_of_pos hy b)
        have hlog := Real.log_le_log hpos hgm
        rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hx a))
            (ne_of_gt (Real.rpow_pos_of_pos hy b)),
            Real.log_rpow hx, Real.log_rpow hy] at hlog
        simp only [smul_eq_mul]
        linarith
      have hsmul := hneglog.smul (show (0 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) by positivity)
      refine hsmul.congr (fun x _ => ?_)
      simp only [smul_eq_mul]; ring
    exact hbase.congr hlog_eq.symm
  exact hconv.congr (fun x hx => by rw [hankelSq_eq_sum ℓ hx])

/-! ### Section 6: Exterior Impedance Helper Lemmas -/

/-- Wronskian identity for reverse Bessel polynomials:
`P_ℓ(w) P_{ℓ+1}(-w) + P_ℓ(-w) P_{ℓ+1}(w) = 2` for all `ℓ : ℕ` and `w : ℂ`. -/
theorem reverseBesselPoly_wronskian (ℓ : ℕ) (w : ℂ) :
    reverseBesselPoly ℓ w * reverseBesselPoly (ℓ + 1) (-w) +
      reverseBesselPoly ℓ (-w) * reverseBesselPoly (ℓ + 1) w = 2 := by
  induction ℓ with
  | zero =>
    simp only [Nat.zero_add, reverseBesselPoly_zero, reverseBesselPoly_one, one_mul]
    ring
  | succ k ih =>
    rw [reverseBesselPoly_succ_succ k (-w), reverseBesselPoly_succ_succ k w]
    linear_combination ih

/-- On the imaginary axis `s = -ix` (`x > 0`), `Re Z_ℓ^{TM}(-ix) = R_{ext,ℓ}(x)`. -/
theorem exteriorImpedance_imag_axis_re (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : ℝ) (hx : 0 < x) :
    (exteriorImpedance ℓ (-Complex.I * (x : ℂ))).re = exteriorResistance ℓ x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  set s : ℂ := -Complex.I * (x : ℂ)
  have hs0 : s ≠ 0 := by
    simp only [s, ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
      false_or]
    exact ne_of_gt hx
  have hsre : 0 ≤ s.re := by simp [s]
  have ht : theta (n + 1) s ≠ 0 := (theta_ratio_re_pos (n + 1) (Nat.succ_pos n) hsre hs0).1
  rw [exteriorImpedance_eq_theta_ratio (n + 1) (Nat.succ_pos n) hs0 ht]
  simp only [Nat.add_sub_cancel, Complex.add_re]
  have h1s : 1 / s = Complex.I / (x : ℂ) := by
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    simp only [s]
    field_simp [hxC]
    simp
  have hfirst : (((n + 1 : ℕ) : ℂ) / s).re = 0 := by
    have : ((n + 1 : ℕ) : ℂ) / s = Complex.I * ((((n + 1 : ℕ) : ℝ) / x : ℝ) : ℂ) := by
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
      simp only [s]
      push_cast
      field_simp [hxC]
      simp
    rw [this]; simp
  rw [hfirst, zero_add]
  have hratio : s * theta n s / theta (n + 1) s =
      reverseBesselPoly n (Complex.I / (x : ℂ)) / reverseBesselPoly (n + 1) (Complex.I / (x : ℂ)) := by
    unfold theta
    rw [h1s, pow_succ s n]
    have hsn : s ^ n ≠ 0 := pow_ne_zero n hs0
    field_simp [hs0, hsn]
  rw [hratio]
  set w : ℂ := Complex.I / (x : ℂ)
  have hstarw : star w = -w := by
    simp only [w, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_div]
  rw [Complex.div_re, ← add_div]
  have hnum : (reverseBesselPoly n w).re * (reverseBesselPoly (n + 1) w).re +
      (reverseBesselPoly n w).im * (reverseBesselPoly (n + 1) w).im = 1 := by
    have hmul : (reverseBesselPoly n w * star (reverseBesselPoly (n + 1) w)).re =
        (reverseBesselPoly n w).re * (reverseBesselPoly (n + 1) w).re +
          (reverseBesselPoly n w).im * (reverseBesselPoly (n + 1) w).im := by
      simp [Complex.mul_re]
    rw [← hmul]
    have hwr := reverseBesselPoly_wronskian n w
    have hre := congrArg Complex.re hwr
    simp only [Complex.add_re, Complex.re_ofNat] at hre
    have hterm1 : reverseBesselPoly n w * reverseBesselPoly (n + 1) (-w) =
        reverseBesselPoly n w * star (reverseBesselPoly (n + 1) w) := by
      rw [← hstarw, reverseBesselPoly_conj]
    have hterm2 : (reverseBesselPoly n (-w) * reverseBesselPoly (n + 1) w).re =
        (reverseBesselPoly n w * star (reverseBesselPoly (n + 1) w)).re := by
      rw [← hstarw, reverseBesselPoly_conj]
      have hconj : star (reverseBesselPoly n w * star (reverseBesselPoly (n + 1) w)) =
          star (reverseBesselPoly n w) * reverseBesselPoly (n + 1) w := by
        simp [mul_comm]
      rw [← hconj, Complex.star_def, Complex.conj_re]
    rw [hterm1, hterm2] at hre
    linarith
  rw [hnum, Complex.normSq_eq_norm_sq, ← x_sq_mul_hankelSq_eq_normSq (n + 1) hx, one_div]
  rfl

/-- Conjugate symmetry of `exteriorImpedance`: `Z_ℓ^{TM}(conj s) = conj (Z_ℓ^{TM}(s))`. -/
theorem exteriorImpedance_conj (ℓ : ℕ) (s : ℂ) :
    exteriorImpedance ℓ (star s) = star (exteriorImpedance ℓ s) := by
  unfold exteriorImpedance
  have h1s : (1 : ℂ) / star s = star (1 / s) := by simp
  rw [h1s, reverseBesselPolyDeriv_conj, reverseBesselPoly_conj]
  simp [star_div₀, star_mul', star_pow]

/-- For real `s > 0` and `ℓ ≥ 1`, `Z_ℓ^{TM}(s)` is real and strictly greater than `1`. -/
theorem exteriorImpedance_real_gt_one (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (s : ℝ) (hs : 0 < s) :
    1 < (exteriorImpedance ℓ (s : ℂ)).re ∧ (exteriorImpedance ℓ (s : ℂ)).im = 0 := by
  have hP : ∃ r : ℝ, 0 < r ∧ reverseBesselPoly ℓ (1 / (s : ℂ)) = (r : ℂ) := by
    refine ⟨∑ k ∈ Finset.range (ℓ + 1),
      ((Nat.factorial (ℓ + k) : ℝ) /
        ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (ℓ - k) : ℝ))) * (1 / s) ^ k,
      ?_, ?_⟩
    · exact Finset.sum_pos
        (fun k _ => mul_pos (by positivity) (pow_pos (one_div_pos.mpr hs) k))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos ℓ)⟩
    · unfold reverseBesselPoly
      push_cast; rfl
  have hPd : ∃ d : ℝ, 0 < d ∧ reverseBesselPolyDeriv ℓ (1 / (s : ℂ)) = (d : ℂ) := by
    refine ⟨∑ k ∈ Finset.range ℓ,
      (((k + 1 : ℕ) : ℝ) * (Nat.factorial (ℓ + k + 1) : ℝ) /
        ((2 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) * (Nat.factorial (ℓ - (k + 1)) : ℝ))) *
        (1 / s) ^ k,
      ?_, ?_⟩
    · exact Finset.sum_pos
        (fun k _ => mul_pos (by positivity) (pow_pos (one_div_pos.mpr hs) k))
        ⟨0, Finset.mem_range.mpr hℓ⟩
    · unfold reverseBesselPolyDeriv
      push_cast; rfl
  obtain ⟨r, hr, hPeq⟩ := hP
  obtain ⟨d, hd, hPdeq⟩ := hPd
  unfold exteriorImpedance
  rw [hPeq, hPdeq]
  have hcast : (1 : ℂ) + (d : ℂ) / ((s : ℂ) ^ 2 * (r : ℂ)) =
      ((1 + d / (s ^ 2 * r) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by linarith [div_pos hd (mul_pos (sq_pos_of_pos hs) hr)], rfl⟩

/-- Low-frequency limit: `s Z_ℓ^{TM}(s) → ℓ` as `s → 0⁺`. -/
theorem exteriorImpedance_low_freq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Tendsto (fun s : ℝ => (s : ℂ) * exteriorImpedance ℓ (s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (ℓ : ℂ)) := by
  have htheta_cont : ∀ m : ℕ, Continuous (fun s : ℝ => thetaPoly m (s : ℂ)) := fun m => by
    unfold thetaPoly
    exact continuous_finset_sum' _ _ (fun k _ =>
      continuous_const.mul ((Complex.continuous_ofReal).pow _))
  have htheta0 : thetaPoly ℓ 0 ≠ 0 := by
    unfold thetaPoly
    rw [Finset.sum_range_succ]
    have hrest : ∑ k ∈ Finset.range ℓ, besselCoeff ℓ k * (0 : ℂ) ^ (ℓ - k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hne : ℓ - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
      simp [zero_pow hne]
    rw [hrest, zero_add, Nat.sub_self, pow_zero, mul_one]
    unfold besselCoeff
    have h1 : (Nat.factorial (ℓ + ℓ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (2 : ℂ) ^ ℓ * (Nat.factorial ℓ : ℂ) * (Nat.factorial (ℓ - ℓ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by positivity) ?_) ?_ <;>
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact div_ne_zero h1 h2
  have hlim : Tendsto
      (fun s : ℝ => (ℓ : ℂ) + (s : ℂ) ^ 2 * thetaPoly (ℓ - 1) (s : ℂ) / thetaPoly ℓ (s : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (ℓ : ℂ)) := by
    have hcont : ContinuousAt
        (fun s : ℝ => (ℓ : ℂ) + (s : ℂ) ^ 2 * thetaPoly (ℓ - 1) (s : ℂ) / thetaPoly ℓ (s : ℂ))
        0 := by
      refine continuousAt_const.add ?_
      refine ContinuousAt.div ?_ (htheta_cont ℓ).continuousAt (by simpa using htheta0)
      exact ((Complex.continuous_ofReal.pow 2).continuousAt).mul (htheta_cont (ℓ - 1)).continuousAt
    have hval := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using hval
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  have hsre : 0 ≤ (s : ℂ).re := by simp [le_of_lt hs]
  have ht : theta ℓ (s : ℂ) ≠ 0 := (theta_ratio_re_pos ℓ hℓ hsre hs0).1
  rw [exteriorImpedance_eq_theta_ratio ℓ hℓ hs0 ht,
      theta_eq_thetaPoly ℓ hs0, theta_eq_thetaPoly (ℓ - 1) hs0]
  field_simp [hs0]

/-- High-frequency limit: `Z_ℓ^{TM}(s) → 1` as `s → +∞`. -/
theorem exteriorImpedance_high_freq (ℓ : ℕ) (_hℓ : 1 ≤ ℓ) :
    Tendsto (fun s : ℝ => exteriorImpedance ℓ (s : ℂ)) atTop (𝓝 (1 : ℂ)) := by
  have hinv : Tendsto (fun s : ℝ => (1 : ℂ) / (s : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero, one_div] using hcomp
  have hP_cont : Continuous (reverseBesselPoly ℓ) := by
    unfold reverseBesselPoly
    exact continuous_finset_sum' _ _ (fun k _ => continuous_const.mul (continuous_pow k))
  have hPd_cont : Continuous (reverseBesselPolyDeriv ℓ) := by
    unfold reverseBesselPolyDeriv
    exact continuous_finset_sum' _ _ (fun k _ => continuous_const.mul (continuous_pow k))
  have hP0 : reverseBesselPoly ℓ 0 = 1 := by
    rw [reverseBesselPoly_eq_sum, Finset.sum_range_succ']
    simp [besselCoeff_zero]
  have hP_lim : Tendsto (fun s : ℝ => reverseBesselPoly ℓ (1 / (s : ℂ))) atTop (𝓝 (1 : ℂ)) := by
    have h := (hP_cont.tendsto 0).comp hinv
    rw [hP0] at h
    exact h
  have hPd_lim : Tendsto (fun s : ℝ => reverseBesselPolyDeriv ℓ (1 / (s : ℂ))) atTop
      (𝓝 (reverseBesselPolyDeriv ℓ 0)) :=
    (hPd_cont.tendsto 0).comp hinv
  have hinv2 : Tendsto (fun s : ℝ => ((1 : ℂ) / (s : ℂ)) ^ 2) atTop (𝓝 (0 : ℂ)) := by
    simpa using hinv.pow 2
  have hfrac : Tendsto
      (fun s : ℝ => ((1 : ℂ) / (s : ℂ)) ^ 2 *
        (reverseBesselPolyDeriv ℓ (1 / (s : ℂ)) / reverseBesselPoly ℓ (1 / (s : ℂ))))
      atTop (𝓝 (0 : ℂ)) := by
    simpa using hinv2.mul (hPd_lim.div hP_lim one_ne_zero)
  have hlim : Tendsto
      (fun s : ℝ => 1 + ((1 : ℂ) / (s : ℂ)) ^ 2 *
        (reverseBesselPolyDeriv ℓ (1 / (s : ℂ)) / reverseBesselPoly ℓ (1 / (s : ℂ))))
      atTop (𝓝 (1 : ℂ)) := by
    simpa using tendsto_const_nhds.add hfrac
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  unfold exteriorImpedance
  field_simp [hs0]

/-- Holomorphicity of `Z_ℓ^{TM}` on the open right half-plane `ℂ_+`. -/
theorem exteriorImpedance_differentiableOn (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    DifferentiableOn ℂ (exteriorImpedance ℓ) rightHalfPlane := by
  have hinv : DifferentiableOn ℂ (fun s : ℂ => 1 / s) rightHalfPlane := by
    intro s hs
    have hs0 : s ≠ 0 := by intro h; simp [rightHalfPlane, h] at hs
    exact ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hs0).differentiableWithinAt
  have hP_diff : Differentiable ℂ (reverseBesselPoly ℓ) := by
    unfold reverseBesselPoly
    exact Differentiable.fun_sum (fun k _ => (differentiable_const _).mul (differentiable_pow k))
  have hPd_diff : Differentiable ℂ (reverseBesselPolyDeriv ℓ) := by
    unfold reverseBesselPolyDeriv
    exact Differentiable.fun_sum (fun k _ => (differentiable_const _).mul (differentiable_pow k))
  unfold exteriorImpedance
  refine (differentiableOn_const 1).add ?_
  refine DifferentiableOn.div (hPd_diff.comp_differentiableOn hinv) ?_ ?_
  · exact (differentiable_pow 2).differentiableOn.mul (hP_diff.comp_differentiableOn hinv)
  · intro s hs
    have hs0 : s ≠ 0 := by intro h; simp [rightHalfPlane, h] at hs
    exact mul_ne_zero (pow_ne_zero 2 hs0) (chu_grosswald_hurwitz ℓ hℓ s (le_of_lt hs) hs0)

/-- Continuity of `Z_ℓ^{TM}` on the punctured closed right half-plane `{Re s ≥ 0, s ≠ 0}`. -/
theorem exteriorImpedance_continuousOn (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ContinuousOn (exteriorImpedance ℓ) {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} := by
  have hinv : ContinuousOn (fun s : ℂ => 1 / s) {s : ℂ | 0 ≤ s.re ∧ s ≠ 0} :=
    continuousOn_const.div continuousOn_id (fun _ hs => hs.2)
  have hP_cont : Continuous (reverseBesselPoly ℓ) := by
    unfold reverseBesselPoly
    exact continuous_finset_sum' _ _ (fun k _ => continuous_const.mul (continuous_pow k))
  have hPd_cont : Continuous (reverseBesselPolyDeriv ℓ) := by
    unfold reverseBesselPolyDeriv
    exact continuous_finset_sum' _ _ (fun k _ => continuous_const.mul (continuous_pow k))
  unfold exteriorImpedance
  refine continuousOn_const.add ?_
  refine ContinuousOn.div (hPd_cont.comp_continuousOn hinv) ?_ ?_
  · exact (continuous_pow 2).continuousOn.mul (hP_cont.comp_continuousOn hinv)
  · intro s hs
    exact mul_ne_zero (pow_ne_zero 2 hs.2) (chu_grosswald_hurwitz ℓ hℓ s hs.1 hs.2)

end FiniteStefanBoltzmann
