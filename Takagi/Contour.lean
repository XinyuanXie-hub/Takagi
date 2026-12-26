import Takagi.Kernel
import Takagi.Shift
import Takagi.Ramp

/-!
# The power cutoff applied to the jumps of the triangular system

On the line through 2 we can sum the rational kernel term by term.
The elementary cutoff loses at most two in the sharp partial sum.
The only hypothesis for the resulting estimate is ZeroFreeRight.
See NOTICE for the sources of the reciprocal series argument.
-/

noncomputable section
open Complex Filter MeasureTheory Asymptotics
open Takagi.RightZeta
namespace LeanClassics.MertensRH
local notation "μ" => Takagi.jump

/-- Absolute convergence comes directly from the bound on the real jumps. -/
private lemma summable_mu {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => (μ n : ℂ) / (n : ℂ) ^ s := by
  refine Summable.of_norm_bounded (Complex.summable_one_div_nat_cpow.mpr hs).norm ?_
  intro n
  rw [norm_div, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (Takagi.X_step_bound n) (norm_nonneg _)

/- Adapted from Mathlib/NumberTheory/LSeries/Convolution.lean.
   Copyright (c) 2024 Michael Stoll. Apache 2.0.
   Group the absolutely convergent double sum directly by the product of its indices.
   The jump equation makes all fibers vanish except the one over 1. -/
private lemma product_fiber {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    (∑' p : (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n},
      1 / (p.val.1 : ℂ) ^ s * ((μ p.val.2 : ℂ) / (p.val.2 : ℂ) ^ s)) =
      if n = 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ite_eq_right (by decide)]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    rintro ⟨⟨m,k⟩, hk⟩
    change m * k = 0 at hk
    have hs₀ : s ≠ 0 := by rintro rfl; norm_num at hs
    rcases Nat.mul_eq_zero.mp hk with rfl | rfl <;> simp [zero_cpow hs₀]
  rw [show (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n} = (↑n.divisorsAntidiagonal : Set _) by
        ext; simp [Nat.mem_divisorsAntidiagonal, hn],
      Finset.tsum_subtype' _ (fun p : ℕ × ℕ =>
        1 / (p.1 : ℂ) ^ s * ((μ p.2 : ℂ) / (p.2 : ℂ) ^ s))]
  calc
    _ = (∑ p ∈ n.divisorsAntidiagonal, (μ p.2 : ℂ)) / (n : ℂ) ^ s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [div_mul_div_comm, one_mul, ← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul,
        (Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ k => (μ k : ℂ)), ← Complex.ofReal_sum,
        Takagi.sum_jump_divisors]
      split <;> simp_all

private lemma product_mu {s : ℂ} (hs : 1 < s.re) :
    (∑' m : ℕ, 1 / (m : ℂ) ^ s) * (∑' n : ℕ, (μ n : ℂ) / (n : ℂ) ^ s) = 1 := by
  have h1 := Complex.summable_one_div_nat_cpow.mpr hs
  have h2 := summable_mu hs
  have hsumm := summable_mul_of_summable_norm h1.norm h2.norm
  have hm := HasSum.mul h1.hasSum h2.hasSum hsumm
  have h := HasSum.tsum_fiberwise hm (fun p : ℕ × ℕ => p.1 * p.2)
  exact h.tsum_eq.symm.trans ((tsum_congr (product_fiber hs)).trans (by simp))

lemma inv_zeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = ∑' n : ℕ, (μ n : ℂ) / (n : ℂ) ^ s := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  exact inv_eq_of_mul_eq_one_right (product_mu hs)

private def term (N n : ℕ) (t : ℝ) : ℂ :=
  (μ n : ℂ) * (K N (2 + t * I) * (((N : ℝ) / n : ℝ) : ℂ) ^ (2 + t * I : ℂ))

private lemma eval_series (N : ℕ) (t : ℝ) :
    G (2 + t * I) * K N (2 + t * I) * ((N : ℝ) : ℂ) ^ (2 + t * I : ℂ) =
      ∑' n : ℕ, term N n t := by
  have h : 1 < (2 + t * I : ℂ).re := by simp
  have hn : (2 + t * I : ℂ) ≠ 1 := fun e => by rw [e] at h; simp at h
  rw [G_eq hn, inv_zeta_eq_tsum h, ← tsum_mul_right, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [term, ofReal_div, div_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    ofReal_natCast, ofReal_natCast]
  ring

private lemma term_bound {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (t : ℝ) :
    ‖term N n t‖ ≤ 1 / (n : ℝ)^2 * ((N : ℝ)^2 * ‖K N (2 + t * I)‖) := by
  by_cases hn : n = 0
  · simp [hn, term]
  have hx : 0 < (N : ℝ) / n := by positivity
  rw [term, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  refine (mul_le_of_le_one_left (by positivity) ?_).trans_eq ?_
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact Takagi.X_step_bound n
  · simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_im, I_re,
      zero_mul, mul_zero, sub_zero, add_zero, Real.rpow_two, div_pow]
    ring

private lemma interchange {N : ℕ} (hN : 1 ≤ N) :
    (∫ t : ℝ, ∑' n : ℕ, term N n t) = ∑' n : ℕ, ∫ t : ℝ, term N n t := by
  let w (t : ℝ) := (N : ℝ)^2 * ‖K N (2 + t * I)‖
  have hK : Integrable (fun t : ℝ => K N (2 + t * I)) := by
    simpa using K_integrable (A := N) (by positivity) (a := 2) (by norm_num)
  have hw : Integrable w := hK.norm.const_mul _
  have hi (n : ℕ) : Integrable (term N n) := by
    refine (hw.const_mul (1 / (n : ℝ)^2)).mono' ?_
      (Eventually.of_forall (term_bound hN n))
    by_cases hn : n = 0
    · rw [show term N n = fun _ => 0 by funext t; simp [term, hn]]
      exact aestronglyMeasurable_const
    have hn' : ((↑((N : ℝ) / n)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    exact (hK.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop (disch := assumption)))).const_mul _
  symm
  refine integral_tsum_of_summable_integral_norm hi ?_
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    ?_ (hs.mul_right (∫ t : ℝ, w t))
  intro n
  rw [← integral_const_mul]
  exact integral_mono (hi n).norm (hw.const_mul _) (term_bound hN n)

/-- Evaluating the integral leaves a finite real sum supported on 1 through N. -/
lemma integral_eq_ramp {N : ℕ} (hN : 1 ≤ N) :
    (∫ t : ℝ, G (2 + t * I) * K N (2 + t * I) * ((N : ℝ) : ℂ) ^ (2 + t * I : ℂ)) =
      (2 * Real.pi : ℂ) * (rampSum N : ℂ) := by
  have ht (n : ℕ) :
      (∫ t : ℝ, term N n t) = (2 * Real.pi : ℂ) * ↑(μ n * ramp N ((N : ℝ) / n)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [term]
    unfold term
    rw [integral_const_mul, K_eval (by positivity) (by positivity), ofReal_mul, ramp]
    ring
  simp_rw [eval_series, interchange hN, ht]
  rw [tsum_eq_sum (s := Finset.Icc 1 N), rampSum, ofReal_sum, Finset.mul_sum]
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · simp
  have h : (N : ℝ) / n < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show N < n from lt_of_not_ge fun h => hn (Finset.mem_Icc.mpr ⟨hn', h⟩))
  simp [ramp, h.not_ge]

end LeanClassics.MertensRH

namespace Takagi
open LeanClassics.MertensRH

theorem triangular_bound_of_zero_free (hf : ZeroFreeRight) (ε : ℝ) (hε : 0 < ε) :
    X =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1/2 + ε)) := by
  obtain ⟨C, _, hb⟩ := kernel_bound hf ε hε
  refine IsBigO.of_bound (2 + C / (2 * Real.pi)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.one_le_rpow hn' (show 0 ≤ 1/2+ε by positivity)
  have h := hb n hn'
  rw [integral_eq_ramp hn, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hp), add_mul]
  have hsum : |X n| ≤ |X n - rampSum n| + |rampSum n| := by
    simpa using abs_add_le (X n - rampSum n) (rampSum n)
  refine hsum.trans (add_le_add ((ramp_error n hn).trans (by linarith)) ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact h

end Takagi
