import Takagi.Bounds

/-!
# Comparing the power cutoff with the sharp cutoff

Bernoulli's inequality shows that the consecutive powers k^N at least
double up to k = N. Thus their sum is bounded by twice the last term.
-/

noncomputable section

namespace LeanClassics.MertensRH

open Finset

def ramp (A x : ℝ) : ℝ := if 1 ≤ x then 1 - x ^ (-A) else 0

def rampSum (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, Takagi.jump n * ramp N ((N : ℝ) / n)

private lemma sum_powers_le (N k : ℕ) (hk : k ≤ N) :
    ∑ n ∈ Icc 1 k, (n : ℝ)^N ≤ 2 * (k : ℝ)^N := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkN : k ≤ N := by omega
    have step : 2 * (k : ℝ)^N ≤ ((k : ℝ) + 1)^N := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · simp [zero_pow (by omega : N ≠ 0)]
      have hpos : 0 < (k : ℝ) := by exact_mod_cast hp
      have h : 1 ≤ (N : ℝ) * (k : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hpos]
        exact_mod_cast hkN
      have h₂ : 2 ≤ (1 + (k : ℝ)⁻¹)^N := by
        apply le_trans _ (one_add_mul_le_pow (by linarith [inv_pos.mpr hpos]) N)
        linarith
      calc
        _ ≤ (1 + (k : ℝ)⁻¹)^N * (k : ℝ)^N :=
          mul_le_mul_of_nonneg_right h₂ (by positivity)
        _ = _ := by rw [← mul_pow, add_mul, one_mul, inv_mul_cancel₀ hpos.ne']
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ, two_mul]
    exact add_le_add_left (ih hkN |>.trans step) _

theorem ramp_error (N : ℕ) (hN : 1 ≤ N) :
    |Takagi.X N - rampSum N| ≤ 2 := by
  rw [← Takagi.sum_jump, rampSum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (n : ℝ)^N / (N : ℝ)^N := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      have h : 1 ≤ (N : ℝ) / n :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast hn₂)
      rw [ramp, ite_eq_left h, mul_sub, mul_one, sub_sub_cancel, Real.rpow_neg_natCast,
        zpow_neg, zpow_natCast, ← inv_pow, inv_div, div_pow, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^N / (N : ℝ)^N)]
      exact mul_le_of_le_one_left (by positivity) (Takagi.X_step_bound n)
    _ ≤ 2 := by
      rw [← sum_div, div_le_iff₀ (by positivity)]
      exact sum_powers_le N N le_rfl

end LeanClassics.MertensRH
