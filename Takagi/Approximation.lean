import Takagi.Bounds

/-!
# Approximating a constant by finite sums of step functions

For a single N, weights w(1), …, w(N) give a bound on |X(N)|. The error
charges both the absolute sum of the weights and how far their linear
combination of floor functions is from 1 at the points ⌊N/k⌋. The bound
is sharp. One can therefore try approximate weights without solving the
triangular system or controlling the inverse on arbitrary inputs.
-/

noncomputable section
open Finset Filter Asymptotics
namespace Takagi

/-- The d-th basis function takes the value ⌊n/d⌋ at n. -/
def staircase (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n, w d * ((n / d : ℕ) : ℝ)

/-- The jumps interpolate the constant function 1 at positive integers. -/
theorem staircase_jump (n : ℕ) (hn : 1 ≤ n) : staircase jump n = 1 := by
  have e := swap_hyperbola n (fun _ k => jump k)
  simp only [sum_jump, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at e
  rw [← X_equation n hn, e]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Evaluating any staircase against these jumps gives the sum of its weights. -/
theorem staircase_pairing (n : ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ Icc 1 n, jump k * staircase w (n / k)) = ∑ d ∈ Icc 1 n, w d := by
  simp only [staircase, mul_sum]
  rw [swap_hyperbola]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd₁, hdn⟩ := mem_Icc.mp hd
  have hpos := (Nat.one_le_div_iff hd₁).mpr hdn
  calc
    _ = w d * staircase jump (n / d) := by
      rw [staircase, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm k d, mul_left_comm]
    _ = w d := by rw [staircase_jump _ hpos, mul_one]

def cost (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  |∑ d ∈ Icc 1 n, w d| + ∑ k ∈ Icc 1 n, |1 - staircase w (n / k)|

/-- The loss for an approximate interpolation is at most its ℓ¹ residual. -/
theorem abs_X_le_cost (n : ℕ) (w : ℕ → ℝ) : |X n| ≤ cost n w := by
  have h : X n = (∑ d ∈ Icc 1 n, w d) +
      ∑ k ∈ Icc 1 n, jump k * (1 - staircase w (n / k)) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_jump, staircase_pairing]
    ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (X_step_bound k)

theorem cost_jump (n : ℕ) : cost n jump = |X n| := by
  have hz (k : ℕ) (hk : k ∈ Icc 1 n) : |1 - staircase jump (n / k)| = 0 := by
    obtain ⟨hp, hle⟩ := mem_Icc.mp hk
    rw [staircase_jump _ ((Nat.one_le_div_iff hp).mpr hle), sub_self, abs_zero]
  rw [cost, sum_jump, sum_eq_zero hz, add_zero]

theorem farey_iff_approximation (ε : ℝ) (hε : 0 ≤ ε) :
    ((fun N => (∑ ρ ∈ F N, τ ρ) - #(F N) * (∫ x in (0 : ℝ)..1, τ x)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε))) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∃ w : ℕ → ℝ, cost N w ≤ C * (N : ℝ) ^ (1/2 + ε) := by
  rw [farey_iff_triangular ε hε]
  constructor
  · intro hx
    obtain ⟨C, hc, hb⟩ := uniform_bound (u := X) (by positivity) hx
    refine ⟨C, hc, fun n => ⟨jump, ?_⟩⟩
    rw [cost_jump]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [X_zero, abs_zero]; positivity
    exact hb n hn
  · rintro ⟨C, -, hw⟩
    refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun n => ?_⟩
    obtain ⟨w, hw⟩ := hw n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/2 + ε))]
    exact (abs_X_le_cost n w).trans hw

end Takagi
