import Takagi.Vertical

/-!
# A vertical integral for the rational kernel

To cross zero we subtract the value at x = 1 and use a divided difference
to fill the removable singularity. Reflection of the line halfway between
the two poles then evaluates the integral using the real Cauchy density.
-/

noncomputable section
open Complex MeasureTheory Set Filter Topology
namespace LeanClassics.MertensRH
set_option maxHeartbeats 700000

private lemma add_A_ne {A : ℝ} {s : ℂ} (hA : 0 < A) (hs : -A / 2 ≤ s.re) :
    s + A ≠ 0 := by
  intro e
  have := congrArg Complex.re e
  simp only [add_re, ofReal_re, zero_re] at this
  linarith

private lemma K_diff {A : ℝ} {s : ℂ} (hA : 0 < A) (hs : -A / 2 ≤ s.re)
    (hs0 : s ≠ 0) : DifferentiableAt ℂ (K A) s :=
  (differentiableAt_const (A : ℂ)).div (differentiableAt_id.mul (differentiableAt_id.add_const _))
    (mul_ne_zero hs0 (add_A_ne hA hs))

lemma K_differentiableAt {A : ℝ} {s : ℂ} (hA : 0 < A) (hs : 0 < s.re) :
    DifferentiableAt ℂ (K A) s :=
  K_diff hA (by linarith) (by intro h; simp [h] at hs)

lemma norm_K_le {A : ℝ} {s : ℂ} (hA : 0 < A) (hs : -A / 2 ≤ s.re) :
    ‖K A s‖ ≤ A / ‖s‖ ^ 2 := by
  by_cases hz : s = 0
  · simp [hz, K]
  have hle : ‖s‖ ≤ ‖s + A‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero]
    nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hs)]
  rw [K, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, sq]
  exact div_le_div_of_nonneg_left hA.le (by positivity)
    (mul_le_mul_of_nonneg_left hle (norm_nonneg _))

private lemma cauchy_weight {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) ∧
    (∫ t : ℝ, (a ^ 2 + t ^ 2)⁻¹) = Real.pi / |a| := by
  have eq : (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) =
      fun t => (a ^ 2)⁻¹ * (1 + (a⁻¹ * t) ^ 2)⁻¹ := by
    funext t
    rw [← mul_inv]
    congr 1
    field_simp
  rw [eq, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_inv]
  refine ⟨(integrable_inv_one_add_mul_sq (inv_ne_zero ha)).const_mul _, ?_⟩
  rw [← sq_abs a]
  have hap := abs_pos.mpr ha
  field_simp

private lemma cpow_diff {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ s) :=
  differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))

private lemma line_bound {A x a : ℝ} (hA : 0 < A) (hx : 0 < x)
    (ha : -A / 2 ≤ a) (t : ℝ) :
    ‖K A (a + t * I) * (x : ℂ) ^ ((a : ℂ) + t * I)‖ ≤
      A * x ^ a * (a ^ 2 + t ^ 2)⁻¹ := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  have h := norm_K_le (s := a + t * I) hA (by simpa using ha)
  have hn : ‖(a : ℂ) + t * I‖ ^ 2 = a ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp [sq]
  rw [hn] at h
  have hr : ((a : ℂ) + t * I).re = a := by simp
  rw [hr, mul_right_comm A, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private lemma line_integrable {A x a : ℝ} (hA : 0 < A) (hx : 0 < x)
    (ha : -A / 2 ≤ a) (ha0 : a ≠ 0) :
    Integrable (fun t : ℝ => K A (a + t * I) * (x : ℂ) ^ ((a : ℂ) + t * I)) := by
  have hc : Continuous (fun t : ℝ => K A (a + t * I) * (x : ℂ) ^ ((a : ℂ) + t * I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have he : (a : ℂ) + t * I ≠ 0 := by
      intro eq
      exact ha0 (by simpa using congrArg Complex.re eq)
    exact ((K_diff hA (by simpa using ha) he).mul (cpow_diff hx _)).continuousAt.comp
      (f := fun u : ℝ => (a : ℂ) + u * I)
      (show ContinuousAt (fun u : ℝ => (a : ℂ) + u * I) t by fun_prop)
  exact ((cauchy_weight ha0).1.const_mul _).mono' hc.aestronglyMeasurable
    (ae_of_all _ (line_bound hA hx ha))

lemma K_integrable {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    Integrable (fun t : ℝ => K A (a + t * I)) := by
  simpa using line_integrable hA (show (0 : ℝ) < 1 by norm_num) (by linarith) ha.ne'

private lemma decay_of_K {A a b M : ℝ} {f : ℂ → ℂ}
    (hA : 0 < A) (ha : -A / 2 ≤ a) (hM : 0 ≤ M)
    (hf : ∀ z : ℂ, z.re ∈ Icc a b → z ≠ 0 → ‖f z‖ ≤ ‖K A z‖ * M) :
    ∀ η > 0, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ |T| → ∀ σ ∈ Icc a b, ‖f (σ + T * I)‖ ≤ η := by
  intro η hη
  refine ⟨max 1 (A * M / η), fun T hT σ hσ => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hT
  let z : ℂ := σ + T * I
  have hz : z.re ∈ Icc a b := by simpa [z] using hσ
  have hn : |T| ≤ ‖z‖ := by simpa [z] using abs_im_le_norm z
  have ht : 0 < |T| := by linarith
  have hz0 := norm_pos_iff.mp (ht.trans_le hn)
  have hsq : |T| ≤ ‖z‖ ^ 2 := hn.trans (by nlinarith)
  refine (hf z hz hz0).trans ?_
  calc
    ‖K A z‖ * M ≤ A / |T| * M :=
      mul_le_mul_of_nonneg_right ((norm_K_le hA (ha.trans hz.1)).trans
        (div_le_div_of_nonneg_left hA.le ht hsq)) hM
    _ ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ht]
      rw [div_le_iff₀ hη, mul_comm |T|] at h2
      exact h2

private def value (A x a : ℝ) : ℂ :=
  ∫ t : ℝ, K A (a + t * I) * (x : ℂ) ^ ((a : ℂ) + t * I)

/-- For x ≤ 1 the vertical integral can be shifted arbitrarily far right. -/
private lemma value_zero {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (hx1 : x ≤ 1) :
    value A x 2 = 0 := by
  have hbnd (b : ℝ) (hb : 2 ≤ b) : ‖value A x 2‖ ≤ A * Real.pi / b := by
    have hb0 : 0 < b := by linarith
    have hshift : value A x 2 = value A x b := by
      refine vertical_shift (f := fun z => K A z * (x : ℂ) ^ z) hb
        (fun z h _ => (K_differentiableAt hA (by linarith)).mul (cpow_diff hx z))
        (line_integrable hA hx (by linarith) (by norm_num))
        (line_integrable hA hx (by linarith) hb0.ne')
        (decay_of_K (a := 2) (b := b) (f := fun z => K A z * (x : ℂ) ^ z)
          (M := 1) hA (by linarith) (by norm_num) ?_)
      intro z hz _
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_one hx.le hx1 (by linarith [hz.1]))
        (norm_nonneg _)
    rw [hshift, value]
    refine (norm_integral_le_of_norm_le ((cauchy_weight hb0.ne').1.const_mul (A * x ^ b))
      (ae_of_all _ (line_bound (a := b) hA hx (by linarith)))).trans ?_
    rw [integral_const_mul, (cauchy_weight hb0.ne').2, abs_of_pos hb0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hA.le (Real.rpow_le_one hx.le hx1 hb0.le))
      Real.pi_pos.le) hb0.le
  by_contra hne
  have hp := norm_pos_iff.mpr hne
  let b := 2 + A * Real.pi / ‖value A x 2‖
  have hb : 2 ≤ b := le_add_of_nonneg_right (by positivity)
  have hi := (le_div_iff₀ (show 0 < b by linarith)).mp (hbnd b hb)
  dsimp [b] at hi
  rw [mul_add, mul_div_cancel₀ _ hp.ne'] at hi
  linarith

/-- The subtraction removes the pole at zero. -/
private def corrected (A x : ℝ) (s : ℂ) : ℂ :=
  (A : ℂ) / (s + A) * dslope (fun z : ℂ => (x : ℂ) ^ z) 0 s

private lemma corrected_eq {s : ℂ} (hs : s ≠ 0) (A x : ℝ) :
    corrected A x s = K A s * ((x : ℂ) ^ s - 1) := by
  rw [corrected, dslope_of_ne _ hs, slope_def_field, sub_zero, cpow_zero, K]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma value_shift {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    value A x 2 = value A x (-A / 2) - value A 1 (-A / 2) := by
  have he (a : ℝ) (ha : -A / 2 ≤ a) (ha0 : a ≠ 0) :
      Integrable (fun t : ℝ => corrected A x (a + t * I)) ∧
      (∫ t : ℝ, corrected A x (a + t * I)) = value A x a - value A 1 a := by
    have eq : (fun t : ℝ => corrected A x (a + t * I)) =
        fun t : ℝ => K A (a + t * I) * (x : ℂ) ^ ((a : ℂ) + t * I) -
          K A (a + t * I) * (((1 : ℝ) : ℂ) ^ ((a : ℂ) + t * I)) := by
      funext t
      have hz : (a : ℂ) + t * I ≠ 0 := by
        intro h
        exact ha0 (by simpa using congrArg Complex.re h)
      rw [corrected_eq hz, mul_sub, ofReal_one, one_cpow]
    have hi := line_integrable hA hx ha ha0
    have hj := line_integrable hA (show (0 : ℝ) < 1 by norm_num) ha ha0
    rw [eq, integral_sub hi hj]
    exact ⟨hi.sub hj, rfl⟩
  have hleft := he (-A / 2) le_rfl (by linarith)
  have hright := he 2 (by linarith) (by norm_num)
  have hshift := vertical_shift (f := corrected A x) (a := -A / 2) (b := 2) (by linarith)
    (fun z hz _ =>
      ((differentiableAt_const (A : ℂ)).div (differentiableAt_id.add_const _)
        (add_A_ne hA hz)).mul (((cpow_diff hx).analyticAt z).dslope 0).differentiableAt)
    hleft.1 hright.1
    (decay_of_K (a := -A / 2) (b := 2) (f := corrected A x)
      (M := x ^ (-A / 2) + x ^ (2 : ℝ) + 1) hA le_rfl (by positivity) (by
      intro z hz hz0
      rw [corrected_eq hz0, norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one, norm_cpow_eq_rpow_re_of_pos hx]
      apply add_le_add_left
      rcases le_total x 1 with h | h
      · exact (Real.rpow_le_rpow_of_exponent_ge hx h hz.1).trans (le_add_of_nonneg_right
          (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_le h hz.2).trans (le_add_of_nonneg_left
          (by positivity))))
  rw [hleft.2, hright.2, value_zero hA (by norm_num) le_rfl, sub_zero] at hshift
  exact hshift.symm

private lemma mid_formula (A t : ℝ) :
    K A (((-A / 2 : ℝ) : ℂ) + t * I) =
      (↑((-A) * ((-A / 2) ^ 2 + t ^ 2)⁻¹) : ℂ) := by
  let z : ℂ := ((-A / 2 : ℝ) : ℂ) + t * I
  have he : z * (z + A) = -Complex.ofReal ((-A / 2) ^ 2 + t ^ 2) := by
    apply Complex.ext <;> simp only [neg_re, neg_im, ofReal_re, ofReal_im] <;>
      simp [z, mul_re, mul_im] <;> ring
  change (A : ℂ) / (z * (z + A)) = Complex.ofReal _
  rw [he, div_neg, div_eq_mul_inv, ofReal_mul, ofReal_neg, ofReal_inv, neg_mul]

private lemma mid_mass {A : ℝ} (hA : 0 < A) :
    value A 1 (-A / 2) = -(2 * Real.pi : ℂ) := by
  have ha : -A / 2 ≠ 0 := by linarith
  simp only [value, ofReal_one, one_cpow, mul_one, mid_formula]
  rw [integral_complex_ofReal, integral_const_mul, (cauchy_weight ha).2,
    abs_of_neg (by linarith : -A / 2 < 0)]
  have eq : -A * (Real.pi / -(-A / 2)) = -(2 * Real.pi) := by field_simp
  rw [eq]
  push_cast
  rfl

private lemma mid_reflect {A x : ℝ} (hx : 0 < x) :
    value A x (-A / 2) = (↑(x ^ (-A)) : ℂ) * value A x⁻¹ (-A / 2) := by
  unfold value
  rw [← integral_neg_eq_self, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hk : K A (((-A / 2 : ℝ) : ℂ) + ↑(-t) * I) =
      K A (((-A / 2 : ℝ) : ℂ) + t * I) := by
    rw [mid_formula, mid_formula, neg_sq]
  have ha : arg (x : ℂ) ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hx.le]
    exact Real.pi_pos.ne
  dsimp only
  rw [hk, Complex.ofReal_cpow hx.le, ofReal_inv x, inv_cpow _ _ ha, ← cpow_neg,
    mul_left_comm, ← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne')]
  congr 2
  push_cast
  ring

/-- The cutoff integral, including its value at x = 1. -/
lemma K_eval {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    (∫ t : ℝ, K A (2 + t * I) * (x : ℂ) ^ (2 + t * I : ℂ)) =
      (2 * Real.pi : ℂ) * ↑(if 1 ≤ x then 1 - x ^ (-A) else (0 : ℝ)) := by
  have he : (∫ t : ℝ, K A (2 + t * I) * (x : ℂ) ^ (2 + t * I : ℂ)) =
      value A x 2 := by simp [value]
  rw [he]
  split_ifs with h
  · have hm : value A x⁻¹ (-A / 2) = value A 1 (-A / 2) := by
      have e := value_shift hA (inv_pos.mpr hx)
      rw [value_zero hA (inv_pos.mpr hx) (inv_le_one_of_one_le₀ h)] at e
      exact sub_eq_zero.mp e.symm
    rw [value_shift hA hx, mid_reflect hx, hm, mid_mass hA, ofReal_sub, ofReal_one]
    ring
  · rw [value_zero hA hx (le_of_not_ge h), ofReal_zero, mul_zero]

end LeanClassics.MertensRH
