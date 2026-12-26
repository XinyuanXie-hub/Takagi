import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Short intervals from a bounded function and its Laplace integral

We use Newman's rectangle argument for the prime windows in Solution.lean.
Compare integrals ending at T and T+h. Their difference cancels a pole
at zero. The error on the two outer edges is bounded by a constant times
B/R, where R is the height of the rectangle. For each fixed R, analytic
continuation across the imaginary axis lets us move the correction left.
This term tends to zero as T grows. Thus the integral over [T,T+h]
tends to zero. The last step uses only the order property of integrals.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.WindowTest.Tauberian

open Filter MeasureTheory
open scoped Topology

structure Data (f : ℝ → ℝ) (B : ℝ) (L : ℂ → ℂ) : Prop where
  meas : Measurable f
  bound (t) : |f t| ≤ B
  neg (t) : t < 0 → f t = 0
  analytic : AnalyticOnNhd ℂ L {s | 0 ≤ s.re}
  laplace (s : ℂ) : 0 < s.re →
    L s = ∫ t : ℝ, Complex.exp (-s * t) * f t

variable {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ} (d : Data f B L)

def partialLaplace (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z * T) * ∫ t in Set.Ioc (0:ℝ) T, Complex.exp (-z * t) * f t

namespace Data
include d

theorem Bnn : 0 ≤ B := (abs_nonneg _).trans (d.bound 0)

open Set

private theorem exp_bound (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-z * t) * (f t : ℂ)‖ ≤ Real.exp (-z.re * t) * B := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (d.bound _) (Real.exp_pos _).le

private theorem exp_meas (z : ℂ) :
    Measurable (fun t : ℝ => Complex.exp (-z * t) * (f t : ℂ)) := by
  have := d.meas
  fun_prop

private theorem exp_int (z : ℂ) (T : ℝ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * t) * (f t : ℂ)) (Ioc 0 T) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-z.re * t) * B) := by fun_prop
  exact Integrable.mono' (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (d.exp_meas z).aestronglyMeasurable (Eventually.of_forall (d.exp_bound z))

theorem partial_diff {T : ℝ} (_hT : 0 ≤ T) : Differentiable ℂ (partialLaplace f T) := by
  intro z
  refine DifferentiableAt.mul (by fun_prop : DifferentiableAt ℂ
    (fun w : ℂ => Complex.exp (w * T)) z) ?_
  let D (w : ℂ) (t : ℝ) := (Complex.exp (-w * t) * (-(1:ℂ) * t)) * (f t : ℂ)
  let U := Metric.closedBall z 1
  have hu : U ∈ 𝓝 z := Metric.closedBall_mem_nhds _ zero_lt_one
  have hc : Continuous (fun p : ℂ × ℝ => Complex.exp (-p.1 * p.2) * (-(1:ℂ) * p.2)) := by
    fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := T))).exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 T), ∀ w ∈ U, ‖D w t‖ ≤ C * B := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht w hw => ?_
    have h := hC (w,t) ⟨hw,Ioc_subset_Icc_self ht⟩
    unfold D
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul h (d.bound t) (abs_nonneg _) ((norm_nonneg _).trans h)
  have dm : Measurable (D z) := by
    have := d.meas
    unfold D
    fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hu
    (Eventually.of_forall fun w => (d.exp_meas w).aestronglyMeasurable) (d.exp_int z T)
    dm.aestronglyMeasurable hb (integrableOn_const (measure_Ioc_lt_top.ne)) ?_).2.differentiableAt
  exact Eventually.of_forall fun t w _ =>
    (((hasDerivAt_id' w).neg.mul_const (t:ℂ)).cexp).mul_const (f t : ℂ)

theorem partial_left {T : ℝ} (_hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖partialLaplace f T z‖ ≤ B / (-z.re) := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-z.re * t) * B) (Iic T) :=
    (integrableOn_exp_mul_Iic (neg_pos.mpr hz) T).mul_const B
  have e : Real.exp (z.re*T) * Real.exp (-z.re*T) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [partialLaplace, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le
    (hi.mono_set (show Ioc (0:ℝ) T ⊆ Iic T from fun _ h => h.2))
    (Eventually.of_forall (d.exp_bound z))).trans (setIntegral_mono_set hi
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le d.Bnn)
      (Eventually.of_forall fun _ h => h.2))) (Real.exp_pos _).le).trans_eq ?_
  rw [integral_mul_const, integral_exp_mul_Iic (neg_pos.mpr hz), ← mul_assoc,
    ← mul_div_assoc, e, one_div, inv_mul_eq_div]

theorem partial_right {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖partialLaplace f T z - Complex.exp (z * T) * L z‖ ≤ B / z.re := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-z.re * t) * B) (Ioi T) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) T).mul_const B
  have hf : IntegrableOn (fun t : ℝ => Complex.exp (-z * t) * (f t : ℂ)) (Ioi T) :=
    Integrable.mono' hi (d.exp_meas z).aestronglyMeasurable (Eventually.of_forall (d.exp_bound z))
  have he : L z = (∫ t in Ioc (0:ℝ) T, Complex.exp (-z * t) * f t) +
      ∫ t in Ioi T, Complex.exp (-z * t) * f t := by
    rw [d.laplace _ hz, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (d.exp_int z T) hf, Ioc_union_Ioi_eq_Ioi hT, ← integral_Ici_eq_integral_Ioi]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [d.neg t (lt_of_not_ge ht)]; simp).symm
  have e : Real.exp (z.re*T) * Real.exp (-z.re*T) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [partialLaplace, he, ← mul_sub, sub_add_cancel_left, norm_mul, norm_neg,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi
    (Eventually.of_forall (d.exp_bound z))) (Real.exp_pos _).le).trans_eq ?_
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hz), neg_div_neg_eq,
    ← mul_assoc, ← mul_div_assoc, e, one_div, inv_mul_eq_div]

end Data
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.WindowTest.Tauberian

end

/-! ## The two rectangles

We compare the finite Laplace integrals at two nearby endpoints. Their difference
allows us to remove the singularity of the analytic correction at zero. The
factor 1 + z² vanishes where the square crosses the imaginary axis. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.WindowTest.Tauberian
open Filter MeasureTheory Complex Set
open scoped Topology Interval

namespace Newman

def xy (x y : ℝ) : ℂ := x + y * I

@[simp] lemma xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] lemma xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]

/-- Three sides joining −i to i through the line Re z = a. -/
def edge (a : ℝ) (F : ℂ → ℂ) : ℂ :=
  (∫ x in (0 : ℝ)..a, F (xy x (-1))) - (∫ x in (0 : ℝ)..a, F (xy x 1)) +
    I * (∫ y in (-1 : ℝ)..1, F (xy a y))

def region (a : ℝ) := {z : ℂ | z.re ∈ uIcc 0 a ∧ z.im ∈ Icc (-1) 1}

lemma edge_eq {a : ℝ} {F : ℂ → ℂ} (h : DifferentiableOn ℂ F (region a)) :
    edge a F = I * (∫ y in (-1 : ℝ)..1, F (xy 0 y)) := by
  have hr : DifferentiableOn ℂ F
      (uIcc (xy 0 (-1)).re (xy a 1).re ×ℂ uIcc (xy 0 (-1)).im (xy a 1).im) := by
    rw [xy_re, xy_re, xy_im, xy_im, uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact h
  simpa only [xy_re, xy_im, smul_eq_mul, sub_eq_zero, edge] using!
    integral_boundary_rect_eq_zero_of_differentiableOn F (xy 0 (-1)) (xy a 1) hr

lemma rel_im {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ x in a..b, g x).im = ∫ x in a..b, (g x).im :=
  (Complex.imCLM.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)).symm

lemma rel_re {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ x in a..b, g x).re = ∫ x in a..b, (g x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)).symm

lemma im_edge_inv {a : ℝ} (ha : a ≠ 0) :
    (edge a Inv.inv).im =
      (∫ x in (0 : ℝ)..a, 1 / (x*x + 1)) - (∫ x in (0 : ℝ)..a, -1 / (x*x + 1)) +
      (∫ y in (-1 : ℝ)..1, a / (a*a + y*y)) := by
  have hh (b : ℝ) (hb : b ≠ 0) : Continuous (fun x => (xy x b)⁻¹) :=
    (show Continuous (fun x => xy x b) by unfold xy; fun_prop).inv₀
      fun x h => hb (by simpa using congrArg Complex.im h)
  have hv : Continuous (fun y => (xy a y)⁻¹) :=
    (show Continuous (fun y => xy a y) by unfold xy; fun_prop).inv₀
      fun y h => ha (by simpa using congrArg Complex.re h)
  rw [edge, add_im, sub_im, I_mul_im, rel_im (hh _ (by norm_num)), rel_im (hh _ one_ne_zero),
    rel_re hv]
  simp [Complex.inv_im, Complex.inv_re, normSq_apply]

/-- The two paths for 1/z differ, with strictly opposite imaginary parts. -/
theorem edge_inv_ne : edge 1 Inv.inv - edge (-1) Inv.inv ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have he := congrArg Complex.im h
  rw [im_edge_inv one_ne_zero, im_edge_inv (neg_ne_zero.mpr one_ne_zero),
    intervalIntegral.integral_symm (-1 : ℝ) 0, intervalIntegral.integral_symm (-1 : ℝ) 0] at he
  have hp (x : ℝ) : 0 < x*x + 1 := by nlinarith [sq_nonneg x]
  have p (a b : ℝ) (h : a ≤ b) :
      0 ≤ ∫ x in a..b, 1 / (x*x + 1) :=
    intervalIntegral.integral_nonneg h fun x _ => div_nonneg zero_le_one (hp x).le
  have m (a b : ℝ) (h : a ≤ b) :
      (∫ x in a..b, -1 / (x*x + 1)) ≤ 0 := by
    simp only [neg_div, intervalIntegral.integral_neg, neg_nonpos]
    exact p a b h
  have v : 0 < ∫ y in (-1 : ℝ)..1, 1 / (1*1 + y*y) := by
    have h (x : ℝ) : 0 < 1*1 + x*x := by nlinarith [sq_nonneg x]
    apply intervalIntegral.integral_pos (by norm_num)
      (Continuous.continuousOn (by fun_prop (disch := intro x; exact (h x).ne'))) (fun x _ => div_nonneg zero_le_one (h x).le)
    exact ⟨0, by simp, by norm_num⟩
  have w : (∫ y in (-1 : ℝ)..1, -1 / (-1 * -1 + y*y)) ≤ 0 := by
    simpa only [neg_mul_neg, neg_div, intervalIntegral.integral_neg, neg_nonpos] using v.le
  linarith [p 0 1 zero_le_one, p (-1) 0 (by norm_num), m 0 1 zero_le_one,
    m (-1) 0 (by norm_num)]

lemma segment_bound {F G : ℂ → ℂ} {c : ℂ} {M u v a : ℝ} {Z : ℝ → ℂ}
    (hF : Continuous F) (hG : ContinuousOn G (region a))
    (hZ : Continuous Z) (hr : MapsTo Z (uIcc u v) (region a))
    (hn : ∀ s ∈ uIcc u v, Z s ≠ 0)
    (hb : ∀ s ∈ uIcc u v, ‖F (Z s) + c * (Z s)⁻¹ - G (Z s)‖ ≤ M) :
    ‖(∫ s in u..v, F (Z s)) + c * (∫ s in u..v, (Z s)⁻¹) - (∫ s in u..v, G (Z s))‖
    ≤ M * |v-u| := by
  have hf : IntervalIntegrable (fun x => F (Z x)) volume u v := (hF.comp hZ).intervalIntegrable (μ := volume) u v
  have hg : IntervalIntegrable (fun x => G (Z x)) volume u v := (hG.comp hZ.continuousOn hr).intervalIntegrable (μ := volume)
  have hi : IntervalIntegrable (fun x => (Z x)⁻¹) volume u v := (hZ.continuousOn.inv₀ hn).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hf (hi.const_mul c),
    ← intervalIntegral.integral_sub (hf.add (hi.const_mul c)) hg]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s h => hb s (uIoc_subset_uIcc h)

/-- Bounds for each of the three sides add with total length four. -/
lemma edge_bound {F G : ℂ → ℂ} {c : ℂ} {M a : ℝ} (ha : |a| = 1)
    (hF : Continuous F) (hG : ContinuousOn G (region a))
    (hb : ∀ z ∈ region a, |z.im| = 1 ∨ z.re = a → ‖F z + c * z⁻¹ - G z‖ ≤ M) :
    ‖edge a F + c * edge a Inv.inv - edge a G‖ ≤ 4 * M := by
  have hh (b : ℝ) (h : |b| = 1) :
      ‖(∫ x in (0 : ℝ)..a, F (xy x b)) + c * (∫ x in (0 : ℝ)..a, (xy x b)⁻¹) -
        (∫ x in (0 : ℝ)..a, G (xy x b))‖ ≤ M := by
    have hr : MapsTo (fun x => xy x b) (uIcc 0 a) (region a) := by
      intro x hx
      simpa only [region, Set.mem_ofPred_eq, mem_Icc, xy_re, xy_im] using And.intro hx (abs_le.mp h.le)
    have hn (x : ℝ) (_ : x ∈ uIcc 0 a) : xy x b ≠ 0 := by
      intro e
      rw [← xy_im x b, e, zero_im, abs_zero] at h
      exact zero_ne_one h
    simpa only [sub_zero, ha, mul_one] using
      segment_bound (c := c) (M := M) hF hG (by unfold xy; fun_prop) hr hn
        (fun x hx => hb _ (hr hx) (.inl (by simpa using h)))
  have hr : MapsTo (xy a) (uIcc (-1) 1) (region a) := by
    intro y hy
    simp only [region, mem_ofPred_eq, xy_re, xy_im, right_mem_uIcc, true_and]
    rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
  have hn (y : ℝ) (_ : y ∈ uIcc (-1) 1) : xy a y ≠ 0 := by
    intro e
    rw [← xy_re a y, e, zero_re, abs_zero] at ha
    exact zero_ne_one ha
  have hv := segment_bound (c := c) (M := M) hF hG (by unfold xy; fun_prop) hr hn
    (fun y hy => hb _ (hr hy) (.inr (xy_re _ _)))
  have v := norm_sub_le _ _ |>.trans
    (add_le_add (hh (-1) (by norm_num)) (hh 1 (by norm_num)))
  have aux {x : ℂ} {r : ℝ} (h : ‖x‖ ≤ r) : ‖I * x‖ ≤ r := by rw [norm_mul, norm_I, one_mul]; exact h
  have v' := norm_add_le _ _ |>.trans (add_le_add v (aux hv))
  unfold edge
  refine le_trans ?_ (show M + M + M * |(1:ℝ) - -1| ≤ 4 * M by norm_num; linarith)
  convert! v' using 2
  ring

lemma geom {z : ℂ} {a : ℝ} (ha : |a| = 1) (hz : z ∈ region a)
    (he : |z.im| = 1 ∨ z.re = a) :
    1 ≤ ‖z‖ ∧ ‖1 + z ^ 2‖ ≤ 5 * |z.re| := by
  have hx : |z.re| ≤ 1 := by
    have hh := hz.1
    rcases abs_eq (show (0:ℝ) ≤ 1 by norm_num) |>.mp ha with h|h
    · rw [h, uIcc_of_le zero_le_one] at hh
      exact abs_le.mpr ⟨(by linarith [hh.1]),hh.2⟩
    · rw [h, uIcc_of_ge (by norm_num : (-1:ℝ) ≤ 0)] at hh
      exact abs_le.mpr ⟨hh.1, by linarith [hh.2]⟩
  have hy : |z.im| ≤ 1 := abs_le.mpr hz.2
  have h₁ : ‖z‖ ≤ 2 := by
    have h := norm_add_le (z.re : ℂ) (z.im * I)
    rw [re_add_im, norm_mul, norm_I, mul_one, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at h
    linarith
  rcases he with h|h
  · refine ⟨h ▸ abs_im_le_norm z, ?_⟩
    have heq : 1 + z^2 = (z.re:ℂ) * (z + z.im * I) := by
      have hi : (z.im * I)^2 = -1 := by
        rw [mul_pow, I_sq, mul_neg_one, ← ofReal_pow, ← sq_abs, h]
        norm_num
      linear_combination (z + z.im * I) * (re_add_im z).symm + hi
    rw [heq, norm_mul, norm_real, Real.norm_eq_abs, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    linarith
  · have heq : |z.re| = 1 := h ▸ ha
    refine ⟨heq ▸ abs_re_le_norm z, ?_⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow, heq]
    nlinarith [norm_nonneg z]

/-- Compactness gives room for a path to the left of the imaginary axis. -/
lemma margin {W : ℂ → ℂ} (hW : AnalyticOnNhd ℂ W {z | 0 ≤ z.re}) :
    ∃ a : ℝ, a < 0 ∧ DifferentiableOn ℂ W (region a) := by
  have ev : ∀ᶠ x in 𝓝 (0:ℝ), ∀ y ∈ Icc (-1:ℝ) 1, AnalyticAt ℂ W (xy x y) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun x y => AnalyticAt ℂ W (xy x y)) fun y _ => ?_
    have hc : Continuous (fun p : ℝ × ℝ => xy p.1 p.2) := by unfold xy; fun_prop
    exact (hc.tendsto (0, y)).eventually
      (hW (xy 0 y) (by simp)).eventually_analyticAt
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp ev
  have hneg : -δ / 2 < 0 := by linarith
  refine ⟨_, hneg, fun z hz => ?_⟩
  have hx := hz.1
  rw [uIcc_of_ge hneg.le] at hx
  have hd : dist z.re 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hx.2]
    linarith [hx.1]
  have h := he hd z.im hz.2
  rw [xy, re_add_im] at h
  exact h.differentiableAt.differentiableWithinAt

lemma fade {a b : ℝ} {Z W : ℝ → ℂ}
    (hz : Continuous Z) (hw : ContinuousOn W (uIcc a b))
    (hn : ∀ x ∈ uIcc a b, x ≠ 0 → (Z x).re < 0) :
    Tendsto (fun T : ℝ => ∫ x in a..b, exp (Z x * T) * W x) atTop (𝓝 0) := by
  have hint : IntervalIntegrable (fun x => ‖W x‖) volume a b := hw.norm.intervalIntegrable
  rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume) (E := ℂ)]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => ‖W x‖)
    (Eventually.of_forall fun T => ?_) ?_ hint ?_
  · have h : ContinuousOn (fun x => exp (Z x * T) * W x) (uIcc a b) :=
      ((hz.mul continuous_const).cexp.continuousOn).mul hw
    exact h.intervalIntegrable.aestronglyMeasurable_restrict_uIoc
  · filter_upwards [eventually_ge_atTop 0] with T hT
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    intro h
    rw [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (hn x (uIoc_subset_uIcc h) hx).le hT))
  · filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    intro h
    have ht : Tendsto (fun T : ℝ => exp (Z x * T)) atTop (𝓝 0) := by
      rw [tendsto_exp_nhds_zero_iff]
      simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact (tendsto_const_mul_atBot_of_neg (hn x (uIoc_subset_uIcc h) hx)).mpr tendsto_id
    simpa only [zero_mul] using ht.mul_const (W x)

def moving (R : ℝ) (W : ℂ → ℂ) (T : ℝ) (z : ℂ) := exp (R * z * T) * W z

lemma moving_diff {R a T : ℝ} {W : ℂ → ℂ} (hw : DifferentiableOn ℂ W (region a)) :
    DifferentiableOn ℂ (moving R W T) (region a) := by
  unfold moving
  exact (Differentiable.differentiableOn (by fun_prop)).mul hw

/-- The exponential factor kills the three edges on the left. -/
lemma fade_edge {R a : ℝ} (hR : 0 < R) (ha : a < 0) {W : ℂ → ℂ}
    (hw : DifferentiableOn ℂ W (region a)) :
    Tendsto (fun T : ℝ => edge a (moving R W T)) atTop (𝓝 0) := by
  have h₁ (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
      Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..a, moving R W T (xy x y)) atTop (𝓝 0) := by
    have hm : MapsTo (fun x => xy x y) (uIcc 0 a) (region a) := fun x hx =>
      by simpa only [region, mem_ofPred_eq, xy_re, xy_im] using And.intro hx hy
    refine fade (Z := fun x => R * xy x y) (W := fun x => W (xy x y))
      (by unfold xy; fun_prop) (hw.continuousOn.comp (by unfold xy; fun_prop) hm) ?_
    intro x hx hn
    rw [uIcc_of_ge ha.le] at hx
    simpa using mul_neg_of_pos_of_neg hR (lt_of_le_of_ne hx.2 hn)
  have h₂ :
      Tendsto (fun T : ℝ => ∫ y in (-1 : ℝ)..1, moving R W T (xy a y)) atTop (𝓝 0) := by
    have hm : MapsTo (xy a) (uIcc (-1) 1) (region a) := by
      intro y hy
      rw [uIcc_of_le (show (-1:ℝ) ≤ 1 by norm_num)] at hy
      simp [region, hy.1, hy.2]
    refine fade (Z := fun y => R * xy a y) (W := fun y => W (xy a y))
      (by unfold xy; fun_prop) (hw.continuousOn.comp (by unfold xy; fun_prop) hm) ?_
    intro y _ _
    simpa using mul_neg_of_pos_of_neg hR ha
  simpa only [edge, sub_zero, mul_zero, add_zero] using!
    ((h₁ (-1) (by simp)).sub (h₁ 1 (by simp))).add (h₂.const_mul I)

lemma right_fades {R : ℝ} (hR : 0 < R) {W : ℂ → ℂ}
    (hw : AnalyticOnNhd ℂ W {z | 0 ≤ z.re}) :
    Tendsto (fun T : ℝ => edge 1 (moving R W T)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hd⟩ := margin hw
  have hp : DifferentiableOn ℂ W (region 1) := by
    intro z hz
    have h := hz.1
    rw [uIcc_of_le zero_le_one] at h
    exact (hw z h.1).differentiableAt.differentiableWithinAt
  refine (fade_edge hR ha hd).congr' (Eventually.of_forall fun T => ?_)
  dsimp only
  rw [edge_eq (moving_diff hd), edge_eq (moving_diff hp)]

/-- A divided difference of an entire function has a removable singularity at zero. -/
lemma diff_slope {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (dslope f 0) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)

def smooth (H : ℂ → ℂ) (z : ℂ) := (1 + z^2) * H z

def filled (H : ℂ → ℂ) := dslope (smooth H) 0

lemma filled_diff {H : ℂ → ℂ} (hh : Differentiable ℂ H) : Differentiable ℂ (filled H) :=
  diff_slope (by unfold smooth; fun_prop)

lemma half_bound {H G : ℂ → ℂ} {M a : ℝ} (ha : |a| = 1) (hh : Differentiable ℂ H)
    (hg : ContinuousOn G (region a)) (hb : ∀ z ∈ region a, ‖H z - z * G z‖ * |z.re| ≤ M) :
    ‖edge a (filled H) + H 0 * edge a Inv.inv - edge a (smooth G)‖ ≤ 4 * (5 * M) := by
  apply edge_bound ha (filled_diff hh).continuous (by unfold smooth; fun_prop)
  intro z hz he
  obtain ⟨hn,hk⟩ := geom ha hz he
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hn)
  have e : filled H z + H 0 * z⁻¹ - smooth G z = (1+z^2) * (H z - z * G z) * z⁻¹ := by
    rw [filled, dslope_of_ne _ hz0, slope_def_field]
    simp only [smooth, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, one_mul]
    field_simp
    ring
  rw [e, norm_mul, norm_inv, norm_mul]
  refine (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hn)).trans ?_
  calc
    _ ≤ 5 * |z.re| * ‖H z - z * G z‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ = 5 * (‖H z - z * G z‖ * |z.re|) := by ring
    _ ≤ 5 * M := mul_le_mul_of_nonneg_left (hb z hz) (by norm_num)

def gap := edge 1 Inv.inv - edge (-1) Inv.inv

/-- Newman's contour comparison. The terms with the removable singularity cancel. -/
lemma compare {H G : ℂ → ℂ} {M : ℝ} (hh : Differentiable ℂ H) (hg : ContinuousOn G (region 1))
    (hleft : ∀ z ∈ region (-1), ‖H z‖ * |z.re| ≤ M)
    (hright : ∀ z ∈ region 1, ‖H z - z * G z‖ * |z.re| ≤ M) :
    ‖H 0‖ * ‖gap‖ ≤ 40 * M + ‖edge 1 (smooth G)‖ := by
  have hl := half_bound (G := fun _ => 0) (M := M) (a := -1) (by norm_num)
    hh continuousOn_const (by simpa using hleft)
  have hr := half_bound (by norm_num : |(1:ℝ)| = 1) hh hg hright
  have h₀ : edge (-1) (smooth (fun _ => 0)) = 0 := by simp [smooth,edge]
  rw [h₀, sub_zero, edge_eq (filled_diff hh).differentiableOn] at hl
  rw [edge_eq (filled_diff hh).differentiableOn] at hr
  have h := (norm_sub_le _ _).trans (add_le_add hr hl)
  have k := (norm_add_le _ (edge 1 (smooth G))).trans (add_le_add h le_rfl)
  rw [← norm_mul]
  rw [show 40 * M = 4 * (5 * M) + 4 * (5 * M) by ring]
  convert! k using 2
  unfold gap
  ring
/-- Subtracting at nearby cutoffs gives a divided difference with no pole. -/
def correction (L : ℂ → ℂ) (R h : ℝ) (z : ℂ) :=
  dslope (fun w : ℂ => exp (R * w * h)) 0 z * L (R * z)

def delta (f : ℝ → ℝ) (R h T : ℝ) (z : ℂ) :=
  partialLaplace f (T+h) (R*z) - partialLaplace f T (R*z)

lemma correction_eq (L : ℂ → ℂ) (R h T : ℝ) {z : ℂ} (hz : z ≠ 0) :
    z * moving R (correction L R h) T z =
    exp (R*z*((T+h:ℝ):ℂ)) * L (R*z) - exp (R*z*T) * L (R*z) := by
  rw [moving, correction, dslope_of_ne _ hz, slope_def_field, ofReal_add, mul_add, exp_add]
  simp only [mul_zero, zero_mul, exp_zero, sub_zero]
  field_simp

variable {f : ℝ → ℝ} {B R h T : ℝ} {L : ℂ → ℂ} (d : Data f B L)
include d

lemma correction_analytic (hR : 0 < R) :
    AnalyticOnNhd ℂ (correction L R h) {z | 0 ≤ z.re} := by
  intro z hz
  have hzr : 0 ≤ (R*z).re := by
    simpa using mul_nonneg hR.le (show 0 ≤ z.re from hz)
  exact ((diff_slope (f := fun w : ℂ => exp (R * w * h)) (by fun_prop)).analyticAt z).mul
    ((d.analytic _ hzr).comp (f := fun w : ℂ => R*w) (by fun_prop))

lemma delta_bound (hR : 0 < R) (hh : 0 < h) (hT : 0 ≤ T) :
    ‖delta f R h T 0‖ * ‖gap‖ ≤ 40 * (2*B/R) +
      ‖edge 1 (moving R (smooth (correction L R h)) T)‖ := by
  have hTh := add_nonneg hT hh.le
  have hD : Differentiable ℂ (delta f R h T) :=
    ((d.partial_diff hTh).comp (f := fun z : ℂ => R*z) (by fun_prop)).sub
    ((d.partial_diff hT).comp (f := fun z : ℂ => R*z) (by fun_prop))
  have hG : ContinuousOn (moving R (correction L R h) T) (region 1) := by
    apply DifferentiableOn.continuousOn (𝕜 := ℂ)
    apply moving_diff
    intro z hz
    have hx := hz.1
    rw [uIcc_of_le zero_le_one] at hx
    exact (correction_analytic d hR z hx.1).differentiableAt.differentiableWithinAt
  have he : moving R (smooth (correction L R h)) T = smooth (moving R (correction L R h) T) := by
    funext z
    unfold smooth moving
    ring
  rw [he]
  apply compare hD hG
  · intro z hz
    have hx := hz.1
    rw [uIcc_of_ge (show (-1:ℝ) ≤ 0 by norm_num)] at hx
    rcases hx.2.eq_or_lt with hx|hx
    · rw [hx, abs_zero, mul_zero]
      exact div_nonneg (mul_nonneg (by norm_num) d.Bnn) hR.le
    have hz' : (R*z).re < 0 := by simpa using mul_neg_of_pos_of_neg hR hx
    refine (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (d.partial_left hTh hz') (d.partial_left hT hz'))) (abs_nonneg _)).trans_eq ?_
    rw [abs_of_neg hx, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    field_simp [hx.ne]
    ring
  · intro z hz
    have hx := hz.1
    rw [uIcc_of_le zero_le_one] at hx
    rcases hx.1.eq_or_lt with hx|hx
    · rw [← hx, abs_zero, mul_zero]
      exact div_nonneg (mul_nonneg (by norm_num) d.Bnn) hR.le
    have hz' : 0 < (R*z).re := by simpa using mul_pos hR hx
    have hn : z ≠ 0 := by intro hn; simp [hn] at hx
    rw [delta, correction_eq _ _ _ _ hn, sub_sub_sub_comm]
    refine (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (d.partial_right hTh hz') (d.partial_right hT hz'))) (abs_nonneg _)).trans_eq ?_
    rw [abs_of_pos hx, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    field_simp
    ring

lemma small_delta (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ‖partialLaplace f (T+h) 0 - partialLaplace f T 0‖ < ε := by
  have hp : 0 < ‖gap‖ := norm_pos_iff.mpr edge_inv_ne
  have hη : 0 < ε * ‖gap‖ / 2 := half_pos (mul_pos hε hp)
  obtain ⟨R,hR₀⟩ := exists_gt (max 0 (40 * (2 * B) / (ε * ‖gap‖ / 2)))
  obtain ⟨hR,hb⟩ := max_lt_iff.mp hR₀
  have he : 40 * (2*B/R) < ε * ‖gap‖ / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hR, mul_comm _ R]
    exact (div_lt_iff₀ hη).mp hb
  have ha : AnalyticOnNhd ℂ (smooth (correction L R h)) {z | 0 ≤ z.re} := by
    intro z hz
    exact (show AnalyticAt ℂ (fun w : ℂ => 1 + w^2) z by fun_prop).mul
      (correction_analytic d hR z hz)
  have ht := (right_fades hR ha).norm
  rw [norm_zero] at ht
  filter_upwards [eventually_ge_atTop 0, ht.eventually (gt_mem_nhds hη)] with T hT ht
  apply lt_of_mul_lt_mul_right _ hp.le
  have hm := delta_bound d hR hh hT
  simp only [delta, mul_zero] at hm
  exact hm.trans_lt ((add_lt_add he ht).trans_eq (add_halves _))

end Newman

namespace Data

variable {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ} (d : Data f B L)

lemma partial_zero {T : ℝ} (hT : 0 ≤ T) :
    partialLaplace f T 0 = ↑(∫ t in (0 : ℝ)..T, f t) := by
  simp [partialLaplace, intervalIntegral.integral_of_le hT, integral_complex_ofReal]

include d

lemma int_interval (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := B)).mono_fun' d.meas.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using d.bound x)

/-- The integral over each fixed-length interval tends to zero as it moves to the right. -/
theorem small_interval {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, |∫ t in T..T+h, f t| < ε := by
  filter_upwards [eventually_ge_atTop 0, Newman.small_delta d hh hε] with T hT hm
  rw [partial_zero (add_nonneg hT hh.le), partial_zero hT, ← ofReal_sub, norm_real,
    Real.norm_eq_abs, intervalIntegral.integral_interval_sub_left
      (d.int_interval _ _) (d.int_interval _ _)] at hm
  exact hm

theorem visits {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (s : ℝ) (hs : |s| = 1) :
    ∀ᶠ x in atTop, ∃ y : ℝ, |y - x| < δ ∧ s * f y < ε := by
  have hh := half_pos hδ
  filter_upwards [d.small_interval hh (mul_pos hh hε)] with x hx
  by_contra! hn
  have hm : (∫ _ in x..x+δ/2, ε) ≤ ∫ t in x..x+δ/2, s * f t := by
    refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right hh.le)
      intervalIntegrable_const ((d.int_interval _ _).const_mul s) ?_
    intro t ht
    apply hn t
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
    intervalIntegral.integral_const_mul] at hm
  have h := hm.trans (le_abs_self _)
  rw [abs_mul, hs, one_mul] at h
  exact (not_le.mpr hx) h

end Data
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.WindowTest.Tauberian

end
