import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeriesComplex
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Zeta on the open right half-plane

We integrate the fractional part times a power of the variable. This defines the
pole-free function directly and gives an elementary bound in the strip used
by the contour argument. On Re(s) > 1 we identify it with the ordinary
Dirichlet series after restoring the pole.

This is a specialization of the finite staircase and fractional-part arguments
in Solution.lean, adapted from RH.Analysis.Windows.RiemannReal (see NOTICE).
-/

noncomputable section

namespace Takagi.RightZeta

open Complex Filter Set Asymptotics Topology MeasureTheory
open scoped ComplexConjugate

variable {s : ℂ}

private def integrand (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-s - 1) * (t - ⌊t⌋₊)

private def remainder (s : ℂ) := ∫ t in Ioi 1, integrand s t

private lemma integrand_bound (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖integrand s t‖ ≤ t ^ (-s.re - 1) := by
  have hp := zero_lt_one.trans ht
  rw [integrand, norm_mul, norm_cpow_eq_rpow_re_of_pos hp, sub_re, neg_re, one_re]
  apply mul_le_of_le_one_right (by positivity)
  rw [← ofReal_natCast, ← ofReal_sub, norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le hp.le))]
  linarith [Nat.lt_floor_add_one t]

/-- Local domination on Re z > 2a. Differentiation costs log t, bounded by t^a/a. -/
private theorem regularity (hs : 0 < s.re) :
    IntegrableOn (integrand s) (Ioi 1) ∧ DifferentiableAt ℂ remainder s := by
  have hm (z : ℂ) : Measurable (integrand z) := by unfold integrand; fun_prop
  have hi : IntegrableOn (integrand s) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).mono'
      (hm _).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi
        fun _ ht => integrand_bound _ ht)
  refine ⟨hi, ?_⟩
  let a := s.re / 3
  have ha : 0 < a := by unfold a; positivity
  let D (z : ℂ) (t : ℝ) := integrand z t * (-(Real.log t : ℂ))
  let U := {z : ℂ | 2 * a < z.re}
  have hu : U ∈ 𝓝 s :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by change 2*a < s.re; unfold a; linarith)
  have hd : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1), ∀ z ∈ U,
      HasDerivAt (fun w => integrand w t) (D z t) z := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z _ => ?_
    have hp : 0 < t := zero_lt_one.trans ht
    have h := ((((hasDerivAt_id' z).neg.sub_const 1).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hp.ne'))).mul_const ((t:ℂ) - ⌊t⌋₊))
    convert h using 1
    · rfl
    simp only [D, integrand, ofReal_log hp.le, Pi.neg_apply]
    ring
  have hb : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1), ∀ z ∈ U,
      ‖D z t‖ ≤ t ^ (-a - 1) / a := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => ?_
    have hp : 0 < t := zero_lt_one.trans ht
    have ht1 : 1 ≤ t := le_of_lt ht
    change 2*a < z.re at hz
    unfold D
    rw [norm_mul, norm_neg, norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1)]
    refine (mul_le_mul (integrand_bound z ht) (Real.log_le_rpow_div hp.le ha)
      (Real.log_nonneg ht1) (by positivity)).trans ?_
    rw [← mul_div_assoc, ← Real.rpow_add hp]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) ha.le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hu
    (Eventually.of_forall fun z => (hm z).aestronglyMeasurable) hi
    (show AEStronglyMeasurable (D s) _ from
      ((hm s).mul (by fun_prop)).aestronglyMeasurable)
    hb ((integrableOn_Ioi_rpow_of_lt (by linarith : -a - 1 < -1) zero_lt_one).div_const a)
    hd).2.differentiableAt

/-- The regularized zeta function. Only its values on Re(s) > 0 are used. -/
def riemannZeta₁ (s : ℂ) : ℂ := s * (1 + (1 - s) * remainder s)

/-- On Re(s) > 0 and away from 1 this restores the simple pole. -/
def riemannZeta (s : ℂ) : ℂ := s / (s - 1) - s * remainder s

lemma riemannZeta₁_one : riemannZeta₁ 1 = 1 := by simp [riemannZeta₁]

lemma riemannZeta₁_of_ne (hs : s ≠ 1) :
    riemannZeta₁ s = (s - 1) * riemannZeta s := by
  unfold riemannZeta₁ riemannZeta
  have h := sub_ne_zero.mpr hs
  field_simp
  ring

lemma riemannZeta_eq_inv_sub_mul (hs : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ * riemannZeta₁ s := by
  rw [riemannZeta₁_of_ne hs, inv_mul_cancel_left₀ (sub_ne_zero.mpr hs)]

lemma analyticAt_riemannZeta₁ (hp : 0 < s.re) : AnalyticAt ℂ riemannZeta₁ s := by
  refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) ?_
    ((isOpen_lt continuous_const continuous_re).mem_nhds hp)
  intro z hz
  have := (regularity hz).2
  unfold riemannZeta₁
  exact DifferentiableAt.differentiableWithinAt (by fun_prop)

lemma analyticAt_riemannZeta (hp : 0 < s.re) (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  apply (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hs)).mul
    (analyticAt_riemannZeta₁ hp)).congr
  exact (eventually_ne_nhds hs).mono fun _ h ↦ (riemannZeta_eq_inv_sub_mul h).symm

lemma differentiableAt_riemannZeta (hp : 0 < s.re) (hs : s ≠ 1) :
    DifferentiableAt ℂ riemannZeta s := (analyticAt_riemannZeta hp hs).differentiableAt

lemma riemannZeta_residue_one :
    Tendsto (fun z ↦ (z - 1) * riemannZeta z) (𝓝[≠] 1) (𝓝 1) := by
  have ht := continuousAt_iff_punctured_nhds.mp
    (analyticAt_riemannZeta₁ (s := 1) (by simp)).continuousAt
  rw [riemannZeta₁_one] at ht
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ h ↦ riemannZeta₁_of_ne h)

private lemma norm_remainder_le (h0 : 1/2 ≤ s.re) : ‖remainder s‖ ≤ 2 := by
  have hexp : (-3/2:ℝ) < -1 := by norm_num
  have hb : (∫ t in Ioi (1:ℝ), t ^ (-3/2:ℝ)) = 2 := by
    rw [integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
    norm_num
  rw [← hb]
  refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact (integrand_bound _ ht).trans (Real.rpow_le_rpow_of_exponent_le
    ht.le (by linarith))

/-- A bound on the strip follows by integrating t^(-3/2). -/
lemma norm_zeta_le_right (h0 : 1/2 ≤ s.re) (h1 : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 2 + 4 * |s.im| := by
  have hb : ‖s‖ ≤ 2 * |s.im| := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)]
    linarith
  have hd : |s.im| ≤ ‖s - 1‖ := by simpa using abs_im_le_norm (s - 1)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, div_le_iff₀ (show 0 < ‖s - 1‖ by linarith)]
    linarith
  · rw [norm_mul]
    linarith [mul_le_mul hb (norm_remainder_le h0) (norm_nonneg _) (by positivity)]

/-- The real fractional part in the integral gives conjugation symmetry
on the half-plane needed for both the nearest pair and the vertical estimates. -/
theorem riemannZeta₁_conj {s : ℂ} (_hs : 0 < s.re) :
    riemannZeta₁ (conj s) = conj (riemannZeta₁ s) := by
  have hr : remainder (conj s) = conj (remainder s) := by
    unfold remainder
    rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 ≤ t := zero_le_one.trans ht.le
    have hc : (t : ℂ) ^ (-conj s - 1) = conj ((t : ℂ) ^ (-s - 1)) := by
      simpa using conj_cpow (t : ℂ) (conj (-s - 1)) (by rw [arg_ofReal_of_nonneg ht']; positivity)
    simp only [integrand, hc, map_mul, map_sub, conj_ofReal, conj_natCast]
  rw [riemannZeta₁, riemannZeta₁, hr]
  simp

theorem riemannZeta_conj_of_ne {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hc : conj s ≠ 1 := fun e => hne (by simpa using congrArg (starRingEnd ℂ) e)
  rw [riemannZeta_eq_inv_sub_mul hc, riemannZeta_eq_inv_sub_mul hne, riemannZeta₁_conj hs]
  simp

/-- Nonvanishing on the real interval (0,1). -/
theorem riemannZeta_real_ne_zero {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    riemannZeta x ≠ 0 := by
  let I := ∫ t in Ioi (1 : ℝ), t ^ (-x - 1) * (t - ⌊t⌋₊)
  have hI : 0 ≤ I := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 ≤ t := zero_le_one.trans ht.le
    exact mul_nonneg (Real.rpow_nonneg ht' _) (sub_nonneg.mpr (Nat.floor_le ht'))
  have heq : (I : ℂ) = remainder x := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [integrand, ofReal_cpow (zero_le_one.trans ht.le)]
  have h1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx'.ne
  rw [riemannZeta_eq_inv_sub_mul h1, riemannZeta₁, ← heq]
  apply mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h1))
  have hpos : 0 < x * (1 + (1 - x) * I) :=
    mul_pos hx (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hx'.le) hI))
  exact_mod_cast hpos.ne'

section
open Finset

/-- Integrate the finite staircase by writing each jump as the indicator of a ray. -/
private lemma sum_at_integer_steps
    {f : ℝ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hi : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f b * ⌊b⌋₊ - f a * ⌊a⌋₊ -
        ∫ t in a..b, deriv f t * ⌊t⌋₊ := by
  let K := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊
  let jump := fun k : ℕ ↦ (Set.Ici (k : ℝ)).indicator (deriv f)
  have int_from {x : ℝ} (hx : a ≤ x) (hx' : x ≤ b) :
      (∫ t in Set.Icc x b, deriv f t) = f b - f x := by
    have hsub : Set.Icc x b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hx
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx']
    exact intervalIntegral.integral_deriv_eq_sub
      (fun t ht => hd t (hsub (Set.uIcc_of_le hx' ▸ ht)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx').mpr (hi.mono_set hsub))
  have step (k : ℕ) (hk : k ∈ K) :
      (∫ t in Set.Icc a b, jump k t) = f b - f k := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hk
    have hx := ((Nat.floor_lt ha).mp h₁).le
    have hset : Set.Icc a b ∩ Set.Ici (k : ℝ) = Set.Icc (k : ℝ) b := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hx.trans h.1, h.2⟩, h.1⟩⟩
    unfold jump
    rw [setIntegral_indicator measurableSet_Ici, hset, int_from hx
      ((Nat.le_floor_iff (ha.trans hab)).mp h₂)]
  have he : Set.EqOn (fun t ↦ deriv f t * ⌊t⌋₊)
      (fun t ↦ deriv f t * ⌊a⌋₊ + ∑ k ∈ K, jump k t) (Set.Icc a b) := by
    intro t ht
    have hset : K.filter (fun k : ℕ ↦ (k : ℝ) ≤ t) = Finset.Ioc ⌊a⌋₊ ⌊t⌋₊ := by
      ext k
      simp only [K, mem_filter, Finset.mem_Ioc, ← Nat.le_floor_iff (ha.trans ht.1)]
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦ ⟨⟨h.1,h.2.trans (Nat.floor_mono ht.2)⟩,h.2⟩⟩
    simp only [jump, Set.indicator, Set.mem_Ici, ← sum_filter, hset, sum_const,
      Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub (Nat.floor_mono ht.1)]
    ring
  have hj (k : ℕ) (_ : k ∈ K) : IntegrableOn (jump k) (Set.Icc a b) :=
    hi.indicator measurableSet_Ici
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc he, integral_add (hi.mul_const _) (integrable_finsetSum K hj),
    integral_mul_const, int_from le_rfl hab, integral_finsetSum K hj, sum_congr rfl step,
    sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold K
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hab)]
  ring

end

/-- On the half-plane of absolute convergence the integral formula agrees
with the series. The zeroth term is zero in Lean. -/
theorem zeta_eq_tsum_one_div_nat_cpow (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s := by
  have h : (-s).re < -1 := by simpa
  have hsum : (∑' n : ℕ, 1 / (n : ℂ) ^ s) =
      s * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) - integrand s t := by
    -- Apply the finite identity to t ↦ t^(-s) and let the upper endpoint grow.
    let F := fun t : ℝ ↦ (t : ℂ) ^ (-s)
    have hbd : Tendsto (fun n : ℕ ↦ F n * n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine Tendsto.congr' ?_ ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : 0 < (n : ℝ) := by exact_mod_cast hn
      simp only [F, Function.comp_apply, norm_mul, norm_natCast,
        norm_cpow_eq_rpow_re_of_pos hp, neg_re, show -(s.re - 1) = -s.re + 1 by ring,
        Real.rpow_add hp, Real.rpow_one]
    have hlim := intervalIntegral_tendsto_integral_Ioi 1
      ((integrableOn_Ioi_cpow_of_lt h zero_lt_one).sub (regularity (zero_lt_one.trans hs)).1)
      tendsto_natCast_atTop_atTop
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr
      (summable_one_div_nat_cpow.mpr hs).hasSum.tendsto_sum_nat) ?_
    have ht := hbd.add (hlim.const_mul s)
    rw [zero_add] at ht
    refine Tendsto.congr' ?_ ht
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hd (t : ℝ) (ht : t ∈ Icc 1 (n : ℝ)) : DifferentiableAt ℝ F t :=
      differentiableAt_id.ofReal_cpow_const (-s) (zero_lt_one.trans_le ht.1).ne'
    have hi : IntegrableOn (deriv F) (Icc 1 (n : ℝ)) :=
      (integrableOn_Ioi_deriv_ofReal_cpow (by norm_num : (0:ℝ) < 1/2)
        (h.trans (by norm_num))).mono_set fun _ ht ↦ lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 1) ht.1
    have hfinite := sum_at_integer_steps zero_le_one hn' hd hi
    simp only [Nat.floor_one, Nat.floor_natCast, Nat.cast_one, mul_one] at hfinite
    have hint : (∫ t in (1:ℝ)..n, deriv F t * ⌊t⌋₊) =
        -s * ∫ t in (1:ℝ)..n, F t - integrand s t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hn'] at ht
      have ht' : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
      change deriv (fun t : ℝ ↦ (t : ℂ) ^ (-s)) t * _ = _
      rw [deriv_ofReal_cpow_const (-s) ht', mul_assoc]
      congr 1
      have hf : F t = (t : ℂ) ^ (-s - 1) * t := by
        rw [cpow_sub _ _ (ofReal_ne_zero.mpr ht'), cpow_one, div_mul_cancel₀ _ (ofReal_ne_zero.mpr ht')]
      rw [hf, integrand, mul_sub, sub_sub_cancel]
    rw [hint] at hfinite
    have h0 : s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le,
      Finset.sum_insert (by simp), zero_add, ← Finset.sum_Ioc_add_eq_sum_Icc hn]
    simp only [Pi.sub_apply, F, ofReal_natCast, ofReal_one, cpow_neg, one_div, Nat.cast_one] at hfinite ⊢
    rw [Nat.cast_zero, zero_cpow h0, inv_zero, zero_add, hfinite]
    ring
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt h zero_lt_one)
    (regularity (zero_lt_one.trans hs)).1, integral_Ioi_cpow_of_lt h zero_lt_one,
    ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq] at hsum
  rw [hsum, riemannZeta, remainder]
  ring

theorem zeta_eq_tsum_one_div_nat_add_one_cpow (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs, (summable_one_div_nat_cpow.mpr hs).tsum_eq_zero_add]
  simp [zero_cpow (ne_zero_of_one_lt_re hs)]

end Takagi.RightZeta

end
