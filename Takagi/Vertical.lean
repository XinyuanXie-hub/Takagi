import Takagi.Bounds
import Takagi.RightZeta
import Takagi.Integrals

/-!
# Uniform bounds in a strip and shifting a vertical line

All external imports are from analysis or measure theory. The analytic input
is stated in terms of the integral of the fractional part from Takagi.RightZeta.
For the source of each part of the contour proof, see its header and NOTICE.
-/

set_option linter.all false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

open Takagi.RightZeta

/-- The integral defining the regularized zeta function does not vanish here. -/
def ZeroFreeRight : Prop := ∀ s : ℂ, 1 / 2 < s.re → riemannZeta₁ s ≠ 0

-- File LeanClassics.RHLindelof
section
/-
Copyright (c) 2026 Sky (GitHub: ChironTheCentaur)
Licensed under the Apache License, Version 2.0.
Modified for the Takagi project (Lean 4.36.0).
This file includes only the material needed from RHLindelof.lean.
-/


section

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.RHLindelof

/-! ### Zeros and bounds -/

lemma zeta_ne_zero (hf : ZeroFreeRight) {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  rw [riemannZeta_eq_inv_sub_mul h1]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h1)) (hf s hs)

lemma norm_one_div_cpow (n : ℕ) (s : ℂ) :
    ‖1 / ((n : ℂ) + 1) ^ s‖ = 1 / ((n : ℝ) + 1) ^ s.re := by
  rw [norm_div, norm_one, show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  push_cast; ring

lemma summable_one_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ σ) := by
  have h := (Real.summable_one_div_nat_rpow.mpr hσ)
  have := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using this

/-- `|ζ(s)| ≤ ∑ (n+1)^{−σ₀}` for `Re s ≥ σ₀ > 1`. -/
lemma norm_zeta_le_of_re {σ₀ : ℝ} (hσ₀ : 1 < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖riemannZeta s‖ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ₀ := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum := summable_one_div_rpow hσ₀
  have hle : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ 1 / ((n : ℝ) + 1) ^ σ₀ := fun n => by
    rw [norm_one_div_cpow]
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  refine (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans ?_
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hsum

/-- `|ζ(s) − 1| ≤ 2/3` for `Re s ≥ 2`. -/
lemma norm_zeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s - 1‖ ≤ 2 / 3 := by
  have hs1 : 1 < s.re := by linarith
  have hsum2 := summable_one_div_rpow (σ := 2) (by norm_num)
  have hle : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℝ) := fun n => by
    rw [norm_one_div_cpow]
    gcongr
    · exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hsC : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) :=
    Summable.of_norm (hsum2.of_nonneg_of_le (fun _ => norm_nonneg _) hle)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsC.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hle' : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ s‖ ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
    fun n => hle (n + 1)
  have hsum2' := (summable_nat_add_iff 1).mpr hsum2
  refine (norm_tsum_le_tsum_norm ((hsum2'.of_nonneg_of_le (fun _ => norm_nonneg _) hle'))).trans ?_
  refine (Summable.tsum_le_tsum hle' (hsum2'.of_nonneg_of_le (fun _ => norm_nonneg _) hle') hsum2').trans ?_
  -- The comparison telescopes from 1/(2 - 1/2) = 2/3.
  let b (n : ℕ) := 1 / ((n:ℝ) + 3/2)
  have step (n : ℕ) :
      1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (2:ℝ) ≤ b n - b (n+1) := by
    dsimp [b]
    rw [Real.rpow_two]
    push_cast
    field_simp
    nlinarith
  apply le_of_tendsto hsum2'.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun N => ?_
  refine (Finset.sum_le_sum (fun i _ => step i)).trans ?_
  rw [Finset.sum_range_sub' b]
  exact (sub_le_self _ (by unfold b; positivity)).trans (by norm_num [b])

lemma norm_zeta_ge {s : ℂ} (hs : 2 ≤ s.re) : 1 / 3 ≤ ‖riemannZeta s‖ := by
  have h := norm_zeta_sub_one_le hs
  have := norm_sub_norm_le (1 : ℂ) (1 - riemannZeta s)
  rw [norm_one, sub_sub_cancel] at this
  have h' : ‖1 - riemannZeta s‖ = ‖riemannZeta s - 1‖ := norm_sub_rev _ _
  linarith

/-! ### Bounds on concentric disks -/

/-- Map the half-plane bound into a disk bound by F = J / (2M − J).
The divided difference F(w)/w is holomorphic at zero. Apply maximum modulus
on circles of radius ρ < R, then let ρ increase to R. -/
lemma bc_bound {J : ℂ → ℂ} {R M r : ℝ} (hM : 0 < M) (hJ : DifferentiableOn ℂ J (Metric.ball 0 R))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) R, (J z).re ≤ M) (h0 : J 0 = 0) (hr0 : 0 ≤ r) (hr : r < R)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖J z‖ ≤ 2 * M * r / (R - r) := by
  have hR := hr0.trans_lt hr
  let D (w : ℂ) := ((2*M : ℝ) : ℂ) - J w
  let F (w : ℂ) := J w / D w
  have hD (w : ℂ) (hw : w ∈ Metric.ball 0 R) : D w ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    unfold D at h
    rw [sub_re, ofReal_re, zero_re] at h
    linarith [hre w hw]
  have hF (w : ℂ) (hw : w ∈ Metric.ball 0 R) : ‖F w‖ ≤ 1 := by
    unfold F
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hD w hw)), one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [D, Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr (hre w hw))]
  have he (w : ℂ) : ‖dslope F 0 w‖ * ‖w‖ = ‖F w‖ := by
    have h : F 0 = 0 := by simp [F, h0]
    simpa only [sub_zero, h, norm_smul, mul_comm] using congrArg norm (sub_smul_dslope F 0 w)
  have hd : DifferentiableOn ℂ (dslope F 0) (Metric.ball 0 R) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ hR)).mpr
      (hJ.div (hJ.const_sub _) hD)
  have hb : ‖dslope F 0 z‖ * R ≤ 1 := by
    have ht : Tendsto id (𝓝[<] R) (𝓝 R) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine le_of_tendsto (ht.const_mul _) ?_
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds]
      with ρ (hρ : ρ < R) (hrρ : r < ρ)
    have hp := hr0.trans_lt hrρ
    rw [id, ← le_div_iff₀ hp]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (hd.diffContOnCl_ball (Metric.closedBall_subset_ball hρ)) ?_
      (subset_closure (mem_ball_zero_iff.mpr (hz.trans_lt hrρ)))
    intro w hw
    rw [frontier_ball _ hp.ne', mem_sphere_zero_iff_norm] at hw
    rw [le_div_iff₀ hp, ← hw, he]
    exact hF w (mem_ball_zero_iff.mpr (hw.trans_lt hρ))
  have hc : ‖F z‖ * R ≤ r := by
    rw [← he, mul_right_comm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hz
  unfold F at hc
  rw [norm_div, div_mul_eq_mul_div, div_le_iff₀
    (norm_pos_iff.mpr (hD z (mem_ball_zero_iff.mpr (hz.trans_lt hr))))] at hc
  have ht := norm_sub_le ((2*M : ℝ) : ℂ) (J z)
  rw [Complex.norm_of_nonneg (by positivity)] at ht
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  linarith only [hc.trans (mul_le_mul_of_nonneg_left ht hr0)]

/-- Divide by one fixed power on a closed annulus. The inner circle contributes a
constant. The coefficient of the outer bound can be made as small as desired. -/
lemma annulus_bound {J : ℂ → ℂ} {R d r D a b : ℝ} (k : ℕ)
    (hd : 0 < d) (hdr : d ≤ r) (hrD : r < D) (hDR : D < R)
    (hJ : DifferentiableOn ℂ J (Metric.ball 0 R))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hinner : ∀ w : ℂ, ‖w‖ ≤ d → ‖J w‖ ≤ a)
    (houter : ∀ w : ℂ, ‖w‖ ≤ D → ‖J w‖ ≤ b)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖J z‖ ≤ a * (r / d) ^ k + b * (r / D) ^ k := by
  have hr := hd.trans_le hdr
  have hD := hr.trans hrD
  rcases le_or_gt ‖z‖ d with h | h
  · exact (hinner z h).trans ((le_mul_of_one_le_right ha
      (one_le_pow₀ ((one_le_div hd).mpr hdr))).trans (le_add_of_nonneg_right (by positivity)))
  let S := (fun w : ℂ => ‖w‖) ⁻¹' Icc d D
  have hS : IsClosed S := isClosed_Icc.preimage continuous_norm
  have hsub : S ⊆ Metric.closedBall 0 D := fun w hw => mem_closedBall_zero_iff.mpr hw.2
  have hzS : z ∈ S := ⟨h.le, hz.trans hrD.le⟩
  have hdiff : DifferentiableOn ℂ (J / id ^ k) (closure S) := by
    rw [hS.closure_eq]
    refine (hJ.mono (hsub.trans (Metric.closedBall_subset_ball hDR))).div
      (differentiableOn_id.pow k) fun w hw => ?_
    exact pow_ne_zero k (norm_pos_iff.mp (hd.trans_le hw.1))
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_closedBall.subset hsub) ⟨z, hzS⟩ hdiff.diffContOnCl
  have hwS : d ≤ ‖w‖ ∧ ‖w‖ ≤ D := hS.frontier_subset hw
  have edge : ‖w‖ ≤ d ∨ D ≤ ‖w‖ := by
    by_contra! h'
    apply hw.2
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (continuous_norm.continuousAt (Ioo_mem_nhds h'.1 h'.2)) (Set.preimage_mono Ioo_subset_Icc_self))
  have hm : ‖J z‖ / ‖z‖ ^ k ≤ ‖J w‖ / ‖w‖ ^ k := by
    simpa [Function.comp_def, norm_div, norm_pow] using hmax (subset_closure hzS)
  have hzw : ‖J z‖ ≤ ‖J w‖ * (r / ‖w‖) ^ k := by
    have hw0 := hd.trans_le hwS.1
    refine ((div_le_iff₀ (pow_pos (hd.trans h) k)).mp hm).trans ?_
    rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div]
    gcongr
  refine hzw.trans ?_
  rcases edge with e | e
  · rw [le_antisymm e hwS.1]
    exact (mul_le_mul_of_nonneg_right (hinner w e) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [le_antisymm hwS.2 e]
    exact (mul_le_mul_of_nonneg_right (houter w hwS.2) (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))

/-! ### The bound on the line Re s = 1/2 + 2δ -/

/-- Z(σ) = ∑ (n+1)^{−σ} = ζ(σ). -/
def Z (σ : ℝ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ

lemma Z_nonneg (σ : ℝ) : 0 ≤ Z σ := tsum_nonneg fun n => by positivity

end LeanClassics.RHLindelof
end
end
end

-- File LeanClassics.MertensRH
section
/-
Copyright (c) 2026 Sky (GitHub: ChironTheCentaur)
Licensed under the Apache License, Version 2.0.
Modified for the Takagi project (Lean 4.36.0).
This file includes only the material needed from Lindelof.lean, RHLindelof.lean and MertensRH.lean.
-/
section

open Complex Real Set Filter Topology
open LeanClassics.RHLindelof

noncomputable section


namespace LeanClassics.Lindelof

abbrev F : ℂ → ℂ := riemannZeta₁

lemma F_eq {s : ℂ} (hs : s ≠ 1) : F s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]


end LeanClassics.Lindelof

namespace LeanClassics.RHLindelof

/-- |ζ(s)| ≤ K |Im s| for Re s ≥ 1/2 and |Im s| ≥ 4. -/
lemma norm_zeta_le_lin : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ K * |s.im| := by
  refine ⟨5, by norm_num, fun s h0 ht => ?_⟩
  rcases le_or_gt s.re 2 with h2 | h2
  · have := norm_zeta_le_right h0 h2 (by linarith)
    linarith
  · have h := norm_zeta_sub_one_le h2.le
    have h3 := norm_le_norm_sub_add (riemannZeta s) 1
    rw [norm_one] at h3
    nlinarith


end LeanClassics.RHLindelof

namespace LeanClassics.MertensRH

/-! ### 1. A uniform bound for 1/ζ on 1/2 + 2δ ≤ Re s ≤ 2 -/

/-- The inner disk gives a bound independent of t, and the outer disk costs a
multiple of log t. The same integer k works at all heights and all points of
the smaller strip. -/
lemma inv_bound_at (k : ℕ) (hfree : ZeroFreeRight) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| → ‖riemannZeta s‖ ≤ K * |s.im|)
    {t : ℝ} (ht : 6 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2 - 2 * δ) :
    ‖riemannZeta (((2 - r : ℝ) : ℂ) + t * I)‖⁻¹ ≤
      3 * Real.exp (4 * Real.log (3 * (Z (5 / 4) + 1)) * ((3 / 2 - 2 * δ) / (1 / 2)) ^ k +
        (6 * Real.log (6 * K * t) / δ) * ((3 / 2 - 2 * δ) / (3 / 2 - δ)) ^ k) := by
  set c : ℂ := 2 + t * I with hc
  set B : ℂ → ℂ := fun z => riemannZeta (c + z) with hB
  set R : ℝ := 3 / 2 - δ / 4 with hR
  have hre : ∀ z : ℂ, (c + z).re = 2 + z.re := fun z => by simp [hc]
  have him : ∀ z : ℂ, (c + z).im = t + z.im := fun z => by simp [hc]
  have hzre : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have hzim : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
  have hne1 : ∀ z : ℂ, ‖z‖ ≤ 3 / 2 → c + z ≠ 1 := by
    intro z hz h
    have h' := congrArg Complex.im h
    rw [him] at h'
    simp only [Complex.one_im] at h'
    have := (abs_le.mp ((hzim z).trans hz)).1
    linarith
  have hBan : AnalyticOnNhd ℂ B (Metric.closedBall 0 R) := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    exact (analyticAt_riemannZeta (s := c + z) (by rw [hre]; linarith [hzre z])
      (hne1 z (by linarith))).comp (analyticAt_const.add analyticAt_id)
  have hBne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, B z ≠ 0 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    refine zeta_ne_zero hfree ?_ (hne1 z (by linarith))
    rw [hre]; linarith [hzre z]
  obtain ⟨J, hJan, hJ0, -, hJre⟩ := LogOfAnalyticFunction (r := 1) one_pos (by linarith) hBan hBne
  have hJd : DifferentiableOn ℂ J (Metric.ball 0 R) := hJan.differentiableOn
  have hB0re : (2 : ℝ) ≤ (c + 0).re := by rw [hre]; simp
  have hB0lo : 1 / 3 ≤ ‖B 0‖ := norm_zeta_ge hB0re
  have hB0hi : ‖B 0‖ ≤ 2 := by
    have h1 := norm_zeta_sub_one_le hB0re
    have h2 := norm_le_norm_sub_add (B 0) 1
    rw [norm_one] at h2
    have : ‖B 0 - 1‖ ≤ 2 / 3 := h1
    linarith
  have hReJ : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ U : ℝ, 0 < U → ‖B z‖ ≤ U →
      (J z).re ≤ Real.log (3 * U) := by
    intro z hz U hU hBz
    rw [← hJre z hz]
    have hBz0 : 0 < ‖B z‖ := norm_pos_iff.mpr (hBne z (Metric.ball_subset_closedBall hz))
    have hB00 : 0 < ‖B 0‖ := by linarith
    rw [← Real.log_div hBz0.ne' hB00.ne']
    apply Real.log_le_log (div_pos hBz0 hB00)
    rw [div_le_iff₀ hB00]
    nlinarith [mul_le_mul_of_nonneg_left hB0lo (by linarith : (0 : ℝ) ≤ 3 * U)]
  -- inner circle
  set M₁ : ℝ := Real.log (3 * (Z (5 / 4) + 1)) with hM₁
  have hM₁pos : 0 < M₁ := Real.log_pos (by linarith [Z_nonneg (5 / 4)])
  have hmaps₁ : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 4), (J w).re ≤ M₁ := by
    intro w hw
    have hw' : ‖w‖ < 3 / 4 := mem_ball_zero_iff.mp hw
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) (Z (5 / 4) + 1)
      (by linarith [Z_nonneg (5 / 4)]) ?_
    exact (norm_zeta_le_of_re (σ₀ := 5 / 4) (s := c + w) (by norm_num)
      (by rw [hre]; linarith [hzre w])).trans (le_add_of_nonneg_right zero_le_one)
  have hinner : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖J z‖ ≤ 4 * M₁ := by
    intro z hz
    have := bc_bound (J := J) (R := 3 / 4) (r := 1 / 2) hM₁pos
      (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₁ hJ0 (by norm_num) (by norm_num) hz
    have e : 2 * M₁ * (1 / 2) / (3 / 4 - 1 / 2) = 4 * M₁ := by ring
    linarith
  -- outer circle
  set M₃ : ℝ := Real.log (6 * K * t) with hM₃
  have hM₃pos : 0 < M₃ := Real.log_pos (by nlinarith)
  have hmaps₃ : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2 - δ / 2), (J w).re ≤ M₃ := by
    intro w hw
    have hw' : ‖w‖ < 3 / 2 - δ / 2 := mem_ball_zero_iff.mp hw
    have h6 : 6 * K * t = 3 * (2 * K * t) := by ring
    rw [hM₃, h6]
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) _ (by positivity) ?_
    have hi := abs_le.mp ((hzim w).trans hw'.le)
    have hsim : 4 ≤ |(c + w).im| := by rw [him, abs_of_pos (by linarith)]; linarith
    refine (hKb (c + w) (by rw [hre]; linarith [hzre w]) hsim).trans ?_
    rw [him, abs_of_pos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show w.im ≤ t by linarith) (by linarith : (0 : ℝ) ≤ K)]
  have houter : ∀ z : ℂ, ‖z‖ ≤ 3 / 2 - δ → ‖J z‖ ≤ 6 * M₃ / δ := by
    intro z hz
    have := bc_bound (J := J) hM₃pos (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₃
      hJ0 (by linarith) (by linarith) hz
    refine this.trans ?_
    rw [div_le_div_iff₀ (by linarith) hδ0]
    nlinarith [mul_pos hM₃pos (mul_pos hδ0 hδ0)]
  -- the point z = −r
  set z₂ : ℂ := -((r : ℝ) : ℂ) with hz₂
  have hr2 : ‖z₂‖ = r := by
    rw [hz₂, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hJz := annulus_bound (J := J) (R := R) (d := 1 / 2) (r := 3 / 2 - 2 * δ)
    (D := 3 / 2 - δ) (a := 4 * M₁) (b := 6 * M₃ / δ) k (by norm_num)
    (by linarith) (by linarith) (by linarith) hJd (by positivity) (by positivity)
    hinner houter (show ‖z₂‖ ≤ 3 / 2 - 2 * δ by rwa [hr2])
  have hcz : c + z₂ = ((2 - r : ℝ) : ℂ) + t * I := by
    rw [hc, hz₂]; push_cast; ring
  have hz2b : z₂ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by rw [hr2]; linarith)
  have hBz2 : 0 < ‖B z₂‖ := norm_pos_iff.mpr (hBne z₂ (Metric.ball_subset_closedBall hz2b))
  have hlog' : -‖J z₂‖ - Real.log 3 ≤ Real.log ‖B z₂‖ := by
    have h1 := hJre z₂ hz2b
    have h2 : -‖J z₂‖ ≤ (J z₂).re := by
      linarith [Complex.abs_re_le_norm (J z₂), neg_abs_le (J z₂).re]
    have h3 : Real.log (1 / 3) ≤ Real.log ‖B 0‖ := Real.log_le_log (by norm_num) hB0lo
    have h4 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    linarith
  have hfin' : ‖B z₂‖⁻¹ ≤ 3 * Real.exp ‖J z₂‖ := by
    calc ‖B z₂‖⁻¹ = Real.exp (-Real.log ‖B z₂‖) := by rw [Real.exp_neg, Real.exp_log hBz2]
      _ ≤ Real.exp (‖J z₂‖ + Real.log 3) := Real.exp_le_exp.mpr (by linarith)
      _ = 3 * Real.exp ‖J z₂‖ := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  have hBz2' : B z₂ = riemannZeta (((2 - r : ℝ) : ℂ) + t * I) := by
    simp only [hB, hcz]
  rw [← hBz2']
  exact hfin'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hJz) (by norm_num))

/-- Given the zero-free half-plane, for 0 < δ ≤ 1/4 and ε > 0 there are C, T with |ζ(σ + it)|⁻¹ ≤ C|t|^ε whenever
|t| ≥ T and 1/2 + 2δ ≤ σ ≤ 2. -/
lemma inv_zeta_strip (hfree : ZeroFreeRight) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {ε : ℝ} (hε : 0 < ε) : ∃ C T : ℝ, 0 ≤ C ∧ 6 ≤ T ∧ ∀ σ t : ℝ, T ≤ |t| →
      1 / 2 + 2 * δ ≤ σ → σ ≤ 2 → ‖riemannZeta (σ + t * I)‖⁻¹ ≤ C * |t| ^ ε := by
  obtain ⟨K, hK, hKb⟩ := norm_zeta_le_lin
  let q : ℝ := (3 / 2 - 2 * δ) / (3 / 2 - δ)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε * δ / 12 by positivity) hq
  let A := 4 * Real.log (3 * (Z (5 / 4) + 1)) * ((3 / 2 - 2 * δ) / (1 / 2)) ^ k
  have hpos : ∀ σ t : ℝ, 6 * K ≤ t → 1 / 2 + 2 * δ ≤ σ → σ ≤ 2 →
      ‖riemannZeta (σ + t * I)‖⁻¹ ≤ 3 * Real.exp A * t ^ ε := by
    intro σ t ht hσ0 hσ1
    have ht6 : 6 ≤ t := by linarith
    have hmain := inv_bound_at k hfree hδ0 hδ hK hKb ht6 (r := 2 - σ) (by linarith) (by linarith)
    rw [show ((2 - (2 - σ) : ℝ)) = σ by ring] at hmain
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hL : Real.log (6 * K * t) ≤ 2 * Real.log t := by
      rw [show 2 * Real.log t = Real.log (t * t) by
        rw [Real.log_mul (by linarith) (by linarith)]; ring]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hstep : (6 * Real.log (6 * K * t) / δ) * q ^ k ≤ Real.log t * ε := by
      calc (6 * Real.log (6 * K * t) / δ) * q ^ k
          ≤ (6 * (2 * Real.log t) / δ) * q ^ k := by gcongr
        _ ≤ (6 * (2 * Real.log t) / δ) * (ε * δ / 12) :=
          mul_le_mul_of_nonneg_left hk.le (by positivity)
        _ = Real.log t * ε := by field_simp; ring
    refine hmain.trans ?_
    rw [Real.rpow_def_of_pos (by linarith), mul_assoc (3 : ℝ) (Real.exp A), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add_right hstep A)) (by norm_num)
  refine ⟨3 * Real.exp A, 6 * K, by positivity, by linarith, fun σ t ht hσ0 hσ1 => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢; exact hpos σ t ht hσ0 hσ1
  · rw [abs_of_neg h0] at ht ⊢
    have hconj : (starRingEnd ℂ) ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) = (σ : ℂ) + t * I := by
      apply Complex.ext <;> simp
    have hp : 0 < ((σ : ℂ) + ((-t : ℝ) : ℂ) * I).re := by simp; linarith
    have hn : (σ : ℂ) + ((-t : ℝ) : ℂ) * I ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, Complex.one_im] at this
      linarith
    rw [← hconj, riemannZeta_conj_of_ne hp hn, Complex.norm_conj]
    exact hpos σ (-t) ht hσ0 hσ1

/-! ### 2. Moving a vertical line integral -/

lemma vertical_shift {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    (ha : MeasureTheory.Integrable (fun t : ℝ => f (a + t * I)))
    (hb : MeasureTheory.Integrable (fun t : ℝ => f (b + t * I)))
    (hdecay : ∀ η > 0, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ |T| → ∀ σ ∈ Icc a b, ‖f (σ + T * I)‖ ≤ η) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  have hrect : ∀ T : ℝ,
      I * ((∫ t in (-T)..T, f (b + t * I)) - ∫ t in (-T)..T, f (a + t * I)) =
        HIntegral f a b T - HIntegral f a b (-T) := by
    intro T
    have h0 := HolomorphicOn.vanishesOnRectangle (f := f) (z := (a : ℂ) - T * I)
      (w := (b : ℂ) + T * I) (U := {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
      (fun s hs => (hf s hs.1 hs.2).differentiableWithinAt) (by
        intro s hs
        have h1 : s.re ∈ Set.uIcc ((a : ℂ) - T * I).re ((b : ℂ) + T * I).re := hs.1
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
          add_zero, Set.uIcc_of_le hab] at h1
        exact ⟨h1.1, h1.2⟩)
    have hz1 : ((a : ℂ) - T * I).re = a := by simp
    have hz2 : ((a : ℂ) - T * I).im = -T := by simp
    have hw1 : ((b : ℂ) + T * I).re = b := by simp
    have hw2 : ((b : ℂ) + T * I).im = T := by simp
    unfold RectangleIntegral at h0
    rw [hz1, hz2, hw1, hw2] at h0
    simp only [VIntegral, smul_eq_mul] at h0
    linear_combination h0
  have hlim : Tendsto (fun T : ℝ => I * ((∫ t in (-T)..T, f (b + t * I)) -
      ∫ t in (-T)..T, f (a + t * I))) atTop
      (𝓝 (I * ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I)))) :=
    ((MeasureTheory.intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id).sub
      (MeasureTheory.intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot
        tendsto_id)).const_mul I
  have hsmall : ∀ η > 0, ‖I * ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I))‖ ≤
      2 * (η * (b - a)) := by
    intro η hη
    obtain ⟨T₀, hT₀⟩ := hdecay η hη
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [eventually_ge_atTop (max T₀ 0)] with T hT
    rw [hrect T]
    have hH : ∀ T' : ℝ, T₀ ≤ |T'| → ‖HIntegral f a b T'‖ ≤ η * (b - a) := by
      intro T' hT'
      unfold HIntegral
      have hpt : ∀ x ∈ Set.uIoc a b, ‖f (x + T' * I)‖ ≤ η := by
        intro x hx
        rw [Set.uIoc_of_le hab] at hx
        exact hT₀ T' hT' x ⟨hx.1.le, hx.2⟩
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
      rw [abs_of_nonneg (by linarith)]
    have hTabs : T₀ ≤ |T| := le_trans (le_max_left _ _) (hT.trans (le_abs_self T))
    have hTabs' : T₀ ≤ |-T| := by rwa [abs_neg]
    calc ‖HIntegral f a b T - HIntegral f a b (-T)‖
        ≤ ‖HIntegral f a b T‖ + ‖HIntegral f a b (-T)‖ := norm_sub_le _ _
      _ ≤ η * (b - a) + η * (b - a) := add_le_add (hH T hTabs) (hH (-T) hTabs')
      _ = 2 * (η * (b - a)) := by ring
  set x := ‖I * ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I))‖ with hx
  have hx0 : x = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    have := hsmall (x / (4 * (b - a + 1))) (by positivity)
    have e : 2 * (x / (4 * (b - a + 1)) * (b - a)) ≤ x / 2 := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  rw [hx, norm_mul, Complex.norm_I, one_mul, norm_eq_zero, sub_eq_zero] at hx0
  exact hx0.symm

/-! ### 3. The integrand -/

/-- (s − 1)/ζ₁(s): equal to 1/ζ(s) for s ≠ 1, and holomorphic wherever ζ₁ ≠ 0. -/
def G (s : ℂ) : ℂ := (s - 1) / riemannZeta₁ s

lemma G_eq {s : ℂ} (hs : s ≠ 1) : G s = (riemannZeta s)⁻¹ := by
  have h := Lindelof.F_eq hs
  unfold G
  rw [show riemannZeta₁ s = Lindelof.F s from rfl, h, ← div_div,
    div_self (sub_ne_zero.mpr hs), one_div]

lemma G_differentiableAt (hfree : ZeroFreeRight) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ G s :=
  (differentiableAt_id.sub_const 1).div (analyticAt_riemannZeta₁ (s := s) (by linarith)).differentiableAt
    (hfree s hs)

/-- Given the zero-free half-plane, |G(σ + it)| ≤ C(1 + |t|)^η uniformly on 1/2 + 2δ ≤ σ ≤ 2. -/
lemma G_bound (hfree : ZeroFreeRight) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, 1 / 2 + 2 * δ ≤ σ → σ ≤ 2 →
      ‖G (σ + t * I)‖ ≤ C * (1 + |t|) ^ η := by
  obtain ⟨C₁, T, hC₁, hT6, hb⟩ := inv_zeta_strip hfree hδ0 hδ hη
  set S : Set ℂ := (Icc (1 / 2 + 2 * δ) 2) ×ℂ (Icc (-T) T) with hS
  have hSc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn G S := fun s hs =>
    (G_differentiableAt hfree (by have := hs.1.1; linarith)).continuousAt.continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := hSc.exists_bound_of_continuousOn hcont
  refine ⟨max C₁ M₂, le_trans hC₁ (le_max_left _ _), fun σ t hσ0 hσ1 => ?_⟩
  have hu : 1 ≤ (1 + |t|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg t]) hη.le
  have hC0 : 0 ≤ max C₁ M₂ := le_trans hC₁ (le_max_left _ _)
  rcases le_or_gt |t| T with htT | htT
  · have hmem : (σ : ℂ) + t * I ∈ S := by
      refine ⟨?_, ?_⟩ <;> rw [Set.mem_preimage]
      · have : ((σ : ℂ) + t * I).re = σ := by simp
        rw [this]; exact ⟨hσ0, hσ1⟩
      · have : ((σ : ℂ) + t * I).im = t := by simp
        rw [this]; exact abs_le.mp htT
    calc ‖G (σ + t * I)‖ ≤ M₂ := hM₂ _ hmem
      _ ≤ max C₁ M₂ := le_max_right _ _
      _ ≤ max C₁ M₂ * (1 + |t|) ^ η := le_mul_of_one_le_right hC0 hu
  · have hne : (σ : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; rw [this] at htT; simp at htT
      linarith
    rw [G_eq hne, norm_inv]
    refine (hb σ t htT.le hσ0 hσ1).trans ?_
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (abs_nonneg t) (by linarith) hη.le)
      (by positivity) hC0

/-- The rational kernel for the explicit cutoff 1 − x⁻ᴬ on x ≥ 1. -/
def K (A : ℝ) (s : ℂ) : ℂ := (A:ℂ) / (s * (s + A))

lemma interp_alg {C₀ C₂ ε r l : ℝ} (hC₀ : 0 < C₀) (hC₂ : 0 < C₂) (hε : 0 < ε) (hr : 0 < r) :
    (C₀ * r⁻¹) ^ (1 - l) * (C₂ * (ε * r ^ 2)⁻¹) ^ l =
      C₀ ^ (1 - l) * C₂ ^ l * ε ^ (-l) * r ^ (-(1 + l)) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos hC₀, Real.rpow_def_of_pos hC₂, Real.rpow_def_of_pos hε,
    Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_mul hC₀.ne' (by positivity), Real.log_inv, Real.log_mul hC₂.ne' (by positivity),
    Real.log_inv, Real.log_mul hε.ne' (by positivity), Real.log_pow]
  push_cast
  ring

lemma min_le_geom {m x y l : ℝ} (hm : 0 ≤ m) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx : m ≤ x)
    (hy : m ≤ y) : m ≤ x ^ (1 - l) * y ^ l := by
  calc m = m ^ (1 - l) * m ^ l := by
        rcases eq_or_lt_of_le hm with h | h
        · rcases eq_or_lt_of_le hl0 with h' | h'
          · rw [← h', sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
          · rw [← h, Real.zero_rpow h'.ne', mul_zero]
        · rw [← Real.rpow_add h]; simp
    _ ≤ x ^ (1 - l) * y ^ l :=
        mul_le_mul (Real.rpow_le_rpow hm hx (by linarith)) (Real.rpow_le_rpow hm hy hl0)
          (by positivity) (by
            have : 0 ≤ x := hm.trans hx
            positivity)

end LeanClassics.MertensRH
end
end
end
