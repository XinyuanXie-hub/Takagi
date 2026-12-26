import Takagi.Bounds
import Takagi.RightZeta
import Takagi.Integrals
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# From a zero-free half-plane to the bound for the triangular system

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

/-! ### Borel–Carathéodory and Hadamard's three circles -/

lemma bc_bound {J : ℂ → ℂ} {R M r : ℝ} (hM : 0 < M) (hJ : DifferentiableOn ℂ J (Metric.ball 0 R))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) R, (J z).re ≤ M) (h0 : J 0 = 0) (hr0 : 0 ≤ r) (hr : r < R)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖J z‖ ≤ 2 * M * r / (R - r) := by
  have hR : 0 < R := by linarith
  have hzb : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  refine (Complex.borelCaratheodory_zero hM hJ (fun w hw => hre w hw) hR hzb h0).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hM.le hR.le) (sub_nonneg.mpr hz)]

/-- Hadamard's three circles theorem, from Mathlib's three lines theorem via z = e^w. -/
lemma three_circles {J : ℂ → ℂ} {R r₁ r₂ r₃ a b : ℝ} (h1 : 0 < r₁) (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (h13 : r₁ < r₃) (h3R : r₃ < R) (hJ : DifferentiableOn ℂ J (Metric.ball 0 R))
    (ha : ∀ z : ℂ, ‖z‖ = r₁ → ‖J z‖ ≤ a) (hb : ∀ z : ℂ, ‖z‖ = r₃ → ‖J z‖ ≤ b)
    {z : ℂ} (hz : ‖z‖ = r₂) :
    ‖J z‖ ≤ a ^ (1 - (Real.log r₂ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) *
      b ^ ((Real.log r₂ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  set g : ℂ → ℂ := fun w => J (Complex.exp w) with hg
  have hlu : Real.log r₁ < Real.log r₃ := Real.log_lt_log h1 h13
  have hexp : ∀ w : ℂ, ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp
  have hdiff : ∀ w : ℂ, w.re ≤ Real.log r₃ → DifferentiableAt ℂ g w := by
    intro w hw
    have hmem : Complex.exp w ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hexp]
      calc Real.exp w.re ≤ Real.exp (Real.log r₃) := Real.exp_le_exp.mpr hw
        _ = r₃ := Real.exp_log (by linarith)
        _ < R := h3R
    exact (hJ.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).comp w
      Complex.differentiableAt_exp
  have hcl : closure (Complex.HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₃)) ⊆
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃) :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hd : DiffContOnCl ℂ g
      (Complex.HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₃)) :=
    ⟨fun w hw => (hdiff w (le_of_lt hw.2)).differentiableWithinAt,
     fun w hw => (hdiff w (hcl hw).2).continuousAt.continuousWithinAt⟩
  obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : ℂ) r₃).exists_bound_of_continuousOn
    (hJ.continuousOn.mono (Metric.closedBall_subset_ball h3R))
  have hB : BddAbove ((norm ∘ g) ''
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃)) := by
    refine ⟨Mb, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hwm : Complex.exp w ∈ Metric.closedBall (0 : ℂ) r₃ := by
      rw [mem_closedBall_zero_iff, hexp]
      calc Real.exp w.re ≤ Real.exp (Real.log r₃) := Real.exp_le_exp.mpr hw.2
        _ = r₃ := Real.exp_log (by linarith)
    exact hMb _ hwm
  have hlz : Complex.log z ∈
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃) := by
    show (Complex.log z).re ∈ Set.Icc _ _
    rw [Complex.log_re, hz]
    exact ⟨Real.log_le_log h1 h12, Real.log_le_log (by linarith) h23⟩
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := g) (a := a) (b := b) hlu hlz hd hB
    (fun w hw => by
      have hw' : w.re = Real.log r₁ := hw
      apply ha
      rw [hexp, hw', Real.exp_log h1])
    (fun w hw => by
      have hw' : w.re = Real.log r₃ := hw
      apply hb
      rw [hexp, hw', Real.exp_log (by linarith)])
  simp only [g, Complex.exp_log hz0, Complex.log_re, hz] at key
  exact key

/-! ### The bound on the line Re s = 1/2 + 2δ -/

/-- Z(σ) = ∑ (n+1)^{−σ} = ζ(σ). -/
def Z (σ : ℝ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ

lemma Z_nonneg (σ : ℝ) : 0 ≤ Z σ := tsum_nonneg fun n => by positivity

/-- The three-circles exponent for the radii 1/2 < 3/2 − 2δ < 3/2 − δ. -/
def theta (δ : ℝ) : ℝ :=
  (Real.log (3 / 2 - 2 * δ) - Real.log (1 / 2)) / (Real.log (3 / 2 - δ) - Real.log (1 / 2))

lemma theta_nonneg {δ : ℝ} (hδ : δ ≤ 1 / 4) : 0 ≤ theta δ := by
  unfold theta
  apply div_nonneg
  · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (show (1 : ℝ) / 2 ≤ 3 / 2 - 2 * δ by linarith)]
  · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (show (1 : ℝ) / 2 ≤ 3 / 2 - δ by linarith)]

lemma theta_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) : theta δ < 1 := by
  unfold theta
  have h1 : Real.log (1 / 2) < Real.log (3 / 2 - δ) := Real.log_lt_log (by norm_num) (by linarith)
  have h2 : Real.log (3 / 2 - 2 * δ) < Real.log (3 / 2 - δ) :=
    Real.log_lt_log (by linarith) (by linarith)
  rw [div_lt_one (by linarith)]; linarith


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
Here μ denotes the first differences of the real sequence X from Takagi.Transfer.
This file includes only the material needed from Lindelof.lean, RHLindelof.lean and MertensRH.lean.
-/
/-
Given the zero-free half-plane, the Mertens function satisfies M(x) = O(x^{1/2+ε}) for every ε > 0
(Littlewood 1912).

Proof.
1. Given the zero-free half-plane, |1/ζ(σ + it)| ≤ C|t|^ε uniformly for 1/2 + 2δ ≤ σ ≤ 2 and large |t|: the
   Borel–Carathéodory and three-circles bound of `RHLindelof`, applied at every radius r ≤ 3/2 − 2δ
   (the three-circles exponent is monotone in r).
2. With PNT+'s smoothing `Smooth1 ν ε` (≈ the indicator of (0, 1], transition width ≍ ε),
   ∑ μ(n) Smooth1(n/X) = (1/2πi) ∫_{(2)} M̃(s) X^s/ζ(s) ds (Fourier inversion in log coordinates, as in PNT+'s
   `SmoothedChebyshevDirichlet` does for Λ).
3. The integrand (s − 1)/ζ₁(s)·M̃(s)·X^s is holomorphic on Re s > 1/2 and decays on
   horizontal segments, so the line moves to σ₀ = 1/2 + 2δ. There |M̃(s)| ≤ min(C₀/|s|, C/(ε|s|²))
   and |1/ζ| ≪ (1+|t|)^η give |∑ μ(n)Smooth1(n/X)| ≪ X^{σ₀} ε^{−2η}.
4. Smooth1(n/X) differs from 1_{n ≤ X} only for n within O(εX) of X; with ε = X^{−1/2},
   |M(X)| ≪ X^{1/2 + 2δ + η} + X^{1/2}.
-/



section

open Complex Real Set Filter Topology
open LeanClassics.RHLindelof
local notation "μ" => Takagi.jump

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

lemma rpow_mono_aux {a b θ θ' : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ θ) (hθ : θ ≤ θ') :
    a ^ (1 - θ) * b ^ θ ≤ a + a ^ (1 - θ') * b ^ θ' := by
  have hp : 0 ≤ a ^ (1 - θ') * b ^ θ' := by positivity
  rcases le_total b a with hba | hab
  · have : a ^ (1 - θ) * b ^ θ ≤ a ^ (1 - θ) * a ^ θ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hba h0) (by positivity)
    rw [← Real.rpow_add ha, show 1 - θ + θ = (1 : ℝ) by ring, Real.rpow_one] at this
    linarith
  · have e1 : a ^ (1 - θ) = a ^ (1 - θ') * a ^ (θ' - θ) := by
      rw [← Real.rpow_add ha]; ring_nf
    have e2 : b ^ θ' = b ^ (θ' - θ) * b ^ θ := by
      rw [← Real.rpow_add hb]; ring_nf
    have h3 : a ^ (θ' - θ) ≤ b ^ (θ' - θ) := Real.rpow_le_rpow ha.le hab (by linarith)
    have : a ^ (1 - θ) * b ^ θ ≤ a ^ (1 - θ') * b ^ θ' := by
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ a ^ (1 - θ') by positivity)
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ b ^ θ by positivity)
      linarith [show a ^ (1 - θ') * a ^ (θ' - θ) * b ^ θ = a ^ (1 - θ') * a ^ (θ' - θ) * b ^ θ from rfl]
    linarith

/-- Given the zero-free half-plane, for t ≥ 6 and 0 ≤ r ≤ 3/2 − 2δ:
|ζ(2 − r + it)|⁻¹ ≤ 3 exp(4M₁ + (4M₁)^{1−θ}(6 log(6Kt)/δ)^θ). -/
lemma inv_bound_at (hfree : ZeroFreeRight) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| → ‖riemannZeta s‖ ≤ K * |s.im|)
    {t : ℝ} (ht : 6 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2 - 2 * δ) :
    ‖riemannZeta (((2 - r : ℝ) : ℂ) + t * I)‖⁻¹ ≤
      3 * Real.exp (4 * Real.log (3 * (Z (5 / 4) + 1)) +
        (4 * Real.log (3 * (Z (5 / 4) + 1))) ^ (1 - theta δ) *
        (6 * Real.log (6 * K * t) / δ) ^ (theta δ)) := by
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
  have hθ0 : 0 ≤ theta δ := theta_nonneg hδ
  have hθ1 : theta δ < 1 := theta_lt_one hδ0 hδ
  have hJz : ‖J z₂‖ ≤ 4 * M₁ + (4 * M₁) ^ (1 - theta δ) * (6 * M₃ / δ) ^ (theta δ) := by
    rcases le_or_gt r (1 / 2) with hr1 | hr1
    · have := hinner z₂ (by rw [hr2]; exact hr1)
      have : 0 ≤ (4 * M₁) ^ (1 - theta δ) * (6 * M₃ / δ) ^ (theta δ) := by positivity
      linarith
    have h3c := three_circles (J := J) (R := R) (r₁ := 1 / 2) (r₂ := r)
      (r₃ := 3 / 2 - δ) (a := 4 * M₁) (b := 6 * M₃ / δ) (by norm_num) hr1.le (by linarith)
      (by linarith) (by linarith) hJd (fun z hz => hinner z hz.le) (fun z hz => houter z hz.le) hr2
    refine h3c.trans (rpow_mono_aux (by positivity) (by positivity) ?_ ?_)
    · apply div_nonneg
      · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hr1.le]
      · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
          (show (1 : ℝ) / 2 ≤ 3 / 2 - δ by linarith)]
    · unfold theta
      have hden : 0 < Real.log (3 / 2 - δ) - Real.log (1 / 2) := by
        linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2)
          (show (1 : ℝ) / 2 < 3 / 2 - δ by linarith)]
      apply div_le_div_of_nonneg_right _ hden.le
      linarith [Real.log_le_log (by linarith : (0 : ℝ) < r) hr]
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
  have hθ0 : 0 ≤ theta δ := theta_nonneg hδ
  have hθ1 : theta δ < 1 := theta_lt_one hδ0 hδ
  set θ := theta δ with hθ
  set M₁ : ℝ := Real.log (3 * (Z (5 / 4) + 1)) with hM₁
  have hM₁0 : 0 ≤ M₁ := (Real.log_pos (by linarith [Z_nonneg (5 / 4)])).le
  set D : ℝ := (4 * M₁) ^ (1 - θ) * (6 / δ) ^ θ * 2 ^ θ with hD
  have hev : ∀ᶠ t : ℝ in atTop, D / ε ≤ Real.log t ^ (1 - θ) :=
    ((tendsto_rpow_atTop (by linarith)).comp Real.tendsto_log_atTop).eventually_ge_atTop _
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  set T : ℝ := max (max T₁ 6) (6 * K) with hT
  have hpos : ∀ σ t : ℝ, T ≤ t → 1 / 2 + 2 * δ ≤ σ → σ ≤ 2 →
      ‖riemannZeta (σ + t * I)‖⁻¹ ≤ 3 * Real.exp (4 * M₁) * t ^ ε := by
    intro σ t ht hσ0 hσ1
    have htT₁ : T₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have ht6 : 6 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have htK : 6 * K ≤ t := le_trans (le_max_right _ _) ht
    have hmain := inv_bound_at hfree hδ0 hδ hK hKb ht6 (r := 2 - σ) (by linarith) (by linarith)
    rw [show ((2 - (2 - σ) : ℝ)) = σ by ring] at hmain
    refine hmain.trans ?_
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hL : Real.log (6 * K * t) ≤ 2 * Real.log t := by
      rw [show 2 * Real.log t = Real.log (t * t) by
        rw [Real.log_mul (by linarith) (by linarith)]; ring]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hstep : (4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ ≤ ε * Real.log t := by
      calc (4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ
          ≤ (4 * M₁) ^ (1 - θ) * ((6 / δ) * (2 * Real.log t)) ^ θ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Real.rpow_le_rpow (by
              have : 0 ≤ Real.log (6 * K * t) := Real.log_nonneg (by nlinarith)
              positivity) ?_ hθ0
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_left hL (by positivity)
        _ = D * Real.log t ^ θ := by
            rw [Real.mul_rpow (x := 6 / δ) (by positivity) (by positivity),
              Real.mul_rpow (x := (2 : ℝ)) (by norm_num) hlt.le, hD]
            ring
        _ ≤ (ε * Real.log t ^ (1 - θ)) * Real.log t ^ θ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := hT₁ t htT₁
            rwa [div_le_iff₀ hε, mul_comm] at this
        _ = ε * Real.log t := by
            rw [mul_assoc, ← Real.rpow_add hlt]; simp
    calc 3 * Real.exp (4 * M₁ + (4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ)
        = 3 * Real.exp (4 * M₁) *
            Real.exp ((4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ) := by
          rw [Real.exp_add]; ring
      _ ≤ 3 * Real.exp (4 * M₁) * Real.exp (ε * Real.log t) := by gcongr
      _ = 3 * Real.exp (4 * M₁) * t ^ ε := by
          rw [Real.rpow_def_of_pos (by linarith), mul_comm ε]
  refine ⟨3 * Real.exp (4 * M₁), T, by positivity,
    le_trans (le_max_right _ _) (le_max_left _ _), fun σ t ht hσ0 hσ1 => ?_⟩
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

/-! ### 4. The smoothing kernel -/

local notation "𝓜" => mellin

lemma mellin_nu_bound {ν : ℝ → ℝ} (hν : Continuous ν) (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 2 → ‖𝓜 (fun x ↦ (ν x : ℂ)) w‖ ≤ C₀ := by
  have hcs : HasCompactSupport (fun t : ℝ => 2 * |ν t|) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) (fun t ht => ?_)
    have : ν t = 0 := by
      by_contra h; exact ht (suppν h)
    simp [this]
  have hint : MeasureTheory.Integrable (fun t : ℝ => 2 * |ν t|) :=
    (continuous_const.mul hν.abs).integrable_of_hasCompactSupport hcs
  refine ⟨∫ t in Ioi 0, 2 * |ν t|, MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    (fun t _ => by positivity), fun w hw0 hw2 => ?_⟩
  unfold mellin
  refine MeasureTheory.norm_integral_le_of_norm_le hint.integrableOn
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
  have ht0 : 0 < t := ht
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
  simp only [Complex.sub_re, Complex.one_re]
  rcases eq_or_ne (ν t) 0 with h | h
  · rw [h]; simp
  have htI : t ∈ Icc (1 / 2 : ℝ) 2 := suppν h
  have hp : t ^ (w.re - 1) ≤ 2 := by
    rcases le_total t 1 with h1 | h1
    · calc t ^ (w.re - 1) ≤ t ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge ht0 h1 (by linarith)
        _ = t⁻¹ := Real.rpow_neg_one t
        _ ≤ 2 := by rw [inv_le_comm₀ ht0 (by norm_num)]; linarith [htI.1]
    · calc t ^ (w.re - 1) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ = t := Real.rpow_one t
        _ ≤ 2 := htI.2
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

/-- |M̃(s)| ≤ C₀/|s| and |M̃(s)| ≤ C₂/(ε|s|²) on σ₁ ≤ Re s ≤ 2. -/
lemma mellin_smooth_bounds {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ C₀ C₂ : ℝ, 0 ≤ C₀ ∧ 0 < C₂ ∧ ∀ σ₁ : ℝ, 0 < σ₁ → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 2 →
        ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C₀ * ‖s‖⁻¹ ∧
        ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C₂ * (ε * ‖s‖ ^ 2)⁻¹ := by
  obtain ⟨C₀, hC₀, hb0⟩ := mellin_nu_bound diffν.continuous suppν
  obtain ⟨C₂, hC₂, hb2⟩ := MellinOfSmooth1b diffν suppν
  refine ⟨C₀, C₂, hC₀, hC₂, fun σ₁ hσ₁ ε hε hε1 s hs1 hs2 => ⟨?_, hb2 σ₁ hσ₁ s hs1 hs2 ε hε hε1⟩⟩
  rw [MellinOfSmooth1a diffν suppν hε (by linarith), norm_mul, norm_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right (hb0 _ ?_ ?_) (by positivity)
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith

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

/-! ### 5. The smoothed Perron formula for μ (after PNT+'s `SmoothedChebyshevDirichlet`) -/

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

set_option backward.isDefEq.respectTransparency false in
lemma moebius_aux_tsum_integral {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ}
    (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε)
    (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    ∫ (t : ℝ),
      ∑' (n : ℕ), (μ n : ℂ) / (n : ℂ) ^ (σ + t * I) *
        𝓜 (fun x ↦ ↑(Smooth1 ν ε x)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
    ∑' (n : ℕ),
      ∫ (t : ℝ), (μ n : ℂ) / (n : ℂ) ^ (σ + ↑t * I) *
        𝓜 (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) * (X : ℂ) ^ (σ + t * I) := by
  have abs_two : ∀ a : ℝ, ∀ i : ℕ, ‖(i : ℂ) ^ ((σ : ℂ) + ↑a * I)‖₊ = i ^ σ := by
    intro a i
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, ne_eq]; linarith)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, Real.toNNReal_of_nonneg <| rpow_nonneg (y := σ) (x := i) (by linarith)]
    norm_cast
  rw [MeasureTheory.integral_tsum]
  · have x_neq_zero : X ≠ 0 := by linarith
    intro i
    by_cases i_eq_zero : i = 0
    · simpa [i_eq_zero] using MeasureTheory.aestronglyMeasurable_const
    · apply Continuous.aestronglyMeasurable
      have cont_mellin_smooth : Continuous fun (a : ℝ) ↦
          𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + ↑a * I) := by
        rw [← continuousOn_univ]
        refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re })
        · refine continuousOn_of_forall_continuousAt ?_
          intro z hz
          exact (Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩
            νpos mass_one hz).continuousAt
        · fun_prop
        · simp only [mapsTo_univ_iff, Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero, forall_const]; linarith
      fun_prop (disch := simp[i_eq_zero, x_neq_zero])
  · rw [← lt_top_iff_ne_top]
    simp_rw [eNorm_mul, eNorm_eq_nnNorm, nnNorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, abs_two]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r := ↑(X ^ σ).toNNReal) (hr := by simp),
      ENNReal.tsum_mul_right]
    apply WithTop.mul_lt_top ?_ ENNReal.coe_lt_top
    conv =>
      arg 1
      arg 1
      intro i
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]
    rw [ENNReal.tsum_mul_right]
    apply WithTop.mul_lt_top
    · rw [WithTop.lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      simpa [Complex.norm_natCast_cpow_of_re_ne_zero _
        (show (σ : ℂ).re ≠ 0 by simpa using (zero_lt_one.trans σ_gt).ne')] using
        (summable_mu (s := (σ : ℂ)) σ_gt).norm
    · simp_rw [← eNorm_eq_nnNorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_eNorm]
      exact SmoothedChebyshevDirichlet_aux_integrable diffν νpos suppν
            mass_one εpos ε_lt_one σ_gt σ_le |>.hasFiniteIntegral

set_option backward.isDefEq.respectTransparency false in
/-- ∑ μ(n) Smooth1(n/X) = (1/2πi) ∫_{(σ)} M̃(s) X^s/ζ(s) ds for 1 < σ ≤ 2. -/
theorem smoothed_moebius_dirichlet {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    1 / (2 * π * I) * (I * ∫ t : ℝ, (riemannZeta (σ + t * I))⁻¹ *
      𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I)) =
    ∑' n : ℕ, (μ n : ℂ) * (Smooth1 ν ε (n / X) : ℂ) := by
  calc
    _ = 1 / (2 * π * I) * (I * ∫ (t : ℝ), ∑' n, (μ n : ℂ) / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, ∫ (t : ℝ), (μ n : ℂ) / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, (μ n : ℂ) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π) * (∑' n, (μ n : ℂ) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, (μ n : ℂ) * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, (μ n : ℂ) * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) *
        ((n : ℂ) / X) ^ (-(σ + ↑t * I))) := ?_
    _ = _ := ?_
  · congr; ext t
    rw [inv_zeta_eq_tsum]
    · rw [← tsum_mul_right, ← tsum_mul_right]
    · simp [σ_gt]
  · congr
    exact moebius_aux_tsum_integral diffν νpos suppν mass_one X_pos εpos ε_lt_one σ_gt σ_le
  · field_simp; congr; ext n; rw [← MeasureTheory.integral_const_mul]; congr; ext t
    by_cases n_ne_zero : n = 0
    · simp [n_ne_zero]
    rw [mul_div_assoc, mul_assoc]
    congr
    rw [(div_eq_iff ?_).mpr]
    · have := @mul_cpow_ofReal_nonneg (a := X / (n : ℝ)) (b := (n : ℝ)) (r := σ + I * t) ?_ ?_
      · push_cast at this ⊢
        rw [← this, div_mul_cancel₀]
        · simp only [ne_eq, Nat.cast_eq_zero, n_ne_zero, not_false_eq_true]
      · apply div_nonneg (by linarith : 0 ≤ X); simp
      · simp
    · simp only [ne_eq, cpow_eq_zero_iff, Nat.cast_eq_zero, n_ne_zero, false_and,
        not_false_eq_true]
  · conv => rw [← mul_assoc, div_mul]; lhs; lhs; rhs; simp
  · simp_rw [← tsum_mul_left, ← mul_assoc, mul_comm]
  · have ht (t : ℝ) : -(σ + t * I) = (-1) * (σ + t * I) := by simp
    have hn (n : ℂ) : (n / X) ^ (-1 : ℂ) = X / n := by simp [cpow_neg_one]
    have (n : ℕ) : (log ((n : ℂ) / (X : ℂ)) * -1).im = 0 := by
      simp [Complex.log_im, arg_eq_zero_iff, div_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ X)]
    have h (n : ℕ) (t : ℝ) : ((n : ℂ) / X) ^ ((-1 : ℂ) * (σ + t * I)) =
        ((n / X) ^ (-1 : ℂ)) ^ (σ + ↑t * I) := by
      rw [cpow_mul] <;> {rw [this n]; simp [Real.pi_pos, Real.pi_nonneg]}
    conv => rhs; lhs; intro n; rhs; rhs; rhs; intro t; rhs; rw [ht t, h n t]; lhs; rw [hn]
  · congr
    ext n
    by_cases n_zero : n = 0
    · simp [n_zero]
    have n_pos : 0 < n := by
      simpa only [n_zero, gt_iff_lt, false_or] using (Nat.eq_zero_or_pos n)
    congr
    have := LogFourier.evaluate σ (f := fun x ↦ (Smooth1 ν ε x : ℂ)) (x := n / X)
      ?_ ?_ ?_ ?_
    · beta_reduce at this
      convert! this using 4
      · norm_cast
      · rw [mul_comm]
        norm_cast
    · exact div_pos (by exact_mod_cast n_pos) X_pos
    · apply Smooth1MellinConvergent diffν suppν ⟨εpos, ε_lt_one⟩ νpos mass_one
      simp only [ofReal_re]
      linarith
    · dsimp [VerticalIntegrable]
      apply SmoothedChebyshevDirichlet_aux_integrable diffν νpos suppν mass_one εpos ε_lt_one
        σ_gt σ_le
    · refine ContinuousAt.comp (g := ofReal) RCLike.continuous_ofReal.continuousAt ?_
      exact Smooth1ContinuousAt diffν νpos suppν εpos (by positivity)

/-! ### 6. Moving the line to σ₀ = 1/2 + 2δ and bounding -/

/-- The integrand G(s)·M̃(s)·X^s. -/
def φ (ν : ℝ → ℝ) (ε X : ℝ) (s : ℂ) : ℂ :=
  G s * 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s * (X : ℂ) ^ s

lemma φ_differentiableAt (hfree : ZeroFreeRight) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {ε X : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hX : 0 < X) {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (φ ν ε X) s := by
  unfold φ
  refine ((G_differentiableAt hfree hs).mul (Smooth1MellinDifferentiable diffν suppν ⟨hε, hε1⟩
    νpos mass_one (by linarith))).mul ?_
  exact (differentiableAt_id (x := s)).const_cpow (Or.inl (by exact_mod_cast hX.ne'))

lemma φ_bound (hfree : ZeroFreeRight) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 0 < X → ∀ σ t : ℝ,
      1 / 2 + 2 * δ ≤ σ → σ ≤ 2 →
      ‖φ ν ε X (σ + t * I)‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ * (1 + |t|) ^ (-(1 + η)) := by
  obtain ⟨CG, hCG, hG⟩ := G_bound hfree hδ0 hδ hη
  obtain ⟨C₀, C₂, hC₀, hC₂, hM⟩ := mellin_smooth_bounds diffν suppν
  set l : ℝ := 2 * η with hl
  set C₀' : ℝ := C₀ + 1 with hC₀'
  have hC₀'0 : 0 < C₀' := by linarith
  refine ⟨CG * (C₀' ^ (1 - l) * C₂ ^ l) * 4 ^ (1 + l), by positivity,
    fun ε hε hε1 X hX σ t hσ0 hσ1 => ?_⟩
  set s : ℂ := σ + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  set u : ℝ := 1 + |t| with hu
  have hu1 : 1 ≤ u := by linarith [abs_nonneg t]
  have hsn : u / 4 ≤ ‖s‖ := by
    have h1 : |t| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
    have h2 : σ ≤ ‖s‖ := by
      rw [← hsre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm s)
    rw [hu]; linarith
  have hsn0 : 0 < ‖s‖ := by linarith
  obtain ⟨hM1, hM2⟩ := hM (1 / 2 + 2 * δ) (by positivity) ε hε hε1 s
    (by rw [hsre]; exact hσ0) (by rw [hsre]; exact hσ1)
  have hM1' : ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C₀' * ‖s‖⁻¹ :=
    hM1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hMg := min_le_geom (norm_nonneg _) (by positivity : 0 ≤ l) (by linarith : l ≤ 1) hM1' hM2
  rw [interp_alg hC₀'0 hC₂ hε hsn0] at hMg
  have hspow : ‖s‖ ^ (-(1 + l)) ≤ 4 ^ (1 + l) * u ^ (-(1 + l)) := by
    calc ‖s‖ ^ (-(1 + l)) ≤ (u / 4) ^ (-(1 + l)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsn (by linarith)
      _ = 4 ^ (1 + l) * u ^ (-(1 + l)) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            div_eq_mul_inv, inv_inv, mul_comm]
  have hM' : ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤
      C₀' ^ (1 - l) * C₂ ^ l * ε ^ (-l) * (4 ^ (1 + l) * u ^ (-(1 + l))) :=
    hMg.trans (mul_le_mul_of_nonneg_left hspow (by positivity))
  have hX' : ‖(X : ℂ) ^ s‖ = X ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, hsre]
  have hGs : ‖G s‖ ≤ CG * u ^ η := hG σ t hσ0 hσ1
  have hupow : u ^ η * u ^ (-(1 + l)) = u ^ (-(1 + η)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; rw [hl]; ring
  unfold φ
  rw [norm_mul, norm_mul, hX']
  calc ‖G s‖ * ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ * X ^ σ
      ≤ (CG * u ^ η) * (C₀' ^ (1 - l) * C₂ ^ l * ε ^ (-l) * (4 ^ (1 + l) * u ^ (-(1 + l)))) *
          X ^ σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hGs hM' (norm_nonneg _) (by positivity))
          (by positivity)
    _ = CG * (C₀' ^ (1 - l) * C₂ ^ l) * 4 ^ (1 + l) * ε ^ (-l) * X ^ σ *
          (u ^ η * u ^ (-(1 + l))) := by ring
    _ = _ := by rw [hupow]

/-- Given the zero-free half-plane, |∑ μ(n) Smooth1(n/X)| ≤ K ε^{−2η} X^{1/2+2δ} for X ≥ 1 and 0 < ε < 1. -/
theorem smoothed_bound (hfree : ZeroFreeRight) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 1 ≤ X →
      ‖∑' n : ℕ, (μ n : ℂ) * (Smooth1 ν ε (n / X) : ℂ)‖ ≤
        K * ε ^ (-(2 * η)) * X ^ (1 / 2 + 2 * δ) := by
  obtain ⟨K, hK, hb⟩ := φ_bound hfree diffν suppν hδ0 hδ hη hη1
  have hint : MeasureTheory.Integrable (fun t : ℝ => (1 + |t|) ^ (-(1 + η))) := by
    have : MeasureTheory.Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(1 + η))) MeasureTheory.volume :=
      integrable_one_add_norm (by simp; linarith)
    simpa [Real.norm_eq_abs] using this
  set Iη : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)) with hIη
  have hIη0 : 0 ≤ Iη := MeasureTheory.integral_nonneg (fun t => by positivity)
  refine ⟨K * Iη / (2 * π), div_nonneg (mul_nonneg hK hIη0) (by positivity),
    fun ε hε hε1 X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  set σ₀ : ℝ := 1 / 2 + 2 * δ with hσ₀
  have hcont : ∀ σ : ℝ, 1 / 2 < σ → Continuous (fun t : ℝ => φ ν ε X (σ + t * I)) := by
    intro σ hσ
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hc : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    exact ContinuousAt.comp (g := φ ν ε X) (f := fun t : ℝ => (σ : ℂ) + t * I)
      (φ_differentiableAt hfree diffν νpos suppν mass_one hε hε1 hX0 (by simpa using hσ)).continuousAt
      hc
  have hlineint : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 2 →
      MeasureTheory.Integrable (fun t : ℝ => φ ν ε X (σ + t * I)) := by
    intro σ h0 h1
    refine (hint.const_mul (K * ε ^ (-(2 * η)) * X ^ σ)).mono'
      (hcont σ (by linarith)).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun t => ?_)
    exact hb ε hε hε1 X hX0 σ t h0 h1
  have hshift := vertical_shift (f := φ ν ε X) (a := σ₀) (b := 2) (by linarith)
    (fun s h0 h1 => φ_differentiableAt hfree diffν νpos suppν mass_one hε hε1 hX0 (by linarith))
    (hlineint σ₀ le_rfl (by linarith)) (hlineint 2 (by linarith) le_rfl) (by
      intro η' hη'
      set A : ℝ := K * ε ^ (-(2 * η)) * X ^ (2 : ℝ) with hA
      have hA0 : 0 ≤ A := by positivity
      refine ⟨A / η', fun T hT σ hσ => ?_⟩
      have h1 := hb ε hε hε1 X hX0 σ T hσ.1 hσ.2
      have hXσ : X ^ σ ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX hσ.2
      have hu : (1 + |T|) ^ (-(1 + η)) ≤ (1 + |T|)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg T]) (by linarith)
      have hTpos : 0 < 1 + |T| := by linarith [abs_nonneg T]
      calc ‖φ ν ε X (σ + T * I)‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ * (1 + |T|) ^ (-(1 + η)) := h1
        _ ≤ A * (1 + |T|)⁻¹ := by
            rw [hA]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hXσ (by positivity)) hu (by positivity)
              (by positivity)
        _ ≤ η' := by
            rw [← div_eq_mul_inv, div_le_iff₀ hTpos]
            have : A ≤ η' * |T| := by rwa [div_le_iff₀ hη', mul_comm] at hT
            nlinarith)
  have hper := smoothed_moebius_dirichlet diffν νpos suppν mass_one hX0 hε hε1
    (σ := 2) (by norm_num) le_rfl
  have hint2 : (∫ t : ℝ, (riemannZeta ((2 : ℝ) + t * I))⁻¹ *
      𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) ((2 : ℝ) + t * I) * (X : ℂ) ^ ((2 : ℝ) + t * I)) =
      ∫ t : ℝ, φ ν ε X ((2 : ℝ) + t * I) := by
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun t => ?_)
    have hne : ((2 : ℝ) : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    simp only [φ, G_eq hne]
  rw [← hper, hint2, ← hshift]
  set Zi := ∫ t : ℝ, φ ν ε X (σ₀ + t * I) with hZi
  have hZ : ‖Zi‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ₀ * Iη := by
    rw [hIη, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.norm_integral_le_of_norm_le (hint.const_mul _)
      (MeasureTheory.ae_of_all _ fun t => hb ε hε hε1 X hX0 σ₀ t le_rfl (by linarith))
  have e : 1 / (2 * π * I) * (I * Zi) = Zi / (2 * π) := by
    field_simp [Complex.I_ne_zero]
  have hpi : ‖(2 * (π : ℂ))‖ = 2 * π := by
    rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [e, norm_div, hpi, div_le_iff₀ (by positivity)]
  calc ‖Zi‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ₀ * Iη := hZ
    _ = K * Iη / (2 * π) * ε ^ (-(2 * η)) * X ^ σ₀ * (2 * π) := by
        field_simp

/-! ### 7. Removing the smoothing -/

lemma card_window_le (B : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (((Finset.range B).filter (fun n : ℕ => a < n ∧ (n : ℝ) < b)).card : ℝ) ≤ b - a + 1 := by
  have hsub : (Finset.range B).filter (fun n : ℕ => a < n ∧ (n : ℝ) < b) ⊆
      Finset.Icc (⌊a⌋₊ + 1) ⌊b⌋₊ := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_Icc]
    exact ⟨Nat.succ_le_of_lt ((Nat.floor_lt ha).mpr hn.2.1), Nat.le_floor hn.2.2.le⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  have hc' : (((Finset.range B).filter (fun n : ℕ => a < n ∧ (n : ℝ) < b)).card : ℝ) ≤
      (⌊b⌋₊ : ℝ) - ⌊a⌋₊ := by
    have : ⌊b⌋₊ + 1 - (⌊a⌋₊ + 1) = ⌊b⌋₊ - ⌊a⌋₊ := by omega
    rw [this] at hc
    have h2 : ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) = (⌊b⌋₊ : ℝ) - ⌊a⌋₊ := Nat.cast_sub hfl
    rw [← h2]; exact_mod_cast hc
  have h1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (ha.trans hab)
  have h2 : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
  linarith

/-- |∑ μ(n) Smooth1(n/N) − M(N)| ≤ cεN + 1. -/
lemma unsmooth {ν : ℝ → ℝ} (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, 1 ≤ N →
      ‖(∑' n : ℕ, (μ n : ℂ) * (Smooth1 ν ε (n / N) : ℂ)) - ∑ k ∈ Finset.Icc 1 N, (μ k : ℂ)‖ ≤
        c * ε * N + 1 := by
  obtain ⟨c₁, hc₁, hc₁e, hbelow⟩ := Smooth1Properties_below suppν mass_one
  obtain ⟨c₂, hc₂, -, habove⟩ := Smooth1Properties_above suppν
  refine ⟨c₁ + c₂, by linarith, fun ε hε hε1 N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc₁1 : c₁ < 1 := by rw [hc₁e]; linarith [Real.log_two_lt_d9]
  set w : ℕ → ℝ := fun n => Smooth1 ν ε (n / N) with hw
  set B : ℕ := ⌊N * (1 + c₂ * ε)⌋₊ + 1 with hB
  have hzero : ∀ n : ℕ, B ≤ n → w n = 0 := by
    intro n hn
    apply habove ε _ ⟨hε, hε1⟩
    rw [le_div_iff₀ hN0]
    have : N * (1 + c₂ * ε) < n := by
      have := Nat.lt_floor_add_one (N * (1 + c₂ * ε))
      have h' : ((⌊N * (1 + c₂ * ε)⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h'
      linarith
    linarith
  have hNB : N + 1 ≤ B := by
    rw [hB]
    have : N ≤ ⌊(N : ℝ) * (1 + c₂ * ε)⌋₊ := Nat.le_floor (by nlinarith [mul_pos hc₂ hε])
    omega
  have htsum : (∑' n : ℕ, (μ n : ℂ) * (Smooth1 ν ε (n / N) : ℂ)) =
      ∑ n ∈ Finset.range B, (μ n : ℂ) * (w n : ℂ) := by
    refine tsum_eq_sum (fun n hn => ?_)
    rw [Finset.mem_range, not_lt] at hn
    have := hzero n hn
    simp only [hw] at this
    rw [this]; simp
  set ind : ℕ → ℝ := fun n => if n ≤ N then 1 else 0 with hind
  have hM : ∑ k ∈ Finset.Icc 1 N, (μ k : ℂ) = ∑ n ∈ Finset.range B, (μ n : ℂ) * (ind n : ℂ) := by
    have h1 : ∑ n ∈ Finset.range B, (μ n : ℂ) * (ind n : ℂ) =
        ∑ n ∈ Finset.range (N + 1), (μ n : ℂ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hNB]
      have h2 : ∑ n ∈ Finset.Ico (N + 1) B, (μ n : ℂ) * (ind n : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_Ico] at hn
        simp [hind, show ¬ n ≤ N by omega]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      simp [hind, show n ≤ N by omega]
    rw [h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.Ico_add_one_right_eq_Icc]
    simp
  rw [htsum, hM, ← Finset.sum_sub_distrib]
  -- each term is bounded by the indicator of the window
  set a : ℝ := N * (1 - c₁ * ε) with ha
  set b : ℝ := N * (1 + c₂ * ε) with hb
  have ha0 : 0 ≤ a := by
    rw [ha]; have : c₁ * ε < 1 := by nlinarith
    exact mul_nonneg hN0.le (by linarith)
  have hab : a ≤ b := by rw [ha, hb]; nlinarith [mul_pos hc₁ hε, mul_pos hc₂ hε]
  have hterm : ∀ n ∈ Finset.range B, ‖(μ n : ℂ) * (w n : ℂ) - (μ n : ℂ) * (ind n : ℂ)‖ ≤
      if a < n ∧ (n : ℝ) < b then 1 else 0 := by
    intro n _
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp only [Takagi.jump_zero, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
      split_ifs <;> norm_num
    have hn0 : (0 : ℝ) < n / N := div_pos (by exact_mod_cast hpos) hN0
    have hw01 : 0 ≤ w n ∧ w n ≤ 1 := ⟨Smooth1Nonneg νpos hn0 hε, Smooth1LeOne νpos mass_one hε hn0⟩
    have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Takagi.X_step_bound n
    rw [← mul_sub, norm_mul]
    split_ifs with hwin
    · have hd : ‖(w n : ℂ) - (ind n : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        simp only [hind]; split_ifs <;> constructor <;> linarith [hw01.1, hw01.2]
      simpa using mul_le_mul hμ hd (norm_nonneg _) zero_le_one
    · rw [not_and_or, not_lt, not_lt] at hwin
      have hzero' : w n - ind n = 0 := by
        rcases hwin with hlo | hhi
        · have hle : (n : ℝ) / N ≤ 1 - c₁ * ε := by
            rw [div_le_iff₀ hN0]; rw [ha] at hlo; linarith
          have h1 : w n = 1 := hbelow ε _ hε hn0 hle
          have h2 : ind n = 1 := by
            simp only [hind]
            rw [if_pos]
            have : (n : ℝ) ≤ N := by
              rw [ha] at hlo; nlinarith [mul_pos hc₁ hε]
            exact_mod_cast this
          rw [h1, h2]; ring
        · have hge : 1 + c₂ * ε ≤ (n : ℝ) / N := by
            rw [le_div_iff₀ hN0]; rw [hb] at hhi; linarith
          have h1 : w n = 0 := habove ε _ ⟨hε, hε1⟩ hge
          have h2 : ind n = 0 := by
            simp only [hind]
            rw [if_neg]
            intro hle
            have : (n : ℝ) ≤ N := by exact_mod_cast hle
            rw [hb] at hhi; nlinarith [mul_pos hc₂ hε]
          rw [h1, h2]; ring
      rw [← Complex.ofReal_sub, hzero']; simp
  calc ‖∑ n ∈ Finset.range B, ((μ n : ℂ) * (w n : ℂ) - (μ n : ℂ) * (ind n : ℂ))‖
      ≤ ∑ n ∈ Finset.range B, ‖(μ n : ℂ) * (w n : ℂ) - (μ n : ℂ) * (ind n : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range B, (if a < n ∧ (n : ℝ) < b then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range B).filter (fun n : ℕ => a < n ∧ (n : ℝ) < b)).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ b - a + 1 := card_window_le B ha0 hab
    _ = (c₁ + c₂) * ε * N + 1 := by rw [ha, hb]; ring

/-! ### 4. Littlewood: ZeroFreeRight ⇒ M(x) = O(x^{1/2+ε}), for every ε > 0 -/

/-- **Littlewood (1912).** Given the zero-free half-plane, `M(n) = ∑_{k ≤ n} μ(k) = O(n^{1/2+ε})`
for every `ε > 0`. -/
theorem jump_sum_bound (hfree : ZeroFreeRight) :
    ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  have ⟨ν, ContDiffν, ν_nonneg', ν_supp, ν_massOne'⟩ := SmoothExistence
  have diffν : ContDiff ℝ 1 ν := ContDiffν.of_le (by simp)
  have νpos : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have mass_one : ∫ x in Ioi 0, ν x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  set e : ℝ := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  obtain ⟨K, hK, hsm⟩ := smoothed_bound hfree diffν νpos ν_supp mass_one
    (δ := e / 8) (by positivity) (by linarith) (η := e / 4) (by positivity) (by linarith)
  obtain ⟨c, hc, hun⟩ := unsmooth νpos ν_supp mass_one
  refine Asymptotics.IsBigO.of_bound (K + c + 1) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ε' : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hε'
  have hε'0 : 0 < ε' := Real.rpow_pos_of_pos hn0 _
  have hε'1 : ε' < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have h1 := hsm ε' hε'0 hε'1 n hn1
  have h2 := hun ε' hε'0 hε'1 n (by omega)
  -- the three pieces, each ≤ its constant times n^{1/2+ε}
  have hpow : ε' ^ (-(2 * (e / 4))) * (n : ℝ) ^ (1 / 2 + 2 * (e / 8)) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    rw [hε', ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hmid : ε' * n ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    have : ε' * n = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [hε']
      nth_rewrite 2 [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hn0]; norm_num
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := Real.one_le_rpow hn1 (by linarith)
  have hP0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hP0]
  set S := ∑' m : ℕ, (μ m : ℂ) * (Smooth1 ν ε' (m / n) : ℂ)
  calc ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖
      = ‖S - (S - ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ))‖ := by ring_nf
    _ ≤ ‖S‖ + ‖S - ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ := norm_sub_le _ _
    _ ≤ K * ε' ^ (-(2 * (e / 4))) * (n : ℝ) ^ (1 / 2 + 2 * (e / 8)) + (c * ε' * n + 1) :=
        add_le_add h1 h2
    _ = K * (ε' ^ (-(2 * (e / 4))) * (n : ℝ) ^ (1 / 2 + 2 * (e / 8))) + c * (ε' * n) + 1 := by
        ring
    _ ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) + c * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) +
          (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        gcongr
    _ = (K + c + 1) * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by ring


end LeanClassics.MertensRH
end
end
end

-- File TakagiBound
section

/-! The estimates above apply directly to the first differences of X. -/
noncomputable section
open Finset Filter Asymptotics
namespace Takagi

theorem triangular_bound_of_zero_free (hf : ZeroFreeRight) (ε : ℝ) (hε : 0 < ε) :
    X =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1/2 + ε)) := by
  have hc (n : ℕ) : (∑ k ∈ Icc 1 n, (jump k : ℂ)) = (X n : ℂ) := by
    rw [← Complex.ofReal_sum, sum_jump]
  simpa only [isBigO_iff, hc, Complex.norm_real] using
    LeanClassics.MertensRH.jump_sum_bound hf ε hε

end Takagi
end
end
