import Takagi.Kernel

/-!
# Shifting the integral with a rational kernel

The two elementary estimates on the kernel give an integrable majorant on
the whole strip. We take the kernel parameter to be the cutoff X.

The shift adapts the MertensRH argument from the original Takagi
contour proof. See NOTICE and the source headers in Takagi.Vertical.
-/

noncomputable section
open Complex Real MeasureTheory

namespace LeanClassics.MertensRH
set_option maxHeartbeats 700000

private lemma K_bound {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : 0 < s.re) :
    ‖K X s‖ ≤ ‖s‖⁻¹ ∧ ‖K X s‖ ≤ X * (‖s‖ ^ 2)⁻¹ := by
  have hx : X ≤ ‖s + X‖ := calc
    X ≤ (s + X).re := by simp; linarith
    _ ≤ ‖s + X‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hn : 0 < ‖s‖ := hs.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  constructor
  · rw [K, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX,
      mul_comm ‖s‖, ← div_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hn.le) ((div_le_one₀ (hX.trans_le hx)).mpr hx)
  · rw [← div_eq_mul_inv]
    exact norm_K_le hX (by linarith)

/-- Geometric interpolation pays X^l to increase the decay exponent by l. -/
private lemma K_decay {X : ℝ} (hX : 0 < X) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    {σ : ℝ} (hσ : 1/2 ≤ σ) (t : ℝ) :
    ‖K X (σ + t * I)‖ ≤ X ^ l * (4 ^ (1 + l) * (1 + |t|) ^ (-(1 + l))) := by
  let s : ℂ := σ + t * I
  have hs : 0 < s.re := by simp [s]; linarith
  have h₁ : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
  have h₂ : σ ≤ ‖s‖ := by
    simpa [s] using (le_abs_self _).trans (Complex.abs_re_le_norm s)
  have lower : (1 + |t|) / 4 ≤ ‖s‖ := by linarith
  have hn : 0 < ‖s‖ := by linarith
  obtain ⟨ha, hb⟩ := K_bound hX hs
  have hm := min_le_geom (norm_nonneg _) hl hl' ha hb
  have he := interp_alg (l := l) zero_lt_one hX zero_lt_one hn
  simp only [one_mul, Real.one_rpow, mul_one] at he
  rw [he] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    ‖s‖ ^ (-(1+l)) ≤ ((1+|t|)/4) ^ (-(1+l)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) lower (by linarith)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num),
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_eq_mul_inv, inv_inv, mul_comm]

private def integrand (X : ℝ) (s : ℂ) : ℂ := G s * K X s * (X : ℂ) ^ s

private lemma integrand_holo (hfree : ZeroFreeRight) {X : ℝ} (hX : 0 < X)
    {s : ℂ} (hs : 1/2 < s.re) : DifferentiableAt ℂ (integrand X) s :=
  ((G_differentiableAt hfree hs).mul (K_differentiableAt hX (by linarith))).mul
    ((differentiableAt_id (x := s)).const_cpow (Or.inl (by exact_mod_cast hX.ne')))

private lemma strip_majorant (hfree : ZeroFreeRight) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → ∀ σ t : ℝ, 1/2 + 2*δ ≤ σ → σ ≤ 2 →
      ‖integrand X (σ + t * I)‖ ≤ C * X ^ (σ + 2*δ) * (1 + |t|) ^ (-(1+δ)) := by
  obtain ⟨C, hC, hb⟩ := G_bound hfree hδ hδ' hδ
  refine ⟨C * 4 ^ (1 + 2*δ), by positivity, fun X hX σ t hσ hσ' => ?_⟩
  have decay := K_decay hX (l := 2*δ) (by positivity) (by linarith) (by linarith : 1/2 ≤ σ) t
  have hx : ‖(X : ℂ) ^ ((σ : ℂ) + t * I)‖ = X ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
    simp
  rw [integrand, norm_mul, norm_mul, hx]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (hb σ t hσ hσ') decay (norm_nonneg _) (by positivity))
    (Real.rpow_nonneg hX.le σ)).trans_eq ?_
  have ht : (1 + |t|) ^ (-(1+δ)) =
      (1 + |t|) ^ δ * (1 + |t|) ^ (-(1+2*δ)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [ht, Real.rpow_add hX]
  ring

/-- Move to the line 1/2 + 2δ. The kernel estimate costs a further 2δ,
so choosing δ ≤ ε/4 gives the requested exponent. -/
theorem kernel_bound (hfree : ZeroFreeRight) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ‖∫ t : ℝ, G (2 + t * I) * K X (2 + t * I) * (X : ℂ) ^ (2 + t * I : ℂ)‖ ≤
        C * X ^ (1/2 + ε) := by
  let δ := min (ε/4) (1/4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/4 := min_le_right _ _
  have hδε : δ ≤ ε/4 := min_le_left _ _
  let a := 1/2 + 2*δ
  have ha : 1/2 < a := by unfold a; linarith
  have ha' : a ≤ 2 := by unfold a; linarith
  obtain ⟨C, hC, hb⟩ := strip_majorant hfree hδ hδ'
  let w := fun t : ℝ => (1 + |t|) ^ (-(1 + δ))
  have hint : Integrable w := by
    have : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(1 + δ))) volume :=
      integrable_one_add_norm (by simp; linarith)
    simpa [w, Real.norm_eq_abs] using this
  let J := ∫ t, w t
  have hJ : 0 ≤ J := integral_nonneg (fun t => by unfold w; positivity)
  refine ⟨C * J + 1, by positivity, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hline : ∀ σ : ℝ, a ≤ σ → σ ≤ 2 →
      Integrable (fun t : ℝ => integrand X (σ + t * I)) := by
    intro σ hσ hσ'
    have hc : Continuous (fun t : ℝ => integrand X (σ + t * I)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hs : 1/2 < ((σ : ℂ) + t * I).re := by simpa using ha.trans_le hσ
      exact (integrand_holo hfree hX0 hs).continuousAt.comp
        (f := fun u : ℝ => (σ : ℂ) + u * I)
        (show ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t by fun_prop)
    exact (hint.const_mul (C * X ^ (σ + 2*δ))).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun t => hb X hX0 σ t hσ hσ')
  have hshift := vertical_shift (f := integrand X) ha'
    (fun s h₁ _ => integrand_holo hfree hX0 (ha.trans_le h₁))
    (hline a le_rfl ha') (hline 2 ha' le_rfl) (by
      intro η hη
      let B := C * X ^ (2 + 2*δ)
      refine ⟨B / η, fun T hT σ hσ => ?_⟩
      have hw : w T ≤ (1 + |T|)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg T]) (by linarith)
      have hσX : X ^ (σ + 2*δ) ≤ X ^ (2 + 2*δ) :=
        Real.rpow_le_rpow_of_exponent_le hX (by linarith [hσ.2])
      refine (hb X hX0 σ T hσ.1 hσ.2).trans ?_
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hσX hC) hw
        (by unfold w; positivity) (by positivity)).trans ?_
      change B * (1 + |T|)⁻¹ ≤ η
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have : B ≤ |T| * η := (div_le_iff₀ hη).mp hT
      nlinarith)
  push_cast at hshift
  change ‖∫ t : ℝ, integrand X (2 + t * I)‖ ≤ _
  rw [← hshift]
  calc
    _ ≤ ∫ t, C * X ^ (a + 2*δ) * w t :=
      norm_integral_le_of_norm_le (hint.const_mul _)
        (ae_of_all _ fun t => hb X hX0 a t le_rfl ha')
    _ = C * J * X ^ (a + 2*δ) := by rw [integral_const_mul, mul_right_comm]
    _ ≤ _ := mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_le hX (by unfold a; linarith)) (by positivity) (by positivity)

end LeanClassics.MertensRH
