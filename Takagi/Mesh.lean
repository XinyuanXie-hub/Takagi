import Takagi.MeshGeometry

/-!
# Rounding linear combinations of integer rows

We apply the Euclidean approximation bound to the integer grid enlarged
by the rows divided by DQ. A short test on the grid has integer entries.
Its pairing with each original row is a multiple of DQ of smaller absolute
value, so it vanishes. The only remaining operation is integer division
to choose bounded representatives of the row coefficients.
-/

set_option maxHeartbeats 900000
noncomputable section
open Module
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I J : Type} [Fintype I] [Fintype J]

/-- Add the integer grid to the group of all scaled integer row combinations. -/
private def grid (X : J → I → ℤ) (M : ℤ) : AddSubgroup (EuclideanSpace ℝ I) where
  carrier := {x | ∃ (c : J → ℤ) (d : I → ℤ), ∀ i,
    (M:ℝ) * x i = ((∑ j, c j * X j i : ℤ):ℝ) + M * (d i:ℝ)}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro x y ⟨c,d,h⟩ ⟨e,f,g⟩
    refine ⟨c+e,d+f,fun i => ?_⟩
    simp only [PiLp.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      Int.cast_add, mul_add, h, g]
    ring
  neg_mem' := by
    rintro x ⟨c,d,h⟩
    refine ⟨-c,-d,fun i => ?_⟩
    simp only [PiLp.neg_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
      Int.cast_neg, mul_neg, h]
    ring

private lemma grid_finite (X : J → I → ℤ) (M : ℤ) (hM : 0 < (M:ℝ)) (r : ℝ) :
    Set.Finite {x : EuclideanSpace ℝ I | x ∈ grid X M ∧ ‖x‖ ≤ r} := by
  classical
  let u : ℤ := ⌊(M:ℝ)*r⌋
  let embed : (I → ↥(Finset.Icc (-u) u)) → EuclideanSpace ℝ I :=
    fun a => WithLp.toLp 2 fun i => ((a i).val : ℝ) / M
  apply (Set.finite_range embed).subset
  rintro x ⟨⟨c,d,h⟩,hx⟩
  let a (i : I) := (∑ j, c j * X j i) + M * d i
  have ea (i) : (a i : ℝ) = M * x i := by simp only [a,Int.cast_add,Int.cast_mul,h]
  have ha (i) : |a i| ≤ u := by
    apply Int.le_floor.mpr
    rw [Int.cast_abs, ea, abs_mul, abs_of_pos hM, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le x i).trans hx) hM.le
  refine ⟨fun i => ⟨a i, Finset.mem_Icc.mpr (abs_le.mp (ha i))⟩, ?_⟩
  ext i
  change (a i : ℝ) / M = x i
  rw [ea, mul_div_cancel_left₀ _ hM.ne']

private def scaled (V : I → ℤ) (M : ℤ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun i => (V i : ℝ) / M

private lemma pair_scaled (V f : I → ℤ) (v : EuclideanSpace ℝ I) (e : ∀ i, v i = (f i:ℝ))
    (M : ℤ) : ⟪v,scaled V M⟫ = ((f ⬝ᵥ V : ℤ):ℝ) / M := by
  simp only [PiLp.inner_apply, Real.inner_apply, scaled, e,
    dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem finite_mesh (X : J → I → ℤ) (Y : I → ℤ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (dim : (Fintype.card I : ℝ)^2 ≤ k)
    (B : ℝ) (hgap : (Fintype.card I : ℝ) * ((m:ℝ)*k*B) < D * (Q:ℝ))
    (small : ∀ j i, |(X j i:ℝ)| ≤ B)
    (test : ∀ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ (m:ℝ)*k) →
      (∀ j, f ⬝ᵥ X j = 0) → f ⬝ᵥ Y = 0) :
    ∃ (c : J → ℤ) (d : I → ℤ), (∀ j, 0 ≤ c j ∧ c j < D*Q) ∧
      ∀ i, |(Y i : ℝ) - ((∑ j, c j * X j i : ℤ):ℝ) / D - Q * d i| ≤ Q/(m:ℝ) := by
  classical
  let M := D*Q
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hM : 0 < M := mul_pos hD hQ
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have sz : (finrank ℝ (EuclideanSpace ℝ I) : ℝ)^2 ≤ 2 * ((m:ℝ)*k) * (1/(m:ℝ)) := by
    rw [finrank_euclideanSpace, show 2 * ((m:ℝ)*k) * (1/(m:ℝ)) = 2 * k by field_simp]
    linarith
  have kill (v : EuclideanSpace ℝ I) (hv : ‖v‖ ≤ (m:ℝ)*k)
      (hz : ∀ x ∈ grid X M, ∃ z : ℤ, ⟪v,x⟫ = (z:ℝ)) : ⟪v,scaled Y Q⟫ = 0 := by
    have ints (i : I) : ∃ z : ℤ, v i = (z:ℝ) := by
      have hi : EuclideanSpace.single i (1:ℝ) ∈ grid X M := by
        refine ⟨0,Pi.single i 1,fun j => ?_⟩
        by_cases hh : j = i <;> simp [hh]
      simpa [EuclideanSpace.inner_single_right] using hz _ hi
    choose f hf using ints
    have short (i) : |(f i : ℝ)| ≤ (m:ℝ)*k := by
      rw [← hf, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le v i).trans hv
    have row (j : J) : f ⬝ᵥ X j = 0 := by
      have hj : scaled (X j) M ∈ grid X M := by
        refine ⟨Pi.single j 1,0,fun i => ?_⟩
        simp [scaled, Pi.single_apply, ite_mul, mul_div_cancel₀ _ hM'.ne']
      obtain ⟨z,hz⟩ := hz _ hj
      rw [pair_scaled _ f v hf] at hz
      have sm : |((f ⬝ᵥ X j : ℤ):ℝ)| < M := by
        simp only [dotProduct,Int.cast_sum,Int.cast_mul]
        calc
          _ ≤ ∑ _ : I, ((m:ℝ)*k)*B := by
            refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (short i) (small j i) (abs_nonneg _) (by positivity)
          _ < _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show (M:ℝ) = D*(Q:ℝ) from Int.cast_mul ..]
            exact hgap
      have tiny : |(z:ℝ)| < 1 := by
        rw [← hz,abs_div, abs_of_pos hM',div_lt_iff₀ hM',one_mul]
        exact sm
      have hz0 : |z| < 1 := by exact_mod_cast tiny
      rw [abs_lt] at hz0
      have : z = 0 := by omega
      apply Int.cast_injective (α := ℝ)
      simpa [this] using (div_eq_iff hM'.ne').mp hz
    rw [pair_scaled _ f _ hf, test f short row, Int.cast_zero, zero_div]
  obtain ⟨x,⟨c,d,hx⟩,dist⟩ := MeshGeometry.transfer (grid X M) (grid_finite X M hM') (scaled Y Q)
    (by positivity) (by positivity) sz kill
  let a (j : J) := c j % M
  let b (i : I) := d i + ∑ j, c j / M * X j i
  refine ⟨a,b,fun j => ⟨Int.emod_nonneg _ hM.ne',Int.emod_lt_of_pos _ hM⟩,fun i => ?_⟩
  have split : (∑ j, c j * X j i) + M * d i = (∑ j, a j * X j i) + M * b i := by
    unfold b
    rw [mul_add,Finset.mul_sum,add_comm (M*d i),← add_assoc,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc,← add_mul, show a j + M * (c j / M) = c j from Int.emod_add_mul_ediv ..]
  have eq : (D:ℝ) * Q * x i = ((∑ j, a j * X j i : ℤ):ℝ) + (D:ℝ) * Q * b i := by
    have e := congrArg (Int.cast (R := ℝ)) split
    simp only [Int.cast_add,Int.cast_mul] at e
    rw [← Int.cast_mul, hx]
    simpa only [M,Int.cast_mul] using e
  have bd := mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (x-scaled Y Q) i).trans dist) hQ'.le
  rw [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm, ← abs_of_pos hQ', ← abs_mul, abs_of_pos hQ',
    ← mul_div_assoc, mul_one] at bd
  change |(Q:ℝ) * ((Y i:ℝ) / Q - x i)| ≤ _ at bd
  convert bd using 2
  field_simp
  linarith

end OAI.NumberTheory.Transcendence.Tensor.Dual
