import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# From short integer tests to a simultaneous approximation

The only volume calculation reduces translates to the real unit cube.
In dimension n, applying this to a basis and its inverse transpose
bounds the product of the two shortest lengths by n.

For a discrete additive subgroup L, a test is a vector pairing to integers
on L. The proof of `MeshGeometry.transfer` uses two dimension reductions.
A short nonzero test cuts out a hyperplane containing the target.
Every test on the smaller group extends to L by rounding in the missing
direction. When there is no such short test, the volume bound supplies a
short vector of L. Projecting along this vector and rounding the lift
then costs at most a quarter of its squared length in squared error.
-/

noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace Matrix

namespace MeshGeometry
set_option maxHeartbeats 800000

section
variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def integralCoords (x : ι → ℝ) : Prop := ∀ i, ∃ n : ℤ, x i = (n : ℝ)

/-- Disjoint pieces of a set, reduced by integer translation to the unit cube. -/
private lemma unit_bound {S : Set (ι → ℝ)} (hs : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ y ∈ S, integralCoords (x-y) → x-y = 0) :
    volume S ≤ 1 := by
  classical
  let z : (ι → ℤ) → ι → ℝ := fun n i => (n i : ℝ)
  let T := fun n : ι → ℤ => (Icc (0 : ι → ℝ) 1) ∩ ((fun x => x + z n) ⁻¹' S)
  have hm (n) : MeasurableSet (T n) :=
    measurableSet_Icc.inter (hs.preimage (measurable_id.add_const _))
  have hd : Pairwise (Function.onFun Disjoint T) := by
    intro n m hnm
    refine disjoint_left.mpr fun x hn hm => hnm ?_
    have hc : integralCoords ((x + z n) - (x + z m)) := by
      intro i
      exact ⟨n i - m i, by simp [z]⟩
    have he := add_left_cancel (sub_eq_zero.mp (h _ hn.2 _ hm.2 hc))
    funext i
    exact_mod_cast (show (n i : ℝ) = (m i : ℝ) from congrFun he i)
  calc
    volume S ≤ volume (⋃ n, (fun x => x + -z n) ⁻¹' (T n)) := by
      apply measure_mono
      intro x hx
      let n : ι → ℤ := fun i => ⌊x i⌋
      refine mem_iUnion.mpr ⟨n, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · intro i
        simp [z, n, ← sub_eq_add_neg]
      · intro i
        simpa [z, n, ← sub_eq_add_neg] using
          (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one (x i)).le)
      · change x + -z n + z n ∈ S
        simpa using hx
    _ ≤ ∑' n, volume ((fun x => x + -z n) ⁻¹' (T n)) := measure_iUnion_le _
    _ = volume (⋃ n, T n) := by simp only [measure_preimage_add_right, measure_iUnion hd hm]
    _ ≤ volume (Icc (0 : ι → ℝ) 1) := measure_mono (iUnion_subset fun n => inter_subset_left)
    _ = _ := by simp [Real.volume_Icc_pi]

/-- The nonzero integer coordinates stay a positive distance outside a closed ball. -/
private lemma radius_gap [FiniteDimensional ℝ E] (v : E →ₗ[ℝ] (ι → ℝ)) {r : ℝ}
    (h : ∀ x, ‖x‖ ≤ r → integralCoords (v x) → v x = 0) :
    ∃ t : ℝ, r < t ∧ ∀ x, ‖x‖ ≤ t → integralCoords (v x) → v x = 0 := by
  let S : Set E := (⋂ i, (fun x => v x i) ⁻¹' range ((↑) : ℤ → ℝ)) ∩ {x | 1 ≤ ‖v x‖}
  have hc : IsClosed S := by
    refine (isClosed_iInter fun i =>
      Real.isClosed_range_intCast.preimage ((continuous_apply i).comp v.continuous_of_finiteDimensional)).inter ?_
    exact isClosed_le continuous_const v.continuous_of_finiteDimensional.norm
  have hmem {x} (hi : integralCoords (v x)) (hn : v x ≠ 0) : x ∈ S := by
    refine ⟨mem_iInter.mpr fun i => ?_, ?_⟩
    · obtain ⟨n, he⟩ := hi i
      exact ⟨n, he.symm⟩
    · obtain ⟨i, hne⟩ := Function.ne_iff.mp hn
      obtain ⟨n, he⟩ := hi i
      refine le_trans ?_ (norm_le_pi_norm (v x) i)
      rw [Real.norm_eq_abs, he]
      have hn' : n ≠ 0 := by rintro rfl; simp [he] at hne
      exact_mod_cast (show (1 : ℤ) ≤ |n| by have := abs_pos.mpr hn'; omega)
  by_cases hs : S.Nonempty
  · obtain ⟨y, hy, hd⟩ := hc.exists_infDist_eq_dist hs 0
    rw [dist_zero_left] at hd
    have hr : r < ‖y‖ := by
      by_contra! hle
      have hz := h y hle fun i => by
        obtain ⟨n, he⟩ := mem_iInter.mp hy.1 i
        exact ⟨n, he.symm⟩
      have : 1 ≤ ‖v y‖ := hy.2
      norm_num [hz] at this
    obtain ⟨t, ht, ht'⟩ := exists_between hr
    refine ⟨t, ht, fun x hx hi => by_contra fun hn => ?_⟩
    have hh := Metric.infDist_le_dist_of_mem (x := (0:E)) (hmem hi hn)
    rw [hd, dist_zero_left] at hh
    exact ht'.not_ge (hh.trans hx)
  exact ⟨r+1, by linarith, fun x _ hi => by_contra fun hn => hs ⟨x, hmem hi hn⟩⟩

/-- A cube mapped by A occupies at most one unit of volume if its pairwise
differences contain no nonzero integral vector. -/
private lemma det_bound (o : OrthonormalBasis ι ℝ E)
    (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {r : ℝ} (hr : 0 < r)
    (hn : 0 < (Fintype.card ι : ℝ))
    (h : ∀ x : E, ‖x‖ ≤ r → integralCoords (A (o.toBasis.equivFun x)) →
      A (o.toBasis.equivFun x) = 0) :
    |LinearMap.det A| * (r / Real.sqrt (Fintype.card ι)) ^ Fintype.card ι ≤ 1 := by
  let d := r / Real.sqrt (Fintype.card ι)
  have hd : 0 < d := by unfold d; positivity
  let Q := Icc (0 : ι → ℝ) (fun _ => d)
  let e := o.toBasis.equivFun
  have hq (x y : ι → ℝ) (hx : x ∈ Q) (hy : y ∈ Q) :
      ‖e.symm (x-y)‖ ≤ r := by
    apply le_of_sq_le_sq _ hr.le
    rw [← o.sum_sq_norm_inner_right]
    calc
      _ ≤ ∑ _ : ι, d^2 := by
        refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [← o.repr_apply_apply, ← o.coe_toBasis_repr_apply, ← Basis.equivFun_apply]
        change ‖e (e.symm (x-y)) i‖ ≤ d
        rw [LinearEquiv.apply_symm_apply, Pi.sub_apply, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [show 0 ≤ x i from hx.1 i, show y i ≤ d from hy.2 i],
          by linarith [show 0 ≤ y i from hy.1 i, show x i ≤ d from hx.2 i]⟩
      _ = r^2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d, div_pow, Real.sq_sqrt hn.le]
        field_simp
  have hm : MeasurableSet (A '' Q) :=
    (isCompact_Icc.image A.continuous_of_finiteDimensional).measurableSet
  have hvol : volume (A '' Q) ≤ 1 := by
    apply unit_bound hm
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hi
    rw [← map_sub] at hi ⊢
    have hb := h _ (hq x y hx hy)
    change integralCoords (A (e (e.symm (x-y)))) → A (e (e.symm (x-y))) = 0 at hb
    rw [LinearEquiv.apply_symm_apply] at hb
    exact hb hi
  rw [Measure.addHaar_image_linearMap, Real.volume_Icc_pi] at hvol
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ,
    ← ENNReal.ofReal_pow hd.le, ← ENNReal.ofReal_mul (abs_nonneg _)] at hvol
  exact ENNReal.ofReal_le_one.mp hvol

private lemma dot_integral {x y : ι → ℝ} (hx : integralCoords x) (hy : integralCoords y) :
    ∃ n : ℤ, x ⬝ᵥ y = (n : ℝ) := by
  choose m hm using hx
  choose n hn using hy
  exact ⟨∑ i, m i * n i, by simp [dotProduct, hm, hn]⟩

/-- Applying the unit-volume bound to a basis and its inverse transpose gives
the dimension bound for the product of the primal and dual minima. -/
theorem mink {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : AddSubgroup E)
    (basis : ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℝ E),
      ∀ x : E, x ∈ L ↔ ∀ i, ∃ n : ℤ, b.repr x i = (n : ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hprod : (finrank ℝ E : ℝ) ≤ a*b)
    (hdual : ∀ f : E, ‖f‖ ≤ a → (∀ x ∈ L, ∃ n : ℤ, ⟪f,x⟫ = (n:ℝ)) → f=0) :
    ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ ≤ b := by
  classical
  obtain ⟨ι, iι, B, hB⟩ := basis
  have hcard := finrank_eq_card_basis B
  have hn : 0 < Fintype.card ι := hcard ▸ (finrank_pos (R := ℝ) (M := E))
  have hn' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  let o : OrthonormalBasis ι ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard.symm).symm
  let e := o.toBasis.equivFun
  let U := e.symm.trans B.equivFun
  let P := U.toLinearMap
  let D := Matrix.toLin' (LinearMap.toMatrix' U.symm.toLinearMap)ᵀ
  have he (x : E) : P (e x) = B.equivFun x := by simp [P, U]
  have hdet : LinearMap.det D * LinearMap.det P = 1 := by
    rw [← LinearMap.det_toMatrix' D, LinearMap.toMatrix'_toLin', Matrix.det_transpose,
      LinearMap.det_toMatrix', ← LinearMap.det_comp]
    have hl : U.symm.toLinearMap.comp P = LinearMap.id := by
      ext x i
      simp [P]
    rw [hl, LinearMap.det_id]
  have hpair (f x : E) : ⟪f, x⟫ = D (e f) ⬝ᵥ B.equivFun x := by
    rw [Matrix.toLin'_apply, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      LinearMap.toMatrix'_mulVec]
    have hux : U.symm.toLinearMap (B.equivFun x) = e x := by simp [U]
    rw [hux, ← o.sum_inner_mul_inner f x]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e, Basis.equivFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, real_inner_comm f]
  have hD := det_bound o D ha hn' (by
    intro f hf hi
    have hz := hdual f hf fun x hx => by
      rw [hpair]
      exact dot_integral hi (show integralCoords (B.equivFun x) from (hB x).mp hx)
    simp [hz])
  by_contra hno
  have hP₀ : ∀ x, ‖x‖ ≤ b → integralCoords (B.equivFun x) → B.equivFun x = 0 := by
    intro x hx hi
    by_cases h : x = 0
    · simp [h]
    exact (hno ⟨x, (hB x).mpr hi, h, hx⟩).elim
  obtain ⟨t, ht, hP₁⟩ := radius_gap B.equivFun.toLinearMap hP₀
  have hP := det_bound o P (hb.trans ht) hn' (by
    intro x hx
    change integralCoords (P (e x)) → P (e x) = 0
    rw [he]
    exact hP₁ x hx)
  have ht' : 0 < t := hb.trans ht
  have hmul := mul_le_mul hD hP (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← abs_mul, hdet, abs_one, one_mul, one_mul, ← mul_pow,
    div_mul_div_comm, Real.mul_self_sqrt hn'.le] at hmul
  refine (one_lt_pow₀ ?_ hn.ne').not_ge hmul
  rw [one_lt_div hn']
  rw [hcard] at hprod
  exact hprod.trans_lt (mul_lt_mul_of_pos_left ht ha)

end


section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev plane (v : E) : Submodule ℝ E := (ℝ ∙ v)ᗮ
abbrev proj (v : E) := (plane v).orthogonalProjectionOnto

def FiniteBalls (L : AddSubgroup E) := ∀ r : ℝ, Set.Finite {x : E | x ∈ L ∧ ‖x‖ ≤ r}

def polar (L : AddSubgroup E) (f : E) := ∀ x ∈ L, ∃ n : ℤ, ⟪f,x⟫ = (n:ℝ)

abbrev projGroup (L : AddSubgroup E) (v : E) : AddSubgroup (plane v) :=
  L.map (proj v).toLinearMap.toAddMonoidHom

abbrev slice (L : AddSubgroup E) (v : E) : AddSubgroup (plane v) :=
  L.comap (plane v).subtype.toAddMonoidHom

lemma plane_dim [FiniteDimensional ℝ E] {v : E} (hv : v ≠ 0) :
    finrank ℝ (plane v) + 1 = finrank ℝ E := by
  simpa only [finrank_span_singleton hv, add_comm] using
    (ℝ ∙ v).finrank_add_finrank_orthogonal

lemma proj_zero (v : E) : proj v v = 0 := by
  rw [proj, Submodule.orthogonalProjectionOnto_eq_zero_iff, plane,
    Submodule.orthogonal_orthogonal]
  exact Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩

lemma proj_ker (v x : E) (h : proj v x = 0) : ∃ c : ℝ, c • v = x := by
  rw [proj, Submodule.orthogonalProjectionOnto_eq_zero_iff, plane,
    Submodule.orthogonal_orthogonal] at h
  exact Submodule.mem_span_singleton.mp h

/-- Lift a point from the projection, rounding the missing coordinate. -/
lemma rounded (L : AddSubgroup E) {v x : E} (hv : v ∈ L) (hx : x ∈ L) (t : E) :
    ∃ y ∈ L, proj v y = proj v x ∧
      ‖y-t‖^2 ≤ ‖proj v x - proj v t‖^2 + ‖v‖^2 / 4 := by
  have hz := (plane v).sub_starProjection_mem_orthogonal (x - t)
  change _ ∈ (ℝ ∙ v)ᗮᗮ at hz
  rw [Submodule.orthogonal_orthogonal] at hz
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
  let k := round c
  have hk : (k:ℝ) • v ∈ L := by
    rw [Int.cast_smul_eq_zsmul]
    exact L.zsmul_mem hv _
  refine ⟨x - (k:ℝ) • v, L.sub_mem hx hk, ?_, ?_⟩
  · rw [map_sub, map_smul, proj_zero, smul_zero, sub_zero]
  let p := proj v (x - t)
  have hp : c • v = x - t - (p:E) := hc
  have he : x - (k:ℝ) • v - t = (p:E) + (c - k) • v := by
    rw [sub_smul, hp]
    abel
  have horth : ⟪(p:E),v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.property
  rw [he, norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
    ← map_sub, norm_smul, Real.norm_eq_abs, mul_pow]
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round c) 2) (sq_nonneg ‖v‖)
  change ‖(p:E)‖^2 + |c - (k:ℝ)|^2 * ‖v‖^2 ≤ ‖(p:E)‖^2 + ‖v‖^2 / 4
  exact add_le_add_right (h.trans (by linarith)) _

lemma finite_project {L : AddSubgroup E} (hL : FiniteBalls L) {v : E} (hv : v ∈ L) :
    FiniteBalls (projGroup L v) := by
  intro r
  refine ((hL (|r| + ‖v‖)).image (proj v)).subset ?_
  rintro u ⟨hu,hr⟩
  obtain ⟨x,hx,he⟩ := AddSubgroup.mem_map.mp hu
  change proj v x = u at he
  obtain ⟨y,hy,hep,hb⟩ := rounded L hv hx 0
  rw [map_zero, sub_zero, sub_zero, he] at hb
  refine ⟨y, ?_, hep.trans he⟩
  change y ∈ L ∧ ‖y‖ ≤ |r| + ‖v‖
  refine ⟨hy, ?_⟩
  nlinarith [norm_nonneg v, norm_nonneg u, norm_nonneg y, le_abs_self r, abs_nonneg r]

lemma finite_slice {L : AddSubgroup E} (hL : FiniteBalls L) (v : E) :
    FiniteBalls (slice L v) := by
  intro r
  exact (hL r).preimage (f := fun u : plane v => (u:E)) Subtype.val_injective.injOn

lemma polar_proj (L : AddSubgroup E) {v : E} {w : plane v}
    (hw : polar (projGroup L v) w) : polar L (w:E) := by
  intro x hx
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w x]
  exact hw _ (AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩)

end


section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The values of a pairing with integer values form a cyclic subgroup. -/
private lemma gen_pair {L : AddSubgroup E} {v : E} (hv : polar L v) :
    ∃ z ∈ L, ∀ x ∈ L, ∃ m : ℤ, ⟪v,x⟫ = (m:ℝ) * ⟪v,z⟫ := by
  let H : AddSubgroup ℤ :=
    (L.map (innerₗ E v).toAddMonoidHom).comap (Int.castAddHom ℝ)
  have e (k : ℤ) : k ∈ H ↔ ∃ x ∈ L, ⟪v,x⟫ = (k:ℝ) := Iff.rfl
  obtain ⟨i,hi⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one H
  rw [zsmul_eq_mul, mul_one, Int.cast_id] at hi
  obtain ⟨z,hz,he⟩ := (e i).mp (hi ▸ AddSubgroup.mem_zmultiples i)
  refine ⟨z,hz,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := hv x hx
  have hk' : k ∈ H := (e k).mpr ⟨x,hx,hk⟩
  rw [← hi, Int.mem_zmultiples_iff] at hk'
  obtain ⟨m,rfl⟩ := hk'
  exact ⟨m,by rw [hk,he,Int.cast_mul,mul_comm]⟩

private lemma lift_aux {L : AddSubgroup E} {v : E} (hv : polar L v) {u : plane v}
    (hu : polar (slice L v) u) : ∃ c : ℝ, polar L ((u:E) + c • v) := by
  have h (y : E) (hy : y ∈ L) (hy' : ⟪v,y⟫ = 0) : ∃ n : ℤ, ⟪(u:E),y⟫ = (n:ℝ) :=
    hu ⟨y, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy'⟩ hy
  obtain ⟨z,hz,hgen⟩ := gen_pair hv
  by_cases he : ⟪v,z⟫ = 0
  · refine ⟨0,fun x hx => ?_⟩
    obtain ⟨m,hm⟩ := hgen x hx
    rw [zero_smul, add_zero]
    exact h x hx (by rw [hm,he,mul_zero])
  refine ⟨-⟪(u:E),z⟫ / ⟪v,z⟫, fun x hx => ?_⟩
  obtain ⟨m,hm⟩ := hgen x hx
  have hy : x - (m:ℝ) • z ∈ L := by
    rw [Int.cast_smul_eq_zsmul]
    exact L.sub_mem hx (L.zsmul_mem hz m)
  obtain ⟨n,hn⟩ := h _ hy (by rw [inner_sub_right,real_inner_smul_right,hm,sub_self])
  refine ⟨n,?_⟩
  rw [← hn,inner_add_left,real_inner_smul_left,inner_sub_right,real_inner_smul_right,hm]
  field_simp
  ring

/-- Lift a test from the section with a loss of at most half a step. -/
lemma lift_bound {L : AddSubgroup E} {v : E} (hv : polar L v)
    {u : plane v} (hu : polar (slice L v) u) :
    ∃ c : ℝ, polar L ((u:E) + c • v) ∧ ‖(u:E) + c • v‖^2 ≤ ‖u‖^2 + ‖v‖^2 / 4 := by
  obtain ⟨c,hc⟩ := lift_aux hv hu
  refine ⟨c - round c, fun x hx => ?_, ?_⟩
  · obtain ⟨a,ha⟩ := hc x hx
    obtain ⟨b,hb⟩ := hv x hx
    refine ⟨a - round c * b, ?_⟩
    rw [Int.cast_sub,Int.cast_mul,← ha,← hb,inner_add_left,inner_add_left,
        real_inner_smul_left,real_inner_smul_left]
    ring
  · have horth : ⟪(u:E),v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.property
    rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow]
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round c) 2) (sq_nonneg ‖v‖)
    change ‖u‖^2 + |c - ↑(round c)|^2 * ‖v‖^2 ≤ ‖u‖^2 + ‖v‖^2 / 4
    linarith

end


section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def noShort (L : AddSubgroup E) (a : ℝ) := ∀ f : E, ‖f‖ ≤ a → polar L f → f = 0

lemma noShort_proj {L : AddSubgroup E} {a : ℝ} (h : noShort L a) (v : E) :
    noShort (projGroup L v) a := by
  intro f hf hpol
  exact Subtype.ext (h f hf (polar_proj L hpol))

lemma primitive_vector [Nontrivial E] {L : AddSubgroup E} (hL : FiniteBalls L)
    {a : ℝ} (ha : 0 < a) (h : noShort L a) :
    ∃ v ∈ L, v ≠ 0 ∧ ∀ c : ℝ, c • v ∈ L → ∃ n : ℤ, c = (n : ℝ) := by
  classical
  have hex : ∃ y ∈ L, y ≠ 0 := by
    by_contra! hz
    obtain ⟨u,hu⟩ := exists_ne (0 : E)
    have hp := norm_pos_iff.mpr hu
    have hs : ‖(a / ‖u‖) • u‖ ≤ a := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hp.ne']
    exact (smul_ne_zero (by positivity) hu) (h _ hs (fun z hz' => ⟨0, by rw [hz z hz']; simp⟩))
  obtain ⟨y,hy,hy0⟩ := hex
  let S := (hL ‖y‖).toFinset.erase 0
  have mem (w : E) : w ∈ S ↔ w ≠ 0 ∧ w ∈ L ∧ ‖w‖ ≤ ‖y‖ := by
    simp [S]
  have hn : S.Nonempty := ⟨y,(mem y).mpr ⟨hy0,hy,le_rfl⟩⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S (fun w => ‖w‖) hn
  obtain ⟨hv0,hv,hvy⟩ := (mem v).mp hv
  refine ⟨v,hv,hv0,fun c hc => ⟨round c,?_⟩⟩
  by_contra hne
  let w := (c - (round c : ℝ)) • v
  have hw : w ∈ L := by
    unfold w
    rw [sub_smul,Int.cast_smul_eq_zsmul]
    exact L.sub_mem hc (L.zsmul_mem hv _)
  have ht : ‖w‖ < ‖v‖ := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hv0) ((abs_sub_round c).trans_lt (by norm_num))
  exact ht.not_ge (hmin w ((mem w).mpr ⟨smul_ne_zero (sub_ne_zero.mpr hne) hv0,
    hw, ht.le.trans hvy⟩))

end


section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def GridBasis (L : AddSubgroup E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℝ E),
    ∀ x : E, x ∈ L ↔ ∀ i, ∃ n : ℤ, b.repr x i = (n : ℝ)

/-- A primitive vector and arbitrary lifts of a projected lattice basis give
a basis of the original lattice. -/
lemma basis_step [FiniteDimensional ℝ E] {L : AddSubgroup E} {v : E}
    (hv : v ∈ L) (hv0 : v ≠ 0) (hprim : ∀ c : ℝ, c • v ∈ L → ∃ n : ℤ, c = (n : ℝ))
    (hb : GridBasis (projGroup L v)) : GridBasis L := by
  classical
  obtain ⟨ι, iι, b, hc⟩ := hb
  have lifts (i : ι) : ∃ y ∈ L, proj v y = b i := by
    change b i ∈ projGroup L v
    refine (hc _).mpr fun j => ⟨if i = j then 1 else 0, ?_⟩
    rw [b.repr_self_apply]
    split <;> simp
  choose y hy hpy using lifts
  let w : Option ι → E := fun j => Option.elim j v y
  have hw : LinearIndependent ℝ w := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    simp only [Fintype.sum_option, w, Option.elim_none, Option.elim_some] at hg
    have hp := congrArg (proj v) hg
    simp only [map_add, map_smul, map_sum, proj_zero, smul_zero, zero_add, hpy, map_zero] at hp
    have hz := (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i => g (some i)) hp
    rintro (_|i)
    · simp only [hz, zero_smul, Finset.sum_const_zero, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv0
    · exact hz i
  have hcard : Fintype.card (Option ι) = finrank ℝ E := by
    rw [Fintype.card_option, ← finrank_eq_card_basis b, plane_dim hv0]
  let e := basisOfLinearIndependentOfCardEqFinrank hw hcard
  have he : ⇑e = w := coe_basisOfLinearIndependentOfCardEqFinrank hw hcard
  refine ⟨Option ι, inferInstance, e, fun x => ?_⟩
  have hx := e.sum_repr x
  rw [he, Fintype.sum_option] at hx
  change e.repr x none • v + ∑ i, e.repr x (some i) • y i = x at hx
  have aux (h : ∀ i, ∃ n : ℤ, e.repr x (some i) = (n : ℝ)) :
      (∑ i, e.repr x (some i) • y i) ∈ L := by
    refine L.sum_mem fun i _ => ?_
    obtain ⟨n,hn⟩ := h i
    rw [hn, Int.cast_smul_eq_zsmul]
    exact L.zsmul_mem (hy i) _
  constructor
  · intro hm
    have hp := congrArg (proj v) hx
    simp only [map_add, map_smul, map_sum, proj_zero, smul_zero, zero_add, hpy] at hp
    have hi (i) : ∃ n : ℤ, e.repr x (some i) = (n : ℝ) := by
      have h := (hc _).mp (AddSubgroup.mem_map.mpr ⟨x, hm, rfl⟩ : proj v x ∈ projGroup L v) i
      rw [← hp, b.repr_sum_self] at h
      exact h
    rintro (_|i)
    · apply hprim
      rw [eq_sub_of_add_eq hx]
      exact L.sub_mem hm (aux hi)
    · exact hi i
  · intro h
    obtain ⟨n, hn⟩ := h none
    refine hx ▸ L.add_mem ?_ (aux fun i => h (some i))
    rw [hn, Int.cast_smul_eq_zsmul]
    exact L.zsmul_mem hv _

end


section
/-- A positive lower bound on nonzero tests guarantees a full basis. -/
private lemma has_grid (n : ℕ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E) (hL : FiniteBalls L)
    (hd : finrank ℝ E = n) {a : ℝ} (ha : 0 < a) (h : noShort L a) : GridBasis L := by
  induction n generalizing E with
  | zero =>
    let : Subsingleton E := Module.finrank_zero_iff.mp hd
    refine ⟨Empty, inferInstance, Basis.empty E, fun x => ⟨fun _ i => isEmptyElim i, fun _ => ?_⟩⟩
    rw [Subsingleton.elim x (0 : E)]
    exact L.zero_mem
  | succ n ih =>
    let : Nontrivial E := not_subsingleton_iff_nontrivial.mp (fun hs => by
      have e : finrank ℝ E = 0 := Module.finrank_zero_iff.mpr hs
      omega)
    obtain ⟨v,hv,hv0,hprim⟩ := primitive_vector hL ha h
    have dim : finrank ℝ (plane v) = n := Nat.succ.inj ((plane_dim hv0).trans hd)
    exact basis_step hv hv0 hprim
      (ih (projGroup L v) (finite_project hL hv) dim (noShort_proj h v))

/-- Each reduction spends at most one dimension of the squared norm budget. -/
private lemma transfer_aux (n : ℕ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E) (hL : FiniteBalls L)
    (hd : finrank ℝ E = n) (t : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : (n:ℝ) ≤ a*b)
    (test : ∀ f : E, ‖f‖^2 ≤ (n:ℝ)*a^2 → polar L f → ⟪f,t⟫ = 0) :
    ∃ x ∈ L, ‖x-t‖^2 ≤ (n:ℝ) * (b^2/4) := by
  induction n generalizing E with
  | zero =>
    let : Subsingleton E := Module.finrank_zero_iff.mp hd
    exact ⟨0, L.zero_mem, by rw [Subsingleton.elim t (0:E)]; simp⟩
  | succ n ih =>
    let : Nontrivial E := not_subsingleton_iff_nontrivial.mp (fun hs => by
      have e : finrank ℝ E = 0 := Module.finrank_zero_iff.mpr hs
      omega)
    rw [Nat.cast_succ] at hab test ⊢
    have hsmall : (n:ℝ) ≤ a*b := by linarith
    by_cases h : noShort L a
    · have hgrid := has_grid (n+1) L hL hd ha h
      obtain ⟨v,hv,hv0,hvb⟩ := mink L hgrid ha hb (by rw [hd,Nat.cast_succ]; exact hab) h
      have dim : finrank ℝ (plane v) = n := Nat.succ.inj ((plane_dim hv0).trans hd)
      have htest (f : plane v) (hf : ‖f‖^2 ≤ (n:ℝ)*a^2) (hp : polar (projGroup L v) f) :
          ⟪f,proj v t⟫ = 0 := by
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
        refine test _ ?_ (polar_proj L hp)
        change ‖f‖^2 ≤ _
        nlinarith
      obtain ⟨u,hu,hu'⟩ := ih (projGroup L v) (finite_project hL hv) dim (proj v t) hsmall htest
      obtain ⟨x,hx,he⟩ := AddSubgroup.mem_map.mp hu
      change proj v x = u at he
      obtain ⟨y,hy,_,hy'⟩ := rounded L hv hx t
      rw [he] at hy'
      exact ⟨y,hy,by nlinarith [pow_le_pow_left₀ (norm_nonneg v) hvb 2]⟩
    · unfold noShort at h
      push Not at h
      obtain ⟨v,hva,hpol,hv0⟩ := h
      have dim : finrank ℝ (plane v) = n := Nat.succ.inj ((plane_dim hv0).trans hd)
      have hv2 : ‖v‖^2 ≤ a^2 := pow_le_pow_left₀ (norm_nonneg _) hva _
      have vt : ⟪v,t⟫ = 0 := by
        apply test v _ hpol
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg a)]
      let s : plane v := ⟨t,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr vt⟩
      have htest (f : plane v) (hf : ‖f‖^2 ≤ (n:ℝ)*a^2) (hp : polar (slice L v) f) :
          ⟪f,s⟫ = 0 := by
        obtain ⟨c,hc,hb'⟩ := lift_bound hpol hp
        have hft := test _ (by nlinarith) hc
        rw [inner_add_left,real_inner_smul_left,vt,mul_zero,add_zero] at hft
        exact hft
      obtain ⟨y,hy,hy'⟩ := ih (slice L v) (finite_slice hL v) dim s hsmall htest
      refine ⟨y,hy,?_⟩
      change ‖y-s‖^2 ≤ _
      nlinarith

/-- A target annihilating all tests up to radius R is within u of L. -/
theorem transfer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E)
    (hL : ∀ r : ℝ, Set.Finite {x : E | x ∈ L ∧ ‖x‖ ≤ r}) (t : E)
    {R u : ℝ} (hR : 0 < R) (hu : 0 < u)
    (hRu : (finrank ℝ E : ℝ)^2 ≤ 2 * R * u)
    (test : ∀ f : E, ‖f‖ ≤ R → (∀ x ∈ L, ∃ n : ℤ, ⟪f,x⟫ = (n:ℝ)) → ⟪f,t⟫ = 0) :
    ∃ x ∈ L, ‖x - t‖ ≤ u := by
  by_cases h : finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp h
    exact ⟨t, Subsingleton.elim (0 : E) t ▸ L.zero_mem, by simpa using hu.le⟩
  let d := (finrank ℝ E : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  let a := R / Real.sqrt d
  let b := 2 * u / Real.sqrt d
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : d ≤ a*b := by
    unfold a b
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt hd.le, le_div_iff₀ hd]
    change d ^ 2 ≤ _ at hRu
    nlinarith
  have htest (f : E) (hf : ‖f‖^2 ≤ d*a^2) (hp : polar L f) : ⟪f,t⟫ = 0 := by
    apply test f _ hp
    apply le_of_sq_le_sq _ hR.le
    unfold a at hf
    rwa [div_pow, Real.sq_sqrt hd.le, mul_div_cancel₀ _ hd.ne'] at hf
  obtain ⟨x,hx,hxt⟩ := transfer_aux (finrank ℝ E) L hL rfl t ha hb hab htest
  refine ⟨x,hx,le_of_sq_le_sq (hxt.trans ?_) hu.le⟩
  change d * (b^2/4) ≤ _
  unfold b
  rw [div_pow, Real.sq_sqrt hd.le]
  field_simp
  nlinarith

end

end MeshGeometry
