import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Coefficientwise polynomial approximation

The tensor proof reads coefficients of translated weights at arbitrary degrees.
An entry of degree n needs only the polynomial data up through degree n, since
the changes of variables fix zero. We work with finite convolutions and use
density of polynomials in the product topology for composition and inversion.

This is a coefficient model for the formal series used in the original proof.
The multiplication and substitution laws are proved here from finite sums.
-/

set_option linter.all false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-!
## Coefficient tables and their finite polynomial models

Each entry of a convolution depends on finitely many entries of each input.
To check the ring laws at a multi-index d we can therefore replace all inputs
by polynomials agreeing with them on the box below d.
-/
noncomputable section
open Finset Finsupp

def CoefficientTable (σ R : Type*) [CommRing R] := (σ →₀ ℕ) → R

namespace CoefficientTable
variable {σ R : Type*} [CommRing R]

instance : AddCommGroup (CoefficientTable σ R) :=
  inferInstanceAs (AddCommGroup ((σ →₀ ℕ) → R))

instance : Module R (CoefficientTable σ R) :=
  inferInstanceAs (Module R ((σ →₀ ℕ) → R))

def coeff (d : σ →₀ ℕ) : CoefficientTable σ R →ₗ[R] R :=
  LinearMap.proj d

@[ext] theorem ext {f g : CoefficientTable σ R} (e : ∀ d, coeff d f = coeff d g) : f = g :=
  funext e

theorem coeff_apply (f : CoefficientTable σ R) (d : σ →₀ ℕ) : coeff d f = f d := rfl

def ofPolynomial (p : MvPolynomial σ R) : CoefficientTable σ R := fun d => p.coeff d

instance : Coe (MvPolynomial σ R) (CoefficientTable σ R) := ⟨ofPolynomial⟩

instance : One (CoefficientTable σ R) := ⟨↑(1 : MvPolynomial σ R)⟩

instance : Mul (CoefficientTable σ R) := by
  classical
  exact ⟨fun f g d => ∑ x ∈ antidiagonal d, coeff x.1 f * coeff x.2 g⟩

theorem coeff_mul [DecidableEq σ] (d : σ →₀ ℕ) (f g : CoefficientTable σ R) :
    coeff d (f * g) = ∑ x ∈ antidiagonal d, coeff x.1 f * coeff x.2 g := by
  have h : (Classical.typeDecidableEq σ) = (inferInstance : DecidableEq σ) :=
    Subsingleton.elim _ _
  cases h
  rfl

/-- The polynomial and table have the same entries up to d. -/
def Models (d : σ →₀ ℕ) (f : CoefficientTable σ R) (p : MvPolynomial σ R) : Prop :=
  ∀ ⦃i⦄, i ≤ d → coeff i f = p.coeff i

variable {d : σ →₀ ℕ} {f g : CoefficientTable σ R} {p q : MvPolynomial σ R}

lemma Models.mul (a : Models d f p) (b : Models d g q) : Models d (f * g) (p * q) := by
  classical
  intro i hi
  rw [coeff_mul, MvPolynomial.coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [a ((Finset.HasAntidiagonal.antidiagonal.fst_le hx).trans hi), b ((Finset.HasAntidiagonal.antidiagonal.snd_le hx).trans hi)]

lemma Models.poly (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    Models d (p : CoefficientTable σ R) p := fun _ _ => rfl

/-- Take the finite section supported on the multi-indices below d. -/
def box (d : σ →₀ ℕ) (f : CoefficientTable σ R) : MvPolynomial σ R := by
  classical
  exact ∑ i ∈ (antidiagonal d).image Prod.fst, MvPolynomial.monomial i (coeff i f)

lemma models_box (d : σ →₀ ℕ) (f : CoefficientTable σ R) : Models d f (box d f) := by
  classical
  intro i h
  have hi : i ∈ (antidiagonal d).image Prod.fst :=
    mem_image.mpr ⟨(i, d-i), mem_antidiagonal.mpr (add_tsub_cancel_of_le h), rfl⟩
  simp [box, MvPolynomial.coeff_monomial, hi]

lemma Models.entry (a : Models d f p) : coeff d f = p.coeff d := a le_rfl

private theorem conv_comm (f g : CoefficientTable σ R) : f * g = g * f := by
  refine ext fun d => ?_
  have a := models_box d f
  have b := models_box d g
  rw [(a.mul b).entry, (b.mul a).entry, mul_comm]

private theorem conv_one (f : CoefficientTable σ R) : f * 1 = f := by
  refine ext fun d => ?_
  have a := models_box d f
  have i : Models d (1 : CoefficientTable σ R) 1 := Models.poly d 1
  rw [(a.mul i).entry, mul_one, a.entry]

private theorem conv_zero (f : CoefficientTable σ R) : f * 0 = 0 := by
  classical
  refine ext fun d => ?_
  simp [coeff_mul]

private theorem conv_add (f g h : CoefficientTable σ R) : f * (g + h) = f * g + f * h := by
  classical
  refine ext fun d => ?_
  simp [coeff_mul, mul_add, sum_add_distrib]

instance : CommRing (CoefficientTable σ R) where
  mul_assoc f g h := by
    refine ext fun d => ?_
    have a := models_box d f
    have b := models_box d g
    have c := models_box d h
    rw [((a.mul b).mul c).entry, (a.mul (b.mul c)).entry, mul_assoc]
  mul_comm := conv_comm
  mul_one := conv_one
  one_mul f := (conv_comm _ _).trans (conv_one f)
  mul_zero := conv_zero
  zero_mul f := (conv_comm _ _).trans (conv_zero f)
  left_distrib := conv_add
  right_distrib f g h := by rw [conv_comm, conv_add, conv_comm h f, conv_comm h g]

end CoefficientTable

namespace MvPolynomial
variable {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R)

@[simp] theorem coeff_coe (n : σ →₀ ℕ) :
    CoefficientTable.coeff n (p : CoefficientTable σ R) = p.coeff n := rfl

@[simp] theorem coe_zero : ((0 : MvPolynomial σ R) : CoefficientTable σ R) = 0 := rfl
@[simp] theorem coe_one : ((1 : MvPolynomial σ R) : CoefficientTable σ R) = 1 := rfl
@[simp] theorem coe_add : (↑(p + q) : CoefficientTable σ R) = ↑p + ↑q := rfl
@[simp] theorem coe_mul : (↑(p * q) : CoefficientTable σ R) = ↑p * ↑q :=
  CoefficientTable.ext fun d =>
    ((CoefficientTable.Models.poly d p).mul (CoefficientTable.Models.poly d q)).entry.symm

def coeToCoefficientTable.ringHom : MvPolynomial σ R →+* CoefficientTable σ R where
  toFun p := ↑p
  map_zero' := coe_zero
  map_one' := coe_one
  map_mul' := coe_mul
  map_add' := coe_add

@[simp] theorem coeToCoefficientTable.ringHom_apply :
    coeToCoefficientTable.ringHom p = ↑p := rfl

@[simp] theorem coe_pow (n : ℕ) : (↑(p ^ n) : CoefficientTable σ R) = (p : CoefficientTable σ R)^n :=
  map_pow coeToCoefficientTable.ringHom p n

end MvPolynomial

namespace CoefficientTable
variable {σ R : Type*} [CommRing R]

def C : R →+* CoefficientTable σ R :=
  MvPolynomial.coeToCoefficientTable.ringHom.comp MvPolynomial.C

def X (s : σ) : CoefficientTable σ R := ↑(MvPolynomial.X s : MvPolynomial σ R)

@[simp] theorem coeff_C_mul (d : σ →₀ ℕ) (f : CoefficientTable σ R) (a : R) :
    coeff d (C a * f) = a * coeff d f := by
  have h : Models d (C a) (MvPolynomial.C a) := fun _ _ => rfl
  rw [(h.mul (models_box d f)).entry, MvPolynomial.coeff_C_mul, (models_box d f).entry]

@[simp] theorem coeff_mul_C (d : σ →₀ ℕ) (f : CoefficientTable σ R) (a : R) :
    coeff d (f * C a) = coeff d f * a := by
  rw [mul_comm, coeff_C_mul, mul_comm]

instance {A : Type*} [CommRing A] [Algebra R A] : Algebra R (CoefficientTable σ A) where
  smul r f d := r • coeff d f
  algebraMap := C.comp (algebraMap R A)
  commutes' _ _ := mul_comm _ _
  smul_def' r f := by
    refine ext fun d => ?_
    change r • coeff d f = coeff d (C (algebraMap R A r) * f)
    rw [coeff_C_mul, Algebra.smul_def]

theorem algebraMap_apply {A : Type*} [CommRing A] [Algebra R A] {r : R} :
    algebraMap R (CoefficientTable σ A) r = C (algebraMap R A r) := rfl

def monomial (n : σ →₀ ℕ) : R →ₗ[R] CoefficientTable σ R where
  toFun a := ↑(MvPolynomial.monomial n a)
  map_add' a b := by rw [map_add, MvPolynomial.coe_add]
  map_smul' a b := by
    rw [map_smul]
    rfl

def constantCoeff : CoefficientTable σ R →+* R where
  toFun := coeff 0
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    classical
    change (1 : MvPolynomial σ R).coeff 0 = 1
    simp
  map_mul' f g := by
    classical
    simp [coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero]

theorem coeff_smul (f : CoefficientTable σ R) (n : σ →₀ ℕ) (a : R) :
    coeff n (a • f) = a * coeff n f := rfl

theorem smul_eq_C_mul (f : CoefficientTable σ R) (a : R) : a • f = C a * f :=
  ext fun n => (coeff_smul f n a).trans (coeff_C_mul n f a).symm

@[simp] theorem coeff_zero (n : σ →₀ ℕ) : coeff n (0 : CoefficientTable σ R) = 0 := rfl

theorem coeff_one [DecidableEq σ] (n : σ →₀ ℕ) :
    coeff n (1 : CoefficientTable σ R) = if n = 0 then 1 else 0 := by
  change (1 : MvPolynomial σ R).coeff n = _
  simp only [MvPolynomial.coeff_one, eq_comm]

theorem coeff_monomial [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if m = n then a else 0 := by
  change (MvPolynomial.monomial n a).coeff m = _
  simp only [MvPolynomial.coeff_monomial, eq_comm]

theorem coeff_mul_monomial (m n : σ →₀ ℕ) (f : CoefficientTable σ R) (a : R) :
    coeff m (f * monomial n a) = if n ≤ m then coeff (m-n) f * a else 0 := by
  have h : Models m (monomial n a) (MvPolynomial.monomial n a) := fun _ _ => rfl
  rw [((models_box m f).mul h).entry, MvPolynomial.coeff_mul_monomial',
    models_box m f tsub_le_self]

@[simp] theorem coeff_C [DecidableEq σ] (n : σ →₀ ℕ) (a : R) :
    coeff n (C a) = if n = 0 then a else 0 :=
  coeff_monomial n 0 a

@[simp] theorem coeff_zero_C (a : R) : coeff (0 : σ →₀ ℕ) (C a) = a := by
  classical
  rw [coeff_C, ite_eq_left rfl]

@[simp] theorem coeff_X [DecidableEq σ] (n : σ →₀ ℕ) (s : σ) :
    coeff n (X s : CoefficientTable σ R) = if n = single s 1 then 1 else 0 := by
  change (MvPolynomial.X s : MvPolynomial σ R).coeff n = _
  simp only [MvPolynomial.coeff_X, eq_comm]

theorem X_pow_eq (s : σ) (n : ℕ) : (X s : CoefficientTable σ R)^n = monomial (single s n) 1 := by
  unfold X
  rw [← MvPolynomial.coe_pow, MvPolynomial.X_pow_eq_monomial]
  rfl

theorem coeff_X_pow [DecidableEq σ] (m : σ →₀ ℕ) (s : σ) (n : ℕ) :
    coeff m ((X s : CoefficientTable σ R)^n) = if m = single s n then 1 else 0 := by
  rw [X_pow_eq, coeff_monomial]

theorem coeff_zero_eq_constantCoeff :
    ⇑(coeff (R := R) (0 : σ →₀ ℕ)) = constantCoeff := rfl

theorem coeff_zero_eq_constantCoeff_apply (f : CoefficientTable σ R) :
    coeff 0 f = constantCoeff f := rfl

@[simp] theorem constantCoeff_C (a : R) : constantCoeff (σ := σ) (C a) = a :=
  coeff_zero_C a

@[simp] theorem constantCoeff_X (s : σ) : constantCoeff (R := R) (X s) = 0 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_X]
  apply ite_eq_right
  intro h
  have he := congrArg (fun d : σ →₀ ℕ => d s) h
  simp at he

lemma coeff_eq_zero_of_lt_pow {f : CoefficientTable σ R} (hf : constantCoeff f = 0)
    {m : ℕ} {d : σ →₀ ℕ} (hd : d.degree < m) : coeff d (f ^ m) = 0 := by
  classical
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    by_cases h : x.2 = 0
    · rw [h, coeff_zero_eq_constantCoeff_apply, hf, mul_zero]
    have hq : degree x.2 ≠ 0 := mt (degree_eq_zero_iff _).mp h
    rw [← mem_antidiagonal.mp hx, map_add] at hd
    rw [ih (by omega), zero_mul]

end CoefficientTable

namespace MvPolynomial
variable {σ R : Type*} [CommRing R]

@[simp] theorem coe_C (a : R) : ((C a : MvPolynomial σ R) : CoefficientTable σ R) =
    CoefficientTable.C a := rfl

@[simp] theorem coe_X (s : σ) : ((X s : MvPolynomial σ R) : CoefficientTable σ R) =
    CoefficientTable.X s := rfl

@[simp] theorem coe_monomial (n : σ →₀ ℕ) (a : R) :
    ((monomial n a : MvPolynomial σ R) : CoefficientTable σ R) = CoefficientTable.monomial n a := rfl

def coeToCoefficientTable.algHom (R : Type*) [CommRing R] :
    MvPolynomial σ R →ₐ[R] CoefficientTable σ R where
  __ := coeToCoefficientTable.ringHom
  commutes' _ := rfl

@[simp] theorem coeToCoefficientTable.algHom_apply (p : MvPolynomial σ R) :
    coeToCoefficientTable.algHom R p = ↑p := rfl

end MvPolynomial
end

/-! ## Product topology and density of polynomials -/

noncomputable section
open Filter Topology
namespace CoefficientTable
variable {σ τ α R S : Type*} [CommRing R] [CommRing S]

namespace WithPiTopology
variable [TopologicalSpace R]

/-- Convergence means convergence of every coefficient. -/
scoped instance : TopologicalSpace (CoefficientTable σ R) :=
  TopologicalSpace.induced (fun f d => coeff d f) inferInstance

lemma continuous_of_coeff [TopologicalSpace α] {f : α → CoefficientTable σ R}
    (h : ∀ d, Continuous (fun a => coeff d (f a))) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi h)

lemma continuous_coeff (d : σ →₀ ℕ) : Continuous (coeff d (R := R)) :=
  (continuous_apply d).comp (continuous_induced_dom (f := fun f : CoefficientTable σ R => fun d => coeff d f))

scoped instance [T2Space R] : T2Space (CoefficientTable σ R) :=
  (show Topology.IsEmbedding (fun f : CoefficientTable σ R => fun d => coeff d f) from
    ⟨⟨rfl⟩,fun _ _ h => CoefficientTable.ext (congrFun h)⟩).t2Space

scoped instance [IsTopologicalRing R] : IsTopologicalRing (CoefficientTable σ R) where
  continuous_add := by
    apply continuous_of_coeff
    intro d
    simp only [map_add]
    exact ((continuous_coeff d).comp continuous_fst).add ((continuous_coeff d).comp continuous_snd)
  continuous_neg := by
    apply continuous_of_coeff
    intro d
    simp only [map_neg]
    exact (continuous_coeff d).neg
  continuous_mul := by
    classical
    apply continuous_of_coeff
    intro d
    simp only [coeff_mul]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_coeff i.1).comp continuous_fst).mul ((continuous_coeff i.2).comp continuous_snd)

lemma hasSum_iff_hasSum_coeff {f : α → CoefficientTable σ R} {g : CoefficientTable σ R} :
    HasSum f g ↔ ∀ d, HasSum (fun i => coeff d (f i)) (coeff d g) := by
  change Tendsto _ _ _ ↔ _
  rw [(show Topology.IsInducing (fun f : CoefficientTable σ R => fun d => coeff d f) from ⟨rfl⟩).tendsto_nhds_iff, tendsto_pi_nhds]
  simp only [Function.comp_def, map_sum, HasSum]

/-- A finite set of prescribed entries is interpolated by one polynomial.
The net of these interpolants converges to the whole table. -/
lemma denseRange_coe (σ R : Type*) [CommRing R] [TopologicalSpace R] :
    DenseRange (fun p : MvPolynomial σ R => (p : CoefficientTable σ R)) := by
  classical
  intro x
  let p (s : Finset (σ →₀ ℕ)) : MvPolynomial σ R := ∑ d ∈ s, MvPolynomial.monomial d (coeff d x)
  have hp : Tendsto (fun s => (p s : CoefficientTable σ R)) atTop (𝓝 x) := by
    rw [(show Topology.IsInducing (fun f : CoefficientTable σ R => fun d => coeff d f) from ⟨rfl⟩).tendsto_nhds_iff, tendsto_pi_nhds]
    intro d
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({d} : Finset (σ →₀ ℕ))] with s hs
    have hd : d ∈ s := Finset.singleton_subset_iff.mp hs
    change coeff d x = (p s).coeff d
    simp [p, MvPolynomial.coeff_monomial, hd]
  exact mem_closure_of_tendsto hp (Eventually.of_forall fun s => ⟨p s,rfl⟩)

end WithPiTopology
end CoefficientTable
end

noncomputable section
namespace CoefficientTable
variable {σ R S : Type*} [CommRing R] [CommRing S]

private def changeRing (h : R →+* S) (a : CoefficientTable σ R) : CoefficientTable σ S :=
  fun d => h (coeff d a)

/-- Applying a coefficient homomorphism respects every finite convolution. -/
def map (h : R →+* S) : CoefficientTable σ R →+* CoefficientTable σ S where
  toFun := changeRing h
  map_zero' := by
    apply ext
    intro d
    change h (coeff d 0) = coeff d 0
    simp
  map_one' := by
    classical
    apply ext
    intro d
    change h (coeff d 1) = coeff d 1
    simp [coeff_one,apply_ite h]
  map_add' a b := by
    apply ext
    intro d
    change h (coeff d (a+b)) = _
    rw [map_add, map_add, map_add]
    rfl
  map_mul' a b := by
    classical
    apply ext
    intro d
    change h (coeff d (a*b)) = _
    rw [coeff_mul, coeff_mul, map_sum]
    simp only [map_mul]
    rfl

@[simp] lemma coeff_map (h : R →+* S) (d : σ →₀ ℕ) (a : CoefficientTable σ R) :
    coeff d (map h a) = h (coeff d a) := rfl

@[simp] lemma map_C (h : R →+* S) (r : R) :
    map h (C r : CoefficientTable σ R) = C (h r) := by
  classical
  apply ext
  intro d
  simp [coeff_C,apply_ite h]

end CoefficientTable
end

/-! ## Linear substitution and composition -/

noncomputable section
namespace CoefficientTable
open Finsupp WithPiTopology
variable {σ τ υ R : Type*} [CommRing R]

/-- A change of variables fixing the origin. -/
def HasSubst (f : σ → CoefficientTable τ R) : Prop := ∀ i, constantCoeff (f i) = 0

variable {f : σ → CoefficientTable τ R} {g : τ → CoefficientTable υ R}

lemma hasSubst_of_constantCoeff_zero (h : ∀ i, constantCoeff (f i) = 0) :
    HasSubst f := h

/-- Matrix entry at target index e and source monomial d. -/
def entry (f : σ → CoefficientTable τ R) (e : τ →₀ ℕ) (d : σ →₀ ℕ) : R :=
  coeff e (d.prod fun i j => f i ^ j)

lemma entry_zero (h : HasSubst f) (d : σ →₀ ℕ) (e : τ →₀ ℕ) (he : e.degree < d.degree) :
    entry f e d = 0 := by
  classical
  have ev (s : σ →₀ ℕ) : (s.prod fun i j => f i ^ j) =
      MvPolynomial.aeval f (MvPolynomial.monomial s (1 : R)) := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
  unfold entry
  rw [ev]
  induction d using Finsupp.induction₂ generalizing e with
  | zero => simp at he
  | add_single i n s _ _ ih =>
    rw [map_add, degree_single] at he
    rw [MvPolynomial.monomial_add_single, map_mul, map_pow, MvPolynomial.aeval_X, coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hd := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hu)
    rw [map_add] at hd
    by_cases ha : u.1.degree < s.degree
    · rw [ih _ ha, zero_mul]
    · rw [coeff_eq_zero_of_lt_pow (h i) (by omega : u.2.degree < n), mul_zero]

/-- Apply each matrix row to the input coefficient vector. -/
def subst (f : σ → CoefficientTable τ R) (p : CoefficientTable σ R) : CoefficientTable τ R :=
  fun e => ∑ᶠ d, coeff d p * entry f e d

lemma coeff_subst (_h : HasSubst f) (p : CoefficientTable σ R) (e : τ →₀ ℕ) :
    coeff e (subst f p) = ∑ᶠ d, coeff d p * coeff e (d.prod fun i j => f i ^ j) := rfl

lemma subst_coe (f : σ → CoefficientTable τ R) (p : MvPolynomial σ R) :
    subst f (p : CoefficientTable σ R) = MvPolynomial.aeval f p := by
  classical
  apply CoefficientTable.ext
  intro e
  change (∑ᶠ d, coeff d (p : CoefficientTable σ R) * coeff e (d.prod fun i j => f i ^ j)) = _
  rw [finsum_eq_sum_of_support_subset _ (s:=p.support) ?_]
  · conv_rhs => rw [p.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_coe,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  · intro d hd
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro z
    exact hd (by dsimp only; rw [MvPolynomial.coeff_coe, z, zero_mul])

lemma subst_X (h : HasSubst f) (i : σ) : subst f (X i) = f i := by
  rw [← MvPolynomial.coe_X, subst_coe, MvPolynomial.aeval_X]

lemma subst_C (f : σ → CoefficientTable τ R) (x : R) : subst f (C x) = C x := by
  classical
  apply CoefficientTable.ext
  intro e
  change (∑ᶠ d, coeff d (C x) * entry f e d) = _
  rw [finsum_eq_single _ 0]
  · simp [entry,coeff_C, coeff_one, mul_ite]
  · intro d hd
    simp [coeff_C,hd]

variable [Finite σ]

lemma coeff_subst_finite (h : HasSubst f) (p : CoefficientTable σ R) (e : τ →₀ ℕ) :
    coeff e (subst f p) = ∑ d ∈ (finite_of_degree_le e.degree).toFinset,
      coeff d p * entry f e d := by
  classical
  refine finsum_eq_sum_of_support_subset _ ?_
  intro d hd
  rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  by_contra! he
  exact hd (by dsimp only; rw [entry_zero h d e he, mul_zero])

theorem continuous_subst [TopologicalSpace R] [IsTopologicalRing R] (h : HasSubst f) :
    Continuous (subst f) := by
  apply continuous_of_coeff
  intro e
  simp_rw [coeff_subst_finite h]
  exact continuous_finsetSum _ fun d _ => (continuous_coeff d).mul continuous_const

lemma constantCoeff_subst (h : HasSubst f) (p : CoefficientTable σ R) :
    constantCoeff (subst f p) = constantCoeff p := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_finite h, Finset.sum_eq_single 0]
  · simp [entry, coeff_zero_eq_constantCoeff_apply]
  · intro d _ hd
    rw [entry_zero h d _ ?_, mul_zero]
    rw [map_zero]; exact Nat.pos_of_ne_zero (mt (degree_eq_zero_iff d).mp hd)
  · simp

lemma subst_add (h : HasSubst f) (p q : CoefficientTable σ R) :
    subst f (p + q) = subst f p + subst f q := by
  apply CoefficientTable.ext
  intro e
  simp only [map_add, coeff_subst_finite h, add_mul, Finset.sum_add_distrib]

/-- Multiplication commutes with the matrix on polynomial inputs.
The equality extends by continuity in the discrete product topology. -/
lemma subst_mul (h : HasSubst f) (p q : CoefficientTable σ R) :
    subst f (p * q) = subst f p * subst f q := by
  letI : TopologicalSpace R := ⊥
  letI : DiscreteTopology R := ⟨rfl⟩
  have hc := continuous_subst h
  refine (denseRange_coe σ R).induction_on₂
    (p:=fun p q => subst f (p * q) = subst f p * subst f q)
    (isClosed_eq (hc.comp continuous_mul) ((hc.comp continuous_fst).mul
      (hc.comp continuous_snd))) ?_ p q
  intro a b
  rw [← MvPolynomial.coe_mul, subst_coe, map_mul, subst_coe, subst_coe]

def substAlgHom (h : HasSubst f) : CoefficientTable σ R →ₐ[R] CoefficientTable τ R where
  toFun := subst f
  map_one' := by simpa using subst_C f 1
  map_zero' := by simpa using subst_C f 0
  map_mul' := subst_mul h
  map_add' := subst_add h
  commutes' := subst_C f

lemma substAlgHom_apply (h : HasSubst f) (p : CoefficientTable σ R) :
    substAlgHom h p = subst f p := rfl

lemma substAlgHom_X (h : HasSubst f) (i : σ) : substAlgHom h (X i) = f i := subst_X h i

lemma subst_smul (h : HasSubst f) (r : R) (p : CoefficientTable σ R) :
    subst f (r • p) = r • subst f p := map_smul (substAlgHom h) r p

lemma subst_pow (h : HasSubst f) (p : CoefficientTable σ R) (n : ℕ) :
    subst f (p ^ n) = subst f p ^ n := map_pow (substAlgHom h) p n

/-- Two continuous substitutions agreeing on the generating variables agree
on polynomial approximations and consequently on every table. -/
lemma eq_on_variables (u v : CoefficientTable σ R →ₐ[R] CoefficientTable τ R)
    [TopologicalSpace R] [DiscreteTopology R]
    (hu : Continuous u) (hv : Continuous v) (h : ∀ i, u (X i) = v (X i)) : ⇑u = ⇑v := by
  refine (denseRange_coe σ R).equalizer hu hv ?_
  funext p
  change u (p : CoefficientTable σ R) = v (p : CoefficientTable σ R)
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C]; exact (u.commutes a).trans (v.commutes a).symm
  | add a b ha hb => rw [MvPolynomial.coe_add, map_add, map_add, ha, hb]
  | mul_X a i ha => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, ha, h]

lemma subst_self : subst (X : σ → CoefficientTable σ R) = id := by
  letI : TopologicalSpace R := ⊥
  letI : DiscreteTopology R := ⟨rfl⟩
  have h : HasSubst (X : σ → CoefficientTable σ R) := fun _ => constantCoeff_X _
  exact eq_on_variables (substAlgHom h) (AlgHom.id _ _) (continuous_subst h)
    continuous_id (subst_X h)

theorem subst_comp_subst_apply [Finite τ] (hf : HasSubst f) (hg : HasSubst g)
    (p : CoefficientTable σ R) :
    subst g (subst f p) = subst (fun i => subst g (f i)) p := by
  letI : TopologicalSpace R := ⊥
  letI : DiscreteTopology R := ⟨rfl⟩
  have hh : HasSubst (fun i => subst g (f i)) := fun i =>
    (constantCoeff_subst hg _).trans (hf i)
  refine congrFun (eq_on_variables ((substAlgHom hg).comp (substAlgHom hf))
    (substAlgHom hh) ((continuous_subst hg).comp (continuous_subst hf))
    (continuous_subst hh) ?_) p
  intro i
  rw [AlgHom.comp_apply, substAlgHom_X hf, substAlgHom_X hh]
  rfl

end CoefficientTable
end

/-! Row relabeling only involves finitely many source variables. Its action
on series is ordinary substitution of the new variables for the old. -/
noncomputable section
namespace CoefficientTable
open Finsupp
variable {σ τ υ R : Type*} [CommRing R] [Finite σ] (f : σ → τ)

lemma HasSubst.X_comp : HasSubst (X ∘ f : σ → CoefficientTable τ R) :=
  hasSubst_of_constantCoeff_zero fun i => by simp

def rename : CoefficientTable σ R →ₐ[R] CoefficientTable τ R :=
  substAlgHom (HasSubst.X_comp f)

lemma rename_eq_subst (p : CoefficientTable σ R) : rename f p = subst (X ∘ f) p :=
  substAlgHom_apply _ _

@[simp] lemma rename_C (r : R) : rename f (C r) = C r := by
  rw [rename_eq_subst, subst_C]

@[simp] lemma rename_X (i : σ) : rename f (X i : CoefficientTable σ R) = X (f i) :=
  substAlgHom_X _ _

@[simp] lemma rename_id (p : CoefficientTable σ R) : rename id p = p := by
  rw [rename_eq_subst, Function.comp_id, subst_self, id_eq]

lemma rename_rename [Finite τ] (g : τ → υ) (p : CoefficientTable σ R) :
    rename g (rename f p) = rename (g ∘ f) p := by
  simp only [rename_eq_subst, subst_comp_subst_apply (.X_comp f) (.X_comp g)]
  congr 1
  exact funext fun i => subst_X (.X_comp g) _

lemma rename_coe (p : MvPolynomial σ R) : rename f (p : CoefficientTable σ R) = p.rename f := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ h k => simp [h,k]
  | mul_X _ _ h => simp [h]

lemma rename_fiber_finite (x : τ →₀ ℕ) :
    {d : σ →₀ ℕ | d.mapDomain f = x}.Finite := by
  refine (Finsupp.finite_of_degree_eq x.degree).subset ?_
  intro d hd
  change d.mapDomain f = x at hd
  change d.degree = x.degree
  rw [← hd, degree_mapDomain]

lemma coeff_rename (p : CoefficientTable σ R) (x : τ →₀ ℕ) : coeff x (rename f p) =
    (rename_fiber_finite f x).toFinset.sum
      (fun d => coeff d p) := by
  classical
  have hx (d : σ →₀ ℕ) :
      (d.prod fun i j => (X (f i) : CoefficientTable τ R)^j) = monomial (mapDomain f d) 1 := by
    have h := rename_coe f (MvPolynomial.monomial d (1 : R))
    rw [rename_eq_subst, subst_coe, MvPolynomial.aeval_monomial, map_one, one_mul,
        MvPolynomial.rename_monomial, MvPolynomial.coe_monomial] at h
    exact h
  let s := (rename_fiber_finite f x).toFinset
  rw [rename_eq_subst, coeff_subst (.X_comp f), finsum_eq_sum_of_support_subset (s := s) _ ?_]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Set.Finite.mem_toFinset] at hd
    have h : mapDomain f d = x := hd
    simp [Function.comp_def,hx,h,coeff_monomial]
  · intro d hd
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    change mapDomain f d = x
    by_contra h
    exact hd (by simp [Function.comp_def,hx,coeff_monomial,Ne.symm h])

lemma coeff_embDomain_rename (e : σ ↪ τ) (p : CoefficientTable σ R) (x : σ →₀ ℕ) :
    coeff (embDomain e x) (rename e p) = coeff x p := by
  rw [coeff_rename, Finset.sum_eq_single_of_mem x]
  · simp [← embDomain_eq_mapDomain]
  · intro y hy hne
    simp [← embDomain_eq_mapDomain, embDomain_inj, hne] at hy

end CoefficientTable
end

/-! ## One-variable coefficient tables

Indexing one-variable coefficients by ℕ identifies them with the multivariate
construction on Unit. Polynomial inclusion is evaluation at the degree-one
table. The substitution identities below use only finitely many entries for
any specified output coefficient. -/

noncomputable section

abbrev TaylorTable (R : Type*) [CommRing R] := CoefficientTable Unit R

namespace TaylorTable

variable {R : Type*} [CommRing R]

def mk (u : ℕ → R) : TaylorTable R := fun d => u (d ())

def coeff (n : ℕ) : TaylorTable R →ₗ[R] R := CoefficientTable.coeff (Finsupp.single () n)

def X : TaylorTable R := CoefficientTable.X ()

def C : R →+* TaylorTable R := CoefficientTable.C

def constantCoeff : TaylorTable R →+* R := CoefficientTable.constantCoeff

lemma coeff_mk (n : ℕ) (u : ℕ → R) : coeff n (mk u) = u n :=
  congrArg u Finsupp.single_eq_same

lemma coeff_zero_eq_constantCoeff_apply (f : TaylorTable R) : coeff 0 f = constantCoeff f := by
  rw [coeff, Finsupp.single_zero]
  rfl

@[simp] lemma constantCoeff_X : constantCoeff (X : TaylorTable R) = 0 :=
  CoefficientTable.constantCoeff_X ()

lemma smul_eq_C_mul (f : TaylorTable R) (a : R) : a • f = C a * f :=
  CoefficientTable.smul_eq_C_mul f a

lemma coeff_X_pow (n i : ℕ) :
    coeff n ((X : TaylorTable R)^i) = if n = i then 1 else 0 := by
  simp only [coeff, X, CoefficientTable.coeff_X_pow, (Finsupp.single_injective ()).eq_iff]

lemma ext {p q : TaylorTable R} (h : ∀ n, coeff n p = coeff n q) : p = q := by
  apply CoefficientTable.ext
  intro d
  obtain ⟨n, rfl⟩ := (Finsupp.uniqueEquiv (M := ℕ) ()).symm.surjective d
  exact h n

end TaylorTable

namespace Polynomial

variable {R : Type*} [CommRing R]

private def embed (p : Polynomial R) : TaylorTable R := aeval TaylorTable.X p

instance : Coe (Polynomial R) (TaylorTable R) := ⟨embed⟩

lemma coe_add (p q : Polynomial R) :
    ((p + q : Polynomial R) : TaylorTable R) = (p : TaylorTable R) + q :=
  map_add (aeval TaylorTable.X : Polynomial R →ₐ[R] TaylorTable R) _ _

lemma coe_mul (p q : Polynomial R) :
    ((p * q : Polynomial R) : TaylorTable R) = (p : TaylorTable R) * q :=
  map_mul (aeval TaylorTable.X : Polynomial R →ₐ[R] TaylorTable R) _ _

lemma coe_pow (p : Polynomial R) (n : ℕ) :
    ((p ^ n : Polynomial R) : TaylorTable R) = (p : TaylorTable R) ^ n :=
  map_pow (aeval TaylorTable.X : Polynomial R →ₐ[R] TaylorTable R) _ _

lemma coe_C (a : R) : ((C a : Polynomial R) : TaylorTable R) = TaylorTable.C a := by
  change aeval TaylorTable.X (C a) = _
  rw [aeval_C]
  rfl

lemma coe_X : ((X : Polynomial R) : TaylorTable R) = TaylorTable.X :=
  aeval_X TaylorTable.X

lemma coeff_coe (p : Polynomial R) (n : ℕ) :
    TaylorTable.coeff n (p : TaylorTable R) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [coe_add, map_add, hp, hq, coeff_add]
  | monomial i a =>
    rw [coeff_monomial, Finsupp.single_apply, ← C_mul_X_pow_eq_monomial, coe_mul, coe_pow,
      coe_C, coe_X, ← TaylorTable.smul_eq_C_mul, map_smul, TaylorTable.coeff_X_pow, smul_eq_mul]
    by_cases h : n = i
    · simp [h]
    · simp [h, Ne.symm h]

lemma constantCoeff_coe (p : Polynomial R) :
    TaylorTable.constantCoeff (p : TaylorTable R) = p.coeff 0 := by
  rw [← TaylorTable.coeff_zero_eq_constantCoeff_apply, coeff_coe]

end Polynomial

namespace TaylorTable

variable {R : Type*} [CommRing R] {σ : Type*} {x y : CoefficientTable σ R}

/-- We evaluate a one-variable table only at inputs with zero constant term. -/
def HasSubst (x : CoefficientTable σ R) : Prop := CoefficientTable.constantCoeff x = 0

lemma HasSubst.of_constantCoeff_zero (h : CoefficientTable.constantCoeff x = 0) : HasSubst x := h

lemma HasSubst.of_constantCoeff_zero' {x : TaylorTable R} (h : constantCoeff x = 0) :
    HasSubst x := h

lemma HasSubst.add (hx : HasSubst x) (hy : HasSubst y) : HasSubst (x + y) := by
  unfold HasSubst at *
  rw [map_add, hx, hy, add_zero]

lemma HasSubst.smul' (r : R) (hx : HasSubst x) : HasSubst (r • x) := by
  unfold HasSubst at *
  rw [CoefficientTable.smul_eq_C_mul, map_mul, hx, mul_zero]

lemma HasSubst.smul_X' (r : R) : HasSubst (r • (X : TaylorTable R)) :=
  HasSubst.smul' r (of_constantCoeff_zero' constantCoeff_X)

lemma HasSubst.const (hx : HasSubst x) : CoefficientTable.HasSubst (fun _ : Unit => x) :=
  fun _ => hx

def subst (x : CoefficientTable σ R) (u : TaylorTable R) : CoefficientTable σ R :=
  CoefficientTable.subst (fun _ : Unit => x) u

lemma subst_add (hx : HasSubst x) (u v : TaylorTable R) :
    subst x (u + v) = subst x u + subst x v :=
  CoefficientTable.subst_add hx.const u v

lemma subst_smul (hx : HasSubst x) (r : R) (u : TaylorTable R) :
    subst x (r • u) = r • subst x u :=
  CoefficientTable.subst_smul hx.const r u

lemma subst_pow (hx : HasSubst x) (u : TaylorTable R) (n : ℕ) :
    subst x (u ^ n) = subst x u ^ n :=
  CoefficientTable.subst_pow hx.const u n

lemma subst_X (hx : HasSubst x) : subst x X = x :=
  CoefficientTable.subst_X hx.const ()

lemma subst_comp_subst_apply {u : TaylorTable R} (hu : HasSubst u) (hx : HasSubst x)
    (v : TaylorTable R) : subst x (subst u v) = subst (subst x u) v :=
  CoefficientTable.subst_comp_subst_apply hu.const hx.const v

lemma coeff_subst (hx : HasSubst x) (u : TaylorTable R) (d : σ →₀ ℕ) :
    CoefficientTable.coeff d (subst x u) =
      ∑ᶠ n : ℕ, (coeff n u) • CoefficientTable.coeff d (x^n) := by
  rw [subst, CoefficientTable.coeff_subst hx.const]
  symm
  apply finsum_eq_of_bijective (Finsupp.single ())
    (Finsupp.uniqueEquiv (M := ℕ) ()).symm.bijective
  intro n
  rw [Finsupp.prod_single_index (by simp), smul_eq_mul]
  rfl

lemma coeff_subst' {x : TaylorTable R} (hx : HasSubst x) (u : TaylorTable R) (n : ℕ) :
    coeff n (subst x u) = ∑ᶠ i : ℕ, (coeff i u) • coeff n (x^i) :=
  coeff_subst hx u (Finsupp.single () n)

lemma coeff_subst_finite (hx : HasSubst x) (u : TaylorTable R) (d : σ →₀ ℕ) :
    (Function.support fun n : ℕ => (coeff n u) • CoefficientTable.coeff d (x^n)).Finite := by
  refine (Finset.finite_toSet (Finset.range (d.degree + 1))).subset ?_
  intro n hn
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra h
  have hz : CoefficientTable.coeff d (x ^ n) = 0 := CoefficientTable.coeff_eq_zero_of_lt_pow hx (by omega)
  exact hn (by simp only [hz, smul_zero])

lemma subst_zero_eq_C_constantCoeff {f : TaylorTable R} :
    subst (0 : CoefficientTable σ R) f = CoefficientTable.C (constantCoeff f) := by
  apply CoefficientTable.ext
  intro d
  have hz : HasSubst (0 : CoefficientTable σ R) := map_zero _
  rw [coeff_subst hz, finsum_eq_single _ 0]
  · rw [coeff_zero_eq_constantCoeff_apply, pow_zero,
      ← map_smul, CoefficientTable.smul_eq_C_mul, mul_one]
  · intro n hn
    rw [zero_pow hn, map_zero, smul_zero]

/-- Scaling the variable multiplies its n-th coefficient by the n-th power. -/
def rescale (a : R) (u : TaylorTable R) := subst (a • (X : TaylorTable R)) u

lemma rescale_eq_subst (a : R) (u : TaylorTable R) :
    rescale a u = subst (a • (X : TaylorTable R)) u := rfl

lemma table_mul_smul (a b : R) (u : CoefficientTable σ R) :
    (a * b) • u = a • b • u := by
  simp only [CoefficientTable.smul_eq_C_mul, map_mul, mul_assoc]

lemma table_smul_add (a : R) (u v : CoefficientTable σ R) :
    a • (u + v) = a • u + a • v := by
  simp only [CoefficientTable.smul_eq_C_mul, mul_add]

@[simp] lemma table_one_smul (u : CoefficientTable σ R) : (1 : R) • u = u := by
  rw [CoefficientTable.smul_eq_C_mul, map_one, one_mul]

@[simp] lemma table_smul_zero (a : R) : a • (0 : CoefficientTable σ R) = 0 := by
  rw [CoefficientTable.smul_eq_C_mul, mul_zero]

lemma table_smul_pow (a : R) (u : TaylorTable R) (n : ℕ) :
    (a • u) ^ n = a ^ n • (u ^ n) := by
  rw [smul_eq_C_mul, smul_eq_C_mul, mul_pow, map_pow]

lemma coeff_rescale (u : TaylorTable R) (a : R) (n : ℕ) :
    coeff n (rescale a u) = a^n * coeff n u := by
  rw [rescale_eq_subst, coeff_subst' (.smul_X' a), finsum_eq_single _ n]
  · rw [table_smul_pow, map_smul, coeff_X_pow, ite_eq_left rfl, smul_eq_mul, smul_eq_mul,
      mul_one, mul_comm]
  · intro i hi
    rw [table_smul_pow, map_smul, coeff_X_pow, ite_eq_right (Ne.symm hi), smul_zero, smul_zero]

lemma rescale_one : rescale (1 : R) = ⇑(RingHom.id (TaylorTable R)) := by
  funext u
  apply TaylorTable.ext
  intro n
  rw [coeff_rescale, one_pow, one_mul, RingHom.id_apply]

end TaylorTable
end

/-! ## Counting coefficients by the first letter -/

namespace WordCount
open Finset MvPolynomial

variable {I K : Type*} [Fintype I]

/-- The number of ordered words with these letter counts. -/
noncomputable def ways (r : I →₀ ℕ) : ℕ :=
  ((∑ i, X i : MvPolynomial I ℕ) ^ r.degree).coeff r

/-- Delete the first letter. Marking the occurrences of each letter makes
the count n! in total degree n and zero in all other degrees. -/
private lemma marked (r : I →₀ ℕ) (n : ℕ) :
    (∏ i, (r i).factorial) * ((∑ i, X i : MvPolynomial I ℕ)^n).coeff r =
    if r.degree = n then n.factorial else 0 := by
  classical
  induction n generalizing r with
  | zero =>
    by_cases h : r = 0
    · simp [h]
    · simp [Finsupp.degree_eq_zero_iff, h, Ne.symm h, MvPolynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ', Finset.sum_mul, MvPolynomial.coeff_sum, Finset.mul_sum]
    have step (i : I) :
        (∏ j, (r j).factorial) *
          (X i * (∑ j, X j : MvPolynomial I ℕ)^n).coeff r =
        r i * (if r.degree = n+1 then n.factorial else 0) := by
      simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff]
      by_cases hi : r i = 0
      · simp [hi]
      let d := r - Finsupp.single i 1
      have e : r = d + Finsupp.single i 1 :=
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))).symm
      have hd : r.degree = d.degree + 1 := by
        exact (congrArg Finsupp.degree e).trans (by rw [map_add, Finsupp.degree_single])
      have hf : (∏ j, (r j).factorial) = r i * ∏ j, (d j).factorial := by
        have hr : r i = d i + 1 := by
          simpa using congrArg (fun f : I →₀ ℕ => f i) e
        rw [← Finset.mul_prod_erase univ (fun j => (r j).factorial) (mem_univ i),
          ← Finset.mul_prod_erase univ (fun j => (d j).factorial) (mem_univ i),
          hr, Nat.factorial_succ, mul_assoc]
        congr 2
        exact Finset.prod_congr rfl fun j hj => by
          simp [d, (mem_erase.mp hj).1]
      rw [ite_eq_left hi, hf, mul_assoc, ih d, hd]
      simp
    simp_rw [step]
    rw [← Finset.sum_mul, ← Finsupp.degree_eq_sum]
    split <;> simp_all [Nat.factorial_succ]

lemma spec (r : I →₀ ℕ) : (∏ i, (r i).factorial) * ways r = r.degree.factorial := by
  simpa [ways] using marked r r.degree

lemma coefficient [CommRing K] (r : I →₀ ℕ) (n : ℕ) :
    ((∑ i, X i : MvPolynomial I K)^n).coeff r =
      if r.degree = n then (ways r : K) else 0 := by
  have h := MvPolynomial.coeff_map (Nat.castRingHom K) ((∑ i, X i : MvPolynomial I ℕ)^n) r
  simp only [map_pow, map_sum, MvPolynomial.map_X] at h
  rw [h]
  by_cases e : r.degree = n
  · simp [ways,e]
  have hm := marked r n
  rw [ite_eq_right e] at hm
  have pos : 0 < ∏ i, (r i).factorial := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  rw [((mul_eq_zero.mp hm).resolve_left pos.ne'), map_zero, ite_eq_right e]

end WordCount
