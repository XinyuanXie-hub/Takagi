import Takagi.Transfer

/-!
# A finite real matrix criterion and an unconditional linear bound

For each N ≥ 1, form the N × N matrix T with T(i,k) counting the occurrences of
k in the list ⌊i/1⌋, …, ⌊i/i⌋. Then T X = 1. In the dual test below,
the least constant bounding |∑ y| by the ℓ¹ norm of Tᵀy equals
max_{1 ≤ k ≤ N} |X k|. The criterion itself uses only finite sums, absolute
values and the explicit quotient counts. No inversion appears in its statement.

The second argument bounds the increments of X by splitting a sum along
the fibers of a least common multiple. This gives the claimed exponent
unconditionally for ε ≥ 1/2.
-/

noncomputable section
open Filter Asymptotics Finset
namespace Takagi

/-- Entry (i,k) of the lower triangular matrix of quotient counts. -/
def quotientCount (i k : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 i, if i / d = k then (1 : ℝ) else 0

/-- The transpose of the quotient count matrix acting on a real test vector. -/
def transposeCount (N : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 N, y i * quotientCount i k

lemma transpose_pairing (N : ℕ) (y f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 N, transposeCount N y k * f k) =
      ∑ i ∈ Icc 1 N, y i * ∑ d ∈ Icc 1 i, f (i / d) := by
  simp only [transposeCount, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum]
  congr 1
  simp only [quotientCount, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
  have hk : i / d ∈ Icc 1 N :=
    mem_Icc.mpr ⟨(Nat.one_le_div_iff hd₁).mpr hd₂,
      (Nat.div_le_self i d).trans (mem_Icc.mp hi).2⟩
  simp [ite_mul, hk]

lemma transpose_total (N : ℕ) (y : ℕ → ℝ) :
    (∑ k ∈ Icc 1 N, transposeCount N y k * X k) = ∑ i ∈ Icc 1 N, y i := by
  rw [transpose_pairing]
  exact sum_congr rfl fun i hi => by rw [X_equation i (mem_Icc.mp hi).1, mul_one]

/-- Forward substitution realizes every coordinate evaluation as a row combination. -/
private lemma row_combination (N n : ℕ) (hn : n ∈ Icc 1 N) :
    ∃ y : ℕ → ℝ, ∀ f : ℕ → ℝ,
      (∑ i ∈ Icc 1 N, y i * ∑ d ∈ Icc 1 i, f (i / d)) = f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hn
    have recs (d : ℕ) : ∃ z : ℕ → ℝ, d ∈ Icc 2 n → ∀ f : ℕ → ℝ,
        (∑ i ∈ Icc 1 N, z i * ∑ q ∈ Icc 1 i, f (i / q)) = f (n / d) := by
      by_cases hd : d ∈ Icc 2 n
      · obtain ⟨hd₂, hd₃⟩ := mem_Icc.mp hd
        obtain ⟨z, hz⟩ := ih (n / d) (Nat.div_lt_self hpos hd₂)
          (mem_Icc.mpr ⟨(Nat.one_le_div_iff (by omega : 0 < d)).mpr hd₃,
            (Nat.div_le_self n d).trans hle⟩)
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h => (hd h).elim⟩
    choose z hz using recs
    refine ⟨fun i => (if i = n then 1 else 0) - ∑ d ∈ Icc 2 n, z d i, fun f => ?_⟩
    simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', ite_eq_left hn,
      sum_mul]
    rw [sum_comm (s := Icc 1 N) (t := Icc 2 n),
      sum_congr rfl (fun d hd => hz d hd f)]
    have hs : Icc 1 n = insert 1 (Icc 2 n) := by ext d; simp; omega
    rw [hs, sum_insert (by simp), Nat.div_one, add_sub_cancel_right]

/-- Sharp duality for each finite matrix, with no loss depending on its dimension. -/
theorem quotient_duality (N : ℕ) (B : ℝ) :
    (∀ n ∈ Icc 1 N, |X n| ≤ B) ↔
      (∀ y : ℕ → ℝ, |∑ i ∈ Icc 1 N, y i| ≤ B * ∑ k ∈ Icc 1 N, |transposeCount N y k|) := by
  constructor
  · intro h y
    rw [← transpose_total, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (h k hk) (abs_nonneg _)
  · intro h n hn
    obtain ⟨y, hy⟩ := row_combination N n hn
    have delta (k : ℕ) : transposeCount N y k = if n = k then 1 else 0 := by
      exact hy (fun t => if t = k then 1 else 0)
    have test := h y
    rw [← transpose_total, transpose_pairing, hy] at test
    simpa [delta, apply_ite abs, hn] using test

/-- A criterion in terms of real finite-dimensional linear inequalities alone. -/
theorem farey_iff_dual (ε : ℝ) (hε : 0 ≤ ε) :
    ((fun N => (∑ ρ ∈ F N, τ ρ) - #(F N) * (∫ x in (0 : ℝ)..1, τ x)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε))) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (y : ℕ → ℝ),
      |∑ i ∈ Icc 1 N, y i| ≤ C * (N : ℝ)^(1/2 + ε) * ∑ k ∈ Icc 1 N, |transposeCount N y k| := by
  rw [farey_iff_triangular ε hε]
  constructor
  · intro h
    obtain ⟨C, hc, hb⟩ := uniform_bound (u := X) (by positivity) h
    refine ⟨C, hc, fun N => (quotient_duality _ _).mp fun n hn => ?_⟩
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    exact (hb n hn₁).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn₂) (by positivity)) hc)
  · rintro ⟨C, -, h⟩
    refine isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/2 + ε))]
    exact (quotient_duality _ _).mpr (h n) n (mem_Icc.mpr ⟨hn, le_rfl⟩)

/-! ## A bound for the increments from the same triangular system -/

def jump (k : ℕ) := X k - X (k - 1)

lemma sum_jump (n : ℕ) : (∑ k ∈ Icc 1 n, jump k) = X n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, jump, Nat.succ_sub_one, add_sub_cancel]

/-- Differentiate the quotient equation by grouping pairs according to their product. -/
private lemma jump_sums (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, ∑ k ∈ n.divisors, jump k) = 1 := by
  rw [← X_equation N hN]
  conv_rhs => arg 2; ext d; rw [← sum_jump]
  symm
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.1 * x.2, x.2⟩)
    (fun y => ⟨y.1 / y.2, y.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,k⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd, -⟩, hk, h⟩ := h
    have hpos : 0 < d*k := Nat.mul_pos hd hk
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm] at h
    exact ⟨⟨hpos, h⟩, dvd_mul_left _ _, hpos.ne'⟩
  · rintro ⟨n,k⟩ h
    obtain ⟨hn,hk⟩ := mem_sigma.mp h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    have hp := Nat.pos_of_mem_divisors hk
    have hd := Nat.dvd_of_mem_divisors hk
    have hq := (Nat.one_le_div_iff hp).mpr (Nat.le_of_dvd h₁ hd)
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq, (Nat.div_le_self _ _).trans h₂⟩,
      mem_Icc.mpr ⟨hp, (Nat.le_div_iff_mul_le hq).mpr ?_⟩⟩
    rwa [Nat.mul_div_cancel' hd]
  · rintro ⟨d,k⟩ h
    have hp := (mem_Icc.mp (mem_sigma.mp h).2).1
    simp [Nat.mul_div_cancel _ hp]
  · rintro ⟨n,k⟩ h
    simp [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_sigma.mp h).2)]

lemma jump_cancel (n : ℕ) (hn : 1 < n) :
    (∑ k ∈ n.divisors, jump k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := jump_sums (m+1) (by omega)
  rw [sum_Icc_succ_top (by omega), jump_sums m (by omega), add_eq_left] at h
  exact h

@[simp] lemma jump_zero : jump 0 = 0 := by simp [jump]

lemma sum_jump_divisors (n : ℕ) :
    (∑ k ∈ n.divisors, jump k) = if n = 1 then 1 else 0 := by
  rcases n with _ | _ | n
  · simp
  · simpa using jump_sums 1 le_rfl
  · rw [jump_cancel _ (by omega), ite_eq_right (by omega)]

/-- Group the zero sum by the value of lcm(a,k). The contributions at
all smaller levels vanish by induction, so the top level also vanishes. -/
private lemma jump_fiber (a : ℕ) (ha : 1 < a) (n : ℕ) (hn : 0 < n) (hd : a ∣ n) :
    (∑ k ∈ n.divisors with Nat.lcm a k = n, jump k) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := jump_cancel n (ha.trans_le (Nat.le_of_dvd hn hd))
    have hmap (k : ℕ) (hk : k ∈ n.divisors) : Nat.lcm a k ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.lcm_dvd hd (Nat.dvd_of_mem_divisors hk), hn.ne'⟩
    rw [← sum_fiberwise_of_maps_to hmap jump,
      sum_eq_single_of_mem n (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩)] at h
    · exact h
    intro m hm hne
    have hmd := Nat.dvd_of_mem_divisors hm
    have hmp := Nat.pos_of_mem_divisors hm
    by_cases hm' : a ∣ m
    · have he : n.divisors.filter (fun k => Nat.lcm a k = m) =
          m.divisors.filter (fun k => Nat.lcm a k = m) := by
        ext k
        simp only [mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨-, hk⟩
          exact ⟨⟨hk ▸ Nat.dvd_lcm_right a k, hmp.ne'⟩, hk⟩
        · rintro ⟨⟨hk, -⟩, heq⟩
          exact ⟨⟨hk.trans hmd, hn.ne'⟩, heq⟩
      rw [he]
      exact ih m (lt_of_le_of_ne (Nat.le_of_dvd hn hmd) hne) hmp hm'
    · exact sum_eq_zero fun k hk =>
        (hm' ((mem_filter.mp hk).2 ▸ Nat.dvd_lcm_left a k)).elim

/-- Each jump has size at most one. Taking the smallest nontrivial divisor a
ensures the top fiber contains at most one index besides n itself. -/
theorem X_step_bound (n : ℕ) : |X n - X (n-1)| ≤ 1 := by
  change |jump n| ≤ 1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n
      · simp [jump]
      · have h : X 1 = 1 := by simpa using X_equation 1 le_rfl
        simp [jump, h]
    have hn₀ : 0 < n := by omega
    have hex : ∃ a : ℕ, 1 < a ∧ a ∣ n := ⟨n, by omega, dvd_refl n⟩
    let a := Nat.find hex
    have ha : 1 < a := (Nat.find_spec hex).1
    have hd : a ∣ n := (Nat.find_spec hex).2
    have hp : 0 < a := by omega
    have h := jump_fiber a ha n hn₀ hd
    rw [← Nat.insert_self_properDivisors hn₀.ne', filter_insert,
      ite_eq_left (Nat.lcm_eq_right hd), sum_insert (by simp)] at h
    let S := n.properDivisors.filter fun k => Nat.lcm a k = n
    have key (k : ℕ) (hk : k ∈ S) : a * k = n := by
      obtain ⟨hk, he⟩ := mem_filter.mp hk
      have hg : Nat.gcd a k = 1 := by
        have hg₁ := Nat.gcd_pos_of_pos_left k hp
        by_contra hne
        have hl : a ≤ Nat.gcd a k := Nat.find_min' hex
          ⟨by omega, (Nat.gcd_dvd_left a k).trans hd⟩
        have hak := Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.gcd_le_left k hp) hl)
        rw [Nat.lcm_eq_right hak] at he
        exact (Nat.mem_properDivisors.mp hk).2.ne he
      rw [← Nat.gcd_mul_lcm a k, hg, one_mul, he]
    rw [eq_neg_of_add_eq_zero_left h, abs_neg]
    by_cases hs : S.Nonempty
    · obtain ⟨k,hk⟩ := hs
      rw [sum_eq_single_of_mem k hk]
      · exact ih k (Nat.mem_properDivisors.mp (mem_filter.mp hk).1).2
      · intro j hj hne
        exact (hne (Nat.mul_left_cancel hp ((key j hj).trans (key k hk).symm))).elim
    · change |∑ k ∈ S, jump k| ≤ 1
      simp [not_nonempty_iff_eq_empty.mp hs]

theorem X_linear (n : ℕ) : |X n| ≤ n := by
  rw [← sum_jump]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => X_step_bound k).trans ?_)
  simp

/-- Unconditional range given by the linear estimate. -/
theorem farey_of_half_le (ε : ℝ) (hε : 1 / 2 ≤ ε) :
    (fun N => (∑ ρ ∈ F N, τ ρ) - #(F N) * (∫ x in (0 : ℝ)..1, τ x)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε)) := by
  apply (farey_iff_triangular ε (by linarith)).2
  refine isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/2 + ε))]
  exact (X_linear n).trans (Real.self_le_rpow_of_one_le (by exact_mod_cast hn) (by linarith))

end Takagi
