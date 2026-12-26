import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A real-variable criterion for the Takagi discrepancy

This adapts the TakagiLinear section of Solution.lean. The function and grids below
are the definitions from Challenge.lean. The criterion uses the same Mathlib import.

The sum over a uniform grid has an exact error depending only on its odd part.
Counting repeated points gives an invertible triangular system. Halving the scale
then cancels all even grids. A single finite estimate on the remaining odd grids
yields both pointwise comparisons, with constants 4 and 20. In particular
`farey_iff_triangular` preserves the exponent even at the endpoint ε = 0.
-/

noncomputable section
open Filter Asymptotics Finset

namespace Takagi

def τ (x : ℝ) : ℝ :=
  ∑' n : ℕ, |2 ^ n * x - round (2 ^ n * x)| / 2 ^ n

def F (N : ℕ) : Finset ℝ :=
  (Icc 1 N).biUnion fun q => (range q).image fun p : ℕ => (p : ℝ) / q

/-- Centered sum over the grid of denominator q, with repetitions across grids allowed. -/
def grid (q : ℕ) : ℝ := ∑ p ∈ range q, (τ ((p : ℝ) / q) - 1/2)

/-- Centered sum over the union, with repeated points counted once. -/
def err (N : ℕ) : ℝ := ∑ ρ ∈ F N, (τ ρ - 1/2)

@[simp] lemma err_zero : err 0 = 0 := by simp [err, F]

open intervalIntegral

/-! ## Continuity, self-similarity and mean -/

lemma tau_term_bound (n : ℕ) (x : ℝ) :
    |2 ^ n * x - round (2 ^ n * x)| / 2 ^ n ≤ (1/2 : ℝ) ^ n := by
  rw [div_pow, one_pow]
  exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) (by positivity)

lemma tau_summable (x : ℝ) :
    Summable fun n : ℕ => |2 ^ n * x - round (2 ^ n * x)| / 2 ^ n :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => tau_term_bound n x)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

lemma tau_rec (x : ℝ) : τ x = |x - round x| + τ (2*x)/2 := by
  unfold τ
  rw [(tau_summable x).tsum_eq_zero_add, ← tsum_div_const]
  simp only [pow_zero, one_mul, div_one]
  congr 1
  apply tsum_congr
  intro i
  rw [pow_succ, mul_assoc, div_div]

lemma tau_period (x : ℝ) (k : ℤ) : τ (x+k) = τ x := by
  unfold τ
  apply tsum_congr
  intro i
  have h : (2 : ℝ)^i * k = ((2^i * k : ℤ) : ℝ) := by push_cast; rfl
  rw [mul_add, h, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

lemma tent_continuous : Continuous (fun x : ℝ => |x - round x|) := by
  have h (x y : ℝ) : |x - round x| ≤ |x - y| + |y - round y| :=
    (round_le _ (round y)).trans (abs_sub_le _ _ _)
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have h' := h y x
  rw [abs_sub_comm y x] at h'
  exact abs_le.mpr ⟨by linarith, by linarith [h x y]⟩

lemma tau_continuous : Continuous τ := by
  unfold τ
  refine continuous_tsum (fun n => ?_)
    (summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)) ?_
  · exact (tent_continuous.comp (continuous_const.mul continuous_id)).div_const _
  · intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact tau_term_bound n x

lemma tent_integral : (∫ x in (0:ℝ)..1, |x - round x|) = 1/4 := by
  have hl : (∫ x in (0:ℝ)..1/2, |x - round x|) = ∫ x in (0:ℝ)..1/2, x := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have h : round x = 0 := round_eq_zero_iff.mpr ⟨by linarith [hx.1], hx.2⟩
    simp [h, abs_of_pos hx.1]
  have hr : (∫ x in (1:ℝ)/2..1, |x - round x|) = ∫ x in (1:ℝ)/2..1, 1-x := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have h : round x = 1 := round_eq_iff.mpr (by
      simp only [Int.cast_one, Set.mem_Ico]
      constructor <;> linarith [hx.1, hx.2])
    simp [h, abs_of_neg (sub_neg.mpr hx.2)]
  have reflection (a b : ℝ) :
      (∫ x in a..b, a + b - x) = ∫ x in a..b, x := by
    simpa using (integral_comp_sub_left (a := a) (b := b) (fun x : ℝ => x) (a+b))
  have half := reflection 0 (1/2)
  rw [integral_sub (continuous_const.intervalIntegrable 0 (1/2)) ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable 0 (1/2)),
      integral_const, smul_eq_mul] at half
  have other := integral_comp_sub_left (a := 1/2) (b := 1) (fun x : ℝ => x) 1
  rw [sub_self, show (1:ℝ) - 1/2 = 1/2 by norm_num] at other
  rw [← integral_add_adjacent_intervals (tent_continuous.intervalIntegrable 0 (1/2))
    (tent_continuous.intervalIntegrable (1/2) 1), hl, hr, other]
  linarith

theorem tau_integral : (∫ x in (0 : ℝ)..1, τ x) = 1/2 := by
  have shift := integral_comp_add_right (a := 0) (b := 1) τ 1
  have hp (x : ℝ) : τ (x + 1) = τ x := by simpa using tau_period x 1
  simp only [hp, zero_add] at shift
  have two := integral_comp_mul_left (a := 0) (b := 1) τ (c := 2) (by norm_num)
  rw [mul_zero, mul_one, smul_eq_mul, show (2:ℝ) = 1 + 1 by norm_num,
    ← integral_add_adjacent_intervals (tau_continuous.intervalIntegrable 0 1)
      (tau_continuous.intervalIntegrable 1 (1+1)), ← shift] at two
  rw [show (1:ℝ) + 1 = 2 by norm_num] at two
  have c : Continuous (fun x : ℝ => τ (2*x) / 2) :=
    (tau_continuous.comp (continuous_const.mul continuous_id)).div_const _
  have h : (∫ x in (0:ℝ)..1, τ x) = ∫ x in (0:ℝ)..1, |x - round x| + τ (2*x) / 2 :=
    integral_congr fun x _ => tau_rec x
  rw [integral_add (tent_continuous.intervalIntegrable 0 1) (c.intervalIntegrable 0 1),
    integral_div, tent_integral, two] at h
  linarith

lemma farey_error (n : ℕ) :
    (∑ ρ ∈ F n, τ ρ) - #(F n) * (∫ x in (0 : ℝ)..1, τ x) = err n := by
  rw [tau_integral, err, sum_sub_distrib, sum_const, nsmul_eq_mul]

/-! ## The distance function on a uniform grid -/

/-- The two halves of the grid pair to give a constant sum. -/
private lemma tent_pairs (q : ℕ) :
    (∑ p ∈ range q, min p (q - p)) = (q / 2) * ((q + 1) / 2) := by
  rcases q.even_or_odd with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [sum_range_add, ← sum_add_distrib,
        show (m + m) / 2 = m by omega, show (m + m + 1) / 2 = m by omega]
    calc
      _ = ∑ _ ∈ range m, m := by
        apply sum_congr rfl
        intro p hp
        simp only [mem_range] at hp
        omega
      _ = _ := by simp
  · rw [two_mul, sum_range_succ', Nat.min_eq_left (Nat.zero_le _), add_zero,
        sum_range_add, ← sum_add_distrib, show (m + m + 1) / 2 = m by omega,
        show (m + m + 1 + 1) / 2 = m + 1 by omega]
    calc
      _ = ∑ _ ∈ range m, (m + 1) := by
        apply sum_congr rfl
        intro p hp
        simp only [mem_range] at hp
        omega
      _ = _ := by simp

theorem tent_sum (q : ℕ) (hq : 0 < q) :
    (∑ p ∈ range q, |(p : ℝ) / q - round ((p : ℝ) / q)|) =
      (q : ℝ)/4 - (if Odd q then 1 / (4 * (q : ℝ)) else 0) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    _ = ((∑ p ∈ range q, min p (q - p) : ℕ) : ℝ) / q := by
      rw [Nat.cast_sum, sum_div]
      apply sum_congr rfl
      intro p hp
      rw [abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt (mem_range.mp hp)]
    _ = _ := by
      rw [tent_pairs]
      rcases q.even_or_odd with he | ho
      · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
        obtain ⟨m, rfl⟩ := he
        rw [show (m + m) / 2 = m by omega, show (m + m + 1) / 2 = m by omega]
        push_cast
        field_simp
        ring
      · rw [ite_eq_left ho]
        obtain ⟨m, rfl⟩ := ho
        rw [show (2*m + 1) / 2 = m by omega, show (2*m + 1 + 1) / 2 = m + 1 by omega]
        push_cast
        field_simp
        ring

/-! ## Exact dyadic grid error -/

private lemma grid_rec (q : ℕ) (hq : 0 < q) :
    grid q = (∑ p ∈ range q, (τ (2 * ((p : ℝ) / q)) - 1/2)) / 2 -
    (if Odd q then 1 / (4 * (q : ℝ)) else 0) := by
  calc
    grid q = ∑ p ∈ range q,
        ((|(p : ℝ) / q - round ((p : ℝ) / q)| - 1/4) +
        (τ (2 * ((p : ℝ) / q)) - 1/2) / 2) := by
      apply sum_congr rfl
      intro p hp
      rw [tau_rec]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, tent_sum q hq, sum_const,
        card_range, nsmul_eq_mul, ← sum_div]
      ring

private lemma grid_odd (m : ℕ) (hm : Odd m) :
    (∑ p ∈ range m, (τ (2 * ((p : ℝ) / m)) - 1/2)) = grid m := by
  let f := fun p : ℕ => 2 * p % m
  have hi : Set.InjOn f ↑(range m) := by
    intro p hp r hr h
    have hmod : 2 * p ≡ 2 * r [MOD m] := h
    have hc : Nat.Coprime m 2 := (Nat.coprime_two_left.mpr hm).symm
    exact (Nat.ModEq.cancel_left_of_coprime hc hmod).eq_of_lt_of_lt
      (mem_range.mp hp) (mem_range.mp hr)
  have he : (range m).image f = range m := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).ge
    intro y hy
    obtain ⟨p, _, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ hm.pos)
  unfold grid
  conv_rhs => rw [← he, sum_image hi]
  apply sum_congr rfl
  intro p _
  have hpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
  have heq : 2 * ((p : ℝ) / m) =
      (f p : ℝ) / m + (((2 * p / m : ℕ) : ℤ) : ℝ) := by
    have hadd : (f p : ℝ) + m * ((2 * p / m : ℕ) : ℝ) = 2 * p := by
      exact_mod_cast Nat.mod_add_div (2*p) m
    rw [Int.cast_natCast, ← mul_div_assoc, ← hadd, add_div,
      mul_div_cancel_left₀ _ hpos]
  rw [heq, tau_period]

private lemma grid_even (m : ℕ) (hm : 0 < m) :
    (∑ p ∈ range (2*m), (τ (2 * ((p : ℝ) / (↑(2*m : ℕ)))) - 1/2)) =
    grid m + grid m := by
  rw [show 2*m = m+m by omega, sum_range_add]
  have hpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hd : ((m+m : ℕ) : ℝ) = 2 * m := by rw [Nat.cast_add]; ring
  have hh (p : ℕ) : 2 * ((p : ℝ) / (2 * m)) = (p : ℝ) / m := by
    field_simp
  congr 1
  · apply sum_congr rfl
    intro p _
    rw [hd, hh]
  · apply sum_congr rfl
    intro p _
    rw [hd, hh]
    have hs : ((m+p : ℕ) : ℝ) / m = (p : ℝ) / m + ((1 : ℤ) : ℝ) := by
      rw [Nat.cast_add, add_div, div_self hpos, add_comm, Int.cast_one]
    rw [hs, tau_period]

theorem grid_exact (a m : ℕ) (hm : Odd m) :
    grid (2^a * m) = -1 / (2 * (m : ℝ)) := by
  induction a with
  | zero =>
    rw [pow_zero, one_mul]
    have h := grid_rec m hm.pos
    rw [grid_odd m hm, ite_eq_left hm] at h
    have hp : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
    field_simp at h ⊢
    linarith
  | succ a ih =>
    have hp := Nat.mul_pos (pow_pos (by decide : 0 < 2) a) hm.pos
    have he : ¬ Odd (2 * (2^a * m)) := by simp [Nat.odd_iff]
    rw [pow_succ', mul_assoc, grid_rec _ (Nat.mul_pos (by decide) hp),
      ite_eq_right he, grid_even _ hp, ih]
    ring

/-! ## Counting overlaps of uniform grids -/

private def points (q : ℕ) : Finset ℝ :=
  (range q).image fun p : ℕ => (p : ℝ) / q

private lemma same_point {p q a b : ℕ} (hq : 0 < q) (hb : 0 < b) :
    (p : ℝ) / q = (a : ℝ) / b ↔ p * b = a * q := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

private lemma reduced {N : ℕ} {x : ℝ} (hx : x ∈ F N) :
    ∃ a b : ℕ, a < b ∧ a.Coprime b ∧ x = (a : ℝ) / b := by
  obtain ⟨q, hq, hx'⟩ := mem_biUnion.mp hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx'
  have hq' : 0 < q := (mem_Icc.mp hq).1
  have hg := Nat.gcd_pos_of_pos_right p hq'
  have hlt := Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right p q) (mem_range.mp hp)
  refine ⟨_, _, hlt, Nat.coprime_div_gcd_div_gcd hg, ?_⟩
  apply (same_point hq' (Nat.zero_lt_of_lt hlt)).mpr
  apply Nat.mul_right_cancel hg
  rw [Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right p q), Nat.mul_right_comm,
    Nat.div_mul_cancel (Nat.gcd_dvd_left p q)]

private lemma reduced_dvd {a b q : ℕ} (hab : a < b) (hc : a.Coprime b) (hq : 0 < q)
    (hx : (a : ℝ) / b ∈ points q) : b ∣ q := by
  obtain ⟨p, _, he⟩ := mem_image.mp hx
  apply hc.symm.dvd_of_dvd_mul_left
  rw [← (same_point hq (Nat.zero_lt_of_lt hab)).mp he]
  exact dvd_mul_left _ _

private lemma point_count (N : ℕ) {x : ℝ} (hx : x ∈ F N) (y : ℝ) :
    (∑ d ∈ Icc 1 N with x ∈ F (N / d), y) =
      ∑ q ∈ Icc 1 N with x ∈ points q, y := by
  obtain ⟨a, b, hab, hc, rfl⟩ := reduced hx
  have hb := Nat.zero_lt_of_lt hab
  refine sum_bij (fun d _ => b * d) ?_ (fun _ _ _ _ h => Nat.mul_left_cancel hb h) ?_
    (fun _ _ => rfl)
  · intro d hd
    obtain ⟨hd', hx'⟩ := mem_filter.mp hd
    have hdpos : 0 < d := (mem_Icc.mp hd').1
    obtain ⟨q, hq, h⟩ := mem_biUnion.mp hx'
    obtain ⟨hqpos, hqle⟩ := mem_Icc.mp hq
    have hdvd := reduced_dvd hab hc hqpos h
    have hbd := (Nat.le_div_iff_mul_le hdpos).mp ((Nat.le_of_dvd hqpos hdvd).trans hqle)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hb hdpos, hbd⟩,
      mem_image.mpr ⟨a * d, mem_range.mpr (Nat.mul_lt_mul_of_pos_right hab hdpos), ?_⟩⟩
    exact (same_point (Nat.mul_pos hb hdpos) hb).mpr (by ac_rfl)
  · intro q hq
    obtain ⟨hq', hx'⟩ := mem_filter.mp hq
    obtain ⟨hqpos, hqle⟩ := mem_Icc.mp hq'
    obtain ⟨d, rfl⟩ := reduced_dvd hab hc hqpos hx'
    have hdpos : 0 < d := Nat.pos_of_mul_pos_left hqpos
    have hdle := (Nat.le_of_dvd hqpos (dvd_mul_left d b)).trans hqle
    refine ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, hdle⟩, ?_⟩, rfl⟩
    exact mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨hb, (Nat.le_div_iff_mul_le hdpos).mpr hqle⟩,
      mem_image.mpr ⟨a, mem_range.mpr hab, rfl⟩⟩

private lemma extend_points {s t : Finset ℝ} (h : s ⊆ t) (f : ℝ → ℝ) :
    (∑ x ∈ s, f x) = ∑ x ∈ t, if x ∈ s then f x else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]

/-- Count each reduced fraction of denominator b once for every multiple of b up to N. -/
theorem farey_grid (N : ℕ) :
    (∑ d ∈ Icc 1 N, err (N / d)) = ∑ q ∈ Icc 1 N, grid q := by
  have left (d : ℕ) : F (N / d) ⊆ F N := by
    intro x hx
    obtain ⟨q, hq, h⟩ := mem_biUnion.mp hx
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hq
    exact mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hpos, hle.trans (Nat.div_le_self _ _)⟩, h⟩
  have right (q : ℕ) (hq : q ∈ Icc 1 N) : points q ⊆ F N :=
    fun _ hx => mem_biUnion.mpr ⟨q, hq, hx⟩
  let f : ℝ → ℝ := fun x => τ x - 1/2
  calc
    _ = ∑ d ∈ Icc 1 N, ∑ x ∈ F N, if x ∈ F (N / d) then f x else 0 :=
      sum_congr rfl (fun d _ => extend_points (left d) f)
    _ = ∑ q ∈ Icc 1 N, ∑ x ∈ F N, if x ∈ points q then f x else 0 := by
      rw [sum_comm, sum_comm (s := Icc 1 N)]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter, ← sum_filter]
      exact point_count N hx (f x)
    _ = _ := by
      refine sum_congr rfl fun q hq => ?_
      rw [← extend_points (right q hq) f]
      unfold points grid
      apply sum_image
      intro i hi j hj h
      have hqpos : 0 < q := (mem_Icc.mp hq).1
      exact Nat.cast_injective (R := ℝ) ((div_left_inj₀ (by positivity : (q : ℝ) ≠ 0)).mp h)

/-! ## A triangular system with positive integer indices -/

/-- The d = 1 term is on the diagonal, with coefficient one. -/
def X (n : ℕ) : ℝ :=
  if h : n = 0 then 0 else
    1 - ∑ d ∈ (Icc 2 n).attach, X (n / d.val)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (mem_Icc.mp d.property).1

@[simp] theorem X_zero : X 0 = 0 := by rw [X, dite_eq_left rfl]

theorem X_equation (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ Icc 1 n, X (n / d)) = 1 := by
  have hs : Icc 1 n = insert 1 (Icc 2 n) := by
    ext d
    simp only [mem_Icc, mem_insert]
    omega
  rw [hs, sum_insert (by simp), Nat.div_one]
  have hx : X n = 1 - ∑ d ∈ Icc 2 n, X (n / d) := by
    conv_lhs => rw [X, dite_eq_right (by omega)]
    rw [sum_attach (Icc 2 n) (fun d => X (n / d))]
  rw [hx, sub_add_cancel]

/-- Exchange the two positive coordinates under the hyperbola d q ≤ N. -/
lemma swap_hyperbola (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ Icc 1 N, ∑ q ∈ Icc 1 (N / d), f d q) =
      ∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / q), f d q := by
  rw [sum_sigma', sum_sigma']
  have swap (d q : ℕ) (h : (1 ≤ d ∧ d ≤ N) ∧ 1 ≤ q ∧ q ≤ N / d) :
      (1 ≤ q ∧ q ≤ N) ∧ 1 ≤ d ∧ d ≤ N / q := by
    obtain ⟨⟨hd,_⟩, hq, hmul⟩ := h
    rw [Nat.le_div_iff_mul_le hd] at hmul
    rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm d q]
    exact ⟨⟨hq, (Nat.le_mul_of_pos_right q hd).trans hmul⟩, hd, hmul⟩
  refine sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩)
    ?_ ?_ (by intros; rfl) (by intros; rfl) (by intros; rfl)
  all_goals
    rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_Icc] at h ⊢
    exact swap i j h

/-- The term d = 1 determines the next value once all smaller values agree. -/
lemma quotient_sum_unique (u v : ℕ → ℝ) (h₀ : u 0 = v 0)
    (h : ∀ n, (∑ d ∈ Icc 1 n, u (n / d)) = ∑ d ∈ Icc 1 n, v (n / d))
    (N : ℕ) : u N = v N := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · exact hn.symm ▸ h₀
    have hsum : (∑ d ∈ Icc 1 n, (u (n / d) - v (n / d))) = 0 := by
      rw [sum_sub_distrib, h n, sub_self]
    rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn⟩)] at hsum
    · simpa using sub_eq_zero.mp hsum
    · intro d hd hne
      have hd₁ := (mem_Icc.mp hd).1
      exact sub_eq_zero.mpr (ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)))

/-- A solution of the unit equation gives the inverse of the quotient sum. -/
theorem invert_linear (err grid : ℕ → ℝ)
    (farey_grid : ∀ N, (∑ d ∈ Icc 1 N, err (N / d)) = ∑ q ∈ Icc 1 N, grid q)
    (zero : err 0 = 0) (X : ℕ → ℝ)
    (hx : ∀ n : ℕ, 1 ≤ n → (∑ d ∈ Icc 1 n, X (n / d)) = 1) (N : ℕ) :
    err N = ∑ q ∈ Icc 1 N, grid q * X (N / q) := by
  refine quotient_sum_unique err (fun n => ∑ q ∈ Icc 1 n, grid q * X (n / q))
    (by simp [zero]) ?_ N
  intro n
  rw [farey_grid n, swap_hyperbola n (fun d q => grid q * X (n / d / q))]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq₁, hqn⟩ := mem_Icc.mp hq
  have hpos : 1 ≤ n / q := (Nat.le_div_iff_mul_le hq₁).mpr (by simpa using hqn)
  simp_rw [Nat.div_div_eq_div_mul, Nat.mul_comm _ q, ← Nat.div_div_eq_div_mul]
  rw [← mul_sum, hx _ hpos, mul_one]

theorem invert (N : ℕ) :
    err N = ∑ q ∈ Icc 1 N, grid q * X (N / q) :=
  invert_linear err grid farey_grid err_zero X X_equation N

/-! ## Bounds for a finite weighted sum -/

/-- Enlarge the asymptotic constant to cover the finite initial segment. -/
lemma uniform_bound {u : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hu : (fun n : ℕ => u n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |u n| ≤ C * (n : ℝ) ^ s := by
  obtain ⟨c, hc, hb⟩ := isBigO_iff'.mp hu
  obtain ⟨k, hk⟩ := eventually_atTop.1 hb
  let B := ∑ i ∈ range k, |u i|
  have hB : 0 ≤ B := sum_nonneg (fun i _ => abs_nonneg (u i))
  refine ⟨c + B, by positivity, fun n hn => ?_⟩
  by_cases hn' : k ≤ n
  · have hb' := hk n hn'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^s)] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
  · have hnB : |u n| ≤ B :=
      single_le_sum (f := fun i => |u i|) (fun i _ => abs_nonneg _) (mem_range.mpr (by omega))
    exact (hnB.trans (le_add_of_nonneg_left hc.le)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hn) hs))

/-- The square root in the denominator supplies the weight from the grid estimate. -/
lemma quotient_weight {u : ℕ → ℝ} {s C : ℝ} (hs : 1/2 ≤ s) (hC : 0 ≤ C)
    (N q : ℕ) (hpos : 1 ≤ q)
    (hb : |u (N / q)| ≤ C * ((N / q : ℕ) : ℝ)^s) :
    |u (N / q)| ≤ C * (N : ℝ)^s / Real.sqrt q := by
  have hpos' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpos
  have hs' : 0 ≤ s := le_trans (by norm_num) hs
  have hd : ((N / q : ℕ) : ℝ) * (q : ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N q
  have hsq : Real.sqrt q ≤ (q : ℝ)^s := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hpos' hs
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt q)).mpr
  calc
    _ ≤ (C * ((N / q : ℕ) : ℝ)^s) * (q : ℝ)^s :=
        mul_le_mul hb hsq
          (Real.sqrt_nonneg _) (by positivity)
    _ = C * (((N / q : ℕ) : ℝ) * q)^s := by
      rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd hs') hC

/-! ## Inverting the weighted sum by a contraction on odd denominators -/

/-- Subtracting the half-scale sum removes every even grid. -/
theorem odd_cancel (grid err X : ℕ → ℝ)
    (ge : ∀ m : ℕ, 0 < m → grid (2*m) = grid m)
    (go : ∀ m : ℕ, Odd m → grid m = -(1 / (2 * (m:ℝ))))
    (he : ∀ n : ℕ, err n = ∑ q ∈ Icc 1 n, grid q * X (n/q))
    (N : ℕ) (hn : 1 ≤ N) :
    X N = -2 * (err N - err (N / 2)) -
      ∑ q ∈ (Icc 3 N).filter Odd, X (N/q) / (q:ℝ) := by
  have ev : err (N/2) =
      ∑ q ∈ (Icc 1 N).filter (fun q => ¬Odd q), grid q * X (N/q) := by
    rw [he]
    apply sum_bij (fun p _ => 2*p)
    · intro p hp
      simp only [mem_filter, mem_Icc, Nat.odd_iff] at *
      omega
    · intro p _ r _ hpr
      omega
    · intro q hq
      simp only [mem_filter, mem_Icc, Nat.odd_iff] at hq
      exact ⟨q/2, mem_Icc.mpr (by omega), by omega⟩
    · intro p hp
      rw [ge p (mem_Icc.mp hp).1, Nat.div_div_eq_div_mul]
  have odds : (Icc 1 N).filter Odd = insert 1 ((Icc 3 N).filter Odd) := by
    ext q
    simp only [mem_filter, mem_insert, mem_Icc, Nat.odd_iff]
    omega
  have tail : -2 * (∑ q ∈ (Icc 3 N).filter Odd, grid q * X (N/q)) =
      ∑ q ∈ (Icc 3 N).filter Odd, X (N/q) / (q:ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [go q (mem_filter.mp hq).2]
    ring
  rw [he N, ← sum_filter_add_sum_filter_not _ Odd, ← ev, add_sub_cancel_right,
    odds, sum_insert (by simp), go 1 (by decide), Nat.cast_one, Nat.div_one, ← tail]
  ring

private lemma odd_tail_step (x : ℝ) (hx : 0 < x) :
    1 / ((x + 2) * Real.sqrt (x + 2)) + 1 / Real.sqrt (x + 2) ≤ 1 / Real.sqrt x := by
  have h : (x + 3) * Real.sqrt x ≤ (x + 2) * Real.sqrt (x + 2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity)]
    nlinarith
  field_simp
  linarith

/-- Pair the odd denominators with consecutive differences of the reciprocal square root. -/
theorem odd_tail (N : ℕ) :
    (∑ q ∈ (Icc 3 N).filter Odd, (1 : ℝ) / (q * Real.sqrt q)) ≤ 4 / 5 := by
  have aux (n : ℕ) :
      (∑ q ∈ (Icc 3 (2*n+3)).filter Odd, (1 : ℝ) / (q * Real.sqrt q)) +
        1 / Real.sqrt (↑(2*n+3 : ℕ)) ≤ 4 / 5 := by
    induction n with
    | zero =>
      norm_num [sum_filter, Nat.odd_iff]
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    | succ n ih =>
      have he : ¬Odd (2*n+3+1) := by rw [Nat.odd_iff]; omega
      have ho : Odd (2*n+3+1+1) := by rw [Nat.odd_iff]; omega
      rw [show 2*n.succ+3 = 2*n+3+1+1 by omega, sum_filter,
        sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ite_eq_right he,
        ite_eq_left ho, add_zero, ← sum_filter, add_assoc]
      apply le_trans _ ih
      apply add_le_add_right
      rw [show (↑(2*n+3+1+1 : ℕ) : ℝ) = (↑(2*n+3 : ℕ) : ℝ) + 2 by push_cast; ring]
      exact odd_tail_step _ (by positivity)
  refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans (aux N))
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (Icc_subset_Icc le_rfl (by omega))
  · intros; positivity

theorem centered_odd (n : ℕ) (hn : 1 ≤ n) :
    X n = -2 * (err n - err (n / 2)) -
      ∑ q ∈ (Icc 3 n).filter Odd, X (n / q) / (q : ℝ) := by
  apply odd_cancel grid err X _ _ invert n hn
  · intro m hm
    have he : ¬ Odd (2 * m) := by simp [Nat.odd_iff]
    rw [grid_rec _ (by omega), ite_eq_right he, grid_even _ hm]
    ring
  · intro m hm
    simpa only [pow_zero, one_mul, neg_div] using grid_exact 0 m hm

/-- Only the values below n are needed to control the odd tail at n. -/
lemma weighted_odd_tail {s C : ℝ} (hs : 1/2 ≤ s) (hc : 0 ≤ C) (n : ℕ) (hn : 1 ≤ n)
    (hx : ∀ m : ℕ, 1 ≤ m → m < n → |X m| ≤ C * (m : ℝ)^s) :
    |∑ q ∈ (Icc 3 n).filter Odd, X (n / q) / (q : ℝ)| ≤
      (4 / 5) * (C * (n : ℝ)^s) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (odd_tail n)
    (by positivity : 0 ≤ C * (n : ℝ)^s))
  rw [sum_mul]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq3, hqn⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hq1 : 1 ≤ q := by omega
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq1)
  have hw := quotient_weight (u := X) hs hc n q hq1
    (hx _ ((Nat.one_le_div_iff hq1).mpr hqn) (Nat.div_lt_self hn (by omega)))
  rw [abs_div, abs_of_pos hp]
  refine (div_le_div_of_nonneg_right hw hp.le).trans_eq ?_
  ring

/-- The half-scale bound is at most 3/4 of the full-scale bound.
The odd denominators contribute at most (1 + 4/5) / 2 at the current scale. -/
theorem transfer_pointwise {s C : ℝ} (hs : 1/2 ≤ s) (hc : 0 ≤ C)
    (hx : ∀ n : ℕ, 1 ≤ n → |X n| ≤ C * (n : ℝ)^s)
    (n : ℕ) : |err n| ≤ 4 * C * (n : ℝ)^s := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · rw [h0, err_zero, abs_zero]
      positivity
    have hn : 1 ≤ n := Nat.pos_of_ne_zero h0
    have hh : |err (n / 2)| ≤ 3 * C * (n : ℝ)^s := by
      refine (quotient_weight (u := err) hs (show 0 ≤ 4 * C by positivity)
        n 2 (by decide) (ih _ (Nat.div_lt_self hn (by decide)))).trans ?_
      rw [Nat.cast_ofNat, mul_assoc, mul_assoc, mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 2)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have tail := weighted_odd_tail hs hc n hn (fun m hm _ => hx m hm)
    apply abs_le.mpr
    constructor <;> linarith only [centered_odd n hn, abs_le.mp hh, abs_le.mp (hx n hn),
      abs_le.mp tail, show 0 ≤ C * (n : ℝ)^s by positivity]

/-- Transfer the bound for X to the original Farey sum, preserving its exponent. -/
theorem transfer
    (ε : ℝ) (hε : 0 ≤ ε)
    (hX : (fun N : ℕ => X N) =O[atTop] (fun N : ℕ => (N : ℝ) ^ (1/2 + ε))) :
    (fun N => (∑ ρ ∈ F N, τ ρ) - #(F N) * (∫ x in (0 : ℝ)..1, τ x)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε)) := by
  obtain ⟨C, hc, hx⟩ := uniform_bound (u := X) (by positivity) hX
  refine isBigO_iff.mpr ⟨4 * C, Eventually.of_forall fun n => ?_⟩
  rw [Real.norm_eq_abs, farey_error, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^(1/2 + ε))]
  exact transfer_pointwise (le_add_of_nonneg_right hε) hc hx n

/-- The coefficient 4/5 leaves one fifth of the budget for the two error terms. -/
theorem recover {s C : ℝ} (hs : 1/2 ≤ s) (hc : 0 ≤ C)
    (he : ∀ n : ℕ, 1 ≤ n → |err n| ≤ C * (n : ℝ)^s)
    (n : ℕ) : |X n| ≤ 20 * C * (n : ℝ)^s := by
  have hs0 : 0 ≤ s := by linarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · rw [h0, X_zero, abs_zero]
      positivity
    have hn : 1 ≤ n := Nat.pos_of_ne_zero h0
    have hh : |err (n / 2)| ≤ C * (n : ℝ)^s := by
      by_cases hz : n / 2 = 0
      · rw [hz, err_zero, abs_zero]
        positivity
      refine (he _ (Nat.pos_of_ne_zero hz)).trans (mul_le_mul_of_nonneg_left ?_ hc)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_le_self n 2) hs0
    have hmain : |-2 * (err n - err (n / 2))| ≤ 4 * C * (n : ℝ)^s := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith only [abs_sub (err n) (err (n / 2)), he n hn, hh]
    have htail := weighted_odd_tail hs (show 0 ≤ 20 * C by positivity) n hn
      (fun m _ hm => ih m hm)
    rw [centered_odd n hn]
    refine (abs_sub _ _).trans ((add_le_add hmain htail).trans_eq ?_)
    ring

/-- Equivalence at the same exponent, including the endpoint ε = 0.
No complex function or arithmetic weight occurs in this criterion. -/
theorem farey_iff_triangular (ε : ℝ) (hε : 0 ≤ ε) :
    ((fun N => (∑ ρ ∈ F N, τ ρ) - #(F N) * (∫ x in (0 : ℝ)..1, τ x)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε))) ↔
    (X =O[atTop] (fun N : ℕ => (N : ℝ) ^ (1/2 + ε))) := by
  refine ⟨?_, transfer ε hε⟩
  intro h
  rw [funext farey_error] at h
  obtain ⟨C,hc,he⟩ := uniform_bound (u := err) (by positivity) h
  refine isBigO_iff.mpr ⟨20*C, Eventually.of_forall fun n => ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/2 + ε))]
  exact recover (le_add_of_nonneg_right hε) hc he n

end Takagi

end
