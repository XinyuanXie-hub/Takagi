module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
open Filter Asymptotics Finset

namespace Takagi

def τ (x : ℝ) : ℝ :=
  ∑' n : ℕ, |2 ^ n * x - round (2 ^ n * x)| / 2 ^ n

def F (N : ℕ) : Finset ℝ :=
  (Icc 1 N).biUnion fun q => (range q).image fun p : ℕ => (p : ℝ) / q

theorem theorem_10_1 (ε : ℝ) (hε : 0 < ε) :
    (fun N => (∑ ρ ∈ F N, τ ρ) - #(F N) * (∫ x in (0 : ℝ)..1, τ x)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε)) := by
  sorry

end Takagi
