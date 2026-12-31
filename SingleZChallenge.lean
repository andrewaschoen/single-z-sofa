module

public import Mathlib

@[expose] public section

/-!
# The sharp area in one Z-shaped corridor

The single motion takes the entire compact connected set from the left arm to the right
arm. It may stop, reverse direction or touch a wall. Each crossing may have a different
initial placement. Time is the interval [0,3]. The middle strip is horizontal. The
quantity d measures horizontal clearance between the two inner corners.

The result states existence and uniqueness of the positive cubic root and existence
of one maximizing set for all sufficiently separated corridors. At every stated fixed
gap it bounds every competitor from a single passage and characterizes all equality
cases up to a direct rigid motion. The separation is sufficient, with no minimality claim.
-/

noncomputable section
open Set MeasureTheory
namespace SingleZResult

/-- A direct rigid placement of a point in Cartesian coordinates. -/
def place (θ : ℝ) (v p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2) + v

/-- A passage through the closed unit-width Z. The allowed points lie in the rectangle
[-1,d+1] × [0,1] or the vertical arms [-1,0] × [0,∞) and [d,d+1] × (-∞,1].
The starting and ending copies lie wholly in their respective arms. -/
def crosses (S : Set (ℝ × ℝ)) (d : ℝ) : Prop :=
  0 < d ∧
  ∃ (a : Icc (0 : ℝ) 3 → ℝ) (v : Icc (0 : ℝ) 3 → ℝ × ℝ),
    Continuous a ∧ Continuous v ∧
    (∀ t, ∀ p ∈ S,
      let q := place (a t) (v t) p;
      -1 ≤ q.1 ∧ q.1 ≤ d+1 ∧ (q.2 < 0 → d ≤ q.1) ∧ (1 < q.2 → q.1 ≤ 0)) ∧
    (∀ t : Icc (0 : ℝ) 3, t.1 = 0 → ∀ p ∈ S,
      let q := place (a t) (v t) p;
      -1 ≤ q.1 ∧ q.1 ≤ 0 ∧ 0 ≤ q.2) ∧
    (∀ t : Icc (0 : ℝ) 3, t.1 = 3 → ∀ p ∈ S,
      let q := place (a t) (v t) p;
      d ≤ q.1 ∧ q.1 ≤ d+1 ∧ q.2 ≤ 1)

/-- A single maximizing body works at every gap d ≥ √(11+8√2). Its Lebesgue area is
the sharp upper bound for that fixed gap, with equality forcing congruence. -/
theorem maximum :
    ∃ y : ℝ, 0 < y ∧ 4*y^3 + 3*y = 1 ∧ (∀ z : ℝ, 4*z^3 + 3*z = 1 → z = y) ∧
    ∃ R : Set (ℝ × ℝ), IsCompact R ∧ IsConnected R ∧
      volume.real R = 1 + 4*y^2 + Real.arctan y ∧
      ∀ d : ℝ, Real.sqrt (11 + 8 * Real.sqrt 2) ≤ d →
        crosses R d ∧
        ∀ S : Set (ℝ × ℝ), IsCompact S → IsConnected S → crosses S d →
          volume.real S ≤ 1 + 4*y^2 + Real.arctan y ∧
          (volume.real S = 1 + 4*y^2 + Real.arctan y →
            ∃ θ v, S = place θ v '' R) := by
  sorry

end SingleZResult
end
