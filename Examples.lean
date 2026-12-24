module

public import Growth
@[expose] public section

/-! # Small checks of the definitions, and two starts -/

set_option autoImplicit false

namespace RRRLL

/-- Every site at phase 0, the ant at (0,0) facing north. -/
def blank : State := ⟨(0, 0), .N, fun _ => 0⟩

/-- The blank grid with the site (2,1) at phase 3, and the ant at (5,-2) facing west. -/
def oneChanged : State := ⟨(5, -2), .W, Function.update (fun _ => 0) (2, 1) 3⟩

/-- From the blank start the first four moves go around a unit square. -/
example : [1, 2, 3, 4].map (fun t => (run blank t).site) = [(1, 0), (1, 1), (0, 1), (0, 0)] := by
  decide

example : farthest blank 4 = 1 ∧ timeWithin blank 0 4 = 1 := by decide

/-- From the infinite diagonal the first six moves are a staircase. -/
example : [1, 2, 3, 4, 5, 6].map (fun t => (run diagonal t).site) =
    [(-1, 0), (-1, -1), (-2, -1), (-2, -2), (-3, -2), (-3, -3)] := by
  decide

theorem blank_finite : FiniteStart blank := by simp [FiniteStart, blank]

theorem oneChanged_finite : FiniteStart oneChanged := by
  refine (Set.finite_singleton ((2, 1) : Site)).subset fun x hx => ?_
  by_contra c
  exact hx (by simp only [oneChanged, Function.update_of_ne c])

/-- The theorems apply to both. -/
example : ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
    (farthest oneChanged T : ℝ) ≤ Real.log T / Real.log (50 / 49) + C := upper oneChanged_finite

end RRRLL
