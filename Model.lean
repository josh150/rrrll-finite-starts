module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Set.Finite.Basic
@[expose] public section

/-! # The RRRLL ant from any start

These are all the definitions that the statements use. East is the first coordinate and south the
second, both positive. Every site of the grid holds a phase 0, 1, 2, 3 or 4. In one move the ant reads
the phase of its site, turns right at 0, 1 or 2 and left at 3 or 4, adds one to that phase (4 goes back
to 0) and steps one site forward. -/

set_option autoImplicit false

namespace RRRLL

/-- A site of the grid, (east, south). -/
abbrev Site := ℤ × ℤ

/-- The four headings. -/
inductive Dir | N | E | S | W

/-- Quarter turn clockwise. -/
def right : Dir → Dir
  | .N => .E | .E => .S | .S => .W | .W => .N

/-- Quarter turn counterclockwise. -/
def left : Dir → Dir
  | .N => .W | .W => .S | .S => .E | .E => .N

/-- The next site in a given direction. -/
def ahead (x : Site) : Dir → Site
  | .N => (x.1, x.2 - 1)
  | .E => (x.1 + 1, x.2)
  | .S => (x.1, x.2 + 1)
  | .W => (x.1 - 1, x.2)

/-- Everything there is before a move: the ant's site, the heading it arrived with, and the phase of
every site. Any choice of the three is allowed. -/
structure State where
  site : Site
  heading : Dir
  phase : Site → Fin 5

/-- The heading after reading phase `k`: right at 0, 1, 2 and left at 3, 4. -/
def turn (k : Fin 5) (d : Dir) : Dir := if k.val < 3 then right d else left d

/-- One move. -/
def step (s : State) : State where
  site := ahead s.site (turn (s.phase s.site) s.heading)
  heading := turn (s.phase s.site) s.heading
  phase := Function.update s.phase s.site (s.phase s.site + 1)

/-- The state after `t` moves from `s`. -/
def run (s : State) : ℕ → State
  | 0 => s
  | t + 1 => step (run s t)

/-- Distance between two sites: the larger of the two coordinate differences. -/
def dist (x y : Site) : ℕ := max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

/-- The greatest distance from the starting site at the times 0, …, T. -/
def farthest (s : State) (T : ℕ) : ℕ :=
  (Finset.range (T + 1)).sup fun t => dist (run s t).site s.site

/-- The number of times `t < T` at which the ant is within distance `R` of its starting site. -/
def timeWithin (s : State) (R T : ℕ) : ℕ :=
  ((Finset.range T).filter fun t => dist (run s t).site s.site ≤ R).card

/-- Only finitely many sites are not at phase 0. The ant may be at any site, with any heading. -/
def FiniteStart (s : State) : Prop := {x | s.phase x ≠ 0}.Finite

end RRRLL
