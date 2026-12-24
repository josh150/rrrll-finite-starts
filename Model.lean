module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Tactic
@[expose] public section

/-! # The RRRLL ant from any start

This file has all the definitions that the statements use: first the RRRLL ant, then the ant for any cyclic
word. East is the first coordinate and south the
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

/-! # The ant on the plane, for any cyclic word

East is the first coordinate and south the second, both positive.
The word has `n` letters, one for each phase
0, …, n−1. Every site holds a phase. One move reads the letter at the phase of the ant's site, adds one
to that phase (n−1 goes back to 0), turns as the letter says, and goes one site forward. -/

namespace WordAnt

/-- The two letters. -/
inductive Turn | R | L deriving DecidableEq, Fintype

/-- The four headings. -/
inductive Dir | N | E | S | W deriving DecidableEq, Fintype

/-- A site of the plane, (east, south). -/
abbrev Site := ℤ × ℤ

/-- Quarter turn to the right or to the left. -/
def turn : Turn → Dir → Dir
  | .R, .N => .E | .R, .E => .S | .R, .S => .W | .R, .W => .N
  | .L, .N => .W | .L, .W => .S | .L, .S => .E | .L, .E => .N

/-- The next site in a given direction. -/
def ahead (x : Site) : Dir → Site
  | .N => (x.1, x.2 - 1)
  | .E => (x.1 + 1, x.2)
  | .S => (x.1, x.2 + 1)
  | .W => (x.1 - 1, x.2)

/-- A cyclic word of `n` letters. -/
abbrev Word (n : ℕ) := Fin n → Turn

/-- Everything there is before a move: the ant's site, the heading it arrived with, and the phase of
every site. Any choice of the three is allowed. -/
structure State (n : ℕ) where
  site : Site
  dir : Dir
  phase : Site → Fin n

variable {n : ℕ} [NeZero n]

/-- One move. -/
def step (W : Word n) (s : State n) : State n :=
  let d := turn (W (s.phase s.site)) s.dir
  { site := ahead s.site d
    dir := d
    phase := Function.update s.phase s.site (s.phase s.site + 1) }

/-- The state after `t` moves. -/
def run (W : Word n) (s : State n) : ℕ → State n
  | 0 => s
  | t + 1 => step W (run W s t)

/-- Manhattan distance. -/
def dist1 (x y : Site) : ℕ := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

/-- Larger coordinate difference. -/
def distInf (x y : Site) : ℕ := max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

/-- `M₁(T)`: the greatest Manhattan distance from the start at the times 0, …, T. -/
def M1 (W : Word n) (s : State n) (T : ℕ) : ℕ :=
  (Finset.range (T + 1)).sup fun t => dist1 (run W s t).site s.site

/-- `M∞(T)`: the same with the larger coordinate difference. -/
def MInf (W : Word n) (s : State n) (T : ℕ) : ℕ :=
  (Finset.range (T + 1)).sup fun t => distInf (run W s t).site s.site

/-- The word contains both letters. -/
def Mixed (W : Word n) : Prop := (∃ i, W i = .L) ∧ ∃ i, W i = .R

/-- `p`: the fraction of the letters that are L. -/
noncomputable def p (W : Word n) : ℝ := (Finset.univ.filter fun i => W i = .L).card / n

/-- `q = 1 − p`. -/
noncomputable def q (W : Word n) : ℝ := 1 - p W

/-- `λ = √(1 + 2/(pq))`. -/
noncomputable def lam (W : Word n) : ℝ := √(1 + 2 / (p W * q W))

/-- The constant `A = max(1, (2−p)/(qλ), (2−q)/(pλ))`. -/
noncomputable def A (W : Word n) : ℝ :=
  max 1 (max ((2 - p W) / (q W * lam W)) ((2 - q W) / (p W * lam W)))

/-- The constant `K_W`. It uses the word and nothing else. -/
noncomputable def K (W : Word n) : ℝ :=
  A W * (2 * n * p W * q W + 2) * lam W * (lam W + 1) / ((lam W - 1) ^ 2 * min (p W) (q W))

end WordAnt
