module
public import Std
@[expose] public section


/- Physical coordinates increase east and south. The unbounded visit count v is read modulo five before incrementing. The record includes the terminal site. -/

namespace Ant
/-- Integer lattice coordinates, east and south positive. -/
abbrev P := Int × Int
/-- Cardinal headings north, east, south and west. -/
inductive Dir | N | E | S | W deriving DecidableEq
open Dir
/-- Clockwise quarter turn. -/
def right : Dir → Dir | N => E | E => S | S => W | W => N
/-- Counterclockwise quarter turn. -/
def left : Dir → Dir | N => W | W => S | S => E | E => N
/-- Neighbor one lattice step from p in the given direction. -/
def go (p : P) : Dir → P
 | N => (p.1,p.2-1)
 | E => (p.1+1,p.2)
 | S => (p.1,p.2+1)
 | W => (p.1-1,p.2)
/-- Northwest corner of the unit face to the right of the incoming heading at p. -/
def nw (p : P) : Dir → P
 | N => p
 | E => (p.1-1,p.2)
 | S => (p.1-1,p.2-1)
 | W => (p.1,p.2-1)
/-- Pre-turn site p, incoming direction d and departure counts v at all sites. -/
structure World where
 p : P
 d : Dir
 v : P → Nat
/-- Number of previous departures here modulo five. -/
def phase (w : World) := w.v w.p % 5
/-- Turn right at phases zero through two and left at phases three and four. -/
def out (w : World) := if phase w < 3 then right w.d else left w.d
/-- Use the old phase to turn, increment only the departure count here and move one unit. -/
def step (w : World) : World :=
 ⟨go w.p (out w), out w, fun q => w.v q + if q = w.p then 1 else 0⟩
/-- World after t moves from the origin facing north with every count zero. -/
def run : Nat → World
 | 0 => ⟨(0,0),N,fun _ => 0⟩
 | t+1 => step (run t)
/-- Right-hand face before turn t, identified by its northwest corner. -/
def face (t : Nat) := nw (run t).p (run t).d
/-- Infinity norm of a site relative to the origin. -/
def norm (p : P) := max p.1.natAbs p.2.natAbs
/-- Largest site norm over times zero through T inclusive. -/
def record : Nat → Nat
 | 0 => 0
 | t+1 => max (record t) (norm (run (t+1)).p)
/-- Number of times t less than T with the initial right-hand face, including time zero when T is positive. -/
def home : Nat → Nat
 | 0 => 0
 | t+1 => home t + if face t = (0,0) then 1 else 0
theorem inside {t T : Nat} (h : t ≤ T) : norm (run t).p ≤ record T := by
 induction T with
 | zero => obtain rfl : t = 0 := (by omega); exact Nat.zero_le _
 | succ T ih =>
   rw [record]
   by_cases e : t = T+1
   · subst t; exact Nat.le_max_right _ _
   · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
theorem corner (t : Nat) : norm (run t).p ≤ norm (face t) + 1 := by
 unfold face norm
 cases (run t).d <;> simp [nw] <;> omega
def diag (p : P) := p.1+p.2
def axis : Dir → Int | N | S => 0 | _ => 1
theorem color (t : Nat) : diag (run t).p % 2 = axis (run t).d := by
 induction t with
 | zero => rfl
 | succ t ih =>
   change diag (go (run t).p (out (run t))) % 2 = axis (out (run t))
   unfold out
   split <;> cases e : (run t).d <;> simp [e,axis,go,diag,right,left] at ih ⊢ <;> omega
end Ant
