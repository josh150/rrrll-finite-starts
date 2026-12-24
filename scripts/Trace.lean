module

meta import Model
meta import Growth
meta import Examples

/-! Runs the Lean definitions for 300 moves from four starts. `replay.sh` compares the output with
`simulate.py --trace`. This is evidence about the definitions only. No theorem uses it. -/

open RRRLL

meta def showDir : Dir → String | .N => "N" | .E => "E" | .S => "S" | .W => "W"

/-- The 49 sites around the origin at assorted phases, the ant at (1,0) facing east. -/
meta def patch : State := ⟨(1, 0), .E, fun p => if p.1.natAbs ≤ 3 ∧ p.2.natAbs ≤ 3 then
  Fin.ofNat 5 ((3*p.1 + 5*p.2 + p.1*p.2 + 2*p.1*p.1) % 5).toNat else 0⟩

meta def trace (name : String) (s0 : State) (T : Nat) : List String := Id.run do
  let mut out := [s!"start {name}"]
  let mut s := s0
  for t in List.range (T + 1) do
    out := out ++ [s!"{t} {s.site.1} {s.site.2} {showDir s.heading} {(s.phase s.site).val}"]
    s := step s
  return out

#eval IO.println ("\n".intercalate (trace "blank" blank 300 ++ trace "one" oneChanged 300 ++
  trace "patch" patch 300 ++ trace "diagonal" diagonal 300))
