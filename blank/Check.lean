module
public import Root0
public import Root1
@[expose] public section

namespace Worm
open Choice
theorem root (b : Nat) (h : b=0 ∨ b=1) : safe 30 (start b) = true := by
  rcases h with rfl | rfl
  · exact root0
  · exact root1
theorem finiteBound (b : Nat) (hb : b = 0 ∨ b = 1) (xs : List Choice) (s : State)
    (h : walk (start b) xs = some s) :
    s.score ≤ 47 ∧ xs.length ≤ 29 :=
  by
    obtain ⟨q,l⟩ := exhaustive (root b hb) h
    exact ⟨q,by omega⟩

def peak : List Choice :=
  [c00,c00,b00,c00,b00,c00,b00,c00,b01,c00,b01,c00,b01,c00,b01,c00,c00]
def longest : List Choice :=
  [c00,c00,c00,b01,c00,b01,b00,b00,c00,b00,c00,b00,c00,b01,c00,b01,
   c00,b01,c00,b01,c00,a00,c00,b00,c00,b00,c00,c00,c00]

theorem attained :
    (walk (start 1) peak).map State.score = some 47 ∧
    (walk (start 0) longest).map State.score = some 21 ∧ longest.length = 29 := by
  decide +kernel
#print axioms root
#print axioms maskCoverage
#print axioms exhaustive
#print axioms finiteBound
#print axioms attained
end Worm
