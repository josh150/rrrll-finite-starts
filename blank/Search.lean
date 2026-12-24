module
public import Std
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace Worm

-- Three-bit digits at edge indices. 0 unknown, 1 marked,
-- 2,3,4,5 unmarked with outstanding debt 0,1,2,3.
def read (g e : Nat) := Nat.shiftRight g (3*e) % 8
def set (g e v : Nat) :=
  g - Nat.shiftLeft (read g e) (3*e) + Nat.shiftLeft v (3*e)
def fits (v b : Nat) : Bool :=
  if v = 0 then true else if v = 1 then b == 1 else b == 0
def fill (v b : Nat) := if v = 0 then 2-b else v
def skip (v : Nat) := if v ≤ 2 then 2 else v-1
def cross (b : Nat) := if b = 0 then 1 else 5

-- Face label 2*(x+64*y), directions E S W N.
def edge (p d : Nat) :=
  if d = 0 then p else if d = 1 then p+1 else if d = 2 then p-2 else p-127
def move (p d : Nat) :=
  if d = 0 then p+2 else if d = 1 then p+128 else if d = 2 then p-2 else p-128

structure State where
  board : Nat
  pos : Nat
  inc : Nat
  score : Nat

def start (b : Nat) : State := ⟨set 0 (edge 4160 2) (2-b),4160,2,0⟩

-- Complete three ports with a,b,c. Incoming always known, including at root.
def attempt (s : State) (k a b : Nat) : Option State :=
  let g := s.board
  let p := s.pos
  let i := s.inc
  let e := edge p ((i+1)%4)
  let f := edge p ((i+2)%4)
  let h := edge p ((i+3)%4)
  let x := read g e
  let y := read g f
  let z := read g h
  let c := (1 + (if read g (edge p i) = 1 then 1 else 0) + a + b)%2
  let fee := 49 + 6*((if k = 1 then x else if k = 2 then y else z)-2)
  let funds := s.score + 20*k
  if funds < fee then none
  else if fits x a && fits y b && fits z c then
    let g1 := set g e (if k=1 then cross a else skip x)
    let g2 := set g1 f (if k=1 then fill y b else if k=2 then cross b else skip y)
    let g3 := set g2 h (if k=3 then cross c else fill z c)
    let d := (i+k)%4
    some ⟨g3,move p d,(d+2)%4,funds-fee⟩
  else none

-- Each constructor fixes k and the first two non-incoming bits.
inductive Choice | a00 | a01 | a10 | a11 | b00 | b01 | c00
open Choice
def child (s : State) : Choice → Option State
  | a00 => if s.score < 29 then none else attempt s 1 0 0
  | a01 => if s.score < 29 then none else attempt s 1 0 1
  | a10 => if s.score < 29 then none else attempt s 1 1 0
  | a11 => if s.score < 29 then none else attempt s 1 1 1
  | b00 => if s.score < 9 then none else attempt s 2 0 0
  | b01 => if s.score < 9 then none else attempt s 2 0 1
  | c00 => attempt s 3 0 0

-- Every affordable odd mask without an earlier marked port is represented.
theorem maskCoverage (s : State) (k m a b c : Nat)
    (length : 1 ≤ k ∧ k ≤ 3) (bits : m ≤ 1 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1)
    (odd : (m+a+b+c)%2 = 1) (first : 2 ≤ k → a = 0)
    (second : 3 ≤ k → b = 0) (funds : 49 ≤ s.score + 20*k) :
    c = (1+m+a+b)%2 ∧ ∃ d, child s d = attempt s k a b := by
  refine ⟨by omega,?_⟩
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl|rfl|rfl
  · have h : ¬ s.score < 29 := by omega
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
      rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact ⟨a00,by simp [child,h]⟩
    · exact ⟨a01,by simp [child,h]⟩
    · exact ⟨a10,by simp [child,h]⟩
    · exact ⟨a11,by simp [child,h]⟩
  · have h : ¬ s.score < 9 := by omega
    rw [first (by decide)]
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact ⟨b00,by simp [child,h]⟩
    · exact ⟨b01,by simp [child,h]⟩
  · rw [first (by decide),second (by decide)]
    exact ⟨c00,rfl⟩

def check (ok : State → Bool) : Option State → Bool
  | none => true
  | some s => ok s

def fan (s : State) (ok : State → Bool) :=
  check ok (child s c00) && check ok (child s b00) && check ok (child s b01) &&
  check ok (child s a00) && check ok (child s a01) &&
  check ok (child s a10) && check ok (child s a11)

def safe : Nat → State → Bool
  | 0, _ => false
  | n+1, s => if s.score ≤ 47 then fan s (safe n) else false

def walk (s : State) : List Choice → Option State
  | [] => some s
  | a::as => (child s a).bind (fun t => walk t as)

theorem exhaustive {n : Nat} {s t : State} {xs : List Choice}
    (h : safe n s = true) (r : walk s xs = some t) :
    t.score ≤ 47 ∧ xs.length < n := by
  induction xs generalizing s n with
  | nil =>
    cases n with
    | zero => simp [safe] at h
    | succ n =>
      simp [walk] at r
      subst t
      simp [safe] at h
      simp [h.1]
  | cons a as ih =>
    cases n with
    | zero => simp [safe] at h
    | succ n =>
      have q : check (safe n) (child s a) = true := by
        simp [safe,fan] at h
        cases a <;> grind
      cases e : child s a with
      | none => simp [walk,e] at r
      | some u =>
        simp [walk,e] at r
        simp [check,e] at q
        have := ih q r
        exact ⟨this.1, Nat.succ_lt_succ this.2⟩
end Worm
