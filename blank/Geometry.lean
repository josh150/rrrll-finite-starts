module
public import Visible
public import Packed
@[expose] public section


/- Translate and rotate relative to the start of a search. Coordinates are doubled, so a midpoint has opposite coordinate parities. Its parity selects the edge orientation. -/

namespace Ant
open Dir Worm
structure Frame where
 o : P
 r : Dir
def rot (r : Dir) (x y : Int) : P :=
 match r with
 | N => (x,y)
 | E => (y,-x)
 | S => (-x,-y)
 | W => (-y,x)
def coord (f : Frame) (p : P) :=
 rot f.r (p.1-f.o.1+(p.2-f.o.2)) (p.2-f.o.2-(p.1-f.o.1))
def mid (f : Frame) (p : P) :=
 rot f.r (p.1-f.o.1+(p.2-f.o.2)-1) (p.2-f.o.2-(p.1-f.o.1))
def small (q : P) (n : Nat) := q.1.natAbs ≤ n ∧ q.2.natAbs ≤ n
def code (q : P) := (4160 + q.1 + 64*q.2 : Int).toNat
def key (q : P) := (4160 + q.1 + 64*q.2 - (if q.1%2 = 1 then 1 else 63) : Int).toNat
def num : Dir → Nat | N => 0 | E => 1 | S => 2 | W => 3
def index (f : Frame) (d : Dir) := (num d + 6 - num f.r)%4
def slot (f : Frame) (p : P) := key (mid f p)

set_option maxHeartbeats 2000000 in
theorem uniqueKey (a b : P) (ha : small a 60) (hb : small b 60)
 (pa : (a.1+a.2)%2=1) (pb : (b.1+b.2)%2=1)
 (h : key a = key b) : a=b := by
 unfold small at *
 unfold key at h
 rw [Prod.ext_iff]
 have t : a.1%2 = b.1%2 := by split at h <;> split at h <;> omega
 simp only [t] at h
 have l : a.2 ≤ b.2+1 ∧ b.2 ≤ a.2+1 := by split at h <;> omega
 have e : a.2=b.2 := by clear h; omega
 rw [e] at h
 split at h <;> omega

theorem oddMid (f : Frame) (p : P) : ((mid f p).1+(mid f p).2)%2=1 := by
 cases e : f.r <;> simp [mid,e,rot] <;> omega

theorem uniqueSlot {f : Frame} {a b : P}
 (ha : small (mid f a) 60) (hb : small (mid f b) 60)
 (h : slot f a = slot f b) : a=b := by
 have eq := uniqueKey _ _ ha hb (oddMid f a) (oddMid f b) h
 rw [Prod.ext_iff]
 cases e : f.r <;> simp [mid,e,rot] at eq <;> omega

def loc (v : View) := nw v.p v.d
def radius (f : Frame) (v : View) (n : Nat) := small (coord f (loc v)) (2*n)
theorem accessPort (f : Frame) (v : View) (n : Nat) (h : radius f v n) (l : n < 30)
 (a : diag (loc v)%2=0) (b : diag f.o%2=0) :
 small (mid f v.p) 60 ∧
 edge (code (coord f (loc v))) (index f v.d) = slot f v.p ∧
 move (code (coord f (loc v))) (index f v.d) = code (coord f (loc (jump v))) ∧
 radius f (jump v) (n+1) := by
 unfold loc at *
 rw [jumpFace]
 cases e : f.r <;> cases d : v.d <;>
   simp [radius,small,loc,jump,go,diag,nw,coord,rot,slot,key,mid,edge,move,code,index,num,
     e,d,left,right] at * <;> split <;> omega
#print axioms uniqueSlot
#print axioms accessPort
end Ant
