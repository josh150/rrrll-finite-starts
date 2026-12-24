module
public import Debt
@[expose] public section


/- The search state at a stay boundary remembers the previous port, one clockwise step behind the current read. The safe fuel counts down from thirty. -/

namespace Ant
open Worm Debit
def back (v : View) := spin (spin (spin v))
def bit (v : View) := (v.m v.p).toNat
def idx (f : Frame) (v : View) := index f (back v).d
def posV (f : Frame) (v : View) := code (coord f (loc v))
def evenV (v : View) := diag (loc v)%2=0
def cell (f : Frame) (g : Nat) (v : View) := read g (slot f v.p)

structure Entry (s : P → Bool) (l : List Tick) (v : View) (f : Frame)
    (n : Nat) (g z : Nat) : Prop where
 even : diag f.o%2=0
 rad : radius f v n
 board : matchesBoard s f l v.m g
 known : cell f g (back v) ≠ 0
 safeAt : safe (30-n) ⟨g,posV f v,idx f v,z⟩ = true

theorem safeInfo {n : Nat} {a : State} (h : safe n a = true) :
 0 < n ∧ a.score ≤ 47 := by
 cases n <;> simp [safe] at h <;> grind

theorem spinLoc (v : View) : loc (spin v) = loc v := spinFace v
theorem backLoc (v : View) : loc (back v) = loc v := by simp [back,spinLoc]
theorem backSpin (v : View) : back (spin v) = v := by
 obtain ⟨⟨x,y⟩,d,m⟩ := v
 cases d <;> simp [back,spin,right,go]
theorem backJump (v : View) : (back (jump v)).p = v.p := by
 cases h : v.d <;> simp [back,spin,jump,right,left,go,h]
theorem revIdx (f : Frame) (v : View) : idx f (jump v) = (index f v.d+2)%4 := by
 cases h : v.d <;> cases k : f.r <;> simp [idx,back,jump,spin,left,right,num,index,h,k]
theorem indexList (f : Frame) (v : View) :
 (idx f v+1)%4 = index f v.d ∧ (idx f v+2)%4 = index f (spin v).d ∧
 (idx f v+3)%4 = index f (spin (spin v)).d := by
 cases h : v.d <;> cases k : f.r <;> simp [idx,back,spin,right,num,index,h,k]
theorem distinctPorts (v : View) :
 v.p ≠ (spin v).p ∧ v.p ≠ (spin (spin v)).p ∧ (spin v).p ≠ (spin (spin v)).p := by
 cases h : v.d <;> simp [spin,right,go,h,Prod.ext_iff] <;> omega

theorem rootEntry (s : P → Bool) (l : List Tick) (v : View) (ev : evenV v) :
 ∃ f n g, Entry s l v f n g 0 := by
 let f := Frame.mk (loc v) (back v).d
 let b := bit (back v)
 have hb : b=0 ∨ b=1 := by unfold b bit; cases (back v).m (back v).p <;> simp
 have c : coord f (loc v) = (0,0) := by
   unfold coord f; cases (back v).d <;> simp [rot]
 have i : idx f v = 2 := by unfold idx index f; cases (back v).d <;> simp [num]
 have a : radius f v 0 := by unfold radius; rw [c]; simp [small]
 have k := accessPort f (back v) 0 (by simpa [radius,backLoc] using a) (by decide)
     (by rw [backLoc]; exact ev) ev
 have e : edge 4160 2 = slot f (back v).p := by
   have j := k.2.1
   rw [backLoc,c] at j
   change edge 4160 (idx f v) = _ at j
   rwa [i] at j
 refine ⟨f,0,(start b).board,ev,a,?_,?_,?_⟩
 · intro p u
   simp only [start,e,readSet _ _ _ _ (show 2-b<8 by omega)]
   split
   next z =>
     rw [uniqueSlot u k.1 z]
     unfold b bit
     change agrees s l (back v).m _ _
     cases j : (back v).m (back v).p <;> simp [agrees,due,j]
   simp [agrees,due,digit]
 · simp only [cell,start,e,readSet _ _ _ _ (show 2-b<8 by omega)]
   simp; omega
 · unfold posV
   rw [i,c]
   exact root b hb

def exitV (v : View) (k : Nat) := if k=1 then v else if k=2 then spin v else spin (spin v)
def updated (f : Frame) (v : View) (g k : Nat) :=
 let w := spin v
 let u := spin w
 let g1 := set g (slot f v.p) (if k=1 then cross (bit v) else skip (cell f g v))
 let g2 := set g1 (slot f w.p) (if k=1 then fill (cell f g w) (bit w)
     else if k=2 then cross (bit w) else skip (cell f g w))
 set g2 (slot f u.p) (if k=3 then cross (bit u) else fill (cell f g u) (bit u))

theorem bitBound (v : View) : bit v ≤ 1 := by unfold bit; cases v.m v.p <;> decide
theorem oddMask (v : View) (odd : degree v.m (loc v)%2=1) :
 (bit (back v)+bit v+bit (spin v)+bit (spin (spin v)))%2=1 := by
 obtain ⟨⟨x,y⟩,d,m⟩ := v
 cases d <;> simp [loc,nw,degree,bit,back,spin,right,go] at odd ⊢ <;> omega
theorem nextSafe {n : Nat} {a b : State} {c : Choice} (h : safe n a = true)
 (e : child a c = some b) : safe (n-1) b = true := by
 cases n with
 | zero => contradiction
 | succ n =>
   have q : check (safe n) (child a c) = true := by
     simp [safe,fan] at h
     cases c <;> grind
   rw [e] at q; exact q

variable {s : P → Bool} {l : List Tick} {v : View} {f : Frame} {n g z : Nat}
theorem ports (en : Entry s l v f n g z) (ev : evenV v)
 (w : View) (eq : loc w=loc v) :
 smallAt f w.p ∧ edge (posV f v) (index f w.d) = slot f w.p ∧
 move (posV f v) (index f w.d) = posV f (jump w) ∧ radius f (jump w) (n+1) := by
 have h := (safeInfo en.safeAt).1
 have a := accessPort f w n (by unfold radius; rw [eq]; exact en.rad) (by omega)
   (by rw [eq]; exact ev) en.even
 rw [eq] at a; exact a

theorem play (en : Entry s l v f n g z) (ev : evenV v)
 (odd : degree v.m (loc v)%2=1) (k : Nat) (len : 1 ≤ k ∧ k ≤ 3)
 (r : 2 ≤ k → bit v=0) (t : 3 ≤ k → bit (spin v)=0)
 (fund : 49 + 6*(cell f g (exitV v k)-2) ≤ z+20*k) :
 safe (30-(n+1)) ⟨updated f v g k,posV f (jump (exitV v k)),idx f (jump (exitV v k)),
     z+20*k-(49 + 6*(cell f g (exitV v k)-2))⟩ = true := by
 let a := State.mk g (posV f v) (idx f v) z
 obtain ⟨c,d,h⟩ := maskCoverage a k _ _ _ _ len
   ⟨bitBound _,bitBound _,bitBound _,bitBound _⟩ (oddMask v odd) r t (by change 49 ≤ z+20*k; omega)
 have p := ports en ev v rfl
 have q := ports en ev (spin v) (spinLoc _)
 have u := ports en ev (spin (spin v)) (by simp [spinLoc])
 have b := ports en ev (back v) (backLoc _)
 have w := ports en ev (exitV v k) (by unfold exitV; split; rfl; split <;> simp [spinLoc])
 have j : (idx f v+k)%4 = index f (exitV v k).d := by
   obtain ⟨a1,a2,a3⟩ := indexList f v
   rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl <;> assumption
 have m : (if read g (slot f (back v).p)=1 then 1 else 0) = bit (back v) := by
   have am := (en.board _ b.1).1 en.known
   change _ ↔ (back v).m (back v).p = true at am
   unfold bit
   cases bm : (back v).m (back v).p <;> simp [bm] at am ⊢ <;> grind
 have fee : cell f g (exitV v k) = (if k=1 then cell f g v else
      if k=2 then cell f g (spin v) else cell f g (spin (spin v))) := by
   unfold exitV; by_cases e : k=1 <;> by_cases j : k=2 <;> simp [e,j]
 rw [show 30-(n+1)=30-n-1 by omega]
 apply nextSafe (c:=d) en.safeAt
 rw [h]
 have i := indexList f v
 have bb : edge (posV f v) (idx f v) = _ := b.2.1
 have fit (y : View) (sm : smallAt f y.p) (em : y.m=v.m) :
     fits (cell f g y) (bit y) = true := by
   unfold bit; rw [em]; exact fitBit (en.board _ sm)
 unfold cell at fit fee fund
 simp only [attempt,a,i.1,i.2.1,i.2.2,p.2.1,q.2.1,u.2.1,bb,m,← c,
   fit v p.1 rfl,fit (spin v) q.1 rfl,fit (spin (spin v)) u.1 rfl,
   ← fee,ite_eq_right (Nat.not_lt.mpr fund),j,w.2.2.1,revIdx,Bool.true_and,ite_true]
 rfl
#print axioms play
end Ant
