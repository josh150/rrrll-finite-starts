module
public import Stay
@[expose] public section


/- An entered stay with three rights must see its marked incoming port next. A fourth tick would complete a forbidden rewrite. -/

namespace Ant
open Debit
def Good (v : View) := evenV v ∧ oddAway v
theorem spinGood {v : View} (h : Good v) : Good (spin v) := by
 obtain ⟨a,b⟩ := h
 constructor
 · unfold evenV; rw [spinLoc]; exact a
 intro q c d; rw [spinFace]; exact b q c d
theorem jumpGood {v : View} (h : Good v) : Good (jump v) := by
 obtain ⟨a,b⟩ := h
 constructor
 · unfold evenV loc at *
   rw [jumpFace]
   cases e : v.d <;> simp [diag,e,right,nw] at a ⊢ <;> omega
 intro q c d
 rw [toggled _ _ a c,b q c d,jumpFace]
 have ne : nw v.p v.d ≠ nw v.p (right (right v.d)) := by
   cases v.d <;> simp [nw,right,Prod.ext_iff] <;> omega
 specialize b q c d
 grind

theorem pairEnds (v : View) (a : evenV v) :
 ends v.p = (loc v,loc (jump v)) ∨ ends v.p = (loc (jump v),loc v) := by
 unfold evenV loc at *
 rw [jumpFace]
 cases e : v.d <;> simp [ends,diag,nw,right,e] at a ⊢ <;> by_cases h : (v.p.1+v.p.2)%2=0 <;> simp [h] <;> omega

def Entered (l : List Tick) (v : View) :=
 ∃ p x, l=p++[x] ∧ x.site=(back v).p ∧ (bit (back v)=1 → x.phase=3)
theorem enteredJump {v : View} {x : Tick} (l : List Tick) (a : valid v x)
 (b : Debit.right x = false) : Entered (l++[x]) (jump v) := by
 refine ⟨l,x,rfl,by rw [backJump,a.1],?_⟩
 change ((jump v).m (back (jump v)).p).toNat=1 → _
 rw [backJump]
 simp [jump,flip,a.2.2.2]
 simp [Debit.right,orig] at b
 have := a.2.2.1
 grind

theorem noFour {l rest : List Tick} {v : View} {a b c d : Tick}
 (ent : Entered l v) (odd : degree v.m (loc v)%2=1)
 (red : ¬ Bad (l++a::b::c::d::rest))
 (u : valid v a) (ur : Debit.right a=true)
 (j : valid (spin v) b) (jr : Debit.right b=true)
 (k : valid (spin (spin v)) c) (kr : Debit.right c=true)
 (t : valid (back v) d) : False := by
 have o := oddMask v odd
 rw [scanBit u ur,scanBit j jr,scanBit k kr] at o
 have z := bitBound (back v)
 have one : bit (back v)=1 := by omega
 obtain ⟨p,x,e,f,g⟩ := ent
 have cl : d.phase=4 := by
   unfold bit at one
   rw [t.2.2.2] at one
   simp at one
   exact one
 apply red
 refine ⟨p,rest,⟨x,loc v,[a,b,c],d⟩,?_,by simp [e]⟩
 refine ⟨g one,cl,f.trans t.1.symm, t.2.1.trans (backLoc _),rfl,?_⟩
 have ua : a.face=loc v := u.2.1
 have ub : b.face=loc v := j.2.1.trans (spinLoc _)
 have uc : c.face=loc v := k.2.1.trans (by change loc _ = _; simp [spinLoc])
 simp; grind

theorem parse {l rest : List Tick} {v w : View}
 (ent : Entered l v) (odd : degree v.m (loc v)%2=1)
 (red : ¬ Bad (l++rest)) (h : path v rest w) :
 (rest.length ≤ 3 ∧ Scans v rest) ∨
 ∃ rs x tail, rest=rs++x::tail ∧ Stay v rs x ∧ path (jump (exitV v (rs.length+1))) tail w := by
 match rest with
 | [] => left; exact ⟨by decide,trivial⟩
 | a::as =>
   rw [path] at h
   cases r : Debit.right a with
   | false =>
     rw [act,r] at h
     exact .inr ⟨[],a,as,rfl,⟨by decide,trivial,h.1,r⟩,h.2⟩
   | true =>
     simp only [act,r,↓reduceIte] at h
     match as with
     | [] => exact .inl ⟨by simp,h.1,r,trivial⟩
     | b::bs =>
       rw [path] at h
       cases j : Debit.right b with
       | false =>
         rw [act,j] at h
         exact .inr ⟨[a],b,bs,rfl,⟨by simp,⟨h.1,r,trivial⟩,h.2.1,j⟩,h.2.2⟩
       | true =>
         simp only [act,j,↓reduceIte] at h
         match bs with
         | [] => exact .inl ⟨by simp,h.1,r,h.2.1,j,trivial⟩
         | c::cs =>
           rw [path] at h
           cases k : Debit.right c with
           | false =>
             rw [act,k] at h
             exact .inr ⟨[a,b],c,cs,rfl,⟨by simp,⟨h.1,r,h.2.1,j,trivial⟩,h.2.2.1,k⟩,h.2.2.2⟩
           | true =>
             simp only [act,k,↓reduceIte] at h
             match cs with
             | [] => exact .inl ⟨by simp,h.1,r,h.2.1,j,h.2.2.1,k,trivial⟩
             | d::ds => exact False.elim (noFour ent odd red h.1 r h.2.1 j h.2.2.1 k h.2.2.2.1)
