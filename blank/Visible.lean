module
public import Reduce
@[expose] public section


/- Visible states forget the counters except for the waiting second left. Each rewrite preserves the entire final visible state, including the heading and mark function. -/

namespace Ant
open Debit Dir
structure View where
 p : P
 d : Dir
 m : P → Bool
def view (t : Nat) : View :=
 ⟨(run t).p,(run t).d,fun p => decide ((run t).v p % 5 = 4)⟩
def flip (m : P → Bool) (p q : P) := if q=p then !m q else m q
def spin (v : View) : View := ⟨go v.p (right v.d),right v.d,v.m⟩
def jump (v : View) : View := ⟨go v.p (left v.d),left v.d,flip v.m v.p⟩
def act (v : View) (x : Tick) := if Debit.right x then spin v else jump v
def valid (v : View) (x : Tick) :=
 x.site=v.p ∧ x.face=nw v.p v.d ∧ x.phase ≤ 5 ∧ v.m v.p = decide (x.phase=4)
def path (v : View) : List Tick → View → Prop
 | [], w => v = w
 | x::xs, w => valid v x ∧ path (act v x) xs w

theorem concat (v w : View) (a b : List Tick) :
 path v (a++b) w ↔ ∃ u, path v a u ∧ path u b w := by
 induction a generalizing v with
 | nil => simp [path]
 | cons x xs ih => simp only [List.cons_append,path,ih]; grind

theorem actual (t : Nat) : path (view 0) (raw t) (view t) := by
 induction t with
 | zero => rfl
 | succ t ih =>
   rw [snoc,concat]
   refine ⟨_,ih,?_,?_⟩
   · exact ⟨rfl,rfl,Nat.le_of_lt (Nat.mod_lt _ (by decide)),rfl⟩
   change act (view t) (tick t) = view (t+1)
   have b : phase (run t) < 5 := Nat.mod_lt _ (by decide)
   have eq : Debit.right (tick t) = decide (phase (run t) < 3) := by
     simp [Debit.right,orig,tick]; grind
   unfold act
   rw [eq]
   by_cases h : phase (run t) < 3 <;>
     simp [h,view,run,step,out,spin,jump] <;>
     funext q <;> unfold phase at * <;> simp [flip] <;> grind

theorem cancel (v : View) :
 jump (spin (spin (spin (jump v)))) = spin v := by
 obtain ⟨⟨x,y⟩,d,m⟩ := v
 cases d <;> simp [jump,spin,left,right,go] <;>
   funext q <;> simp [flip] <;> split <;> simp_all

theorem replaceBatch (v w : View) (d : Batch) (ok : d.Legal)
 (h : path v ([d.opening] ++ d.scans ++ [d.closing]) w) :
 path v [d.fake] w := by
 obtain ⟨op,cl,_,_,len,r⟩ := ok
 obtain ⟨a,b,c,e⟩ : ∃ a b c, d.scans = [a,b,c] := by
   generalize d.scans = l at *
   match l with
   | [a,b,c] => exact ⟨_,_,_,rfl⟩
   | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
 have no : Debit.right d.opening = false := by simp [Debit.right,orig,op]
 have ne : Debit.right d.closing = false := by simp [Debit.right,orig,cl]
 rw [e] at r h
 simp only [List.cons_append,List.nil_append,path,act,no,ne,(r a (by simp)).1,
   (r b (by simp)).1,(r c (by simp)).1,Bool.false_eq_true,↓reduceIte,cancel] at h
 refine ⟨?_,h.2.2.2.2.2⟩
 have k := h.1
 simp [valid,Batch.fake,op] at k ⊢
 exact k

theorem survives {a b : List Tick} {ds : List Batch} (r : Red a b ds)
 (v w : View) (h : path v a w) : path v b w := by
 induction r with
 | done => exact h
 | @step d pre post o ds ok r ih =>
   apply ih
   rw [List.append_assoc pre,List.append_assoc pre,concat] at h
   obtain ⟨u,g,hw⟩ := h
   obtain ⟨z,hz,hu⟩ := (concat _ _ _ _).mp g
   rw [concat]
   exact ⟨u,(concat _ _ _ _).mpr ⟨z,hz,replaceBatch _ _ d ok (by simpa using hu)⟩,hw⟩

def degree (m : P → Bool) (q : P) :=
 (m q).toNat + (m (go q E)).toNat + (m (go (go q E) S)).toNat + (m (go q S)).toNat
def oddAway (v : View) := ∀ q : P, diag q % 2 = 0 → q ≠ (0,0) →
 degree v.m q % 2 = if nw v.p v.d = q then 1 else 0

theorem spinFace (v : View) : nw (spin v).p (spin v).d = nw v.p v.d := by
 cases e : v.d <;> simp [spin,e,go,nw,right]
theorem jumpFace (v : View) : nw (jump v).p (jump v).d = nw v.p (right (right v.d)) := by
 cases e : v.d <;> simp [jump,e,go,nw,right,left]

theorem toggled (v : View) (q : P) (a : diag (nw v.p v.d) % 2 = 0)
 (b : diag q % 2 = 0) :
 degree (jump v).m q % 2 =
 if nw v.p v.d = q ∨ nw (jump v).p (jump v).d = q then
 (degree v.m q + 1) % 2 else degree v.m q % 2 := by
 rw [jumpFace]
 have e : (nw v.p v.d = q ∨ nw v.p (right (right v.d)) = q) ↔
   (q=v.p ∨ go q E=v.p ∨ go (go q E) S=v.p ∨ go q S=v.p) := by
   cases h : v.d <;> simp [h,diag,nw,go,right,Prod.ext_iff] at a b ⊢ <;> omega
 simp only [e]
 simp only [degree,jump,flip]
 have no : q ≠ go q E ∧ q ≠ go q S ∧ q ≠ go (go q E) S ∧ go q E ≠ go q S ∧
     go q E ≠ go (go q E) S ∧ go q S ≠ go (go q E) S := by
   simp [go,Prod.ext_iff]; omega
 by_cases i : q = v.p <;> by_cases j : go q E = v.p <;>
   by_cases k : go (go q E) S = v.p <;> by_cases l : go q S = v.p <;>
   simp only [ite_eq_left,i,j,k,l,or_true,true_or,or_false,ite_false] <;> first | omega | grind [Bool.toNat]

theorem parity (t : Nat) : oddAway (view t) := by
 induction t with
 | zero =>
   intro q _ h
   simp [view,run,nw,degree,Ne.symm h]
 | succ t ih =>
   have h := actual (t+1)
   rw [snoc,concat] at h
   have unique (l : List Tick) (u v w : View) (f : path u l v) (g : path u l w) : v=w := by
     induction l generalizing u with
     | nil => exact (Eq.symm f).trans g
     | cons x l ih => exact ih _ f.2 g.2
   obtain ⟨u,a,c⟩ := h
   rw [unique _ _ _ _ a (actual t)] at c
   rw [← show act (view t) (tick t) = view (t+1) from c.2]
   intro q b n
   specialize ih q b n
   unfold act
   split
   · rw [spinFace]; exact ih
   have even : diag (nw (view t).p (view t).d) % 2 = 0 := by
     have := color t
     cases e : (run t).d <;> simp [view,e,diag,axis,nw] at * <;> omega
   rw [toggled _ _ even b,ih,jumpFace]
   have ne : nw (view t).p (view t).d ≠ nw (view t).p (right (right (view t).d)) := by
     cases (view t).d <;> simp [nw,right,Prod.ext_iff] <;> omega
   grind
#print axioms survives
#print axioms parity
end Ant
