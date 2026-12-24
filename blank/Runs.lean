module
public import Blocks
@[expose] public section


/- Induct on the remaining suffix. The available allowance is zero outside the tracked set and 47 minus the current score inside. A crossing into the set funds the new allowance. -/

namespace Ant
open Debit
def Paid (s : P → Bool) (o rest : List Tick) (amount : Nat) :=
 ∃ gs : List Gap, gs.Pairwise (fun g h => g.hi.id < h.hi.id) ∧
 (∀ g ∈ gs, g.valid o ∧ internal s g.lo.site ∧ g.hi ∈ rest) ∧
 20*timeIn s rest ≤ 49*cost (hit s) rest + 6*(gs.map (charge o)).sum + amount

def Finish (r : List Tick) := ∀ a x, r=a++[x] → Debit.right x=false
theorem suffixFinish {l r} (h : Finish (l++r)) : Finish r :=
 fun a x e => h (l++a) x (by simp [e])
theorem doneScans {r : List Tick} {v} (h : Finish r) (sc : Scans v r) : r=[] := by
 induction r generalizing v with
 | nil => rfl
 | cons x xs ih =>
   have a := ih (suffixFinish (l:=[x]) h) sc.2.2
   subst xs
   have := h [] x rfl
   have := sc.2.1
   grind

variable {s : P → Bool} {o l rs r : List Tick} {x : Tick} {v : View} {m n d : Nat}

theorem pay (p : Paid s o r n) (e : o=l++rs++x::r) (ch : Chron o)
 (tok : Token s o x d)
 (a : 20*timeIn s (rs++x::r)+n ≤ 20*timeIn s r + 49+6*d+m)
 (b : cost (hit s) (rs++x::r) = cost (hit s) r + 1) :
 Paid s o (rs++x::r) m := by
 obtain ⟨gs,f,g,h⟩ := p
 rcases tok with z|⟨u,i,j,k,w⟩
 · exact ⟨gs,f,fun t ht => ⟨(g t ht).1,(g t ht).2.1,by simp [(g t ht).2.2]⟩,by omega⟩
 refine ⟨u::gs,List.pairwise_cons.mpr ⟨?_,f⟩,?_,?_⟩
 · intro t ht
   rw [e] at ch
   rw [i]
   exact (List.pairwise_cons.mp (List.pairwise_append.mp ch).2.1).1 _ (g t ht).2.2
 · intro t ht
   rcases List.mem_cons.mp ht with rfl|a
   · exact ⟨j,k,by simp [i]⟩
   exact ⟨(g t a).1,(g t a).2.1,by simp [(g t a).2.2]⟩
 simp only [List.map_cons,List.sum_cons]; omega

theorem costExit (st : Stay v rs x) (h : hit s x.site=true) :
 cost (hit s) (rs++x::r) = cost (hit s) r + 1 := by
 obtain ⟨a,b,_,k⟩ := st
 match rs with
 | [] => simp [cost,k,h]
 | [_] => simp [cost,k,h,b.2.1]
 | [_,_] => simp [cost,k,h,b.2.1,b.2.2.2.1]
 | _::_::_::_ => simp at a

theorem timeLe (rs : List Tick) (x : Tick) (r : List Tick) (s : P → Bool) :
 timeIn s (rs++x::r) ≤ timeIn s r + (rs.length+1) := by
 unfold timeIn
 rw [List.filter_append,List.length_append,List.filter_cons]
 have := List.length_filter_le (fun t : Tick => s t.face) rs
 split <;> simp <;> omega

def Mode (s : P → Bool) (l : List Tick) (v : View) (m : Nat) :=
 (s (loc v)=false ∧ m=0) ∨
 (s (loc v)=true ∧ Entered l v ∧ ∃ f n g z, Entry s l v f n g z ∧ m=47-z)

theorem endpoint (a : Good v) (ok : valid v x) :
 hit s x.site = (s (loc v) || s (loc (jump v))) ∧
 (internal s x.site ↔ s (loc v)=true ∧ s (loc (jump v))=true) := by
 unfold hit internal
 rw [ok.1]
 rcases pairEnds v a.1 with e|e <;> rw [e] <;> simp [Bool.or_comm,and_comm]

theorem exitGood (v : View) (k : Nat) (h : Good v) : Good (exitV v k) := by
 unfold exitV; split; exact h; split; exact spinGood h; exact spinGood (spinGood h)

theorem runs (s : P → Bool) (zero : s (0,0)=false) (o : List Tick)
 (red : ¬Bad o) (ch : Chron o) (slack : Nat) (last : slack < 60 → Finish o)
 (l r : List Tick) (e : o=l++r) (v w : View) (a : Good v) (h : path v r w)
 (m : Nat) (mode : Mode s l v m) : Paid s o r (m+slack) := by
 rcases mode with ⟨out,me⟩|⟨ins,ent,f,n,g,z,en,me⟩
 · cases r with
   | nil => exact ⟨[],by simp [timeIn]⟩
   | cons x r =>
     rw [path] at h
     have no : s x.face=false := by rw [h.1.2.1]; exact out
     have eq : o=l++[x]++r := by simp [e]
     cases b : Debit.right x with
     | true =>
       simp only [act,b,↓reduceIte] at h
       have p := runs s zero o red ch slack last _ _ eq (spin v) w (spinGood a) h.2 m
         (.inl ⟨by rw [spinLoc]; exact out,me⟩)
       obtain ⟨gs,j,k,u⟩ := p
       exact ⟨gs,j,fun y t => ⟨(k y t).1,(k y t).2.1,by simp [(k y t).2.2]⟩,
         by simpa [timeIn,cost,no,b] using u⟩
     | false =>
       simp only [act,b,Bool.false_eq_true,↓reduceIte] at h
       have ag := jumpGood a
       cases i : s (loc (jump v)) with
       | false =>
         obtain ⟨gs,j,k,u⟩ := runs s zero o red ch slack last _ _ eq (jump v) w ag h.2 m
           (.inl ⟨i,me⟩)
         have nh : hit s x.site=false := by rw [(endpoint a h.1).1,out,i]; rfl
         exact ⟨gs,j,fun y t => ⟨(k y t).1,(k y t).2.1,by simp [(k y t).2.2]⟩,
           by simpa [timeIn,cost,no,nh] using u⟩
       | true =>
         obtain ⟨f,n,g,en⟩ := rootEntry s (l++[x]) _ ag.1
         have p := runs s zero o red ch slack last _ _ eq (jump v) w ag h.2 47
           (.inr ⟨i,enteredJump _ h.1 b,f,n,g,0,en,rfl⟩)
         have nh : hit s x.site=true := by rw [(endpoint a h.1).1,i]; simp
         exact pay (rs:=[]) p (by simpa using e : o=l++[]++x::r) ch (d:=0) (.inl rfl)
           (by simp [timeIn,no]; omega) (by simp [cost,nh,b])
 · have odd := a.2 (loc v) a.1 (by intro j; rw [j,zero] at ins; contradiction)
   simp only [show nw v.p v.d = loc v from rfl,↓reduceIte] at odd
   rcases parse ent odd (e ▸ red) h with ⟨len,sc⟩|⟨rs,x,t,rfl,st,tail⟩
   · refine ⟨[],by simp,by simp,?_⟩
     have bound := List.length_filter_le (fun x : Tick => s x.face) r
     unfold timeIn
     by_cases b : slack < 60
     · have q := doneScans (suffixFinish (l:=l) (e ▸ last b)) sc
       simp [q]
     omega
   let u := exitV v (rs.length+1)
   have gu := exitGood _ (rs.length+1) a
   have ju := jumpGood gu
   have ep := endpoint (s:=s) gu st.2.2.1
   rw [exitLoc,ins] at ep
   have c := costExit (r:=t) st (show hit s x.site=true by rw [ep.1]; rfl)
   have j : o=l++rs++x::t := by simpa using e
   obtain ⟨d,y,tok,b,lim,next⟩ := advance en a.1 odd st (rest:=t) (j ▸ ch)
   rw [← j] at tok
   have eq : o=l++rs++[x]++t := by simp [e]
   have le := timeLe rs x t s
   have score : z ≤ 47 := (safeInfo en.safeAt).2
   cases i : s (loc (jump u)) with
   | false =>
     have p := runs s zero o red ch slack last _ _ eq (jump u) w ju tail 0 (.inl ⟨i,rfl⟩)
     exact pay p j ch tok (by omega) c
   | true =>
     obtain ⟨f',n',g',en'⟩ := next (ep.2.mpr ⟨rfl,i⟩) ju.1
     have p := runs s zero o red ch slack last _ _ eq (jump u) w ju tail (47-y)
       (.inr ⟨i,enteredJump _ st.2.2.1 st.2.2.2,f',n',g',y,en',rfl⟩)
     exact pay p j ch tok (by omega) c
termination_by r.length
decreasing_by all_goals subst_vars <;> simp <;> omega
#print axioms runs
end Ant
