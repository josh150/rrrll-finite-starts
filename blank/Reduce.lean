module
public import Raw
@[expose] public section


/- Normalize by decreasing list length. The fake tick retains the opening ID and face. Each rewrite removes four child ticks and two incident crossings. -/

namespace Ant
open Debit
def Bad (l : List Tick) := ∃ (a b : List Tick) (d : Batch),
 d.Legal ∧ l = a ++ [d.opening] ++ d.scans ++ [d.closing] ++ b

theorem reduce (l : List Tick) : ∃ o ds, Red l o ds ∧ ¬Bad o := by
 by_cases h : Bad l
 · obtain ⟨a,b,d,ok,e⟩ := h
   have len : (a ++ [d.fake] ++ b).length < l.length := by
     rw [e]; simp; omega
   obtain ⟨o,ds,r,g⟩ := reduce (a ++ [d.fake] ++ b)
   exact ⟨o,_,e.symm ▸ Red.step ok r,g⟩
 exact ⟨l,[],Red.done _,h⟩
termination_by l.length

def timeIn (s : P → Bool) (l : List Tick) := (l.filter fun x => s x.face).length
def cost (s : P → Bool) (l : List Tick) :=
 (l.filter fun x => s x.site && !(Debit.right x)).length
def hit (s : P → Bool) (p : P) := s (ends p).1 || s (ends p).2
theorem balance {l o : List Tick} {ds : List Batch} (r : Red l o ds)
 (s : P → Bool) (inc : ∀ x ∈ l, x.face = (ends x.site).1 ∨ x.face = (ends x.site).2) :
 timeIn s l = timeIn s o + 4*localN s ds ∧
 cost (hit s) o + 2*localN s ds ≤ cost (hit s) l := by
 induction r with
 | done => simp [localN]
 | @step d a b o ds ok r ih =>
   obtain ⟨op,cl,eq,f,len,scan⟩ := ok
   have c := inc d.closing (by simp)
   have io := inc d.opening (by simp)
   have j := ih (by
     intro x m
     simp only [List.mem_append,List.mem_singleton] at m
     rcases m with (m|rfl)|m
     · exact inc x (by simp [m])
     · exact io
     exact inc x (by simp [m]))
   have a1 : Debit.right d.opening = false := by simp [Debit.right,orig,op]
   have a2 : Debit.right d.closing = false := by simp [Debit.right,orig,cl]
   have a3 : Debit.right d.fake = true := rfl
   have a4 : d.fake.face = d.opening.face := rfl
   have sc : (d.scans.filter fun x => hit s x.site && !Debit.right x) = [] := by
     apply List.filter_eq_nil_iff.mpr
     intro x m
     simp [(scan x m).1]
   have sf : (d.scans.filter fun x => s x.face) = if s d.child then d.scans else [] := by
     split
     next h => exact List.filter_eq_self.mpr (fun x m => by rw [(scan x m).2,h])
     next h => exact List.filter_eq_nil_iff.mpr (fun x m => by simp [(scan x m).2,h])
   have link : s d.child = true → hit s d.closing.site = true := by
     unfold hit; grind
   cases u : s d.child <;> cases v : hit s d.closing.site <;>
     simp [timeIn,cost,localN,List.filter_append,a1,a2,a3,eq,sc,u,v] at j ⊢ <;> grind

def shell (d : Nat) (p : P) := decide (d ≤ norm p)
theorem occupation (t d : Nat) : timeIn (shell d) (raw t) = tail d t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   unfold timeIn at *
   rw [snoc,List.filter_append,List.length_append,ih,tail]
   simp [shell,tick,dist]
   by_cases h : d ≤ norm (face t) <;> simp [h]

theorem rawCost (t d : Nat) : cost (hit (shell d)) (raw t) = total (turns (near d)) t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   unfold cost at *
   rw [snoc,List.filter_append,List.length_append,ih,add]
   have a : phase (run t) < 5 := Nat.mod_lt _ (by decide)
   simp [turns,near,hit,shell,Debit.right,orig,tick]
   grind
#print axioms reduce
#print axioms balance
end Ant
