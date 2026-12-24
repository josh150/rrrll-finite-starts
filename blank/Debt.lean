module
public import Geometry
@[expose] public section


/- A digit above two carries a witness in the processed prefix. It records an internal erasure followed at that site only by rights. The next addition turns this witness into a chargeable gap. -/

namespace Ant
open Debit Worm
def internal (s : P → Bool) (p : P) := s (ends p).1 = true ∧ s (ends p).2 = true
def later (x : Tick) (y : Tick) := decide (y.site=x.site ∧ x.id < y.id)
def due (s : P → Bool) (l : List Tick) (p : P) (n : Nat) :=
 2 < n → internal s p ∧ ∃ x ∈ l, x.phase=4 ∧ x.site=p ∧
 (∀ y ∈ l, later x y = true → Debit.right y = true) ∧
 n+(l.filter (later x)).length ≤ 5

theorem extendDue {s l p n} (h : due s l p n) (x : Tick)
 (r : x.site=p → Debit.right x = true) :
 due s (l++[x]) p (if x.site=p then skip n else n) := by
 intro b
 unfold skip at *
 obtain ⟨u,y,m,e,f,a,c⟩ := h (by split at b <;> grind)
 refine ⟨u,y,by simp [m],e,f,?_,?_⟩
 · simp only [List.mem_append,List.mem_singleton,later,decide_eq_true_eq] at *
   grind
 rw [List.filter_append,List.length_append]
 by_cases k : x.site=p <;> simp [later,f,k] at * <;> grind

theorem extract {s l p n} (h : due s l p n) (x : Tick) (r : List Tick)
 (ch : Chron (l++x::r)) (a : x.phase=3) (e : x.site=p) (b : 2 < n) :
 ∃ g : Gap, g.hi=x ∧ g.valid (l++x::r) ∧ internal s g.lo.site ∧
 n-2 ≤ charge (l++x::r) g := by
 obtain ⟨u,y,m,v,f,z,c⟩ := h b
 obtain ⟨_,j,k⟩ := List.pairwise_append.mp ch
 have xy := k y m x (by simp)
 have jr := (List.pairwise_cons.mp j).1
 let g : Gap := ⟨y,x⟩
 have no (w : Tick) (hw : w ∈ x::r) : Debit.inside g w = false := by
   simp [Debit.inside,g] at *
   grind
 refine ⟨g,rfl,⟨List.mem_append_left _ m,by simp [g],v,a,by exact f.trans e.symm,xy,?_⟩,
    by simpa [g,f] using u,?_⟩
 · intro w hw i
   rcases List.mem_append.mp hw with t|t
   · exact z w t (by simp [Debit.inside,g,later] at *; grind)
   rw [no _ t] at i; contradiction
 have a1 : ((x::r).filter (Debit.inside g))=[] :=
   List.filter_eq_nil_iff.mpr (by intro w hw; simp [no w hw])
 have le : (l.filter (Debit.inside g)).length ≤ (l.filter (later y)).length := by
   have a2 : (l.filter (later y)).filter (Debit.inside g) = l.filter (Debit.inside g) := by
     rw [List.filter_filter]
     apply List.filter_congr
     intro w _
     simp [later,Debit.inside,g]; grind
   rw [← a2]; exact List.length_filter_le _ _
 have le2 := (List.Sublist.filter (Debit.inside g)
    (List.filter_sublist (p:=Debit.right) (l:=l++x::r))).length_le
 rw [List.filter_append (p:=Debit.inside g) (l₁:=l),a1,List.append_nil] at le2
 unfold charge count
 omega

def agrees (s : P → Bool) (l : List Tick) (m : P → Bool) (p : P) (n : Nat) :=
 (n ≠ 0 → (n=1 ↔ m p = true)) ∧ due s l p n
def smallAt (f : Frame) (p : P) := small (mid f p) 60
def matchesBoard (s : P → Bool) (f : Frame) (l : List Tick) (m : P → Bool) (g : Nat) :=
 ∀ p, smallAt f p → agrees s l m p (read g (slot f p))

variable {s : P → Bool} {f : Frame} {l : List Tick} {v : View} {g : Nat} {x : Tick}
theorem fitBit {m p n} (h : agrees s l m p n) : fits n (m p).toNat = true := by
 have j := h.1
 cases e : m p <;> simp [fits,e] at j ⊢ <;> grind

theorem fillBoard {m p} (h : matchesBoard s f l m g) (a : smallAt f p) :
 matchesBoard s f l m (set g (slot f p) (fill (read g (slot f p)) (m p).toNat)) := by
 have b : fill (read g (slot f p)) (m p).toNat < 8 := by
   unfold fill; rw [digit]; split <;> omega
 intro q u
 rw [readSet _ _ _ _ b]
 split
 next e =>
   obtain rfl := uniqueSlot u a e
   unfold fill
   split
   · cases k : m q <;> simp [agrees,due,k]
   exact h _ u
 exact h _ u

theorem skipBoard (h : matchesBoard s f l v.m g) (a : smallAt f v.p)
 (ok : valid v x) (r : Debit.right x = true) :
 matchesBoard s f (l++[x]) v.m (set g (slot f v.p) (skip (read g (slot f v.p)))) := by
 have b : skip (read g (slot f v.p)) < 8 := by unfold skip; rw [digit]; split <;> omega
 intro q u
 obtain ⟨i,j⟩ := h q u
 have k := extendDue j x (fun _ => r)
 rw [readSet _ _ _ _ b]
 rw [ok.1] at k
 by_cases e : q=v.p
 · subst q
   have z := ok.2.2.2
   simp [Debit.right,orig] at r
   simp at k ⊢
   exact ⟨by unfold skip; grind,k⟩
 rw [ite_eq_right (fun z => e (uniqueSlot u a z))]
 rw [ite_eq_right (Ne.symm e)] at k
 exact ⟨i,k⟩

theorem crossBoard (h : matchesBoard s f l v.m g) (a : smallAt f v.p)
 (ok : valid v x) (r : Debit.right x = false) (i : internal s v.p) (ch : Chron (l++[x])) :
 matchesBoard s f (l++[x]) (jump v).m (set g (slot f v.p) (cross (v.m v.p).toNat)) := by
 have b : cross (v.m v.p).toNat < 8 := by unfold cross; split <;> decide
 intro q u
 rw [readSet _ _ _ _ b]
 by_cases e : q=v.p
 · subst q
   rw [ite_eq_left rfl]
   constructor
   · cases k : v.m v.p <;> simp [jump,flip,k,cross]
   intro z
   have a4 := ok.2.2.2
   have t : x.phase=4 := by simp [cross,a4] at z; grind
   refine ⟨i,x,by simp,t,ok.1,?_,?_⟩
   · intro y m
     have le : y.id ≤ x.id := by
       have j := (List.pairwise_append.mp ch).2.2
       simp at m
       rcases m with m|rfl
       · exact Nat.le_of_lt (j y m x (by simp))
       exact Nat.le_refl _
     simp [later]; omega
   have no : (l.filter (later x)) = [] := by
     apply List.filter_eq_nil_iff.mpr
     intro y m
     have := (List.pairwise_append.mp ch).2.2 y m x (by simp)
     simp [later]; omega
   rw [List.filter_append,no]
   simp [later,cross]; grind
 rw [ite_eq_right (fun z => e (uniqueSlot u a z))]
 obtain ⟨b1,b2⟩ := h q u
 have k := extendDue b2 x (by rw [ok.1]; grind)
 rw [ite_eq_right (by rw [ok.1]; grind)] at k
 exact ⟨by simpa [jump,flip,e] using b1,k⟩
#print axioms extract
#print axioms crossBoard
end Ant
