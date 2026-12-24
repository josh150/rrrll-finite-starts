module
public import Plane
@[expose] public section


/- Stop at the first attainment of a face record. An earlier crossing of its entry site would already visit both incident faces. Hence the last read has phase three. -/

namespace Ant
open Dir
def dist (t : Nat) := norm (face t)
def tail (d : Nat) : Nat → Nat
 | 0 => 0
 | t+1 => tail d t + if d ≤ dist t then 1 else 0

theorem adjacent (t : Nat) : dist (t+1) ≤ dist t + 1 := by
 unfold dist face norm
 rw [run]
 simp only [step,out]
 split <;> cases (run t).d <;> simp [left,right,go,nw] <;> omega

theorem same (t : Nat) (h : phase (run t) < 3) : face (t+1) = face t := by
 unfold face
 rw [run]
 simp only [step,out,h,ite_true]
 cases (run t).d <;> simp [right,go,nw]

theorem zeroTail (t : Nat) : tail 0 t = t := by
 induction t <;> simp_all [tail]

theorem complement (t : Nat) : home t + tail 1 t = t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   rw [home,tail]
   by_cases h : face t = (0,0)
   · have a : dist t = 0 := by rw [dist,h]; rfl
     simp [h,a]; omega
   · have a : 1 ≤ dist t := by
       unfold dist norm
       simp [Prod.ext_iff] at h
       omega
     simp [h,a]; omega

def Fresh (t : Nat) := ∀ i, i < t → dist i < dist t
theorem newSite (t : Nat) (h : Fresh (t+1)) :
    phase (run t) = 3 := by
 have jump := h t (by omega)
 have lo : 3 ≤ phase (run t) := by
   apply Classical.byContradiction; intro hf
   unfold dist at jump
   rw [same t (by omega)] at jump
   omega
 have no (i : Nat) (hi : i < t) (e : (run i).p = (run t).p) :
     phase (run i) < 3 := by
   have a := h i (by omega)
   have b := h (i+1) (by omega)
   have c := color i
   rw [e,color] at c
   apply Classical.byContradiction; intro hf
   have both (j : Nat) (g : 3 ≤ phase (run j)) :
       face (j+1) = nw (run j).p (right (right (run j).d)) := by
     unfold face
     rw [run]
     simp only [step,out,ite_eq_right (Nat.not_lt.mpr g)]
     cases (run j).d <;> simp [go,nw,right,left]
   unfold dist at a b
   rw [both i (by omega),both t lo,e] at b
   rw [both t lo,face,e] at a
   cases ei : (run i).d <;> cases et : (run t).d <;>
     simp [ei,et,axis,right] at a b c
 have bound (j : Nat) (hj : j ≤ t) : (run j).v (run t).p ≤ 3 := by
   induction j with
   | zero => exact Nat.zero_le _
   | succ j ih =>
     specialize ih (by omega)
     change (run j).v (run t).p + (if (run t).p = (run j).p then 1 else 0) ≤ 3
     split
     next e =>
       have a := no j (by omega) e.symm
       unfold phase at a
       rw [← e] at a
       omega
     omega
 have a := bound t (by omega)
 unfold phase at *
 omega

theorem first (t : Nat) : ∃ i, i ≤ t ∧ Fresh i ∧ dist t ≤ dist i := by
 cases t with
 | zero => exact ⟨0,by decide,fun i h => by omega,by decide⟩
 | succ t =>
   -- Strengthen via least witness instead.
   by_cases h : Fresh (t+1)
   · exact ⟨_,Nat.le_refl _,h,Nat.le_refl _⟩
   · unfold Fresh at h
     simp only [Classical.not_forall,Nat.not_lt] at h
     obtain ⟨i,hi,a⟩ := h
     obtain ⟨j,hj,b,c⟩ := first i
     exact ⟨j,by omega,b,by omega⟩
termination_by t

theorem power (t : Nat) (h : ∀ d, 50*tail (d+1) t ≤ 49*tail d t) (n : Nat) :
 50^n * tail n t ≤ 49^n * t := by
 induction n with
 | zero => simp [zeroTail]
 | succ n ih =>
   rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm (49^n),Nat.mul_assoc]
   apply Nat.le_trans (Nat.mul_le_mul_left _ (h n))
   rw [Nat.mul_left_comm]
   exact Nat.mul_le_mul_left _ ih

theorem positive (t d : Nat) (a : d ≤ dist t) : 1 ≤ tail d (t+1) := by
 rw [tail,ite_eq_left a]; omega

theorem maximum (t : Nat) : ∃ i, i ≤ t ∧ record t = norm (run i).p := by
 induction t with
 | zero => exact ⟨0,by decide,rfl⟩
 | succ t ih =>
   obtain ⟨i,h,e⟩ := ih
   rw [record,e]
   by_cases a : norm (run i).p ≤ norm (run (t+1)).p
   · exact ⟨_,Nat.le_refl _,Nat.max_eq_right a⟩
   exact ⟨i,by omega,Nat.max_eq_left (by omega)⟩

theorem recordConversion (T : Nat) (ht : 1 ≤ T)
 (contract : ∀ t, t+1 ≤ T → Fresh (t+1) → phase (run t) = 3 →
    ∀ d, 50*tail (d+1) (t+1) ≤ 49*tail d (t+1)) :
 50^(record T-2) ≤ 49^(record T-2)*T := by
 obtain ⟨i,hi,e⟩ := maximum T
 obtain ⟨j,hj,f,b⟩ := first i
 have c := corner i
 change norm (run i).p ≤ dist i + 1 at c
 cases j with
 | zero =>
   have : dist 0 = 0 := rfl
   rw [show record T-2=0 by omega]
   simpa using ht
 | succ j =>
   have a := adjacent j
   have p := positive j (record T-2) (by omega)
   exact Nat.le_trans (Nat.le_mul_of_pos_right _ p)
    (Nat.le_trans (power _ (contract j (by omega) f (newSite j f)) _)
     (Nat.mul_le_mul_left _ (by omega)))

theorem homeConversion (t : Nat) (h : 50 * tail 1 t ≤ 49 * tail 0 t + 150) :
 t ≤ 50 * (home t + 3) := by
 rw [zeroTail] at h
 have := complement t
 omega
#print axioms newSite
#print axioms recordConversion
#print axioms homeConversion
end Ant
