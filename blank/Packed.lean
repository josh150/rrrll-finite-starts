module
public import Check
@[expose] public section


/- The packed search uses base-eight digits. Prove the update law by separating lower, current and higher digits. -/

namespace Worm
def unitAt (e : Nat) := 2^(3*e)
theorem pos (e : Nat) : 0 < unitAt e := Nat.pow_pos (by decide)
theorem gap {e f : Nat} (h : e < f) : ∃ k, unitAt f = unitAt e * 8 * k := by
 obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3*e+3 ≤ 3*f by omega)
 unfold unitAt
 exact ⟨2^k,by rw [hk,Nat.pow_add,Nat.pow_add]⟩

theorem digit (g e : Nat) : read g e = g / unitAt e % 8 := by
 unfold read unitAt
 exact congrArg (· % 8) (Nat.shiftRight_eq_div_pow _ _)

theorem form (g e v : Nat) :
 set g e v = g % unitAt e + unitAt e * (v + 8*(g / unitAt e / 8)) := by
 have a := Nat.mod_add_div g (unitAt e)
 have b := congrArg (unitAt e * ·) (Nat.mod_add_div (g / unitAt e) 8)
 rw [Nat.mul_add] at b
 change g - (read g e <<< (3*e)) + (v <<< (3*e)) = _
 rw [digit,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
 unfold unitAt at *
 rw [Nat.mul_comm (_ % 8),Nat.mul_comm v,Nat.mul_add]
 omega

theorem splitDigit (g e v : Nat) :
 set g e v / unitAt e = v + 8*(g / unitAt e / 8) ∧
 set g e v % unitAt e = g % unitAt e := by
 apply (Nat.div_mod_unique (pos e)).mpr
 exact ⟨(form g e v).symm,Nat.mod_lt _ (pos e)⟩

theorem readSet (g e v f : Nat) (h : v < 8) :
 read (set g e v) f = if f=e then v else read g f := by
 rw [digit,digit]
 obtain ⟨a,b⟩ := splitDigit g e v
 rcases Nat.lt_trichotomy f e with l|rfl|l
 · obtain ⟨k,hk⟩ := gap l
   have aux (n : Nat) : n / unitAt f % 8 = n % unitAt e / unitAt f % 8 := by
     have t := Nat.mod_add_div n (unitAt e)
     rw [hk,Nat.mul_assoc, Nat.mul_assoc] at t
     conv => lhs; rw [← t]
     rw [Nat.add_mul_div_left _ _ (pos f),Nat.mul_assoc 8,Nat.add_mul_mod_self_left,hk,Nat.mul_assoc]
   rw [ite_eq_right (by omega),aux (set g e v),b,← aux]
 · rw [a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,ite_eq_left rfl]
 · obtain ⟨k,hk⟩ := gap l
   rw [ite_eq_right (by omega),hk,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
     ← Nat.div_div_eq_div_mul g,← Nat.div_div_eq_div_mul g,a,
     Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,Nat.zero_add]
#print axioms readSet
end Worm
