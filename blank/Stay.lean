module
public import Entry
@[expose] public section


/- Process up to two skips and one crossing. An unaffordable extension restarts at score zero, dropping the negative prefix. The debt witness is extracted before restarting. -/

namespace Ant
open Worm Debit
def Scans (v : View) (rs : List Tick) : Prop :=
 match rs with
 | [] => True
 | x::xs => valid v x ∧ Debit.right x = true ∧ Scans (spin v) xs
def Stay (v : View) (rs : List Tick) (x : Tick) :=
 rs.length ≤ 2 ∧ Scans v rs ∧ valid (exitV v (rs.length+1)) x ∧ Debit.right x = false
variable {s : P → Bool} {l rs : List Tick} {v : View} {f : Frame} {n g z : Nat} {x : Tick}

theorem readOther {p q : P} (a : smallAt f p) (b : smallAt f q) (e : p ≠ q)
 (g i : Nat) (h : i < 8) :
 read (set g (slot f p) i) (slot f q) = read g (slot f q) := by
 rw [readSet _ _ _ _ h,ite_eq_right (fun j => e (uniqueSlot a b j.symm))]

theorem skipLt (f g v) : skip (cell f g v) < 8 := by
 unfold skip cell; rw [digit]; split <;> omega
theorem crossLt (v) : cross (bit v) < 8 := by unfold cross; split <;> decide
theorem fillLt (f g v) : fill (cell f g v) (bit v) < 8 := by
 unfold fill cell; rw [digit]; split <;> omega

theorem updateStay (en : Entry s l v f n g z) (ev : evenV v) (st : Stay v rs x)
 (i : internal s x.site) (ch : Chron (l++rs++[x])) :
 let k := rs.length+1
 let w := exitV v k
 let u := updated f v g k
 matchesBoard s f (l++rs++[x]) (jump w).m u ∧ cell f u (back (jump w)) ≠ 0 := by
 have a := (ports en ev v rfl).1
 have b := (ports en ev (spin v) (spinLoc _)).1
 have c := (ports en ev (spin (spin v)) (by simp [spinLoc])).1
 obtain ⟨ab,ac,bc⟩ := distinctPorts v
 obtain ⟨len,sc,ok,r⟩ := st
 rw [ok.1] at i
 match rs with
 | [] =>
   have h := crossBoard en.board a ok r i (by simpa using ch)
   have j := fillBoard h b
   have k := fillBoard j c
   have mb : (jump v).m (spin v).p = v.m (spin v).p := by simp [jump,flip,Ne.symm ab]
   have mc : (jump v).m (spin (spin v)).p = v.m (spin (spin v)).p := by simp [jump,flip,Ne.symm ac]
   change matchesBoard s f _ (jump v).m (updated f v g 1) ∧ cell _ _ (back (jump v)) ≠ 0
   simp [updated,cell,backJump]
   rw [mb,mc,readOther b c bc _ _ (by unfold fill; rw [digit]; split <;> omega),
     readOther a b ab _ _ (by unfold cross; split <;> decide), readOther a c ac _ _ (by unfold cross; split <;> decide)] at k
   constructor
   · exact k
   rw [readOther c a ac.symm _ _ (by unfold fill; rw [digit]; split <;> omega),
       readOther b a ab.symm _ _ (by unfold fill; rw [digit]; split <;> omega),readSet _ _ _ _ (crossLt v)]
   simp [cross]; grind
 | [y] =>
   have h := skipBoard en.board a sc.1 sc.2.1
   have j := crossBoard (v:=spin v) h b ok r i ch
   have k := fillBoard j c
   have mc : (jump (spin v)).m (spin (spin v)).p = v.m (spin (spin v)).p := by
     change (if (spin (spin v)).p = (spin v).p then _ else _) = _
     rw [ite_eq_right bc.symm]; rfl
   change matchesBoard s f _ (jump (spin v)).m (updated f v g 2) ∧ cell _ _ (back (jump (spin v))) ≠ 0
   simp [updated,cell,backJump]
   rw [mc,readOther b c bc _ _ (by unfold cross; split <;> decide),
     readOther a c ac _ _ (by unfold skip; rw [digit]; split <;> omega)] at k
   constructor
   · simp at k; exact k
   rw [readOther c b bc.symm _ _ (by unfold fill; rw [digit]; split <;> omega),readSet _ _ _ _ (crossLt (spin v))]
   simp [cross]; grind
 | [y,t] =>
   have h := skipBoard en.board a sc.1 sc.2.1
   have j := skipBoard (v:=spin v) h b sc.2.2.1 sc.2.2.2.1
   have k := crossBoard (v:=spin (spin v)) j c ok r i (by simpa using ch)
   rw [readOther a b ab _ _ (by unfold skip; rw [digit]; split <;> omega)] at k
   change matchesBoard s f _ (jump (spin (spin v))).m (updated f v g 3) ∧ cell _ _ (back (jump (spin (spin v)))) ≠ 0
   simp [updated,cell,backJump]
   constructor
   · simp at k; exact k
   rw [readSet _ _ _ _ (crossLt (spin (spin v)))]
   simp [cross]; grind
 | _::_::_::_ => simp at len

theorem scanBit {v : View} {y : Tick} (a : valid v y) (b : Debit.right y=true) :
 bit v=0 := by
 simp [bit,a.2.2.2]
 simp [Debit.right,orig] at b; grind

theorem stayBits (st : Stay v rs x) :
 (2 ≤ rs.length+1 → bit v=0) ∧ (3 ≤ rs.length+1 → bit (spin v)=0) := by
 obtain ⟨a,b,_⟩ := st
 match rs with
 | [] => simp
 | [_] => exact ⟨fun _ => scanBit b.1 b.2.1,by simp⟩
 | [_ ,_] => exact ⟨fun _ => scanBit b.1 b.2.1,fun _ => scanBit b.2.2.1 b.2.2.2.1⟩
 | _::_::_::_ => simp at a

theorem exitLoc (v : View) (k : Nat) : loc (exitV v k) = loc v := by
 unfold exitV; split; rfl; split <;> simp [spinLoc]

theorem sameDebt (en : Entry s l v f n g z) (ev : evenV v) (st : Stay v rs x) :
 due s (l++rs) x.site (cell f g (exitV v (rs.length+1))) := by
 have h := (en.board _ (ports en ev _ (exitLoc v (rs.length+1))).1).2
 rw [st.2.2.1.1]
 have ext (p : P) (j : ∀ y ∈ rs, y.site ≠ p) (t : Nat) (d : due s l p t) :
     due s (l++rs) p t := by
   intro u
   obtain ⟨a,b,c,e,i,o,m⟩ := d u
   have no : rs.filter (later b) = [] := by
     apply List.filter_eq_nil_iff.mpr
     intro y hy; simp [later,i,j y hy]
   refine ⟨a,b,by simp [c],e,i,?_,by simpa [List.filter_append,no] using m⟩
   intro y hy z
   rcases List.mem_append.mp hy with k|k
   · exact o _ k z
   simp [later,i,j y k] at z
 apply ext _ _ _ h
 obtain ⟨a,b,c⟩ := distinctPorts v
 obtain ⟨len,sc,_⟩ := st
 match rs with
 | [] => simp
 | [_] => simp [sc.1.1,exitV,a]
 | [_,_] => simp [sc.1.1,sc.2.2.1.1,exitV,b,c]
 | _::_::_::_ => simp at len

def Token (s : P → Bool) (o : List Tick) (x : Tick) (d : Nat) :=
 d=0 ∨ ∃ g : Gap, g.hi=x ∧ g.valid o ∧ internal s g.lo.site ∧ d ≤ charge o g

theorem advance {rest : List Tick} (en : Entry s l v f n g z) (ev : evenV v)
 (odd : degree v.m (loc v)%2=1) (st : Stay v rs x) (ch : Chron (l++rs++x::rest)) :
 ∃ d z', Token s (l++rs++x::rest) x d ∧ z+20*(rs.length+1) ≤ 49+6*d+z' ∧ z' ≤ 47 ∧
 (internal s x.site → evenV (jump (exitV v (rs.length+1))) →
  ∃ f' n' g', Entry s (l++rs++[x]) (jump (exitV v (rs.length+1))) f' n' g' z') := by
 let k := rs.length+1
 let w := exitV v k
 let d := cell f g w - 2
 have tok : Token s (l++rs++x::rest) x d := by
   by_cases h : cell f g w ≤ 2
   · exact .inl (by unfold d; omega)
   have a := (en.board _ (ports en ev _ (exitLoc v k)).1).1 (by change cell f g w ≠ 0; omega)
   have b := st.2.2.1
   have e : x.phase=3 := by
     have r := st.2.2.2
     simp [Debit.right,orig] at r
     have wm : v.m=w.m := by unfold w exitV; split; rfl; split <;> rfl
     rw [wm] at a
     change cell f g w = 1 ↔ w.m w.p=true at a
     change valid w x at b
     rw [b.2.2.2] at a
     have := b.2.2.1
     grind
   exact .inr (extract (sameDebt en ev st) x rest ch e rfl (by exact Nat.lt_of_not_ge h))
 by_cases fund : 49+6*d ≤ z+20*k
 · have h := play en ev odd k ⟨by unfold k; omega,by have := st.1; unfold k; omega⟩
     (stayBits st).1 (stayBits st).2 fund
   refine ⟨d,z+20*k-(49+6*d),tok,by unfold k at *; omega,(safeInfo h).2,?_⟩
   intro i _
   have c : Chron (l++rs++[x]) := by
     unfold Chron at *
     rw [List.pairwise_append] at *
     exact ⟨ch.1,by simp,by intro y m t ht; simp at ht; subst t; exact ch.2.2 _ m x (by simp)⟩
   have u := updateStay en ev st i c
   exact ⟨f,n+1,updated f v g k,en.even,(ports en ev _ (exitLoc v k)).2.2.2,u.1,u.2,h⟩
 exact ⟨d,0,tok,by unfold k at *; omega,by decide,fun _ j => rootEntry _ _ _ j⟩
#print axioms advance
end Ant
