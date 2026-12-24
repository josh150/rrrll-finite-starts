module
public import Upper
public import Debit
@[expose] public section


/- Map physical time to immutable tick IDs. Count the crossings at selected sites by removing one site at a time and applying the single-site phase potential. -/

namespace Ant
open Dir Debit
def ends (p : P) : P × P :=
 if diag p % 2 = 0 then (nw p N,nw p S) else (nw p E,nw p W)
def tick (t : Nat) : Tick := ⟨t,(run t).p,face t,phase (run t)⟩
def raw (t : Nat) := (List.range t).map tick
theorem snoc (t : Nat) : raw (t+1) = raw t ++ [tick t] := by simp [raw,List.range_succ]
theorem chronological (t : Nat) : Chron (raw t) :=
 List.pairwise_map.mpr List.pairwise_lt_range

theorem incident (t : Nat) (x : Tick) (h : x ∈ raw t) :
 x.face = (ends x.site).1 ∨ x.face = (ends x.site).2 := by
 obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
 simp only [tick,face,ends,color]
 cases (run i).d <;> simp [axis]

theorem extend (p : P) (l : List Tick) (x : Tick) (k : Nat)
 (hk : k < 5) (h : Reads p k l)
 (e : x.site = p → x.phase = (k+(l.filter (fun y => decide (y.site=p))).length)%5) :
 Reads p k (l ++ [x]) := by
 induction l generalizing k with
 | nil =>
   simp [Reads]
   -- starting residue
   simp at e; grind
 | cons y ys ih =>
   by_cases a : y.site = p
   · simp [Reads,a] at h ⊢
     refine ⟨h.1,ih _ (by omega) h.2 ?_⟩
     simp [a] at e
     intro b
     rw [e b]
     omega
   · simp [Reads,a] at h e ⊢
     exact ih _ hk h e

theorem siteCount (p : P) (t : Nat) :
 ((raw t).filter (fun x => decide (x.site=p))).length = (run t).v p := by
 induction t with
 | zero => rfl
 | succ t ih =>
   rw [snoc,List.filter_append,List.length_append,ih]
   change _ = (run t).v p + if p = (run t).p then 1 else 0
   by_cases e : p = (run t).p <;> simp [tick,e,Ne.symm]

theorem clocks (p : P) (t : Nat) : Reads p 0 (raw t) := by
 induction t with
 | zero => trivial
 | succ t ih =>
   rw [snoc]
   apply extend _ _ _ _ (by decide) ih
   rw [siteCount]
   simp [tick,phase]; grind

def near (d : Nat) (p : P) :=
 decide (d ≤ norm (ends p).1 ∨ d ≤ norm (ends p).2)
def total (f : Tick → Bool) (t : Nat) := ((raw t).filter f).length
theorem add (f : Tick → Bool) (t : Nat) :
 total f (t+1) = total f t + if f (tick t) then 1 else 0 := by
 unfold total
 rw [snoc,List.filter_append,List.length_append]
 cases h : f (tick t) <;> simp [h]

def readsAt (s : P → Bool) (x : Tick) := s x.site
def turns (s : P → Bool) (x : Tick) := s x.site && decide (3 ≤ x.phase)
def pot (n : Nat) := 2*(n%5) - if n%5=4 then 5 else 0
def single (p : P) (q : P) := decide (q=p)
theorem localClock (p : P) (t : Nat) :
 5*total (turns (single p)) t + pot ((run t).v p) = 2*total (readsAt (single p)) t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   rw [add,add]
   change _ + pot ((run t).v p + if p = (run t).p then 1 else 0) = _
   by_cases e : p = (run t).p
   · subst p
     simp [pot,readsAt,single,tick,turns,phase] at ih ⊢
     grind
   simp [e,Ne.symm e,turns,readsAt,single,tick,ih]

def withoutSite (s : P → Bool) (p q : P) := s q && decide (q ≠ p)
theorem partitionSite (s : P → Bool) (p : P) (h : s p = true) (t : Nat)
 (f : (P → Bool) → Tick → Bool) (a : f = turns ∨ f = readsAt) :
 total (f s) t = total (f (withoutSite s p)) t + total (f (single p)) t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   rw [add,add,add,ih]
   by_cases e : (tick t).site = p <;> rcases a with rfl|rfl <;>
     simp [turns,readsAt,withoutSite,single,e,h] <;> grind

theorem clockBound (t : Nat) (s : P → Bool) :
 5*total (turns s) t ≤ 2*total (readsAt s) t := by
 induction t generalizing s with
 | zero => exact Nat.zero_le _
 | succ t ih =>
   let p := (tick t).site
   have ignore (u : P → Bool) (e : u p = false) :
       5*total (turns u) (t+1) ≤ 2*total (readsAt u) (t+1) := by
     unfold p at e
     rw [add,add]
     simpa [turns,readsAt,e] using ih u
   cases e : s p with
   | false => exact ignore _ e
   | true =>
     rw [partitionSite s p e _ turns (.inl rfl),partitionSite s p e _ readsAt (.inr rfl)]
     have a := ignore (withoutSite s p) (by simp [withoutSite])
     have b := localClock p (t+1)
     omega

theorem nearSource (t d : Nat) (h : near (d+1) (run t).p = true) : d ≤ dist t := by
 unfold near ends at h
 rw [color] at h
 unfold dist face norm
 cases e : (run t).d <;> simp [e,axis,nw,norm] at h ⊢ <;> omega

theorem nearBound (t d : Nat) : total (readsAt (near (d+1))) t ≤ tail d t := by
 induction t with
 | zero => exact Nat.zero_le _
 | succ t ih =>
   rw [add,tail]
   simp only [readsAt,tick]
   have := nearSource t d
   grind

theorem crossingBound (t d : Nat) :
 5*total (turns (near (d+1))) t ≤ 2*tail d t :=
 Nat.le_trans (clockBound _ _) (Nat.mul_le_mul_left _ (nearBound _ _))

theorem debitBound {t : Nat} {l : List Tick} {ds : List Batch} {gs : List Gap}
 (r : Red (raw t) l ds) (S : P → Bool)
 (order : gs.Pairwise (fun g h => g.lo.id < h.lo.id))
 (ok : ∀ g ∈ gs, g.valid l)
 (internal : ∀ g ∈ gs, S (ends g.lo.site).1 ∧ S (ends g.lo.site).2) :
 (gs.map (charge l)).sum ≤ 3 * localN S ds :=
 localized r (chronological t) order ok (fun p => ⟨0,clocks p t⟩) ends S (incident t) internal
#print axioms crossingBound
#print axioms debitBound
end Ant
