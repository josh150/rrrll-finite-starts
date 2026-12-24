module
public import Std
@[expose] public section

set_option autoImplicit false
namespace Debit
abbrev Site := Int × Int
abbrev Face := Int × Int
-- 0,1,2 physical rights, 3 addition, 4 erasure, 5 synthetic right
structure Tick where
  id : Nat
  site : Site
  face : Face
  phase : Nat

def orig (x : Tick) := decide (x.phase < 3)
def right (x : Tick) := orig x || decide (x.phase = 5)
def Chron (l : List Tick) := l.Pairwise (fun x y => x.id < y.id)
structure Batch where
  opening : Tick
  child : Face
  scans : List Tick
  closing : Tick

def Batch.Legal (d : Batch) :=
  d.opening.phase = 3 ∧ d.closing.phase = 4 ∧ d.opening.site = d.closing.site ∧
  d.closing.face = d.child ∧ d.scans.length = 3 ∧
  ∀ x ∈ d.scans, right x = true ∧ x.face = d.child

def Batch.fake (d : Batch) := {d.opening with phase := 5}

-- One arbitrary contextual rewrite followed by the rest of the trace.
inductive Red : List Tick → List Tick → List Batch → Prop where
  | done (l) : Red l l []
  | step {d : Batch} {pre post out ds} (ok : d.Legal)
      (tail : Red (pre ++ [d.fake] ++ post) out ds) :
      Red (pre ++ [d.opening] ++ d.scans ++ [d.closing] ++ post) out (d::ds)

def owned (ds : List Batch) := ds.flatMap (fun d => d.scans.filter orig)
def localN (S : Face → Bool) (ds : List Batch) :=
  (ds.filter fun d => S d.child).length

variable {raw out : List Tick} {ds : List Batch}

theorem partition (r : Red raw out ds) :
    (raw.filter orig).Perm (owned ds ++ out.filter orig) := by
  induction r with
  | done => simp [owned]
  | @step d pre post out ds ok _ ih =>
    have a : orig d.opening = false := by simp [orig,ok.1]
    have b : orig d.closing = false := by simp [orig,ok.2.1]
    have c : orig d.fake = false := rfl
    simp [List.filter_append,a,b,c,owned,List.append_assoc] at ih ⊢
    have p := List.perm_append_comm (l₁:=pre.filter orig) (l₂:=d.scans.filter orig)
      |>.append_right (post.filter orig)
    rw [List.append_assoc,List.append_assoc] at p
    exact p.trans (ih.append_left _)

theorem ownership (r : Red raw out ds) (ch : Chron raw) :
    ((owned ds ++ out.filter orig).map Tick.id).Nodup := by
  rw [← ((partition r).map Tick.id).nodup_iff]
  exact List.pairwise_map.mpr ((List.Pairwise.sublist List.filter_sublist ch).imp
    (by intro a b h; exact Nat.ne_of_lt h))

theorem crossings (r : Red raw out ds) {x : Tick} (m : x ∈ out)
    (h : x.phase = 3 ∨ x.phase = 4) : x ∈ raw := by
  induction r with
  | done => exact m
  | @step d pre post out ds ok _ ih =>
    have ne : x ≠ d.fake := by intro e; rw [e] at h; simp [Batch.fake] at h
    simp only [List.mem_append,List.mem_singleton] at ih ⊢
    grind

theorem capacity (r : Red raw out ds) (S : Face → Bool) :
    ((owned ds).filter (fun x => S x.face)).length ≤ 3 * localN S ds := by
  induction r with
  | done => simp [owned]
  | @step d pre post out ds ok _ ih =>
    obtain ⟨_,_,_,_,len,faces⟩ := ok
    have a := List.length_filter_le orig d.scans
    have b := List.length_filter_le (fun x : Tick => S x.face) (d.scans.filter orig)
    cases v : S d.child with
    | true => simp [owned,localN,v,List.filter_append] at ih b ⊢; omega
    | false =>
      have nil : ((d.scans.filter orig).filter (fun x => S x.face)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x m
        simp [(faces x (List.mem_filter.mp m).1).2,v]
      simp only [List.filter_filter] at nil
      simp [owned,localN,v,List.filter_append,nil] at ih ⊢
      omega

-- The raw subsequence at a given physical site follows the cycle.
def Reads (z : Site) (k : Nat) : List Tick → Prop
  | [] => True
  | x::xs => if x.site = z then x.phase=k ∧ Reads z ((k+1)%5) xs else Reads z k xs

structure Gap where
  lo : Tick
  hi : Tick

def inside (g : Gap) (x : Tick) : Bool :=
  decide (x.site=g.lo.site ∧ g.lo.id < x.id ∧ x.id < g.hi.id)

def Gap.valid (g : Gap) (out : List Tick) :=
  g.lo ∈ out ∧ g.hi ∈ out ∧ g.lo.phase=4 ∧ g.hi.phase=3 ∧
  g.lo.site=g.hi.site ∧ g.lo.id<g.hi.id ∧
  ∀ x ∈ out, inside g x = true → right x = true

def count (g : Gap) (l : List Tick) := (l.filter (inside g)).length
def charge (out : List Tick) (g : Gap) := 3 - count g (out.filter right)

theorem tailRights (g : Gap) (xs : List Tick) (k : Nat)
    (ch : Chron xs) (gt : ∀ x ∈ xs, g.lo.id < x.id)
    (a : g.hi ∈ xs) (ph : g.hi.phase = 3) (site : g.lo.site = g.hi.site)
    (clock : Reads g.lo.site k xs) :
    3 ≤ k + count g (xs.filter orig) := by
  induction xs generalizing k with
  | nil => simp at a
  | cons x xs ih =>
    obtain ⟨first,ordered⟩ := List.pairwise_cons.mp ch
    by_cases done : 3 ≤ k
    · omega
    have gt' : ∀ y ∈ xs, g.lo.id < y.id := fun y m => gt y (by simp [m])
    by_cases eq : x.site = g.lo.site
    · simp only [Reads,ite_eq_left eq] at clock
      have mem : g.hi ∈ xs := (List.mem_cons.mp a).resolve_left (by grind)
      have prev := ih ((k+1)%5) ordered gt' mem clock.2
      have o : orig x = true := by simp [orig,clock.1]; omega
      have b : inside g x = true := by
        exact decide_eq_true ⟨eq,gt x (by simp),first g.hi mem⟩
      simp only [count,List.filter_cons,o,b,↓reduceIte,List.length_cons] at prev ⊢
      omega
    · simp only [Reads,ite_eq_right eq] at clock
      have mem : g.hi ∈ xs := (List.mem_cons.mp a).resolve_left (by grind)
      have prev := ih k ordered gt' mem clock
      have b : inside g x = false := by simp [inside,eq]
      cases o : orig x <;> simp only [count,List.filter_cons,o,b,Bool.false_eq_true,↓reduceIte] at prev ⊢ <;> omega

theorem prepared {g : Gap} (r : Red raw out ds) (ch : Chron raw)
    (valid : g.valid out) (k : Nat) (clock : Reads g.lo.site k raw) :
    3 ≤ count g (raw.filter orig) := by
  obtain ⟨a,b,e,l,s,d,_⟩ := valid
  have u := crossings r a (.inr e)
  have v := crossings r b (.inl l)
  clear r
  induction raw generalizing k with
  | nil => simp at u
  | cons x xs ih =>
    obtain ⟨first,ordered⟩ := List.pairwise_cons.mp ch
    have mono : count g (xs.filter orig) ≤ count g ((x::xs).filter orig) := by
      unfold count
      cases o : orig x <;> cases h : inside g x <;>
        simp only [List.filter_cons,o,h,Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega
    apply Nat.le_trans _ mono
    by_cases head : g.lo = x
    · subst x
      simp [Reads,e] at clock
      have mem := (List.mem_cons.mp v).resolve_left (by grind)
      have := tailRights g xs 0 ordered first mem l s (by rw [← clock.1] at clock; exact clock.2)
      omega
    have lo := (List.mem_cons.mp u).resolve_left head
    have hi := (List.mem_cons.mp v).resolve_left (by have := first _ lo; grind)
    unfold Reads at clock
    split at clock
    · exact ih ordered _ clock.2 lo hi
    · exact ih ordered _ clock lo hi

def ticket (out : List Tick) (ds : List Batch) (g : Gap) :=
  ((owned ds).filter (inside g)).take (charge out g)

theorem enough {g : Gap} (r : Red raw out ds) (ch : Chron raw)
    (valid : g.valid out) (clock : ∃ k, Reads g.lo.site k raw) :
    (ticket out ds g).length = charge out g := by
  obtain ⟨k,ck⟩ := clock
  have a := prepared r ch valid k ck
  have b := ((partition r).filter (inside g)).length_eq
  rw [List.filter_append,List.length_append] at b
  have c (xs : List Tick) :
      count g (xs.filter orig) ≤ count g (xs.filter right) := by
    induction xs with
    | nil => simp [count]
    | cons x xs ih =>
      cases h : orig x <;> cases v : right x <;> cases t : inside g x <;>
        simp only [count,List.filter_cons,h,v,t,Bool.false_eq_true,↓reduceIte,
          List.length_cons] at ih ⊢ <;> first | omega | (unfold right at v; simp [h] at v)
  have p := c out
  unfold ticket charge
  rw [List.length_take]
  unfold count at *
  omega

theorem distinct {g h : Gap} (v : g.valid out) (u : h.valid out)
    (earlier : g.lo.id < h.lo.id) {x : Tick}
    (a : inside g x = true) (b : inside h x = true) : False := by
  obtain ⟨_,_,_,_,_,_,no⟩ := v
  simp only [inside,decide_eq_true_eq] at a b
  have er := no h.lo u.1 (by unfold inside; simp; grind)
  simp [right,orig,u.2.2.1] at er

theorem assigned {gs : List Gap} (r : Red raw out ds) (ch : Chron raw)
    (order : gs.Pairwise (fun g h => g.lo.id < h.lo.id))
    (ok : ∀ g ∈ gs, g.valid out) (clocks : ∀ e, ∃ k, Reads e k raw) :
    (gs.flatMap (ticket out ds)).Nodup ∧
    (gs.flatMap (ticket out ds)).length = (gs.map (charge out)).sum := by
  have nd : (owned ds).Nodup := by
    have a := ownership r ch
    rw [List.map_append,List.nodup_append] at a
    exact (List.pairwise_map.mp a.1).imp (by intro x y ne e; exact ne (congrArg Tick.id e))
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨f,t⟩ := List.pairwise_cons.mp order
    obtain ⟨d,l⟩ := ih t (by intro h m; exact ok h (by simp [m]))
    have v := ok g (by simp)
    rw [List.flatMap_cons,List.nodup_append,List.length_append,l,
        enough r ch v (clocks _),List.map_cons,List.sum_cons]
    refine ⟨⟨?_,d,?_⟩,rfl⟩
    · exact (nd.sublist List.filter_sublist).sublist (List.take_sublist _ _)
    intro x a y b e
    subst y
    obtain ⟨h,m,u⟩ := List.mem_flatMap.mp b
    exact distinct v (ok h (by simp [m])) (f h m)
      (List.mem_filter.mp (List.mem_of_mem_take a)).2
      (List.mem_filter.mp (List.mem_of_mem_take u)).2

-- Endpoint map of the face graph. No restriction on S or the order of rewrites.
theorem localized {gs : List Gap} (r : Red raw out ds) (ch : Chron raw)
    (order : gs.Pairwise (fun g h => g.lo.id < h.lo.id))
    (ok : ∀ g ∈ gs, g.valid out) (clocks : ∀ e, ∃ k, Reads e k raw)
    (ends : Site → Face × Face) (S : Face → Bool)
    (incident : ∀ x ∈ raw, x.face = (ends x.site).1 ∨ x.face = (ends x.site).2)
    (internal : ∀ g ∈ gs, S (ends g.lo.site).1 ∧ S (ends g.lo.site).2) :
    (gs.map (charge out)).sum ≤ 3 * localN S ds := by
  obtain ⟨nd,l⟩ := assigned r ch order ok clocks
  rw [← l]
  apply Nat.le_trans _ (capacity r S)
  apply nd.length_le_of_subset
  intro x m
  obtain ⟨g,h,a⟩ := List.mem_flatMap.mp m
  obtain ⟨b,t⟩ := List.mem_filter.mp (List.mem_of_mem_take a)
  have origMem := (partition r).mem_iff.mpr (List.mem_append_left _ b)
  have f := incident x (List.mem_filter.mp origMem).1
  have e := internal g h
  simp [inside] at t
  exact List.mem_filter.mpr ⟨b,by grind⟩
end Debit
#print axioms Debit.partition
#print axioms Debit.ownership
#print axioms Debit.crossings
#print axioms Debit.capacity
#print axioms Debit.tailRights
#print axioms Debit.prepared
#print axioms Debit.enough
#print axioms Debit.distinct
#print axioms Debit.assigned
#print axioms Debit.localized
