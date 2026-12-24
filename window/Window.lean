module

public import WindowLocal
@[expose] public section

/-! # The window bound: the theorems

`home_window` is the bound for the time at home in a window of the blank walk. `faceSet_window`
is the bound for a set of faces, from any board, and `layer_window` its form for distances. -/

set_option autoImplicit false

open Ant hiding norm flip
open Debit

namespace Window

variable {w : World} {n : ℕ}

/-! ## Counting left turns by the phases of the sites -/

def readsOf (w : World) (n : ℕ) (p : P) : ℕ :=
  ((Finset.range n).filter fun t => (walk w t).p = p).card

def turnsOf (w : World) (n : ℕ) (p : P) : ℕ :=
  ((Finset.range n).filter fun t => (walk w t).p = p ∧ 3 ≤ phase (walk w t)).card

/-- Each right turn raises a site's weight by 2 and each left turn lowers it by 3. -/
theorem site_clock (w : World) (n : ℕ) (p : P) :
    5 * turnsOf w n p + weight ((walk w n).v p) = 2 * readsOf w n p + weight (w.v p) := by
  induction n with
  | zero => simp [turnsOf, readsOf, walk]
  | succ n ih =>
    unfold turnsOf readsOf at *
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    change _ + weight ((walk w n).v p + if p = (walk w n).p then 1 else 0) = _
    by_cases e : (walk w n).p = p
    · subst e
      by_cases h : 3 ≤ phase (walk w n) <;>
        simp [weight, pot, phase] at ih h ⊢ <;> grind
    · simp [e, Ne.symm e, ih]

open scoped Classical in
theorem cost_card (S : Set P) (w : World) (n : ℕ) :
    cost (hit fun f => decide (f ∈ S)) (reads w n) =
      ((Finset.range n).filter fun t => Touches S (walk w t).p ∧ 3 ≤ phase (walk w t)).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cost at *
    rw [reads_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    have a : phase (walk w n) < 5 := Nat.mod_lt _ (by decide)
    have b : Debit.right (tickOf w n) = decide (phase (walk w n) < 3) := by
      simp [Debit.right, orig, tickOf]; grind
    have c : hit (fun f => decide (f ∈ S)) (tickOf w n).site = decide (Touches S (walk w n).p) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      unfold hit Touches
      rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      rfl
    by_cases h : Touches S (walk w n).p <;> by_cases k : 3 ≤ phase (walk w n) <;>
      simp [b, c, h, k]

theorem time_card (S : Set P) [DecidablePred (· ∈ S)] (w : World) (n : ℕ) :
    windowTime S w n = timeIn (fun f => decide (f ∈ S)) (reads w n) := by
  classical
  unfold windowTime
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold timeIn at *
    rw [reads_succ, List.filter_append, List.length_append, ← ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : faceOf (walk w n) ∈ S <;> simp [h, tickOf]

/-- Left turns at the sites touching `S`: at most 2/5 of the time in `S` and its neighbours, plus a
fifth of the starting weight. -/
theorem cost_le (S : Set P) [DecidablePred (· ∈ S)] (hw : PoseOK w) (n : ℕ) :
    5 * cost (hit fun f => decide (f ∈ S)) (reads w n) ≤
      2 * windowTime (expand S) w n + stock S w n := by
  classical
  have e : cost (hit fun f => decide (f ∈ S)) (reads w n) =
      ∑ p ∈ (sitesRead w n).filter (Touches S), turnsOf w n p := by
    have := cost_card S w n
    rw [show (fun f => decide (f ∈ S)) = (fun f => @decide (f ∈ S) (Classical.propDecidable _)) from
      by funext f; congr, this,
      Finset.card_eq_sum_card_fiberwise (f := fun t => (walk w t).p)
        (t := (sitesRead w n).filter (Touches S))]
    · apply Finset.sum_congr rfl
      intro p hp
      unfold turnsOf
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro t _
      have := (Finset.mem_filter.mp hp).2
      grind
    · intro t ht
      have ht := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht.1, ht.2.1⟩
  have r : ∑ p ∈ (sitesRead w n).filter (Touches S), readsOf w n p ≤ windowTime (expand S) w n := by
    have a : ∑ p ∈ (sitesRead w n).filter (Touches S), readsOf w n p =
        ((Finset.range n).filter fun t => Touches S (walk w t).p).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (walk w t).p)
        (t := (sitesRead w n).filter (Touches S))]
      · apply Finset.sum_congr rfl
        intro p hp
        unfold readsOf
        rw [Finset.filter_filter]
        congr 1
        apply Finset.filter_congr
        intro t _
        have := (Finset.mem_filter.mp hp).2
        grind
      · intro t ht
        have ht := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht.1, ht.2⟩
    rw [a]
    unfold windowTime
    apply Finset.card_le_card
    apply Finset.monotone_filter_right
    intro t _ h
    have k := ends_neighbour (walk w t).p
    rcases face_ends (pose_walk hw t) with e | e <;> rw [e] <;> rcases h with h | h
    · exact .inl h
    · exact .inr ⟨_, h, k.symm⟩
    · exact .inr ⟨_, h, k⟩
    · exact .inl h
  have t : 5 * ∑ p ∈ (sitesRead w n).filter (Touches S), turnsOf w n p ≤
      2 * ∑ p ∈ (sitesRead w n).filter (Touches S), readsOf w n p + stock S w n := by
    unfold stock
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ => by have := site_clock w n p; omega
  omega

/-! ## The bound for a set of faces, from any board -/

theorem fine_of (S : Set P) [DecidablePred (· ∈ S)] (hw : PoseOK w) (hS : Disjoint S (offFaces w)) :
    Fine (fun f => decide (f ∈ S)) (viewOf w) := by
  constructor
  · unfold PoseOK at hw
    change diag (nw w.p w.d) % 2 = 0
    cases e : w.d <;> simp [e, diag, axis, nw] at hw ⊢ <;> omega
  · intro q a b
    by_contra c
    exact Set.disjoint_left.mp hS (by simpa using b) ⟨a, c⟩

/-- **The window bound for a set of faces.** Start the ant from any state `w` with the blank start's
pose parity, on any board. Let `S` be any set of faces that contains none of the faces where the
parity rule fails at the start. In the next `n` moves the time in `S` is at most 49/50 of the time
in `S` and its neighbours, plus 49/100 of the starting weight of the sites read that touch `S`,
plus 7. -/
theorem faceSet_window (w : World) (hw : PoseOK w) (S : Set P) (hS : Disjoint S (offFaces w)) (n : ℕ) :
    (windowTime S w n : ℝ) ≤ 49/50 * windowTime (expand S) w n + 49/100 * stock S w n + 7 := by
  classical
  have a := local_window w n hw _ (fine_of S hw hS)
  have b := cost_le S hw n
  rw [← time_card] at a
  have c : 100 * windowTime S w n ≤ 98 * windowTime (expand S) w n + 49 * stock S w n + 700 := by
    omega
  have d : (100 * windowTime S w n : ℝ) ≤ 98 * windowTime (expand S) w n + 49 * stock S w n + 700 := by
    exact_mod_cast c
  linarith

theorem weight_le (k : ℕ) : weight k ≤ if k % 5 ≠ 0 then 6 else 0 := by
  unfold weight pot
  have := Nat.mod_lt k (show 5 > 0 by decide)
  split <;> split <;> omega

/-- The starting weight is at most six for each site read that was not at phase 0. -/
theorem stock_le (S : Set P) (w : World) (n : ℕ) : stock S w n ≤ 6 * usedSites w n := by
  classical
  unfold stock usedSites
  calc _ ≤ ∑ p ∈ sitesRead w n, weight (w.v p) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ p ∈ sitesRead w n, if w.v p % 5 ≠ 0 then 6 else 0 := Finset.sum_le_sum fun p _ => weight_le _
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

theorem used_le_read (w : World) (n : ℕ) : usedSites w n ≤ (sitesRead w n).card :=
  Finset.card_filter_le _ _

theorem used_le_nonzero (w : World) (n : ℕ) (f : {p | w.v p % 5 ≠ 0}.Finite) :
    usedSites w n ≤ nonzero w := by
  unfold usedSites nonzero
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun p h => (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2) f

/-! ## Distances -/

theorem windowTime_mono {S R : Set P} (h : S ⊆ R) (w : World) (n : ℕ) :
    windowTime S w n ≤ windowTime R w n := by
  classical
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ x => h x)

theorem windowTime_univ (w : World) (n : ℕ) : windowTime Set.univ w n = n := by simp [windowTime]

theorem windowTime_compl (S : Set P) (w : World) (n : ℕ) :
    windowTime S w n + windowTime Sᶜ w n = n := by
  classical
  simpa [windowTime] using
    Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun t => faceOf (walk w t) ∈ S)

/-- **Time far away in a window, from any board.** Suppose the parity rule fails at the start only
at faces within distance `c` of face (0,0). Then the time at distance `c + r` or more is at most
`(49/50)^r n + 147 κ + 350`, with `κ` the number of sites read that were not at phase 0. -/
theorem layer_window (w : World) (hw : PoseOK w) (c : ℕ) (hc : ∀ f ∈ offFaces w, Ant.norm f ≤ c)
    (r n : ℕ) :
    (windowTime {f | c + r ≤ Ant.norm f} w n : ℝ) ≤ (49/50)^r * n + 147 * usedSites w n + 350 := by
  induction r with
  | zero =>
    have : (windowTime {f | c + 0 ≤ Ant.norm f} w n : ℝ) ≤ n := by
      exact_mod_cast (windowTime_mono (Set.subset_univ _) w n).trans_eq (windowTime_univ w n)
    have := Nat.cast_nonneg (α := ℝ) (usedSites w n)
    simp only [pow_zero, one_mul]; linarith
  | succ r ih =>
    have a := faceSet_window w hw {f | c + (r + 1) ≤ Ant.norm f}
      (Set.disjoint_left.mpr fun f h k => by
        have := hc f k
        have : c + (r + 1) ≤ Ant.norm f := h
        omega) n
    have b : (windowTime (expand {f | c + r + 1 ≤ Ant.norm f}) w n : ℝ) ≤
        windowTime {f | c + r ≤ Ant.norm f} w n := by
      exact_mod_cast windowTime_mono (expand_far (c + r)) w n
    have d : (stock {f | c + (r + 1) ≤ Ant.norm f} w n : ℝ) ≤ 6 * usedSites w n := by
      exact_mod_cast stock_le _ w n
    rw [← add_assoc] at a d ⊢
    rw [pow_succ]
    linarith

/-- Singleton states: the faces with an odd number of marked corners are home and the ant's
face, or none when the two are equal. The other phases are arbitrary. -/
def Singleton (w : World) : Prop :=
  PoseOK w ∧ ∀ f, diag f % 2 = 0 →
    (degree (marked w) f % 2 = 1 ↔ (f = (0, 0) ∧ faceOf w ≠ f) ∨ (f ≠ (0, 0) ∧ faceOf w = f))

theorem Singleton.off (h : Singleton w) : offFaces w ⊆ {(0, 0)} := by
  rintro f ⟨a, b⟩
  by_contra c
  have c' : f ≠ (0, 0) := c
  have := h.2 f a
  apply b
  by_cases e : faceOf w = f <;> simp [e, c'] at this ⊢ <;> omega

/-- **The layer lemma.** From every singleton state, the time at distance `r` or more from home in
the next `n` moves is at most `(49/50)^r n + 147 K + 350`, with `K` the number of sites read. -/
theorem layer_singleton (w : World) (h : Singleton w) (r n : ℕ) :
    (windowTime {f | r ≤ Ant.norm f} w n : ℝ) ≤
      (49/50)^r * n + 147 * (sitesRead w n).card + 350 := by
  have a := layer_window w h.1 0 (fun f k => by rw [h.off k]; simp [Ant.norm]) r n
  have b : (usedSites w n : ℝ) ≤ (sitesRead w n).card := by exact_mod_cast used_le_read w n
  rw [Nat.zero_add] at a
  linarith

/-- **Any board with finitely many sites off phase 0.** There is a distance `c`, set by the start
alone, beyond which the time falls off by 49/50 at each step. -/
theorem layer_finite (w : World) (hw : PoseOK w) (fin : {p | w.v p % 5 ≠ 0}.Finite) :
    ∃ c : ℕ, ∀ r n : ℕ, (windowTime {f | c + r ≤ Ant.norm f} w n : ℝ) ≤
      (49/50)^r * n + 147 * nonzero w + 350 := by
  obtain ⟨b, hb⟩ := (fin.image Ant.norm).bddAbove
  refine ⟨max (b + 1) (Ant.norm (faceOf w)), fun r n => ?_⟩
  have off : ∀ f ∈ offFaces w, Ant.norm f ≤ max (b + 1) (Ant.norm (faceOf w)) := by
    rintro f ⟨_, k⟩
    by_contra far
    have away : faceOf w ≠ f := by rintro rfl; omega
    have clean : ∀ p, Ant.norm f ≤ Ant.norm p + 1 → marked w p = false := by
      intro p near
      by_contra m
      have m : w.v p % 5 = 4 := by simpa [marked] using m
      have := hb ⟨p, show w.v p % 5 ≠ 0 by omega, rfl⟩
      omega
    apply k
    rw [ite_eq_right away]
    simp only [degree]
    rw [clean f (by omega), clean (go f .E) (by unfold Ant.norm go; dsimp only; omega),
      clean (go (go f .E) .S) (by unfold Ant.norm go; dsimp only; omega),
      clean (go f .S) (by unfold Ant.norm go; dsimp only; omega)]
    rfl
  have a := layer_window w hw _ off r n
  have d : (usedSites w n : ℝ) ≤ nonzero w := by exact_mod_cast used_le_nonzero w n fin
  linarith

/-! ## The blank walk -/

theorem off_run (s : ℕ) : offFaces (run s) ⊆ {(0, 0)} := by
  rintro f ⟨a, b⟩
  by_contra c
  exact b (parity s f a c)

theorem windowTime_run (S : Set P) (s n : ℕ) : time S (s + n) = time S s + windowTime S (run s) n := by
  classical
  unfold time windowTime
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.range_add_one, Finset.range_add_one, Finset.filter_insert,
      Finset.filter_insert]
    have e : faceOf (walk (run s) n) = face (s + n) := by rw [walk_run]; rfl
    rw [e]
    split
    · simp [ih]; omega
    · simp [ih]

/-- At any time the blank walk has only finitely many sites that are not at phase 0. -/
theorem nonzero_finite (s : ℕ) : {p | (run s).v p % 5 ≠ 0}.Finite := by
  induction s with
  | zero => simp [run]
  | succ s ih =>
    refine (ih.insert (run s).p).subset ?_
    intro p h
    by_cases e : p = (run s).p
    · exact .inl e
    · refine .inr ?_
      change ((run s).v p + if p = (run s).p then 1 else 0) % 5 ≠ 0 at h
      simpa [e] using h

/-- **The window bound for a set of faces.** On the blank walk, for any set `S` of faces without
home and the `n` moves after time `s`. -/
theorem faceSet_window_blank (S : Set P) (hS : (0, 0) ∉ S) (s n : ℕ) :
    ((time S (s + n) : ℝ) - time S s) ≤
      49/50 * (time (expand S) (s + n) - time (expand S) s) + 49/100 * stock S (run s) n + 7 := by
  have a := faceSet_window (run s) (pose_run s) S
    (Set.disjoint_left.mpr fun f h k => hS (off_run s k ▸ h)) n
  rw [windowTime_run, windowTime_run]
  push_cast
  linarith

/-- **The window bound for home.** On the blank RRRLL walk, home gets at least
`n/50 - 147 F(s)/50 - 7` of the `n` moves after time `s`, where `F(s) = nonzero (run s)` is the
number of sites that are not at phase 0 at time `s`. -/
theorem home_window (s n : ℕ) :
    (n : ℝ) / 50 - 147 * nonzero (run s) / 50 - 7 ≤ (home (s + n) : ℝ) - home s := by
  rw [home_eq, home_eq, windowTime_run]
  have a := faceSet_window (run s) (pose_run s) {(0, 0)}ᶜ
    (Set.disjoint_left.mpr fun f h k => h (off_run s k)) n
  have b : (windowTime (expand {(0, 0)}ᶜ) (run s) n : ℝ) ≤ n := by
    exact_mod_cast (windowTime_mono (Set.subset_univ _) _ n).trans_eq (windowTime_univ _ n)
  have c : (windowTime {(0, 0)} (run s) n : ℝ) + windowTime {(0, 0)}ᶜ (run s) n = n := by
    exact_mod_cast windowTime_compl _ _ n
  have d : (stock {(0, 0)}ᶜ (run s) n : ℝ) ≤ 6 * nonzero (run s) := by
    exact_mod_cast (stock_le _ _ n).trans
      (Nat.mul_le_mul_left 6 (used_le_nonzero _ n (nonzero_finite s)))
  push_cast
  linarith

/-- A window of the blank walk without home has at most `147 F(s) + 350` moves. -/
theorem absence (s n : ℕ) (h : home (s + n) = home s) : n ≤ 147 * nonzero (run s) + 350 := by
  have a := home_window s n
  rw [h, sub_self] at a
  have : (n : ℝ) ≤ 147 * nonzero (run s) + 350 := by linarith
  exact_mod_cast this

/-- A move does not change whether the parity rule holds at a face. -/
theorem rule_step (hw : PoseOK w) (f : P) (a : diag f % 2 = 0) :
    (degree (marked (step w)) f + if faceOf (step w) = f then 1 else 0) % 2 =
      (degree (marked w) f + if faceOf w = f then 1 else 0) % 2 := by
  have e := act_step w 0
  have ev : diag (nw (viewOf w).p (viewOf w).d) % 2 = 0 := (fine_of ∅ hw (by simp)).1
  change (degree (viewOf (step w)).m f +
    if nw (viewOf (step w)).p (viewOf (step w)).d = f then 1 else 0) % 2 =
    (degree (viewOf w).m f + if nw (viewOf w).p (viewOf w).d = f then 1 else 0) % 2
  rw [← e]
  generalize viewOf w = v at *
  unfold act
  split
  · rw [spinFace]; rfl
  · have t := toggled v f ev a
    have ne : nw v.p v.d ≠ nw (jump v).p (jump v).d := by
      rw [jumpFace]
      cases v.d <;> simp [nw, Ant.right, Prod.ext_iff] <;> omega
    by_cases x : nw v.p v.d = f <;> by_cases y : nw (jump v).p (jump v).d = f
    · exact absurd (x.trans y.symm) ne
    all_goals simp [x, y] at t ⊢; omega

/-- The blank walk is in a singleton state at every time. -/
theorem singleton_run (s : ℕ) : Singleton (run s) := by
  refine ⟨pose_run s, fun f a => ?_⟩
  have k : (degree (marked (run s)) f + if faceOf (run s) = f then 1 else 0) % 2 =
      if f = (0, 0) then 1 else 0 := by
    induction s with
    | zero =>
      have z : degree (marked (run 0)) f = 0 := by simp [degree, marked, run]
      rw [z]
      change (0 + if ((0, 0) : P) = f then 1 else 0) % 2 = _
      by_cases c : f = (0, 0)
      · simp [c]
      · simp [c, Ne.symm c]
    | succ s ih => rw [← ih]; exact rule_step (pose_run s) f a
  by_cases c : f = (0, 0) <;> by_cases e : faceOf (run s) = f <;> simp [c, e] at k ⊢ <;>
    first | omega | simp_all

end Window
