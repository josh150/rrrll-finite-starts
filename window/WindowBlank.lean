module

public import Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section

/-! # The bound for a set of faces, for the blank RRRLL ant

`Ant.*` is the model in `blank/Plane.lean`. In it, east and south
positive, and a face is named by its northwest corner. `Ant.run t` is the state after `t` moves
from the origin, facing north, on a blank board. `Ant.face t` is the face on the ant's right then,
and home is `(0,0) = face 0`. -/

set_option autoImplicit false

open Ant hiding norm

namespace Window

/-! ## Definitions -/

open scoped Classical in
/-- Number of times `t < T` at which the ant's face is in `S`. -/
noncomputable def time (S : Set P) (T : ℕ) : ℕ := ((Finset.range T).filter (fun t => face t ∈ S)).card

/-- Two faces are neighbours when they touch at a corner only. See `share_site`. -/
def Neighbour (f g : P) : Prop := |f.1 - g.1| = 1 ∧ |f.2 - g.2| = 1

/-- `S` together with all neighbours of its faces. -/
def expand (S : Set P) : Set P := S ∪ {g | ∃ f ∈ S, Neighbour f g}

/-- Site `p` is one of the four corners of face `f`. -/
def IsCorner (f p : P) : Prop := (p.1 = f.1 ∨ p.1 = f.1 + 1) ∧ (p.2 = f.2 ∨ p.2 = f.2 + 1)

/-! ## The definitions mean what they should -/

/-- The ant's face always has even coordinate sum. -/
theorem face_even (t : ℕ) : ((face t).1 + (face t).2) % 2 = 0 := by
  have := color t
  unfold face
  cases e : (run t).d <;> simp [e, diag, axis, nw] at this ⊢ <;> omega

/-- For faces the ant can use, being equal or neighbours is the same as sharing a site. -/
theorem share_site (f g : P) (hf : (f.1 + f.2) % 2 = 0) (hg : (g.1 + g.2) % 2 = 0) :
    (∃ p, IsCorner f p ∧ IsCorner g p) ↔ f = g ∨ Neighbour f g := by
  obtain ⟨a, b⟩ := f
  obtain ⟨c, d⟩ := g
  simp only [IsCorner, Neighbour, Prod.mk.injEq, abs_eq (zero_le_one' ℤ)] at *
  constructor
  · rintro ⟨p, h, k⟩; omega
  · intro h
    exact ⟨(max a c, max b d), by simp only; omega, by simp only; omega⟩

theorem Neighbour.symm {f g : P} (h : Neighbour f g) : Neighbour g f := by
  unfold Neighbour at *
  rwa [abs_sub_comm g.1, abs_sub_comm g.2]

theorem Neighbour.norm_le {f g : P} (h : Neighbour f g) : Ant.norm g ≤ Ant.norm f + 1 := by
  simp only [Neighbour, abs_eq (zero_le_one' ℤ)] at h
  unfold Ant.norm
  omega

/-- `Ant.norm` is the number of neighbour steps from home: `n` rounds of adding neighbours,
starting from home, reach exactly the faces with `Ant.norm` at most `n`, among those the ant can use. -/
theorem mem_ball (n : ℕ) (f : P) (hf : (f.1 + f.2) % 2 = 0) :
    f ∈ expand^[n] {(0, 0)} ↔ Ant.norm f ≤ n := by
  constructor
  · clear hf
    induction n generalizing f with
    | zero => rintro rfl; simp [Ant.norm]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rintro (h | ⟨g, h, k⟩)
      · exact (ih f h).trans (Nat.le_succ n)
      · exact k.norm_le.trans (Nat.succ_le_succ (ih g h))
  · induction n generalizing f with
    | zero => intro h; unfold Ant.norm at h; exact Prod.ext (by simp only; omega) (by simp only; omega)
    | succ n ih =>
      intro h
      rw [Function.iterate_succ_apply']
      by_cases k : Ant.norm f ≤ n
      · exact .inl (ih f hf k)
      obtain ⟨a, b⟩ := f
      let g : P := (if 0 < a then a - 1 else a + 1, if 0 < b then b - 1 else b + 1)
      refine .inr ⟨g, ih g ?_ ?_, ?_⟩
      · simp only [g] at *; split <;> split <;> omega
      · unfold Ant.norm at *; simp only [g] at *; split <;> split <;> omega
      · simp only [Neighbour, g, abs_eq (zero_le_one' ℤ)]; split <;> split <;> omega

/-- The count of home times in `blank/`. -/
theorem home_eq (T : ℕ) : home T = time {(0, 0)} T := by
  classical
  unfold time
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [home, Finset.range_add_one, Finset.filter_insert]
    split <;> simp_all

/-! ## From the estimate in `blank/` to a set and its neighbours -/

theorem time_eq (S : Set P) [DecidablePred (· ∈ S)] (T : ℕ) :
    time S T = timeIn (fun f => decide (f ∈ S)) (raw T) := by
  classical
  unfold time
  induction T with
  | zero => rfl
  | succ T ih =>
    unfold timeIn at *
    rw [snoc, List.filter_append, List.length_append, ← ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : face T ∈ S <;> simp [h, tick]

/-- Crossings at the sites of `s`, counted on the reduced side by `cost`, are the raw left turns. -/
theorem cost_eq (s : P → Bool) (t : ℕ) : cost s (raw t) = total (turns s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold cost at *
    rw [snoc, List.filter_append, List.length_append, ih, add]
    have a : phase (run t) < 5 := Nat.mod_lt _ (by decide)
    simp [turns, Debit.right, Debit.orig, tick]
    grind

/-- A site joins two neighbouring faces. -/
theorem ends_neighbour (p : P) : Neighbour (ends p).1 (ends p).2 := by
  unfold ends Neighbour
  split <;> simp [nw]

/-- Every read of a site that touches `S` is made from `S` or from a neighbour of `S`. -/
theorem reads_le (S : Set P) (T : ℕ) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ expand S)] :
    total (readsAt (hit fun f => decide (f ∈ S))) T ≤ time (expand S) T := by
  rw [time_eq]
  unfold total timeIn
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro x m h
  have n := ends_neighbour x.site
  have n' : Neighbour (ends x.site).2 (ends x.site).1 := n.symm
  simp only [readsAt, hit, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [decide_eq_true_eq]
  rcases incident T x m with e | e <;> rw [e] <;> rcases h with h | h
  · exact .inl h
  · exact .inr ⟨_, h, n'⟩
  · exact .inr ⟨_, h, n⟩
  · exact .inl h

/-- The estimate in whole numbers. It holds with `slack` 60 for every `T`, and with any `slack` when
the last of the `T` reads is at phase 3, the first left. -/
theorem estimate (S : Set P) (hS : (0, 0) ∉ S) (T slack : ℕ) (last : slack < 60 → Last3 (raw T)) :
    100 * time S T ≤ 98 * time (expand S) T + 5 * slack := by
  classical
  have a := localEstimate T (fun f => decide (f ∈ S)) (by simpa using hS) slack last
  have b := clockBound T (hit fun f => decide (f ∈ S))
  have c := reads_le S T
  rw [cost_eq] at a
  rw [← time_eq] at a
  omega

/-! ## The bounds for the blank walk -/

/-- **The bound for a set of faces.** For any set `S` of faces without home and any `T`, the
time in `S` is at most 49/50 of the time in `S` and its neighbours, plus 3. -/
theorem faceSet_bound (S : Set P) (hS : (0, 0) ∉ S) (T : ℕ) :
    (time S T : ℝ) ≤ 49/50 * time (expand S) T + 3 := by
  have h : (100 * time S T : ℝ) ≤ 98 * time (expand S) T + 5 * 60 := by
    exact_mod_cast estimate S hS T 60 (by omega)
  linarith

theorem time_mono {S R : Set P} (h : S ⊆ R) (T : ℕ) : time S T ≤ time R T := by
  classical
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ x => h x)

theorem time_univ (T : ℕ) : time Set.univ T = T := by simp [time]

theorem time_compl (S : Set P) (T : ℕ) : time S T + time Sᶜ T = T := by
  classical
  simpa [time] using Finset.card_filter_add_card_filter_not (s := Finset.range T) (fun t => face t ∈ S)

/-- **Home time.** The ant is at home at least `T/50 - 3` of the first `T` times. -/
theorem home_bound (T : ℕ) : (T : ℝ) / 50 - 3 ≤ time {(0, 0)} T := by
  have a := faceSet_bound {(0, 0)}ᶜ (by simp) T
  have b : (time (expand {(0, 0)}ᶜ) T : ℝ) ≤ T := by
    exact_mod_cast (time_mono (Set.subset_univ _) T).trans_eq (time_univ T)
  have c : (time {(0, 0)} T : ℝ) + time {(0, 0)}ᶜ T = T := by exact_mod_cast time_compl _ T
  linarith

theorem expand_far (d : ℕ) : expand {f | d + 1 ≤ Ant.norm f} ⊆ {f | d ≤ Ant.norm f} := by
  rintro g (h | ⟨f, h, n⟩)
  · exact Nat.le_of_succ_le h
  · have := n.symm.norm_le
    have : d + 1 ≤ Ant.norm f := h
    change d ≤ Ant.norm g
    omega

/-- **Time far from home.** The time at distance `d` or more from home is at most
`(49/50)^d T + 150`. Distance is `Ant.norm`, the number of neighbour steps by `mem_ball`. -/
theorem far_bound (d T : ℕ) : (time {f | d ≤ Ant.norm f} T : ℝ) ≤ (49/50)^d * T + 150 := by
  induction d with
  | zero => simp [time_univ]
  | succ d ih =>
    have a := faceSet_bound {f | d + 1 ≤ Ant.norm f} (by simp [Ant.norm]) T
    have b : (time (expand {f | d + 1 ≤ Ant.norm f}) T : ℝ) ≤ time {f | d ≤ Ant.norm f} T := by
      exact_mod_cast time_mono (expand_far d) T
    rw [pow_succ]
    linarith

/-- **Greatest site distance.** At every time through `T ≥ 1` the ant's site is within
`2 + log T / log (50/49)` of the origin, in the maximum of the two coordinates. -/
theorem distance_bound (T : ℕ) (hT : 1 ≤ T) (t : ℕ) (ht : t ≤ T) :
    (Ant.norm (run t).p : ℝ) ≤ 2 + Real.log T / Real.log (50/49) := by
  have T0 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have L : 0 < Real.log (50/49) := Real.log_pos (by norm_num)
  have r : (Ant.norm (run t).p : ℝ) ≤ 2 + (record T - 2 : ℕ) := by
    have := inside ht
    exact_mod_cast (by omega : Ant.norm (run t).p ≤ 2 + (record T - 2))
  refine r.trans (add_le_add_right ?_ 2)
  have h : (50 : ℝ)^(record T - 2) ≤ 49^(record T - 2) * T := by exact_mod_cast upper T hT
  rw [le_div_iff₀ L, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith

end Window
