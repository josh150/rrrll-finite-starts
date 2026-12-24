module

public import WindowBlank
@[expose] public section

/-! # The bound for a window that starts at a later time

The blank-board results in `blank/` and `WindowBlank.lean` count from time 0. Here the count starts from any
state of the ant and the board (`World`), so a window of `n` moves from time `s` of the blank walk
is the case `World = Ant.run s`. The path reduction, the finite search and the counting of missing
rights are those of `blank/`. New here are the walk from any state, the reads before the first crossing, and
the phases already present at the start. -/

set_option autoImplicit false

open Ant hiding norm flip
open Debit

namespace Window

/-! ## Definitions -/

/-- The state after `t` more moves from `w`. -/
def walk (w : World) : ℕ → World
  | 0 => w
  | t + 1 => step (walk w t)

/-- The face on the ant's right in state `w`. -/
def faceOf (w : World) : P := nw w.p w.d

open scoped Classical in
/-- Number of times `t < n` at which the ant, started from `w`, has its face in `S`. -/
noncomputable def windowTime (S : Set P) (w : World) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun t => faceOf (walk w t) ∈ S)).card

/-- The different sites read in the first `n` moves from `w`. -/
def sitesRead (w : World) (n : ℕ) : Finset P := (Finset.range n).image fun t => (walk w t).p

/-- The site is waiting for its second left turn. -/
def marked (w : World) (p : P) : Bool := decide (w.v p % 5 = 4)

/-- The pose has the parity of the blank start: the ant arrives along a north-south edge exactly
when its site has even coordinate sum. -/
def PoseOK (w : World) : Prop := diag w.p % 2 = axis w.d

/-- Faces of even coordinate sum where the parity rule of the blank walk fails. The rule says that
the number of marked corners is odd at the ant's face and even at every other face. -/
def offFaces (w : World) : Set P :=
  {f | diag f % 2 = 0 ∧ degree (marked w) f % 2 ≠ if faceOf w = f then 1 else 0}

/-- Phase weights 0, 2, 4, 6, 3 for phases 0 to 4. -/
def weight (k : ℕ) : ℕ := pot k

theorem weight_values : [0, 1, 2, 3, 4].map weight = [0, 2, 4, 6, 3] := by decide

/-- One of the two faces that meet at site `p` is in `S`. -/
def Touches (S : Set P) (p : P) : Prop := (ends p).1 ∈ S ∨ (ends p).2 ∈ S

open scoped Classical in
/-- Total starting weight of the sites that are read in the window and touch `S`. -/
noncomputable def stock (S : Set P) (w : World) (n : ℕ) : ℕ :=
  ∑ p ∈ (sitesRead w n).filter (Touches S), weight (w.v p)

/-- Number of sites read in the window that were not at phase 0 at its start. -/
def usedSites (w : World) (n : ℕ) : ℕ := ((sitesRead w n).filter fun p => w.v p % 5 ≠ 0).card

/-- Number of sites that are not at phase 0. -/
noncomputable def nonzero (w : World) : ℕ := {p | w.v p % 5 ≠ 0}.ncard

/-! ## The walk from any state -/

theorem walk_run (s t : ℕ) : walk (run s) t = run (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk, ih]; rfl

variable {w : World} {n : ℕ}

theorem pose_step (h : PoseOK w) : PoseOK (step w) := by
  unfold PoseOK at *
  change diag (go w.p (out w)) % 2 = axis (out w)
  unfold out
  split <;> cases e : w.d <;> simp [e, axis, go, diag, Ant.right, Ant.left] at h ⊢ <;> omega

theorem pose_walk (h : PoseOK w) (t : ℕ) : PoseOK (walk w t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact pose_step ih

theorem pose_run (s : ℕ) : PoseOK (run s) := color s

def viewOf (w : World) : View := ⟨w.p, w.d, marked w⟩

def tickOf (w : World) (t : ℕ) : Tick := ⟨t, (walk w t).p, faceOf (walk w t), phase (walk w t)⟩

def reads (w : World) (n : ℕ) : List Tick := (List.range n).map (tickOf w)

theorem reads_succ (n : ℕ) : reads w (n + 1) = reads w n ++ [tickOf w n] := by
  simp [reads, List.range_succ]

theorem reads_chron (n : ℕ) : Chron (reads w n) :=
  List.pairwise_map.mpr List.pairwise_lt_range

theorem face_ends (h : PoseOK w) : faceOf w = (ends w.p).1 ∨ faceOf w = (ends w.p).2 := by
  unfold PoseOK at h
  unfold faceOf ends
  rw [h]
  cases w.d <;> simp [axis]

theorem reads_incident (h : PoseOK w) (n : ℕ) (x : Tick) (m : x ∈ reads w n) :
    x.face = (ends x.site).1 ∨ x.face = (ends x.site).2 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp m
  exact face_ends (pose_walk h i)

theorem reads_count (p : P) (n : ℕ) :
    ((reads w n).filter (fun x => decide (x.site = p))).length + w.v p = (walk w n).v p := by
  induction n with
  | zero => simp [reads, walk]
  | succ n ih =>
    rw [reads_succ, List.filter_append, List.length_append]
    change _ = (walk w n).v p + if p = (walk w n).p then 1 else 0
    by_cases e : p = (walk w n).p
    · simp [tickOf, ← e]; omega
    · simp [tickOf, e, Ne.symm e]; omega

theorem reads_clock (p : P) (n : ℕ) : Reads p (w.v p % 5) (reads w n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [reads_succ]
    apply extend _ _ _ _ (Nat.mod_lt _ (by decide)) ih
    intro e
    have c := reads_count (w := w) p n
    have e' : (walk w n).p = p := e
    change (walk w n).v (walk w n).p % 5 = _
    rw [e', ← c]
    omega

theorem act_step (w : World) (i : ℕ) :
    act (viewOf w) ⟨i, w.p, faceOf w, phase w⟩ = viewOf (step w) := by
  have b : phase w < 5 := Nat.mod_lt _ (by decide)
  have eq : Debit.right (⟨i, w.p, faceOf w, phase w⟩ : Tick) = decide (phase w < 3) := by
    simp [Debit.right, orig]; grind
  unfold act
  rw [eq]
  by_cases h : phase w < 3 <;>
    simp [h, viewOf, step, out, spin, jump] <;>
    funext q <;> unfold phase at * <;> simp [Ant.flip, marked] <;> grind

theorem reads_path (n : ℕ) : path (viewOf w) (reads w n) (viewOf (walk w n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reads_succ, concat]
    refine ⟨_, ih, ⟨rfl, rfl, Nat.le_of_lt (Nat.mod_lt _ (by decide)), rfl⟩, act_step _ _⟩

/-! ## Parity on the faces of `S` only -/

/-- The parity rule holds at the faces of `s`. -/
def Fine (s : P → Bool) (v : View) : Prop :=
  evenV v ∧ ∀ q, diag q % 2 = 0 → s q = true → degree v.m q % 2 = if nw v.p v.d = q then 1 else 0

variable {s : P → Bool} {v u : View}

theorem Fine.spin (h : Fine s v) : Fine s (Ant.spin v) := by
  refine ⟨by unfold evenV; rw [spinLoc]; exact h.1, fun q c d => ?_⟩
  rw [spinFace]; exact h.2 q c d

theorem even_jump (a : evenV v) : evenV (jump v) := by
  unfold evenV loc at *
  rw [jumpFace]
  cases e : v.d <;> simp [diag, e, Ant.right, nw] at a ⊢ <;> omega

theorem Fine.jump (h : Fine s v) : Fine s (Ant.jump v) := by
  obtain ⟨a, b⟩ := h
  refine ⟨even_jump a, fun q c d => ?_⟩
  rw [toggled _ _ a c, b q c d, jumpFace]
  have ne : nw v.p v.d ≠ nw v.p (Ant.right (Ant.right v.d)) := by
    cases v.d <;> simp [nw, Ant.right, Prod.ext_iff] <;> omega
  specialize b q c d
  grind

theorem Fine.exit (h : Fine s v) (k : ℕ) : Fine s (exitV v k) := by
  unfold exitV; split
  · exact h
  · split
    · exact h.spin
    · exact h.spin.spin

theorem Fine.odd (h : Fine s v) (i : s (loc v) = true) : degree v.m (loc v) % 2 = 1 := by
  have := h.2 (loc v) h.1 i
  simpa only [show nw v.p v.d = loc v from rfl, ite_true] using this

theorem ends_of (a : evenV v) {x : Tick} (ok : valid v x) :
    hit s x.site = (s (loc v) || s (loc (jump v))) ∧
    (internal s x.site ↔ s (loc v) = true ∧ s (loc (jump v)) = true) := by
  unfold hit internal
  rw [ok.1]
  rcases pairEnds v a with e | e <;> rw [e] <;> simp [Bool.or_comm, and_comm]

/-- `Ant.runs`, with the parity rule asked only at the faces of `s`. -/
theorem runs_on (s : P → Bool) (o : List Tick) (red : ¬Bad o) (ch : Chron o)
    (l r : List Tick) (e : o = l ++ r) (v w : View) (a : Fine s v) (h : path v r w)
    (m : ℕ) (mode : Mode s l v m) : Paid s o r (m + 60) := by
  rcases mode with ⟨out, me⟩ | ⟨ins, ent, f, n, g, z, en, me⟩
  · cases r with
    | nil => exact ⟨[], by simp [timeIn]⟩
    | cons x r =>
      rw [path] at h
      have no : s x.face = false := by rw [h.1.2.1]; exact out
      have eq : o = l ++ [x] ++ r := by simp [e]
      cases b : Debit.right x with
      | true =>
        simp only [act, b, ↓reduceIte] at h
        obtain ⟨gs, j, k, u⟩ := runs_on s o red ch _ _ eq (Ant.spin v) w a.spin h.2 m
          (.inl ⟨by rw [spinLoc]; exact out, me⟩)
        exact ⟨gs, j, fun y t => ⟨(k y t).1, (k y t).2.1, by simp [(k y t).2.2]⟩,
          by simpa [timeIn, cost, no, b] using u⟩
      | false =>
        simp only [act, b, Bool.false_eq_true, ↓reduceIte] at h
        have ag := a.jump
        cases i : s (loc (Ant.jump v)) with
        | false =>
          obtain ⟨gs, j, k, u⟩ := runs_on s o red ch _ _ eq (Ant.jump v) w ag h.2 m (.inl ⟨i, me⟩)
          have nh : hit s x.site = false := by rw [(ends_of a.1 h.1).1, out, i]; rfl
          exact ⟨gs, j, fun y t => ⟨(k y t).1, (k y t).2.1, by simp [(k y t).2.2]⟩,
            by simpa [timeIn, cost, no, nh] using u⟩
        | true =>
          obtain ⟨f, n, g, en⟩ := rootEntry s (l ++ [x]) _ ag.1
          have p := runs_on s o red ch _ _ eq (Ant.jump v) w ag h.2 47
            (.inr ⟨i, enteredJump _ h.1 b, f, n, g, 0, en, rfl⟩)
          have nh : hit s x.site = true := by rw [(ends_of a.1 h.1).1, i]; simp
          exact pay (rs := []) p (by simpa using e : o = l ++ [] ++ x :: r) ch (d := 0) (.inl rfl)
            (by simp [timeIn, no]; omega) (by simp [cost, nh, b])
  · have odd := a.odd ins
    rcases parse ent odd (e ▸ red) h with ⟨len, sc⟩ | ⟨rs, x, t, rfl, st, tail⟩
    · refine ⟨[], by simp, by simp, ?_⟩
      have bound := List.length_filter_le (fun x : Tick => s x.face) r
      unfold timeIn
      omega
    let u := exitV v (rs.length + 1)
    have gu : Fine s u := a.exit (rs.length + 1)
    have ju := gu.jump
    have ep := ends_of (s := s) gu.1 st.2.2.1
    rw [exitLoc, ins] at ep
    have c := costExit (r := t) st (show hit s x.site = true by rw [ep.1]; rfl)
    have j : o = l ++ rs ++ x :: t := by simpa using e
    obtain ⟨d, y, tok, b, lim, next⟩ := advance en a.1 odd st (rest := t) (j ▸ ch)
    rw [← j] at tok
    have eq : o = l ++ rs ++ [x] ++ t := by simp [e]
    have le := timeLe rs x t s
    have score : z ≤ 47 := (safeInfo en.safeAt).2
    cases i : s (loc (Ant.jump u)) with
    | false =>
      have p := runs_on s o red ch _ _ eq (Ant.jump u) w ju tail 0 (.inl ⟨i, rfl⟩)
      exact pay p j ch tok (by omega) c
    | true =>
      obtain ⟨f', n', g', en'⟩ := next (ep.2.mpr ⟨rfl, i⟩) ju.1
      have p := runs_on s o red ch _ _ eq (Ant.jump u) w ju tail (47 - y)
        (.inr ⟨i, enteredJump _ st.2.2.1 st.2.2.2, f', n', g', y, en', rfl⟩)
      exact pay p j ch tok (by omega) c
termination_by r.length
decreasing_by all_goals subst_vars <;> simp <;> omega

/-! ## The reads before the first crossing -/

/-- At a face with an odd number of marked corners at most three reads in a row stay put. -/
theorem scans_le {r : List Tick} (odd : degree v.m (loc v) % 2 = 1) (sc : Scans v r) :
    r.length ≤ 3 := by
  match r with
  | [] | [_] | [_, _] | [_, _, _] => simp
  | a :: b :: c :: d :: _ =>
    have o := oddMask v odd
    have h1 := scanBit sc.1 sc.2.1
    have h2 := scanBit sc.2.2.1 sc.2.2.2.1
    have h3 := scanBit sc.2.2.2.2.1 sc.2.2.2.2.2.1
    have h4 : bit (back v) = 0 := scanBit sc.2.2.2.2.2.2.1 sc.2.2.2.2.2.2.2.1
    omega

/-- Cut a path at its first crossing. -/
theorem first_crossing (r : List Tick) (v w : View) (a : Fine s v) (h : path v r w) :
    Scans v r ∨ ∃ rs x t u, r = rs ++ x :: t ∧ Scans v rs ∧ valid u x ∧ Debit.right x = false ∧
      path (Ant.jump u) t w ∧ loc u = loc v ∧ Fine s u := by
  induction r generalizing v with
  | nil => exact .inl trivial
  | cons x r ih =>
    rw [path] at h
    cases b : Debit.right x with
    | false =>
      simp only [act, b, Bool.false_eq_true, ↓reduceIte] at h
      exact .inr ⟨[], x, r, v, rfl, trivial, h.1, b, h.2, rfl, a⟩
    | true =>
      simp only [act, b, ↓reduceIte] at h
      rcases ih _ a.spin h.2 with sc | ⟨rs, y, t, u, rfl, sc, rest⟩
      · exact .inl ⟨h.1, b, sc⟩
      · refine .inr ⟨x :: rs, y, t, u, rfl, ⟨h.1, b, sc⟩, rest.1, rest.2.1, rest.2.2.1, ?_, rest.2.2.2.2⟩
        rw [rest.2.2.2.1, spinLoc]

/-- A reduced path from any state: the allowance is 60 for the end and 80 for the beginning. -/
theorem paid_from_start (s : P → Bool) (o : List Tick) (red : ¬Bad o) (ch : Chron o)
    (v w : View) (a : Fine s v) (h : path v o w) : Paid s o o 140 := by
  cases i : s (loc v) with
  | false =>
    obtain ⟨gs, x, y, z⟩ := runs_on s o red ch [] o rfl v w a h 0 (.inl ⟨i, rfl⟩)
    exact ⟨gs, x, y, by omega⟩
  | true =>
    have odd := a.odd i
    rcases first_crossing o v w a h with sc | ⟨rs, x, t, u, e, sc, ok, b, tail, lu, fu⟩
    · refine ⟨[], by simp, by simp, ?_⟩
      have := scans_le odd sc
      have bound := List.length_filter_le (fun x : Tick => s x.face) o
      unfold timeIn
      omega
    · have len := scans_le odd sc
      have eq : o = (rs ++ [x]) ++ t := by simp [e]
      have ep := ends_of (s := s) fu.1 ok
      rw [lu, i] at ep
      have hx : hit s x.site = true := by rw [ep.1]; rfl
      have c : cost (hit s) t + 1 ≤ cost (hit s) o := by
        rw [e]; unfold cost
        rw [List.filter_append, List.length_append, List.filter_cons]
        simp [hx, b]
      have le := timeLe rs x t s
      rw [← e] at le
      have p : Paid s o t (47 + 60) := by
        cases k : s (loc (Ant.jump u)) with
        | false =>
          obtain ⟨gs, x, y, z⟩ := runs_on s o red ch _ _ eq _ w fu.jump tail 0 (.inl ⟨k, rfl⟩)
          exact ⟨gs, x, y, by omega⟩
        | true =>
          obtain ⟨f, n, g, en⟩ := rootEntry s (rs ++ [x]) _ fu.jump.1
          exact runs_on s o red ch _ _ eq _ w fu.jump tail 47
            (.inr ⟨k, enteredJump _ ok b, f, n, g, 0, en, rfl⟩)
      obtain ⟨gs, y1, y2, y3⟩ := p
      exact ⟨gs, y1, fun g m => ⟨(y2 g m).1, (y2 g m).2.1, by rw [e]; simp [(y2 g m).2.2]⟩, by omega⟩

/-- The local estimate from any state, for a set of faces where the parity rule holds. -/
theorem local_window (w : World) (n : ℕ) (hw : PoseOK w) (s : P → Bool)
    (fine : Fine s (viewOf w)) :
    20 * timeIn s (reads w n) ≤ 49 * cost (hit s) (reads w n) + 140 := by
  obtain ⟨o, ds, r, red⟩ := reduce (reads w n)
  have h := survives r _ _ (reads_path n)
  obtain ⟨gs, ord, ok, b⟩ :=
    paid_from_start s o red (chronology r (reads_chron n)) _ _ fine h
  have debit := localizedHigh r (reads_chron n) ord (fun g m => (ok g m).1)
    (fun e => ⟨_, reads_clock e n⟩) ends s (reads_incident hw n) (fun g m => (ok g m).2.1)
  obtain ⟨c, d⟩ := balance r s (reads_incident hw n)
  omega
