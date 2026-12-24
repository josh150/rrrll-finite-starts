module

public import Model
public import Window
public import WordLower
@[expose] public section

/-! # The model here, the window model and the word model describe the same walk -/

set_option autoImplicit false

namespace RRRLL

/-! ## To the model of `window/Window.lean`, moved `a` sites east -/

def toAnt : Dir → Ant.Dir
  | .N => .N | .E => .E | .S => .S | .W => .W

/-- `w` is `s` with everything moved `a` sites east. -/
structure Rel (a : ℤ) (s : State) (w : Ant.World) : Prop where
  site : w.p = (s.site.1 + a, s.site.2)
  heading : w.d = toAnt s.heading
  phase : ∀ x : Site, w.v (x.1 + a, x.2) % 5 = (s.phase x).val

theorem Rel.step {a : ℤ} {s : State} {w : Ant.World} (h : Rel a s w) :
    Rel a (step s) (Ant.step w) := by
  have e : Ant.phase w = (s.phase s.site).val := by
    unfold Ant.phase; rw [h.site]; exact h.phase s.site
  have o : Ant.out w = toAnt (turn (s.phase s.site) s.heading) := by
    unfold Ant.out turn
    rw [e, h.heading]
    split <;> cases s.heading <;> rfl
  refine ⟨?_, o, fun x => ?_⟩
  · change Ant.go w.p (Ant.out w) = _
    rw [o, h.site]
    change _ = ((ahead s.site (turn (s.phase s.site) s.heading)).1 + a,
      (ahead s.site (turn (s.phase s.site) s.heading)).2)
    generalize turn (s.phase s.site) s.heading = d
    cases d <;> simp only [toAnt, Ant.go, ahead, Prod.mk.injEq, and_true] <;> omega
  · change (w.v (x.1 + a, x.2) + if (x.1 + a, x.2) = w.p then 1 else 0) % 5 =
      (Function.update s.phase s.site (s.phase s.site + 1) x).val
    have k := h.phase x
    by_cases c : x = s.site
    · subst c
      rw [h.site, Function.update_self, ite_eq_left rfl, Fin.val_add, ← k]
      simp [Nat.add_mod]
    · have c' : (x.1 + a, x.2) ≠ w.p := by
        rw [h.site]; intro q; apply c
        simp only [Prod.mk.injEq] at q
        exact Prod.ext (by omega) q.2
      rw [Function.update_of_ne c, ite_eq_right c', add_zero, k]

theorem Rel.run {a : ℤ} {s : State} {w : Ant.World} (h : Rel a s w) (t : ℕ) :
    Rel a (run s t) (Window.walk w t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step

/-- The state `s`, moved `a` sites east. -/
def shifted (a : ℤ) (s : State) : Ant.World :=
  ⟨(s.site.1 + a, s.site.2), toAnt s.heading, fun x => (s.phase (x.1 - a, x.2)).val⟩

theorem rel_shifted (a : ℤ) (s : State) : Rel a s (shifted a s) :=
  ⟨rfl, rfl, fun x => by
    change (s.phase (x.1 + a - a, x.2)).val % 5 = _
    rw [add_sub_cancel_right]
    exact Nat.mod_eq_of_lt (s.phase x).isLt⟩

/-- One of the two shifts meets the parity condition of `window/Window.lean`. -/
theorem exists_pose (s : State) : ∃ a : ℤ, Window.PoseOK (shifted a s) := by
  by_cases h : Window.PoseOK (shifted 0 s)
  · exact ⟨0, h⟩
  · refine ⟨1, ?_⟩
    unfold Window.PoseOK shifted at *
    cases e : s.heading <;> simp only [e, toAnt, Ant.diag, Ant.axis] at h ⊢ <;> omega

theorem finite_shifted {s : State} (h : FiniteStart s) (a : ℤ) :
    {p | (shifted a s).v p % 5 ≠ 0}.Finite := by
  refine (h.image fun x : Site => (x.1 + a, x.2)).subset fun p hp => ?_
  refine ⟨(p.1 - a, p.2), fun c => hp ?_, by simp⟩
  change (s.phase (p.1 - a, p.2)).val % 5 = 0
  rw [c]; rfl

/-! ## To the model of `word/WordLower.lean` -/

def toWord : Dir → WordAnt.Dir
  | .N => .N | .E => .E | .S => .S | .W => .W

def toState (s : State) : WordAnt.State 5 := ⟨s.site, toWord s.heading, s.phase⟩

theorem toState_step (s : State) : toState (step s) = WordAnt.step WordAnt.rrrll (toState s) := by
  have k : toWord (turn (s.phase s.site) s.heading) =
      WordAnt.turn (WordAnt.rrrll (s.phase s.site)) (toWord s.heading) := by
    generalize s.phase s.site = k
    fin_cases k <;> cases s.heading <;> rfl
  have m : ∀ (x : Site) (d : Dir), ahead x d = WordAnt.ahead x (toWord d) := by
    intro x d; cases d <;> rfl
  unfold toState step WordAnt.step
  simp only [k, m]

theorem toState_run (s : State) (t : ℕ) :
    toState (run s t) = WordAnt.run WordAnt.rrrll (toState s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, toState_step, ih]; rfl

theorem farthest_eq (s : State) (T : ℕ) :
    farthest s T = WordAnt.MInf WordAnt.rrrll (toState s) T := by
  unfold farthest WordAnt.MInf
  refine Finset.sup_congr rfl fun t _ => ?_
  rw [← toState_run]; rfl

end RRRLL
