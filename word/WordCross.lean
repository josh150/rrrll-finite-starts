module

public import WordModel
@[expose] public section

/-! # Counting crossings

Levels are the diagonals `x + y`. A visit goes through its level when it arrives from one neighbouring
level and leaves to the other. -/

set_option autoImplicit false

open Finset

namespace WordAnt

variable {n : ℕ} [NeZero n]

/-! ## Geometry of one move -/

def lev (x : Site) : ℤ := x.1 + x.2

/-- Change of level along a heading. -/
def sgn : Dir → ℤ | .E | .S => 1 | .N | .W => -1

def other : Turn → Turn | .R => .L | .L => .R

/-- The letter that takes a visit through: L after a vertical arrival, R after a horizontal one. -/
def req : Dir → Turn | .N | .S => .L | .E | .W => .R

theorem other_other (a : Turn) : other (other a) = a := by cases a <;> rfl

theorem lev_ahead (x : Site) (d : Dir) : lev (ahead x d) = lev x + sgn d := by
  cases d <;> simp [lev, ahead, sgn] <;> ring

theorem sgn_cases (d : Dir) : sgn d = 1 ∨ sgn d = -1 := by cases d <;> decide

theorem req_turn (a : Turn) (d : Dir) : req (turn a d) = other (req d) := by
  cases a <;> cases d <;> rfl

theorem through_iff (a : Turn) (d : Dir) : sgn d = sgn (turn a d) ↔ a = req d := by
  cases a <;> cases d <;> decide

theorem run_site (W : Word n) (s : State n) (t : ℕ) :
    (run W s (t + 1)).site = ahead (run W s t).site (run W s (t + 1)).dir := rfl

theorem run_dir (W : Word n) (s : State n) (t : ℕ) : (run W s (t + 1)).dir =
    turn (W ((run W s t).phase (run W s t).site)) (run W s t).dir := rfl

/-! ## The letter that goes through depends on the level only -/

/-- The letter that goes through on a level, given the start. -/
def lett (s : State n) (i : ℤ) : Turn :=
  if (i - lev s.site) % 2 = 0 then req s.dir else other (req s.dir)

omit [NeZero n] in
theorem lett_step (s : State n) (i e : ℤ) (he : e = 1 ∨ e = -1) :
    lett s (i + e) = other (lett s i) := by
  unfold lett
  rcases he with rfl | rfl <;> split_ifs <;> first | omega | rfl | exact (other_other _).symm

theorem req_run (W : Word n) (s : State n) (t : ℕ) :
    req (run W s t).dir = lett s (lev (run W s t).site) := by
  induction t with
  | zero => simp [run, lett]
  | succ t ih =>
    rw [run_site, lev_ahead, lett_step _ _ _ (sgn_cases _), ← ih, run_dir, req_turn]

/-! ## Visits, and visits that go through -/

/-- Visits to a site at times before `T`. -/
def visits (W : Word n) (s : State n) (T : ℕ) (x : Site) : ℕ :=
  ((range T).filter fun t => (run W s t).site = x).card

def Through (W : Word n) (s : State n) (t : ℕ) : Prop :=
  sgn (run W s t).dir = sgn (run W s (t + 1)).dir

instance (W : Word n) (s : State n) : DecidablePred (Through W s) := fun _ => by
  unfold Through; infer_instance

def throughAt (W : Word n) (s : State n) (T : ℕ) (x : Site) : ℕ :=
  ((range T).filter fun t => (run W s t).site = x ∧ Through W s t).card

theorem card_filter_succ (P : ℕ → Prop) [DecidablePred P] (T : ℕ) :
    ((range (T + 1)).filter P).card = ((range T).filter P).card + if P T then 1 else 0 := by
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem phase_run (W : Word n) (s : State n) (T : ℕ) (x : Site) :
    (run W s T).phase x = s.phase x + Fin.ofNat n (visits W s T x) := by
  induction T with
  | zero => simp [run, visits]
  | succ T ih =>
    unfold visits at *
    rw [card_filter_succ]
    change Function.update (run W s T).phase (run W s T).site _ x = _
    by_cases h : x = (run W s T).site
    · subst h
      simp only [Function.update_self, ite_true]
      rw [ih, add_assoc]
      congr 1
      simp [Fin.ext_iff, Fin.val_add]
    · rw [Function.update_of_ne h, ite_eq_right (Ne.symm h), ih, add_zero]

theorem throughAt_eq (W : Word n) (s : State n) (T : ℕ) (x : Site) :
    throughAt W s T x =
      Nat.count (fun j => W (s.phase x + Fin.ofNat n j) = lett s (lev x)) (visits W s T x) := by
  induction T with
  | zero => simp [throughAt, visits]
  | succ T ih =>
    have hv : visits W s (T + 1) x = visits W s T x + if (run W s T).site = x then 1 else 0 :=
      card_filter_succ _ _
    have ht : throughAt W s (T + 1) x = throughAt W s T x +
        if (run W s T).site = x ∧ Through W s T then 1 else 0 := card_filter_succ _ _
    rw [hv, ht, ih]
    by_cases h : (run W s T).site = x
    · subst h
      simp only [true_and, ite_true]
      rw [Nat.count_succ]
      congr 1
      have : Through W s T ↔ W (s.phase (run W s T).site +
          Fin.ofNat n (visits W s T (run W s T).site)) = lett s (lev (run W s T).site) := by
        unfold Through
        rw [run_dir, through_iff, req_run, phase_run]
      simp only [this]
    · simp [h]

/-! ## The share of one letter in any stretch of consecutive phases -/

def letters (W : Word n) (a : Turn) : ℕ := (univ.filter fun i => W i = a).card

theorem count_cycle (W : Word n) (a : Turn) (f : Fin n) :
    Nat.count (fun j => W (f + Fin.ofNat n j) = a) n = letters W a := by
  rw [Nat.count_eq_card_filter_range, letters]
  refine card_bij (fun j _ => f + Fin.ofNat n j) ?_ ?_ ?_
  · intro j hj; simpa using (mem_filter.mp hj).2
  · intro i hi j hj h
    have := add_left_cancel h
    simp only [Fin.ext_iff, Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at this
  · intro i hi
    have e : f + Fin.ofNat n (i - f).val = i := by simp
    refine ⟨(i - f).val, mem_filter.mpr ⟨mem_range.mpr (i - f).isLt, ?_⟩, e⟩
    rw [e]; exact (mem_filter.mp hi).2

theorem count_add_cycle (W : Word n) (a : Turn) (f : Fin n) (N : ℕ) :
    Nat.count (fun j => W (f + Fin.ofNat n j) = a) (n + N) =
      letters W a + Nat.count (fun j => W (f + Fin.ofNat n j) = a) N := by
  rw [Nat.count_add, count_cycle]
  congr 2
  ext j
  have : Fin.ofNat n (n + j) = Fin.ofNat n j := by simp [Fin.ext_iff]
  rw [this]

omit [NeZero n] in
theorem letters_le (W : Word n) (a : Turn) : letters W a ≤ n := by
  simpa [letters] using card_filter_le (univ : Finset (Fin n)) fun i => W i = a

/-- Among any `N` consecutive phases, letter `a` falls short of its share by at most `k(n−k)/n`. -/
theorem count_share (W : Word n) (a : Turn) (f : Fin n) (N : ℕ) :
    (letters W a * N : ℤ) - letters W a * (n - letters W a) ≤
      n * Nat.count (fun j => W (f + Fin.ofNat n j) = a) N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hk := letters_le W a
    by_cases h : N < n
    · have hc := count_cycle W a f
      have split := Nat.count_add (fun j => W (f + Fin.ofNat n j) = a) N (n - N)
      have hm := Nat.count_le (p := fun k => W (f + Fin.ofNat n (N + k)) = a) (n := n - N)
      rw [Nat.add_sub_cancel' h.le, hc] at split
      generalize letters W a = k at *
      generalize Nat.count (fun j => W (f + Fin.ofNat n j) = a) N = c at *
      have h1 : (k : ℤ) ≤ c + (n - N) := by omega
      have h2 : (k : ℤ) ≤ n := by exact_mod_cast hk
      have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      by_cases h3 : (N : ℤ) ≤ n - k
      · nlinarith [mul_nonneg (Int.natCast_nonneg k) (sub_nonneg.mpr h3),
          mul_nonneg hn (Int.natCast_nonneg c)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (not_le.mp h3).le),
          mul_nonneg hn (sub_nonneg.mpr h1)]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      have := ih m (by have := NeZero.pos n; omega)
      rw [count_add_cycle]
      push_cast
      nlinarith

/-! ## Two neighbouring levels -/

/-- Visits to a level at times before `T`. -/
def levelVisits (W : Word n) (s : State n) (T : ℕ) (i : ℤ) : ℕ :=
  ((range T).filter fun t => lev (run W s t).site = i).card

def levelThrough (W : Word n) (s : State n) (T : ℕ) (i : ℤ) : ℕ :=
  ((range T).filter fun t => lev (run W s t).site = i ∧ Through W s t).card

/-- Step ends at level `i` that lie toward level `i+1` (`e = 1`) or level `i−1` (`e = -1`). The arrival
at time 0 is a fictitious one. -/
def ends (W : Word n) (s : State n) (T : ℕ) (i e : ℤ) : ℤ :=
  ∑ t ∈ range T, if lev (run W s t).site = i then
    (if sgn (run W s t).dir = -e then 1 else 0) + (if sgn (run W s (t + 1)).dir = e then 1 else 0)
    else 0

theorem ends_add (W : Word n) (s : State n) (T : ℕ) (i : ℤ) :
    ends W s T i 1 + ends W s T i (-1) = 2 * levelVisits W s T i := by
  unfold ends levelVisits
  rw [← sum_add_distrib, card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rcases sgn_cases (run W s t).dir with h | h <;>
    rcases sgn_cases (run W s (t + 1)).dir with h' | h' <;> simp [h, h'] <;> split_ifs <;> rfl

theorem through_le_ends (W : Word n) (s : State n) (T : ℕ) (i e : ℤ) (he : e = 1 ∨ e = -1) :
    (levelThrough W s T i : ℤ) ≤ ends W s T i e := by
  unfold ends levelThrough
  rw [card_filter]
  push_cast
  refine sum_le_sum fun t _ => ?_
  unfold Through
  rcases he with rfl | rfl <;> rcases sgn_cases (run W s t).dir with h | h <;>
    rcases sgn_cases (run W s (t + 1)).dir with h' | h' <;> simp [h, h'] <;> split_ifs <;> simp

/-- The unpaired end at one time. -/
def loose (W : Word n) (s : State n) (i : ℤ) (t : ℕ) : ℤ :=
  (if lev (run W s t).site = i ∧ sgn (run W s t).dir = -1 then 1 else 0) -
    (if lev (run W s t).site = i + 1 ∧ sgn (run W s t).dir = 1 then 1 else 0)

/-- Every step between two levels has one end at each. Only the first arrival and the last departure
lack partners. -/
theorem ends_pair (W : Word n) (s : State n) (T : ℕ) (i : ℤ) :
    ends W s T i 1 - ends W s T (i + 1) (-1) = loose W s i 0 - loose W s i T := by
  induction T with
  | zero => simp [ends]
  | succ T ih =>
    unfold ends at *
    rw [sum_range_succ, sum_range_succ]
    have e : lev (run W s (T + 1)).site = lev (run W s T).site + sgn (run W s (T + 1)).dir := by
      rw [run_site, lev_ahead]
    have : (if lev (run W s T).site = i then
        (if sgn (run W s T).dir = -1 then 1 else 0) +
          (if sgn (run W s (T + 1)).dir = 1 then 1 else 0) else 0 : ℤ) -
        (if lev (run W s T).site = i + 1 then
        (if sgn (run W s T).dir = - -1 then 1 else 0) +
          (if sgn (run W s (T + 1)).dir = -1 then 1 else 0) else 0) =
        loose W s i T - loose W s i (T + 1) := by
      unfold loose
      rw [e]
      generalize lev (run W s T).site = l
      rcases sgn_cases (run W s T).dir with h | h <;>
        rcases sgn_cases (run W s (T + 1)).dir with h' | h' <;> rw [h, h'] <;>
        norm_num <;> split_ifs <;> omega
    linarith

theorem loose_bound (W : Word n) (s : State n) (i : ℤ) (t : ℕ) :
    -1 ≤ loose W s i t ∧ loose W s i t ≤ 1 := by
  unfold loose; split_ifs <;> simp

/-- The inequality across one cut, in both directions. -/
theorem cut (W : Word n) (s : State n) (T : ℕ) (i e : ℤ) (he : e = 1 ∨ e = -1) :
    (levelThrough W s T i : ℤ) + levelThrough W s T (i + e) ≤ 2 * levelVisits W s T (i + e) + 2 := by
  have key : ∀ j : ℤ, |ends W s T j 1 - ends W s T (j + 1) (-1)| ≤ 2 := fun j => by
    rw [ends_pair, abs_le]
    have := loose_bound W s j 0
    have := loose_bound W s j T
    constructor <;> linarith
  rcases he with rfl | rfl
  · have := (abs_le.mp (key i)).2
    have := ends_add W s T (i + 1)
    have := through_le_ends W s T i 1 (.inl rfl)
    have := through_le_ends W s T (i + 1) 1 (.inl rfl)
    linarith
  · have h := (abs_le.mp (key (i + -1))).1
    rw [show i + -1 + 1 = i by ring] at h
    have := ends_add W s T (i + -1)
    have := through_le_ends W s T i (-1) (.inr rfl)
    have := through_le_ends W s T (i + -1) (-1) (.inr rfl)
    linarith

/-! ## A level within distance R has at most R+1 sites -/

/-- Sites of level `i` visited before time `T`. -/
def sites (W : Word n) (s : State n) (T : ℕ) (i : ℤ) : Finset Site :=
  ((range T).filter fun t => lev (run W s t).site = i).image fun t => (run W s t).site

theorem sites_card (W : Word n) (s : State n) (T R : ℕ) (i : ℤ)
    (h : ∀ t < T, dist1 (run W s t).site s.site ≤ R) : (sites W s T i).card ≤ R + 1 := by
  rw [← card_range (R + 1)]
  have near : ∀ x ∈ sites W s T i, dist1 x s.site ≤ R ∧ lev x = i := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨a, b⟩ := mem_filter.mp ht
    exact ⟨h t (mem_range.mp a), b⟩
  refine card_le_card_of_injOn
    (fun x => (((x.1 - s.site.1) - (x.2 - s.site.2) + R) / 2).toNat) ?_ ?_
  · intro x hx
    have := (near x hx).1
    simp only [dist1] at this
    simp only [coe_range, Set.mem_Iio]
    omega
  · intro x hx y hy e
    have a := near x hx
    have b := near y hy
    simp only [dist1, lev] at a b e
    ext <;> omega

theorem levelVisits_eq (W : Word n) (s : State n) (T : ℕ) (i : ℤ) :
    levelVisits W s T i = ∑ x ∈ sites W s T i, visits W s T x := by
  unfold levelVisits
  rw [card_eq_sum_card_fiberwise (f := fun t => (run W s t).site) (t := sites W s T i)
    (fun t ht => mem_image_of_mem _ ht)]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  rw [filter_filter]
  refine congrArg card (filter_congr fun u _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩)
  rw [h]; exact (mem_filter.mp ht).2

theorem levelThrough_eq (W : Word n) (s : State n) (T : ℕ) (i : ℤ) :
    levelThrough W s T i = ∑ x ∈ sites W s T i, throughAt W s T x := by
  unfold levelThrough
  rw [card_eq_sum_card_fiberwise (f := fun t => (run W s t).site) (t := sites W s T i)]
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    rw [filter_filter]
    refine congrArg card (filter_congr fun u _ =>
      ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩)
    rw [h.1]; exact (mem_filter.mp ht).2
  · intro t ht
    obtain ⟨a, b⟩ := mem_filter.mp ht
    exact mem_image_of_mem _ (mem_filter.mpr ⟨a, b.1⟩)

/-- Visits that go through a level make up their share, up to `k(n−k)/n` for each of `R+1` sites. -/
theorem level_share (W : Word n) (s : State n) (T R : ℕ) (i : ℤ)
    (h : ∀ t < T, dist1 (run W s t).site s.site ≤ R) :
    (letters W (lett s i) * levelVisits W s T i : ℤ) -
      letters W (lett s i) * (n - letters W (lett s i)) * (R + 1) ≤ n * levelThrough W s T i := by
  have one : ∀ x ∈ sites W s T i, (letters W (lett s i) * visits W s T x : ℤ) -
      letters W (lett s i) * (n - letters W (lett s i)) ≤ n * throughAt W s T x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    rw [throughAt_eq, (mem_filter.mp ht).2]
    exact count_share _ _ _ _
  have := sum_le_sum one
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at this
  simp only [← mul_sum] at this
  rw [levelVisits_eq, levelThrough_eq]
  push_cast
  have c : ((sites W s T i).card : ℤ) ≤ R + 1 := by exact_mod_cast sites_card W s T R i h
  have k : (0 : ℤ) ≤ letters W (lett s i) * (n - letters W (lett s i)) := by
    have : (letters W (lett s i) : ℤ) ≤ n := by exact_mod_cast letters_le W _
    exact mul_nonneg (Int.natCast_nonneg _) (by linarith)
  have := mul_le_mul_of_nonneg_right c k
  linarith

end WordAnt
