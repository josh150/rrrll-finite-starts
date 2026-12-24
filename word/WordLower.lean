module

public import WordCross
@[expose] public section

/-! # The lower bound for every cyclic word with both letters -/

set_option autoImplicit false

open Finset Filter

namespace WordAnt

variable {n : ℕ} [NeZero n]

/-! ## The constants of the word -/

omit [NeZero n] in
theorem letters_add (W : Word n) : letters W .L + letters W .R = n := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => W i = .L)
  have e : (univ.filter fun i => ¬ W i = .L) = univ.filter fun i => W i = .R :=
    filter_congr fun i _ => by cases W i <;> simp
  rw [e, card_univ, Fintype.card_fin] at this
  exact this

/-- The fraction of one letter. -/
noncomputable def frac (W : Word n) (a : Turn) : ℝ := letters W a / n

theorem n_pos' : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n

omit [NeZero n] in
theorem frac_L (W : Word n) : frac W .L = p W := rfl

theorem frac_R (W : Word n) : frac W .R = q W := by
  have h : (letters W .L : ℝ) + letters W .R = n := by exact_mod_cast letters_add W
  have := n_pos' (n := n)
  change _ = 1 - (letters W .L : ℝ) / n
  unfold frac
  field_simp
  linarith

theorem frac_other (W : Word n) (a : Turn) : frac W (other a) = 1 - frac W a := by
  cases a <;> simp [other, frac_L, frac_R, q]

theorem p_pos {W : Word n} (h : Mixed W) : 0 < p W := by
  obtain ⟨⟨i, hi⟩, -⟩ := h
  exact div_pos (by exact_mod_cast card_pos.mpr ⟨i, by simp [hi]⟩) n_pos'

theorem q_pos {W : Word n} (h : Mixed W) : 0 < q W := by
  obtain ⟨-, i, hi⟩ := h
  rw [← frac_R]
  exact div_pos (by exact_mod_cast card_pos.mpr ⟨i, by simp [hi]⟩) n_pos'

theorem lam_sq {W : Word n} (h : Mixed W) : lam W ^ 2 = 1 + 2 / (p W * q W) := by
  have := p_pos h; have := q_pos h
  exact Real.sq_sqrt (by positivity)

/-- The same number in another form. -/
theorem lam_sq_eq {W : Word n} (h : Mixed W) :
    lam W ^ 2 = (2 - p W) * (2 - q W) / (p W * q W) := by
  have := p_pos h; have := q_pos h
  have e : p W + q W = 1 := by unfold q; ring
  rw [lam_sq h]
  field_simp
  linear_combination 2 * e

theorem one_lt_lam {W : Word n} (h : Mixed W) : 1 < lam W := by
  have := p_pos h; have := q_pos h
  apply Real.lt_sqrt_of_sq_lt
  have : 0 < 2 / (p W * q W) := by positivity
  linarith

omit [NeZero n] in
theorem one_le_A (W : Word n) : 1 ≤ A W := le_max_left _ _

theorem K_pos {W : Word n} (h : Mixed W) : 0 < K W := by
  have := p_pos h; have := q_pos h; have := one_lt_lam h
  have := one_le_A W
  have : 0 < lam W - 1 := by linarith
  unfold K
  positivity

/-- What a level passes to its neighbour: `(1+c)/c`, where `c` is the level's share. -/
noncomputable def pass (W : Word n) (a : Turn) : ℝ := (1 + frac W a) / frac W a

theorem frac_pos {W : Word n} (h : Mixed W) (a : Turn) : 0 < frac W a := by
  cases a
  · rw [frac_R]; exact q_pos h
  · rw [frac_L]; exact p_pos h

theorem min_le_frac (W : Word n) (a : Turn) : min (p W) (q W) ≤ frac W a := by
  cases a
  · rw [frac_R]; exact min_le_right _ _
  · rw [frac_L]; exact min_le_left _ _

theorem pass_pos {W : Word n} (h : Mixed W) (a : Turn) : 0 < pass W a := by
  have := frac_pos h a; unfold pass; positivity

/-- Two consecutive factors multiply to `λ²`. -/
theorem pass_mul {W : Word n} (h : Mixed W) (a : Turn) :
    pass W a * pass W (other a) = lam W ^ 2 := by
  have hp := p_pos h; have hq := q_pos h
  have e : p W + q W = 1 := by unfold q; ring
  rw [lam_sq h]
  cases a <;> simp only [pass, other, frac_L, frac_R] <;> field_simp <;> linear_combination e

theorem pass_le {W : Word n} (h : Mixed W) (a : Turn) : pass W a ≤ A W * lam W := by
  have hp := p_pos h; have hq := q_pos h; have hl := one_lt_lam h
  have l0 : 0 < lam W := by linarith
  rw [← div_le_iff₀ l0]
  have hpq : q W = 1 - p W := rfl
  cases a
  · refine le_trans (le_of_eq ?_) ((le_max_left _ _).trans (le_max_right _ _))
    rw [pass, frac_R, div_div, hpq]; congr 1; ring
  · refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans (le_max_right _ _))
    rw [pass, frac_L, div_div, hpq]; congr 1; ring

/-! ## Products of factors, summed -/

/-- `1 + f + f f' + …`, `m` terms, starting from a level whose letter is `a`. -/
noncomputable def chain (W : Word n) : ℕ → Turn → ℝ
  | 0, _ => 0
  | m + 1, a => pass W a * chain W m (other a) + 1

theorem chain_le {W : Word n} (h : Mixed W) (m : ℕ) :
    ∀ a, chain W m a ≤ A W * (lam W ^ m - 1) / (lam W - 1) := by
  have hl := one_lt_lam h
  have l1 : 0 < lam W - 1 := by linarith
  have hA := one_le_A W
  induction m using Nat.twoStepInduction with
  | zero => intro a; simp [chain]
  | one =>
    intro a
    simp only [chain, mul_zero, zero_add, pow_one]
    rwa [mul_div_assoc, div_self l1.ne', mul_one]
  | more m ih _ =>
    intro a
    rw [le_div_iff₀ l1]
    have h1 := (le_div_iff₀ l1).mp (ih a)
    have h2 := pass_mul h a
    have h3 := pass_le h a
    have e : chain W (m + 2) a = lam W ^ 2 * chain W m a + pass W a + 1 := by
      simp only [chain, other_other]; rw [← h2]; ring
    rw [e]
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (lam W))
    have h5 := mul_le_mul_of_nonneg_right h3 l1.le
    have h6 := mul_le_mul_of_nonneg_right hA l1.le
    calc _ = lam W ^ 2 * (chain W m a * (lam W - 1)) + pass W a * (lam W - 1) + 1 * (lam W - 1) := by
            ring
      _ ≤ lam W ^ 2 * (A W * (lam W ^ m - 1)) + A W * lam W * (lam W - 1) + A W * (lam W - 1) := by
            linarith
      _ = _ := by ring

/-! ## From level to level -/

/-- The constant `B = npq(R+1)`. -/
noncomputable def slack (W : Word n) (R : ℕ) : ℝ := n * p W * q W * (R + 1)

theorem share (W : Word n) (s : State n) (T R : ℕ) (i : ℤ)
    (h : ∀ t < T, dist1 (run W s t).site s.site ≤ R) :
    frac W (lett s i) * levelVisits W s T i - slack W R ≤ levelThrough W s T i := by
  have key : ((letters W (lett s i) * levelVisits W s T i : ℤ) -
      letters W (lett s i) * (n - letters W (lett s i)) * (R + 1) : ℝ) ≤ n * levelThrough W s T i := by
    exact_mod_cast level_share W s T R i h
  have n0 := n_pos' (n := n)
  have e : (letters W (lett s i) : ℝ) = n * frac W (lett s i) := by unfold frac; field_simp
  have c : frac W (lett s i) * (1 - frac W (lett s i)) = p W * q W := by
    rw [← frac_other]
    cases lett s i <;> simp only [other, frac_L, frac_R] ; ring
  push_cast at key
  rw [e] at key
  refine le_of_mul_le_mul_left ?_ n0
  unfold slack
  refine le_trans (le_of_eq ?_) key
  linear_combination ((n : ℝ) ^ 2 * (R + 1)) * c

theorem neighbour {W : Word n} (hW : Mixed W) (s : State n) (T R : ℕ) (i e : ℤ)
    (he : e = 1 ∨ e = -1) (h : ∀ t < T, dist1 (run W s t).site s.site ≤ R) :
    (levelVisits W s T i : ℝ) ≤ pass W (lett s i) * levelVisits W s T (i + e) +
      (2 * slack W R + 2) / min (p W) (q W) := by
  have a := share W s T R i h
  have b := share W s T R (i + e) h
  have c : (levelThrough W s T i : ℝ) + levelThrough W s T (i + e) ≤
    2 * levelVisits W s T (i + e) + 2 := by exact_mod_cast cut W s T i e he
  rw [lett_step _ _ _ he, frac_other] at b
  have f0 := frac_pos hW (lett s i)
  have m0 : 0 < min (p W) (q W) := lt_min (p_pos hW) (q_pos hW)
  have s0 : 0 ≤ 2 * slack W R + 2 := by
    have := p_pos hW; have := q_pos hW; unfold slack; positivity
  have d := div_le_div_of_nonneg_left s0 m0 (min_le_frac W (lett s i))
  refine le_trans ?_ (add_le_add_right d _)
  unfold pass
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ f0]
  linarith

theorem lev_near (x y : Site) : (lev x - lev y).natAbs ≤ dist1 x y := by
  unfold lev dist1; omega

theorem level_empty (W : Word n) (s : State n) (T R : ℕ) (i : ℤ) (hi : R < i.natAbs)
    (h : ∀ t < T, dist1 (run W s t).site s.site ≤ R) : levelVisits W s T (lev s.site + i) = 0 := by
  unfold levelVisits
  rw [card_eq_zero, filter_eq_empty_iff]
  intro t ht e
  have := lev_near (run W s t).site s.site
  have := h t (mem_range.mp ht)
  omega

theorem level_chain {W : Word n} (hW : Mixed W) (s : State n) (T R : ℕ)
    (h : ∀ t < T, dist1 (run W s t).site s.site ≤ R) (m : ℕ) :
    ∀ i : ℤ, i.natAbs + m = R + 1 → (levelVisits W s T (lev s.site + i) : ℝ) ≤
      (2 * slack W R + 2) / min (p W) (q W) * chain W m (lett s (lev s.site + i)) := by
  induction m with
  | zero =>
    intro i hi
    rw [level_empty W s T R i (by omega) h]; simp [chain]
  | succ m ih =>
    intro i hi
    obtain ⟨e, he, hj⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (i + e).natAbs = i.natAbs + 1 := by
      by_cases h0 : 0 ≤ i
      · exact ⟨1, .inl rfl, by omega⟩
      · exact ⟨-1, .inr rfl, by omega⟩
    have a := neighbour hW s T R (lev s.site + i) e he h
    have b := ih (i + e) (by omega)
    rw [← add_assoc, lett_step _ _ _ he] at b
    have c := mul_le_mul_of_nonneg_left b (pass_pos hW (lett s (lev s.site + i))).le
    simp only [chain]
    refine a.trans ((add_le_add_left c _).trans (le_of_eq ?_))
    ring

/-! ## Summing the levels -/

theorem sum_levels (g : ℕ → ℝ) (R : ℕ) :
    ∑ i ∈ Icc (-(R : ℤ)) R, g i.natAbs = g 0 + 2 * ∑ k ∈ range R, g (k + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have e : Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) =
        insert (-((R + 1 : ℕ) : ℤ)) (insert ((R + 1 : ℕ) : ℤ) (Icc (-(R : ℤ)) R)) := by
      ext i; simp only [mem_insert, mem_Icc]; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ, Int.natAbs_neg,
      Int.natAbs_natCast]
    ring

theorem geometric {l : ℝ} (hl : 1 < l) (R : ℕ) :
    ∑ i ∈ Icc (-(R : ℤ)) R, l ^ (R + 1 - i.natAbs) ≤ l ^ (R + 1) * (l + 1) / (l - 1) := by
  have l1 : 0 < l - 1 := by linarith
  rw [sum_levels (fun k => l ^ (R + 1 - k))]
  have e : ∑ k ∈ range R, l ^ (R + 1 - (k + 1)) = l * ∑ k ∈ range R, l ^ k := by
    rw [← sum_range_reflect, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    rw [← pow_succ']; congr 1; omega
  rw [e, geom_sum_eq hl.ne', Nat.sub_zero, le_div_iff₀ l1]
  have : (l ^ (R + 1) + 2 * (l * ((l ^ R - 1) / (l - 1)))) * (l - 1) =
      l ^ (R + 1) * (l - 1) + 2 * l * (l ^ R - 1) := by field_simp
  rw [this, pow_succ]
  nlinarith

theorem time_levels (W : Word n) (s : State n) (T R : ℕ)
    (h : ∀ t < T, dist1 (run W s t).site s.site ≤ R) :
    (T : ℝ) = ∑ i ∈ Icc (-(R : ℤ)) R, (levelVisits W s T (lev s.site + i) : ℝ) := by
  have := card_eq_sum_card_fiberwise (s := range T) (t := Icc (-(R : ℤ)) R)
    (f := fun t => lev (run W s t).site - lev s.site) (fun t ht => by
      have := lev_near (run W s t).site s.site
      have := h t (mem_range.mp ht)
      simp only [coe_Icc, Set.mem_Icc]
      omega)
  rw [card_range] at this
  have e : T = ∑ i ∈ Icc (-(R : ℤ)) R, levelVisits W s T (lev s.site + i) := by
    refine this.trans (sum_congr rfl fun i _ => congrArg card (filter_congr fun t _ => ?_))
    constructor <;> intro h <;> linarith
  exact_mod_cast e

/-- The finite bound. Only the positions before the last move have to be within `R`. -/
theorem steps_le {W : Word n} (hW : Mixed W) (s : State n) (T R : ℕ)
    (h : ∀ t < T, dist1 (run W s t).site s.site ≤ R) : (T : ℝ) ≤ K W * (R + 1) * lam W ^ R := by
  have hp := p_pos hW; have hq := q_pos hW; have hl := one_lt_lam hW
  have hA := one_le_A W
  have l1 : 0 < lam W - 1 := by linarith
  have m0 : 0 < min (p W) (q W) := lt_min hp hq
  set c := (2 * slack W R + 2) / min (p W) (q W) with hc
  have c0 : 0 ≤ c := by unfold c slack; positivity
  have level : ∀ i ∈ Icc (-(R : ℤ)) R, (levelVisits W s T (lev s.site + i) : ℝ) ≤
      c * (A W / (lam W - 1)) * lam W ^ (R + 1 - i.natAbs) := by
    intro i hi
    have hi := mem_Icc.mp hi
    have a := level_chain hW s T R h (R + 1 - i.natAbs) i (by omega)
    have b := chain_le hW (R + 1 - i.natAbs) (lett s (lev s.site + i))
    refine a.trans ((mul_le_mul_of_nonneg_left b c0).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ l1.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [time_levels W s T R h]
  refine (sum_le_sum level).trans ?_
  rw [← mul_sum]
  have g := geometric hl R
  have c1 : c ≤ (2 * n * p W * q W + 2) * (R + 1) / min (p W) (q W) := by
    refine div_le_div_of_nonneg_right ?_ m0.le
    unfold slack
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith
  have a0 : 0 ≤ A W / (lam W - 1) := div_nonneg (by linarith) l1.le
  calc _ ≤ (2 * n * p W * q W + 2) * (R + 1) / min (p W) (q W) * (A W / (lam W - 1)) *
        (lam W ^ (R + 1) * (lam W + 1) / (lam W - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right c1 a0) g (by positivity) (by positivity)
    _ = _ := by unfold K; rw [pow_succ]; field_simp

/-! ## The three statements -/

theorem le_M1 (W : Word n) (s : State n) {t T : ℕ} (h : t ≤ T) :
    dist1 (run W s t).site s.site ≤ M1 W s T :=
  le_sup (f := fun t => dist1 (run W s t).site s.site) (mem_range.mpr (by omega))

/-- **The time bound.** `T ≤ K_W (R+1) λ^R` with `R = M₁(T)`. -/
theorem time_bound {W : Word n} (hW : Mixed W) (s : State n) (T : ℕ) :
    (T : ℝ) ≤ K W * (M1 W s T + 1) * lam W ^ M1 W s T :=
  steps_le hW s T _ fun _ ht => le_M1 W s ht.le

theorem M1_le (W : Word n) (s : State n) (T : ℕ) : M1 W s T ≤ 2 * MInf W s T := by
  refine Finset.sup_le fun t ht => ?_
  have h : distInf (run W s t).site s.site ≤ MInf W s T :=
    le_sup (f := fun t => distInf (run W s t).site s.site) ht
  unfold dist1; unfold distInf at h; omega

/-- Below any constant under `1/log λ`, for all large `T`. -/
theorem eventually_M1 {W : Word n} (hW : Mixed W) (s : State n) (c : ℝ)
    (hc : c < 1 / Real.log (lam W)) : ∀ᶠ T : ℕ in atTop, c * Real.log T ≤ M1 W s T := by
  have hl := one_lt_lam hW
  have ll : 0 < Real.log (lam W) := Real.log_pos hl
  have hK := K_pos hW
  have hlog : ∀ᶠ T : ℕ in atTop, (1 : ℝ) ≤ T := by
    filter_upwards [eventually_ge_atTop 1] with T hT; exact_mod_cast hT
  by_cases c0 : c ≤ 0
  · filter_upwards [hlog] with T hT
    exact (mul_nonpos_of_nonpos_of_nonneg c0 (Real.log_nonneg hT)).trans (Nat.cast_nonneg _)
  push Not at c0
  set r := 1 - c * Real.log (lam W) with hr
  have r0 : 0 < r := by
    have := (lt_div_iff₀ ll).mp hc
    linarith
  -- `K (c log T + 1) < T^r` for large `T`
  have small : ∀ᶠ x : ℝ in atTop, K W * (c * Real.log x + 1) < x ^ r := by
    have o1 := (isLittleO_log_rpow_atTop r0).bound (c := 1 / (2 * (K W * c + 1))) (by positivity)
    have o2 := (tendsto_rpow_atTop r0).eventually_gt_atTop (2 * K W)
    filter_upwards [o1, o2, eventually_ge_atTop 1] with x h1 h2 h3
    have x0 : 0 < x ^ r := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.norm_of_nonneg (Real.log_nonneg h3), Real.norm_of_nonneg x0.le] at h1
    have d : 0 < 2 * (K W * c + 1) := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ d] at h1
    have := Real.log_nonneg h3
    nlinarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small, hlog] with T hT h1
  by_contra hM
  push Not at hM
  have T0 : (0 : ℝ) < T := by linarith
  have a := time_bound hW s T
  have e : lam W ^ M1 W s T ≤ (T : ℝ) ^ (c * Real.log (lam W)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos T0]
    apply Real.exp_le_exp.mpr
    nlinarith
  have b : (T : ℝ) < T ^ r * (T : ℝ) ^ (c * Real.log (lam W)) := by
    refine a.trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ?_ e (by positivity)
      (Real.rpow_pos_of_pos T0 _))
    refine lt_of_le_of_lt ?_ hT
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le
  rw [← Real.rpow_add T0, hr, sub_add_cancel, Real.rpow_one] at b
  exact lt_irrefl _ b

theorem eventually_MInf {W : Word n} (hW : Mixed W) (s : State n) (c : ℝ)
    (hc : c < 1 / (2 * Real.log (lam W))) : ∀ᶠ T : ℕ in atTop, c * Real.log T ≤ MInf W s T := by
  have h2 : 2 * c < 1 / Real.log (lam W) := by
    rw [mul_comm, ← lt_div_iff₀ two_pos, div_div, mul_comm]; exact hc
  filter_upwards [eventually_M1 hW s (2 * c) h2] with T hT
  have : (M1 W s T : ℝ) ≤ 2 * MInf W s T := by exact_mod_cast M1_le W s T
  linarith

/-- From "eventually above every smaller constant" to a lower limit. The lower limit is taken in the
extended reals, since nothing here bounds the ratio from above. -/
theorem liminf_of_eventually (M : ℕ → ℕ) (a : ℝ)
    (h : ∀ c < a, ∀ᶠ T : ℕ in atTop, c * Real.log T ≤ M T) :
    (a : EReal) ≤ liminf (fun T : ℕ => ((M T / Real.log T : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt fun b hb => ?_
  obtain ⟨c, hbc, hca⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  refine hbc.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [h c (EReal.coe_lt_coe_iff.mp hca), eventually_ge_atTop 2] with T hT h2
  have : 0 < Real.log T := Real.log_pos (by exact_mod_cast h2)
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ this).mpr hT)

/-- **The three bounds.** For every word with both letters there is a constant that depends on the word alone,
such that for every phase field and pose the three bounds hold. -/
theorem theorem1 (W : Word n) (hW : Mixed W) : ∃ C : ℝ, ∀ s : State n,
    (∀ T : ℕ, (T : ℝ) ≤ C * (M1 W s T + 1) * lam W ^ M1 W s T) ∧
    ((1 / Real.log (lam W) : ℝ) : EReal) ≤
      liminf (fun T : ℕ => ((M1 W s T / Real.log T : ℝ) : EReal)) atTop ∧
    ((1 / (2 * Real.log (lam W)) : ℝ) : EReal) ≤
      liminf (fun T : ℕ => ((MInf W s T / Real.log T : ℝ) : EReal)) atTop :=
  ⟨K W, fun s => ⟨time_bound hW s, liminf_of_eventually _ _ (eventually_M1 hW s),
    liminf_of_eventually _ _ (eventually_MInf hW s)⟩⟩

/-- An ant that has stayed within distance `R` has made at most `K (R+1) λ^R` moves. -/
theorem stays_within {W : Word n} (hW : Mixed W) (s : State n) (T R : ℕ)
    (h : ∀ t ≤ T, dist1 (run W s t).site s.site ≤ R) : (T : ℝ) ≤ K W * (R + 1) * lam W ^ R :=
  steps_le hW s T R fun t ht => h t ht.le

/-! ## Restarts, one letter only, and RRRLL -/

/-- The moves after time `a` are the moves from the state at time `a`, so every statement above holds
from a restart. -/
theorem run_add (W : Word n) (s : State n) (a t : ℕ) : run W s (a + t) = run W (run W s a) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← add_assoc, run, ih, run]

/-- The first inequality from a restart at time `a`, written with the original walk. -/
theorem restart {W : Word n} (hW : Mixed W) (s : State n) (a T : ℕ) :
    (T : ℝ) ≤ K W * (((range (T + 1)).sup fun t =>
        dist1 (run W s (a + t)).site (run W s a).site : ℕ) + 1) *
      lam W ^ (range (T + 1)).sup fun t => dist1 (run W s (a + t)).site (run W s a).site := by
  simp only [run_add]
  exact time_bound hW (run W s a) T

/-- With a single turn type the ant circles a square: at every time it is back four moves later, with
the same heading, and is at a different site one and two moves later. -/
theorem one_letter (W : Word n) (a : Turn) (h : ∀ i, W i = a) (s : State n) (t : ℕ) :
    (run W s (t + 4)).site = (run W s t).site ∧ (run W s (t + 4)).dir = (run W s t).dir ∧
      (run W s (t + 1)).site ≠ (run W s t).site ∧ (run W s (t + 2)).site ≠ (run W s t).site := by
  simp only [run, step, h]
  generalize run W s t = u
  cases a <;> cases u.dir <;> simp [turn, ahead, Prod.ext_iff]

/-- RRRLL. -/
def rrrll : Word 5 := ![.R, .R, .R, .L, .L]

theorem rrrll_mixed : Mixed rrrll := ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩

/-- For RRRLL, `λ² = 28/3`. -/
theorem rrrll_lam : lam rrrll ^ 2 = 28 / 3 := by
  have h : p rrrll = 2 / 5 := by
    have : (univ.filter fun i => rrrll i = .L).card = 2 := by decide
    rw [p, this]; norm_num
  rw [lam_sq rrrll_mixed, q, h]; norm_num

end WordAnt
