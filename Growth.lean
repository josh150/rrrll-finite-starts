module

public import Bridge
@[expose] public section

/-! # RRRLL from every finite start -/

set_option autoImplicit false

open Filter Asymptotics

namespace RRRLL

/-! ## Moving one site at a time -/

theorem dist_step (s : State) (x : Site) : dist s.site x ≤ dist (step s).site x + 1 ∧
    dist (step s).site x ≤ dist s.site x + 1 := by
  change _ ≤ dist (ahead s.site (turn (s.phase s.site) s.heading)) x + 1 ∧
    dist (ahead s.site (turn (s.phase s.site) s.heading)) x ≤ _
  generalize turn (s.phase s.site) s.heading = d
  cases d <;> simp only [dist, ahead] <;> omega

theorem dist_back (s : State) (x : Site) (t i : ℕ) :
    dist (run s (t + i)).site x ≤ dist (run s t).site x + i := by
  induction i with
  | zero => simp
  | succ i ih => have := (dist_step (run s (t + i)) x).2; change dist (step (run s (t + i))).site x ≤ _; omega

/-- The number of times `t < n` at distance `a` or more from the starting site. -/
def timeBeyond (s : State) (a n : ℕ) : ℕ :=
  ((Finset.range n).filter fun t => a ≤ dist (run s t).site s.site).card

/-- To get far out, the ant has to spend time far out. -/
theorem le_beyond (s : State) (a T : ℕ) : farthest s T ≤ a + timeBeyond s a T := by
  refine Finset.sup_le fun t ht => ?_
  have ht : t ≤ T := by simpa [Nat.lt_succ_iff] using ht
  by_contra h
  push Not at h
  have z : dist (run s 0).site s.site = 0 := by simp [run, dist]
  have far : ∀ i < dist (run s t).site s.site - a, i + 1 ≤ t := by
    intro i hi
    have := dist_back s s.site 0 t
    rw [zero_add, z] at this
    omega
  have sub : (Finset.range (dist (run s t).site s.site - a)).image (fun i => t - (i + 1)) ⊆
      (Finset.range T).filter fun u => a ≤ dist (run s u).site s.site := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have hi := Finset.mem_range.mp hi
    have l := far i hi
    have b := dist_back s s.site (t - (i + 1)) (i + 1)
    rw [Nat.sub_add_cancel l] at b
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have c := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn, Finset.card_range] at c
  · unfold timeBeyond at h; omega
  · intro i hi j hj e
    have := far i (by simpa using hi)
    have := far j (by simpa using hj)
    simp only at e
    omega

theorem within_add_beyond (s : State) (R T : ℕ) :
    timeWithin s R T + timeBeyond s (R + 1) T = T := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.range T)
    (fun t => dist (run s t).site s.site ≤ R)
  rw [Finset.card_range] at this
  refine Eq.trans ?_ this
  unfold timeWithin timeBeyond
  congr 2
  exact Finset.filter_congr fun t _ => by omega

/-! ## The time far from a finite start -/

/-- From a finite start, the time at distance `c + r` or more falls by the factor 49/50 with each
further step in `r`, up to a constant. The constants depend on the start. -/
theorem beyond_le {s : State} (h : FiniteStart s) : ∃ c K : ℕ, ∀ r n : ℕ,
    (timeBeyond s (c + r) n : ℝ) ≤ (49 / 50) ^ r * n + K := by
  obtain ⟨a, pose⟩ := exists_pose s
  obtain ⟨c, hc⟩ := Window.layer_finite _ pose (finite_shifted h a)
  let m := Ant.norm (s.site.1 + a, s.site.2)
  refine ⟨c + m + 1, 147 * Window.nonzero (shifted a s) + 350, fun r n => ?_⟩
  refine le_trans ?_ ((hc r n).trans (by push_cast; linarith))
  unfold timeBeyond Window.windowTime
  refine Nat.cast_le.mpr (Finset.card_le_card fun t ht => ?_)
  classical
  obtain ⟨ht, k⟩ := Finset.mem_filter.mp ht
  simp only [Finset.mem_filter]
  refine ⟨ht, ?_⟩
  have e := ((rel_shifted a s).run t).site
  change c + r ≤ Ant.norm (Ant.nw (Window.walk (shifted a s) t).p (Window.walk (shifted a s) t).d)
  rw [e]
  simp only [m, dist, Ant.norm] at k ⊢
  cases (Window.walk (shifted a s) t).d <;> simp only [Ant.nw] <;> omega

/-! ## The theorems -/

theorem log_pos' : 0 < Real.log (50 / 49) := Real.log_pos (by norm_num)

/-- **Upper bound.** From every finite start the greatest distance is at most
`log T / log (50/49)` plus a constant that depends on the start. -/
theorem upper {s : State} (h : FiniteStart s) :
    ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → (farthest s T : ℝ) ≤ Real.log T / Real.log (50 / 49) + C := by
  obtain ⟨c, K, hb⟩ := beyond_le h
  refine ⟨c + K + 2, fun T hT => ?_⟩
  have T0 : (0 : ℝ) < T := by exact_mod_cast hT
  set r := ⌈Real.log T / Real.log (50 / 49)⌉₊ with hr
  have r1 : Real.log T / Real.log (50 / 49) ≤ r := Nat.le_ceil _
  have r2 : (r : ℝ) < Real.log T / Real.log (50 / 49) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by exact_mod_cast hT)) log_pos'.le)
  have small : (49 / 50 : ℝ) ^ r * T ≤ 1 := by
    have k : (T : ℝ) ≤ (50 / 49) ^ r := by
      rw [← Real.log_le_log_iff T0 (by positivity), Real.log_pow]
      exact (div_le_iff₀ log_pos').mp r1
    calc (49 / 50 : ℝ) ^ r * T ≤ (49 / 50) ^ r * (50 / 49) ^ r :=
          mul_le_mul_of_nonneg_left k (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have f : (farthest s T : ℝ) ≤ c + r + timeBeyond s (c + r) T := by
    exact_mod_cast le_beyond s (c + r) T
  have := hb r T
  linarith

theorem lam_log : 2 * Real.log (WordAnt.lam WordAnt.rrrll) = Real.log (28 / 3) := by
  rw [← WordAnt.rrrll_lam, Real.log_pow]; norm_num

/-- **Lower bound.** From every start, finite or not, the greatest distance is in the end above
`c log T` for each `c` under `1 / log (28/3)`. -/
theorem lower (s : State) (c : ℝ) (hc : c < 1 / Real.log (28 / 3)) :
    ∀ᶠ T : ℕ in atTop, c * Real.log T ≤ farthest s T := by
  simp only [farthest_eq]
  exact WordAnt.eventually_MInf WordAnt.rrrll_mixed (toState s) c (by rwa [lam_log])

theorem tendsto_log : Tendsto (fun T : ℕ => Real.log T) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **Order of growth.** From every finite start the greatest distance is of order `log T`. -/
theorem order {s : State} (h : FiniteStart s) :
    (fun T : ℕ => (farthest s T : ℝ)) =Θ[atTop] fun T : ℕ => Real.log T := by
  constructor
  · obtain ⟨C, hC⟩ := upper h
    refine IsBigO.of_bound (1 / Real.log (50 / 49) + |C|) ?_
    filter_upwards [eventually_ge_atTop 1, tendsto_log.eventually_ge_atTop 1] with T hT hl
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
    have := hC T hT
    have a := le_abs_self C
    have b := abs_nonneg C
    have e : (1 / Real.log (50 / 49) + |C|) * Real.log T =
        Real.log T / Real.log (50 / 49) + |C| * Real.log T := by ring
    rw [e]
    nlinarith
  · have l : 0 < Real.log (28 / 3) := Real.log_pos (by norm_num)
    have c : 1 / (2 * Real.log (28 / 3)) < 1 / Real.log (28 / 3) :=
      one_div_lt_one_div_of_lt l (by linarith)
    refine IsBigO.of_bound (2 * Real.log (28 / 3)) ?_
    filter_upwards [lower s _ c, tendsto_log.eventually_ge_atTop 0] with T hT hl
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hl]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hT
    linarith

/-- **Slower than every power.** -/
theorem below_powers {s : State} (h : FiniteStart s) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun T : ℕ => (farthest s T : ℝ) / (T : ℝ) ^ ε) atTop (nhds 0) := by
  have o := (isLittleO_log_rpow_atTop hε).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)
  exact ((order h).1.trans_isLittleO o).tendsto_div_nhds_zero

/-- **No highway.** From a finite start the path never repeats for good with a net shift: if from some
time on the ant is always displaced by `v` after `P` moves, then `v = 0`. -/
theorem no_highway {s : State} (h : FiniteStart s) (N P : ℕ) (v : Site)
    (hv : ∀ t ≥ N, (run s (t + P)).site = (run s t).site + v) : v = 0 := by
  by_contra ne
  have it : ∀ k : ℕ, (run s (N + k * P)).site = (run s N).site + k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) * P = N + k * P + P by ring, hv _ (by omega), ih, succ_nsmul, add_assoc]
  have big : ∀ k : ℕ, k ≤ farthest s (N + k * P) + dist (run s N).site s.site := by
    intro k
    have a : dist (run s (N + k * P)).site s.site ≤ farthest s (N + k * P) :=
      Finset.le_sup (f := fun t => dist (run s t).site s.site) (Finset.mem_range.mpr (by omega))
    rw [it] at a
    have nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra c; push Not at c; exact ne (Prod.ext c.1 c.2)
    have g : ∀ x : ℤ, x ≠ 0 → k ≤ (k * x).natAbs := by
      intro x hx
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hx)
    have e1 : (k • v).1 = k * v.1 := by simp
    have e2 : (k • v).2 = k * v.2 := by simp
    simp only [dist, Prod.fst_add, Prod.snd_add, e1, e2] at a ⊢
    rcases nz with c | c
    · have := g _ c; omega
    · have := g _ c; omega
  have P0 : 0 < P := by
    rcases Nat.eq_zero_or_pos P with c | c
    · exfalso; apply ne
      have := hv N le_rfl
      rw [c, add_zero] at this
      exact (left_eq_add.mp this)
    · exact c
  -- the distance would be at least `k` at time `N + k P`, against `log`
  have lim := (below_powers h 1 one_pos).comp
    (tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_right k P0).trans (Nat.le_add_left _ N))
      tendsto_id : Tendsto (fun k : ℕ => N + k * P) atTop atTop)
  have δ : (0 : ℝ) < 1 / (4 * P) := by positivity
  have ev := (lim.eventually (gt_mem_nhds δ)).and
    (eventually_ge_atTop (N + 2 * dist (run s N).site s.site + 1))
  obtain ⟨k, hk, hk'⟩ := ev.exists
  simp only [Function.comp, Real.rpow_one] at hk
  have pos : (0 : ℝ) < ((N + k * P : ℕ) : ℝ) := by
    have : 0 < k * P := Nat.mul_pos (by omega) P0
    exact_mod_cast (by omega : 0 < N + k * P)
  rw [div_lt_div_iff₀ pos (by positivity), one_mul] at hk
  have nat : farthest s (N + k * P) * (4 * P) < N + k * P := by exact_mod_cast hk
  have b := big k
  have : 2 * farthest s (N + k * P) ≥ k := by omega
  nlinarith

/-- **Nearly all the time is spent near the start.** For each `ε > 0` there is a distance `R` such that
the ant is within `R` of its starting site for all but a share `ε` of the time, up to a constant. -/
theorem mostly_near {s : State} (h : FiniteStart s) (ε : ℝ) (hε : 0 < ε) :
    ∃ (R : ℕ) (C : ℝ), ∀ T : ℕ, (1 - ε) * T - C ≤ timeWithin s R T := by
  obtain ⟨c, K, hb⟩ := beyond_le h
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (49 / 50 : ℝ) < 1)
  refine ⟨c + r, K, fun T => ?_⟩
  have a : (timeWithin s (c + r) T : ℝ) + timeBeyond s (c + r + 1) T = T := by
    exact_mod_cast within_add_beyond s (c + r) T
  have b := hb (r + 1) T
  have d : (49 / 50 : ℝ) ^ (r + 1) * T ≤ ε * T := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg T)
    rw [pow_succ]
    have : (0 : ℝ) < (49 / 50) ^ r := by positivity
    linarith
  rw [← add_assoc] at b
  linarith

/-- **Some site is visited again and again.** From every finite start there is a site to which the ant
returns at arbitrarily late times. The proof does not say which. -/
theorem some_site_forever {s : State} (h : FiniteStart s) :
    ∃ x : Site, ∀ N : ℕ, ∃ t ≥ N, (run s t).site = x := by
  obtain ⟨R, C, hR⟩ := mostly_near h (1/2) (by norm_num)
  by_contra c
  push Not at c
  choose N hN using c
  let B : Finset Site := Finset.Icc (s.site.1 - R) (s.site.1 + R) ×ˢ Finset.Icc (s.site.2 - R) (s.site.2 + R)
  let M := B.sup N
  have late : ∀ t, RRRLL.dist (run s t).site s.site ≤ R → t < M := by
    intro t d
    by_contra k
    push Not at k
    have m : (run s t).site ∈ B := by
      simp only [B, Finset.mem_product, Finset.mem_Icc, RRRLL.dist] at d ⊢; omega
    exact hN _ t ((Finset.le_sup (f := N) m).trans k) rfl
  have b : ∀ T, timeWithin s R T ≤ M := by
    intro T
    rw [← Finset.card_range M]
    exact Finset.card_le_card fun t ht => Finset.mem_range.mpr (late t (Finset.mem_filter.mp ht).2)
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * (M + C))
  have := hR T
  have b' : (timeWithin s R T : ℝ) ≤ M := by exact_mod_cast b T
  linarith

/-! ## An infinite start from which the ant runs away -/

/-- The ant at the origin facing north, with phase 3 on the diagonal going up and to the left, and
phase 0 everywhere else. -/
def diagonal : State := ⟨(0, 0), .N, fun x => if x.1 = x.2 ∧ x.1 ≤ 0 then 3 else 0⟩

theorem step_of {s : State} {k : Fin 5} (h : s.phase s.site = k) : step s =
    ⟨ahead s.site (turn k s.heading), turn k s.heading, Function.update s.phase s.site (k + 1)⟩ := by
  subst h; rfl

theorem diagonal_run (j : ℕ) : (run diagonal (2 * j)).site = (-(j : ℤ), -(j : ℤ)) ∧
    (run diagonal (2 * j)).heading = .N ∧
    ∀ x : Site, x.1 ≤ -(j : ℤ) → x.2 ≤ -(j : ℤ) →
      (run diagonal (2 * j)).phase x = if x.1 = x.2 ∧ x.1 ≤ 0 then 3 else 0 := by
  induction j with
  | zero => exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨p, d, f⟩ := ih
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    change (step (step (run diagonal (2 * j)))).site = _ ∧ (step (step _)).heading = _ ∧
      ∀ x : Site, _ → _ → (step (step (run diagonal (2 * j)))).phase x = _
    generalize run diagonal (2 * j) = s at *
    have r1 : s.phase s.site = 3 := by rw [p, f _ (by simp) (by simp)]; simp
    have s1 : step s = ⟨(-(j : ℤ) - 1, -(j : ℤ)), .W, Function.update s.phase s.site 4⟩ := by
      rw [step_of r1, d]
      congr 1
      rw [p]; rfl
    have r2 : (step s).phase (step s).site = 0 := by
      rw [s1]
      change Function.update s.phase s.site 4 (-(j : ℤ) - 1, -(j : ℤ)) = 0
      rw [Function.update_of_ne (by rw [p]; simp), f _ (by simp) (by simp)]
      simp
    have s2 : step (step s) = ⟨(-(j : ℤ) - 1, -(j : ℤ) - 1), .N,
        Function.update (step s).phase (step s).site 1⟩ := by
      rw [step_of r2]
      congr 1 <;> rw [s1] <;> rfl
    refine ⟨?_, by rw [s2], fun x a b => ?_⟩
    · rw [s2]; push_cast; exact Prod.ext (by simp only; ring) (by simp only; ring)
    · push_cast at a b
      rw [s2]
      change Function.update (step s).phase (step s).site 1 x = _
      rw [s1]
      simp only
      rw [Function.update_of_ne (by rintro rfl; simp at b), Function.update_of_ne (by
        rw [p]; rintro rfl; simp at b), f x (by omega) (by omega)]

/-- The infinite diagonal is not a finite start: every site (-j, -j) is at phase 3. -/
theorem diagonal_infinite : ¬ FiniteStart diagonal := by
  intro h
  have sub : Set.range (fun j : ℕ => ((-(j : ℤ), -(j : ℤ)) : Site)) ⊆
      {x | diagonal.phase x ≠ 0} := by
    rintro _ ⟨j, rfl⟩
    simp [diagonal]
  refine Set.infinite_range_of_injective ?_ (h.subset sub)
  intro i j e
  simpa using congrArg Prod.fst e

/-- **Finiteness is needed.** From some start with infinitely many sites off phase 0 the ant runs away
along a diagonal, one site every two moves in each coordinate. -/
theorem infinite_escape : ∃ s : State, ¬ FiniteStart s ∧ ∀ j : ℕ,
    (run s (2 * j)).site = (s.site.1 - j, s.site.2 - j) :=
  ⟨diagonal, diagonal_infinite, fun j => by rw [(diagonal_run j).1]; simp [diagonal]⟩

end RRRLL
