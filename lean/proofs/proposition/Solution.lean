import Target

private noncomputable def phiN (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x

private lemma phiN_eq (x : ℝ) :
    phiN x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  unfold phiN ProbabilityTheory.gaussianPDFReal
  simp [sub_zero, mul_one]

private lemma phiN_pos (x : ℝ) : 0 < phiN x :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero

private lemma phiN_nonneg (x : ℝ) : 0 ≤ phiN x :=
  (phiN_pos x).le

private lemma phiN_even (x : ℝ) : phiN (-x) = phiN x := by
  rw [phiN_eq, phiN_eq]; ring_nf

private lemma phiN_le_one (x : ℝ) : phiN x ≤ 1 := by
  rw [phiN_eq]
  have h1 : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have h3 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
  nlinarith [Real.exp_pos (-(x ^ 2) / 2), inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))]

private lemma hasDerivAt_phiN (x : ℝ) : HasDerivAt phiN (-x * phiN x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hd := (hasDerivAt_pow 2 x).neg.div_const 2
    convert hd using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2) / 2) * (-x))) x :=
    (h1.exp).const_mul _
  have hEq : phiN = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    ext t; exact phiN_eq t
  rw [hEq]
  convert h2 using 1
  ring

private lemma continuous_phiN : Continuous phiN :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_phiN x).continuousAt)

private lemma integrable_phiN : MeasureTheory.Integrable phiN :=
  ProbabilityTheory.integrable_gaussianPDFReal 0 1

private lemma integral_phiN : ∫ x, phiN x = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

private lemma tendsto_phiN_atTop :
    Filter.Tendsto phiN Filter.atTop (nhds 0) := by
  have hEq : phiN = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    ext t; exact phiN_eq t
  rw [hEq]
  have h0 : Filter.Tendsto (fun t : ℝ => -(t ^ 2) / 2) Filter.atTop Filter.atBot := by
    have hsq : Filter.Tendsto (fun t : ℝ => t ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hneg : Filter.Tendsto (fun t : ℝ => -(t ^ 2)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hsq
    exact hneg.atBot_div_const (by norm_num : (0 : ℝ) < 2)
  have hexp := Real.tendsto_exp_atBot.comp h0
  simpa [mul_zero] using hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹

private lemma tendsto_inv_pow_mul_phiN (k : ℕ) :
    Filter.Tendsto (fun t : ℝ => t⁻¹ ^ k * phiN t) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ => t⁻¹ ^ k) Filter.atTop (nhds ((0 : ℝ) ^ k)) :=
    (tendsto_inv_atTop_zero).pow k
  simpa [mul_zero] using h1.mul tendsto_phiN_atTop

private lemma integral_Iic_add_Ioi_eq {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) (x : ℝ) :
    (∫ t in Set.Iic x, f t) + (∫ t in Set.Ioi x, f t) = ∫ t, f t := by
  rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    hf.integrableOn hf.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]

private noncomputable def PhiN (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, phiN t

private noncomputable def PhiBarN (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, phiN t

private lemma PhiN_add_PhiBarN (x : ℝ) : PhiN x + PhiBarN x = 1 := by
  unfold PhiN PhiBarN
  rw [integral_Iic_add_Ioi_eq integrable_phiN x, integral_phiN]

private lemma PhiN_nonneg (x : ℝ) : 0 ≤ PhiN x :=
  MeasureTheory.setIntegral_nonneg measurableSet_Iic (fun t _ => phiN_nonneg t)

private lemma PhiBarN_nonneg (x : ℝ) : 0 ≤ PhiBarN x :=
  MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun t _ => phiN_nonneg t)

private lemma PhiN_le_one (x : ℝ) : PhiN x ≤ 1 := by
  linarith [PhiN_add_PhiBarN x, PhiBarN_nonneg x]

private lemma PhiBarN_le_one (x : ℝ) : PhiBarN x ≤ 1 := by
  linarith [PhiN_add_PhiBarN x, PhiN_nonneg x]

private lemma PhiN_sub_eq_intervalIntegral (x y : ℝ) :
    PhiN y - PhiN x = ∫ t in x..y, phiN t := by
  unfold PhiN
  rcases le_total x y with hxy | hyx
  · rw [intervalIntegral.integral_of_le hxy]
    have hsplit : (∫ t in Set.Iic y, phiN t) =
        (∫ t in Set.Iic x, phiN t) + ∫ t in Set.Ioc x y, phiN t := by
      have hunion : Set.Iic x ∪ Set.Ioc x y = Set.Iic y := Set.Iic_union_Ioc_eq_Iic hxy
      rw [← hunion, MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc integrable_phiN.integrableOn integrable_phiN.integrableOn]
    linarith
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hyx]
    have hsplit : (∫ t in Set.Iic x, phiN t) =
        (∫ t in Set.Iic y, phiN t) + ∫ t in Set.Ioc y x, phiN t := by
      have hunion : Set.Iic y ∪ Set.Ioc y x = Set.Iic x := Set.Iic_union_Ioc_eq_Iic hyx
      rw [← hunion, MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc integrable_phiN.integrableOn integrable_phiN.integrableOn]
    linarith

private lemma hasDerivAt_PhiN (x : ℝ) : HasDerivAt PhiN (phiN x) x := by
  have h1 : HasDerivAt (fun y => ∫ t in x..y, phiN t) (phiN x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_phiN.intervalIntegrable x x)
      (continuous_phiN.stronglyMeasurableAtFilter _ _)
      continuous_phiN.continuousAt
  have hEq : PhiN = fun y => PhiN x + ∫ t in x..y, phiN t := by
    ext y; linarith [PhiN_sub_eq_intervalIntegral x y]
  rw [hEq]
  simpa using h1.const_add (PhiN x)

private lemma hasDerivAt_PhiBarN (x : ℝ) : HasDerivAt PhiBarN (-phiN x) x := by
  have hEq : PhiBarN = fun t => 1 - PhiN t := by
    ext t; linarith [PhiN_add_PhiBarN t]
  rw [hEq]
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_PhiN x)
  simpa [Pi.sub_def] using h

private lemma PhiN_neg (x : ℝ) : PhiN (-x) = PhiBarN x := by
  let f : ℝ → ℝ := fun y => PhiN (-y) - PhiBarN y
  have hderiv : ∀ y, HasDerivAt f 0 y := fun y => by
    have h1 : HasDerivAt (fun t => PhiN (-t)) (phiN (-y) * (-1)) y :=
      (hasDerivAt_PhiN (-y)).comp y (hasDerivAt_id y).neg
    have h2 : HasDerivAt PhiBarN (-phiN y) y := hasDerivAt_PhiBarN y
    have hfn : f = (fun t => PhiN (-t)) - PhiBarN := rfl
    rw [hfn]
    convert h1.sub h2 using 1
    rw [phiN_even]; ring
  have hconst : ∀ y, f y = f x := fun y =>
    is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) y x
  have htend1 : Filter.Tendsto (fun n : ℕ => PhiN (-(n : ℝ))) Filter.atTop (nhds 0) := by
    have hEq : (fun n : ℕ => PhiN (-(n : ℝ))) =
        fun n : ℕ => ∫ t, (Set.Iic (-(n : ℝ))).indicator phiN t := by
      ext n; unfold PhiN; rw [MeasureTheory.integral_indicator measurableSet_Iic]
    rw [hEq]
    have h0 : (0 : ℝ) = ∫ _t : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence phiN
      (fun n => continuous_phiN.aestronglyMeasurable.indicator measurableSet_Iic)
      integrable_phiN
      (fun n => Filter.Eventually.of_forall fun t => ?_)
      (Filter.Eventually.of_forall fun t => ?_)
    · by_cases ht : t ∈ Set.Iic (-(n : ℝ))
      · simp [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_pos (phiN_pos t)]
      · simp [Set.indicator_of_notMem ht, phiN_nonneg t]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (-t)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hnt : ¬ (t ≤ -(n : ℝ)) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [Set.indicator_of_notMem (show t ∉ Set.Iic (-(n : ℝ)) from hnt)]
  have htend2 : Filter.Tendsto (fun n : ℕ => PhiBarN (n : ℝ)) Filter.atTop (nhds 0) := by
    have hEq : (fun n : ℕ => PhiBarN (n : ℝ)) =
        fun n : ℕ => ∫ t, (Set.Ioi (n : ℝ)).indicator phiN t := by
      ext n; unfold PhiBarN; rw [MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [hEq]
    have h0 : (0 : ℝ) = ∫ _t : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence phiN
      (fun n => continuous_phiN.aestronglyMeasurable.indicator measurableSet_Ioi)
      integrable_phiN
      (fun n => Filter.Eventually.of_forall fun t => ?_)
      (Filter.Eventually.of_forall fun t => ?_)
    · by_cases ht : t ∈ Set.Ioi (n : ℝ)
      · simp [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_pos (phiN_pos t)]
      · simp [Set.indicator_of_notMem ht, phiN_nonneg t]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt t
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hnt : ¬ ((n : ℝ) < t) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [Set.indicator_of_notMem (show t ∉ Set.Ioi (n : ℝ) from hnt)]
  have htendf : Filter.Tendsto (fun n : ℕ => f (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [f] using htend1.sub htend2
  have htendc : Filter.Tendsto (fun n : ℕ => f (n : ℝ)) Filter.atTop (nhds (f x)) := by
    simp [hconst]
  have hfx0 : f x = 0 := tendsto_nhds_unique htendc htendf
  dsimp [f] at hfx0
  linarith

private noncomputable def muN (b : ℝ) : ℝ :=
  phiN b - b * PhiBarN b

private lemma integrable_mul_phiN :
    MeasureTheory.Integrable (fun x : ℝ => x * phiN x) := by
  have hEq : (fun x : ℝ => x * phiN x) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-(2⁻¹ * x ^ 2))) := by
    ext x; rw [phiN_eq]; ring_nf
  rw [hEq]
  have h1 := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 1)
  have h1' : MeasureTheory.Integrable (fun x : ℝ => x * Real.exp (-(2⁻¹ * x ^ 2))) := by
    simpa [one_div] using h1
  exact h1'.const_mul _

private lemma integral_Ioi_mul_phiN (b : ℝ) :
    ∫ x in Set.Ioi b, x * phiN x = phiN b := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun x => -phiN x) (f' := fun x => x * phiN x) (a := b) (m := 0)
    (fun x _ => by
      have hd := (hasDerivAt_phiN x).neg
      convert hd using 1; ring)
    integrable_mul_phiN.integrableOn
    (by simpa using tendsto_phiN_atTop.neg)
  linarith

private lemma silvaGaussianHingeMean_eq_muN (b : ℝ) :
    silvaGaussianHingeMean b = muN b := by
  unfold silvaGaussianHingeMean muN
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  change (∫ x, phiN x * silvaHinge b x) = phiN b - b * PhiBarN b
  have hint : MeasureTheory.Integrable (fun x => phiN x * silvaHinge b x) := by
    have hdom : MeasureTheory.Integrable (fun x => |x * phiN x| + |b| * phiN x) :=
      integrable_mul_phiN.abs.add (integrable_phiN.const_mul |b|)
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => phiN x * silvaHinge b x) :=
      (continuous_phiN.mul ((continuous_id.sub continuous_const).max continuous_const)).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phiN_pos x)]
    unfold silvaHinge
    have hle : |max (x - b) 0| ≤ |x| + |b| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self x, neg_le_abs b]) (by positivity)
    calc phiN x * |max (x - b) 0|
        ≤ phiN x * (|x| + |b|) := mul_le_mul_of_nonneg_left hle (phiN_nonneg x)
      _ = |x * phiN x| + |b| * phiN x := by
          rw [abs_mul, abs_of_pos (phiN_pos x)]; ring
  rw [← integral_Iic_add_Ioi_eq hint b]
  have hzero : ∫ x in Set.Iic b, phiN x * silvaHinge b x = 0 := by
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    unfold silvaHinge
    rw [max_eq_right (by linarith [Set.mem_Iic.mp hx]), mul_zero]
  have hpos : ∫ x in Set.Ioi b, phiN x * silvaHinge b x = phiN b - b * PhiBarN b := by
    have hcongr : ∫ x in Set.Ioi b, phiN x * silvaHinge b x =
        ∫ x in Set.Ioi b, (x * phiN x - b * phiN x) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      unfold silvaHinge
      rw [max_eq_left (by linarith [Set.mem_Ioi.mp hx])]
      ring
    rw [hcongr, MeasureTheory.integral_sub integrable_mul_phiN.integrableOn
      (integrable_phiN.const_mul b).integrableOn]
    rw [integral_Ioi_mul_phiN b, MeasureTheory.integral_const_mul]
    rfl
  linarith

private lemma muN_neg (b : ℝ) : muN (-b) - muN b = b := by
  unfold muN
  have h1 : PhiBarN (-b) = 1 - PhiBarN b := by
    have := PhiN_neg (-b)
    simp only [neg_neg] at this
    linarith [PhiN_add_PhiBarN b]
  rw [phiN_even, h1]
  ring

private noncomputable def millsN (u : ℝ) : ℝ :=
  PhiBarN u / phiN u

private lemma millsN_nonneg (u : ℝ) : 0 ≤ millsN u :=
  div_nonneg (PhiBarN_nonneg u) (phiN_nonneg u)

private lemma millsN_le_inv {u : ℝ} (hu : 0 < u) : millsN u ≤ 1 / u := by
  unfold millsN PhiBarN
  rw [div_le_div_iff₀ (phiN_pos u) hu]
  have hle : (∫ t in Set.Ioi u, phiN t) ≤ ∫ t in Set.Ioi u, u⁻¹ * (t * phiN t) := by
    apply MeasureTheory.setIntegral_mono_on integrable_phiN.integrableOn
      (integrable_mul_phiN.integrableOn.const_mul u⁻¹)
      measurableSet_Ioi
    intro t ht
    have htu : 1 ≤ u⁻¹ * t := by
      rw [← div_eq_inv_mul]
      exact (one_le_div hu).mpr (Set.mem_Ioi.mp ht).le
    nlinarith [phiN_nonneg t]
  rw [MeasureTheory.integral_const_mul, integral_Ioi_mul_phiN u] at hle
  have : u * (u⁻¹ * phiN u) = phiN u := by field_simp [hu.ne']
  nlinarith

private lemma millsN_ge_two_term {u : ℝ} (hu : 0 < u) :
    1 / u - 1 / u ^ 3 ≤ millsN u := by
  unfold millsN PhiBarN
  rw [le_div_iff₀ (phiN_pos u)]
  let G : ℝ → ℝ := fun t => -(t⁻¹ - t⁻¹ ^ 3) * phiN t
  let G' : ℝ → ℝ := fun t => (1 - 3 * t⁻¹ ^ 4) * phiN t
  have hderiv : ∀ t ∈ Set.Ici u, HasDerivAt G (G' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hu ht).ne'
    have h1 : HasDerivAt (fun s : ℝ => -(s⁻¹ - s⁻¹ ^ 3)) (t⁻¹ ^ 2 - 3 * t⁻¹ ^ 4) t := by
      have hi := hasDerivAt_inv ht0
      have hi3 := hi.pow 3
      convert (hi.sub hi3).neg using 1
      simp only [inv_pow]
      field_simp [ht0]; ring
    convert h1.mul (hasDerivAt_phiN t) using 1
    dsimp [G']
    simp only [inv_pow]
    field_simp [ht0]; ring
  have hintG' : MeasureTheory.IntegrableOn G' (Set.Ioi u) := by
    have hdom : MeasureTheory.IntegrableOn (fun t => (1 + 3 * u⁻¹ ^ 4) * phiN t) (Set.Ioi u) :=
      (integrable_phiN.const_mul _).integrableOn
    refine hdom.mono' (by
      dsimp [G']
      exact (((continuousOn_const.sub ((continuousOn_inv₀.mono (fun t ht => (lt_trans hu ht).ne')).pow 4 |>.const_mul 3)).mul
        continuous_phiN.continuousOn).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phiN_pos t)]
    have ht_pos : 0 < t := lt_trans hu (Set.mem_Ioi.mp ht)
    have htu : t⁻¹ ≤ u⁻¹ := inv_anti₀ hu (Set.mem_Ioi.mp ht).le
    have hpow : t⁻¹ ^ 4 ≤ u⁻¹ ^ 4 := pow_le_pow_left₀ (by positivity) htu 4
    have habs : |1 - 3 * t⁻¹ ^ 4| ≤ 1 + 3 * u⁻¹ ^ 4 := by
      rw [abs_le]; constructor <;> linarith [show 0 ≤ t⁻¹ ^ 4 by positivity]
    exact mul_le_mul_of_nonneg_right habs (phiN_nonneg t)
  have htend : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have hEq : G = fun t => -(t⁻¹ ^ 1 * phiN t - t⁻¹ ^ 3 * phiN t) := by
      ext t; dsimp [G]; ring
    rw [hEq]
    simpa using ((tendsto_inv_pow_mul_phiN 1).sub (tendsto_inv_pow_mul_phiN 3)).neg
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintG' htend
  have hmono : ∫ t in Set.Ioi u, G' t ≤ ∫ t in Set.Ioi u, phiN t := by
    apply MeasureTheory.setIntegral_mono_on hintG' integrable_phiN.integrableOn measurableSet_Ioi
    intro t _
    dsimp [G']
    nlinarith [phiN_nonneg t, show (0 : ℝ) ≤ t⁻¹ ^ 4 by positivity]
  have hGu : 0 - G u = (1 / u - 1 / u ^ 3) * phiN u := by
    dsimp [G]; simp only [inv_pow]; field_simp [hu.ne']; ring
  linarith

private lemma millsN_le_three_term {u : ℝ} (hu : 0 < u) :
    millsN u ≤ 1 / u - 1 / u ^ 3 + 3 / u ^ 5 := by
  unfold millsN PhiBarN
  rw [div_le_iff₀ (phiN_pos u)]
  let H : ℝ → ℝ := fun t => -(t⁻¹ - t⁻¹ ^ 3 + 3 * t⁻¹ ^ 5) * phiN t
  let H' : ℝ → ℝ := fun t => (1 + 15 * t⁻¹ ^ 6) * phiN t
  have hderiv : ∀ t ∈ Set.Ici u, HasDerivAt H (H' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hu ht).ne'
    have h1 : HasDerivAt (fun s : ℝ => -(s⁻¹ - s⁻¹ ^ 3 + 3 * s⁻¹ ^ 5))
        (t⁻¹ ^ 2 - 3 * t⁻¹ ^ 4 + 15 * t⁻¹ ^ 6) t := by
      have hi := hasDerivAt_inv ht0
      have hi3 := hi.pow 3
      have hi5 := (hi.pow 5).const_mul 3
      convert ((hi.sub hi3).add hi5).neg using 1
      simp only [inv_pow]
      field_simp [ht0]; ring
    convert h1.mul (hasDerivAt_phiN t) using 1
    dsimp [H']
    simp only [inv_pow]
    field_simp [ht0]; ring
  have hintH' : MeasureTheory.IntegrableOn H' (Set.Ioi u) := by
    have hdom : MeasureTheory.IntegrableOn (fun t => (1 + 15 * u⁻¹ ^ 6) * phiN t) (Set.Ioi u) :=
      (integrable_phiN.const_mul _).integrableOn
    refine hdom.mono' (by
      dsimp [H']
      exact (((continuousOn_const.add ((continuousOn_inv₀.mono (fun t ht => (lt_trans hu ht).ne')).pow 6 |>.const_mul 15)).mul
        continuous_phiN.continuousOn).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phiN_pos t)]
    have ht_pos : 0 < t := lt_trans hu (Set.mem_Ioi.mp ht)
    have htu : t⁻¹ ≤ u⁻¹ := inv_anti₀ hu (Set.mem_Ioi.mp ht).le
    have hpow : t⁻¹ ^ 6 ≤ u⁻¹ ^ 6 := pow_le_pow_left₀ (by positivity) htu 6
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (phiN_nonneg t)
  have htend : Filter.Tendsto H Filter.atTop (nhds 0) := by
    have hEq : H = fun t => -(t⁻¹ ^ 1 * phiN t - t⁻¹ ^ 3 * phiN t + 3 * (t⁻¹ ^ 5 * phiN t)) := by
      ext t; dsimp [H]; ring
    rw [hEq]
    simpa using (((tendsto_inv_pow_mul_phiN 1).sub (tendsto_inv_pow_mul_phiN 3)).add
      ((tendsto_inv_pow_mul_phiN 5).const_mul 3)).neg
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintH' htend
  have hmono : ∫ t in Set.Ioi u, phiN t ≤ ∫ t in Set.Ioi u, H' t := by
    apply MeasureTheory.setIntegral_mono_on integrable_phiN.integrableOn hintH' measurableSet_Ioi
    intro t _
    dsimp [H']
    nlinarith [phiN_nonneg t, show (0 : ℝ) ≤ t⁻¹ ^ 6 by positivity]
  have hHu : 0 - H u = (1 / u - 1 / u ^ 3 + 3 / u ^ 5) * phiN u := by
    dsimp [H]; simp only [inv_pow]; field_simp [hu.ne']; ring
  linarith

private lemma millsN_third_bound {u : ℝ} (hu : 0 ≤ u) :
    |(u ^ 3 + 3 * u) * millsN u - (u ^ 2 + 2)| ≤ 27 ∧
    |u * ((u ^ 3 + 3 * u) * millsN u - (u ^ 2 + 2))| ≤ 27 := by
  by_cases h1 : 1 ≤ u
  · have hu_pos : 0 < u := by linarith
    have hlo := millsN_ge_two_term hu_pos
    have hhi := millsN_le_three_term hu_pos
    have hcoeff : 0 ≤ u ^ 3 + 3 * u := by positivity
    have hL : (u ^ 3 + 3 * u) * (1 / u - 1 / u ^ 3) - (u ^ 2 + 2) = -(3 / u ^ 2) := by
      field_simp [hu_pos.ne']; ring
    have hU : (u ^ 3 + 3 * u) * (1 / u - 1 / u ^ 3 + 3 / u ^ 5) - (u ^ 2 + 2) = 9 / u ^ 4 := by
      field_simp [hu_pos.ne']; ring
    have hA : -(3 / u ^ 2) ≤ (u ^ 3 + 3 * u) * millsN u - (u ^ 2 + 2) := by
      nlinarith
    have hB : (u ^ 3 + 3 * u) * millsN u - (u ^ 2 + 2) ≤ 9 / u ^ 4 := by
      nlinarith
    have hu2 : (1 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu4 : (1 : ℝ) ≤ u ^ 4 := by nlinarith
    have h9 : 9 / u ^ 4 ≤ 9 / u ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h39 : 3 / u ^ 2 ≤ 9 / u ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have habs : |(u ^ 3 + 3 * u) * millsN u - (u ^ 2 + 2)| ≤ 9 / u ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    refine ⟨?_, ?_⟩
    · exact le_trans habs (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    · rw [abs_mul, abs_of_pos hu_pos]
      calc u * |(u ^ 3 + 3 * u) * millsN u - (u ^ 2 + 2)|
          ≤ u * (9 / u ^ 2) := mul_le_mul_of_nonneg_left habs hu_pos.le
        _ = 9 / u := by field_simp [hu_pos.ne']
        _ ≤ 27 := by rw [div_le_iff₀ hu_pos]; linarith
  · push Not at h1
    have hphi : (1 / 6 : ℝ) ≤ phiN u := by
      rw [phiN_eq]
      have hsq : Real.sqrt (2 * Real.pi) ≤ 3 := by
        rw [Real.sqrt_le_iff]; constructor; · norm_num
        linarith [Real.pi_lt_four]
      have hinv : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsq
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(u ^ 2) / 2) := by
        have hle : -(1 / 2 : ℝ) ≤ -(u ^ 2) / 2 := by nlinarith
        have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have := Real.exp_one_lt_d9
          have hsq2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
          _ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) he2
          _ = Real.exp (-(1 / 2 : ℝ)) := (Real.exp_neg _).symm
          _ ≤ Real.exp (-(u ^ 2) / 2) := Real.exp_le_exp.mpr hle
      nlinarith
    have hm : millsN u ≤ 6 := by
      unfold millsN
      rw [div_le_iff₀ (phiN_pos u)]
      linarith [PhiBarN_le_one u]
    have habs : |(u ^ 3 + 3 * u) * millsN u - (u ^ 2 + 2)| ≤ 27 := by
      have hm0 := millsN_nonneg u
      have hu2_le : u ^ 2 ≤ 1 := by nlinarith
      have hu3 : u ^ 3 + 3 * u ≤ 4 := by nlinarith
      have hu2 : u ^ 2 + 2 ≤ 3 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    refine ⟨habs, ?_⟩
    rw [abs_mul, abs_of_nonneg hu]
    nlinarith [abs_nonneg ((u ^ 3 + 3 * u) * millsN u - (u ^ 2 + 2))]

private lemma muN_bounds {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ muN b ∧ muN b ≤ phiN b := by
  unfold muN
  refine ⟨?_, by nlinarith [PhiBarN_nonneg b]⟩
  rcases eq_or_lt_of_le hb with rfl | hpos
  · simp [phiN_nonneg]
  · have h := millsN_le_inv hpos
    unfold millsN at h
    rw [div_le_div_iff₀ (phiN_pos b) hpos] at h
    linarith

private lemma muN_le_phiN_div_sq {b : ℝ} (hb : 0 < b) :
    muN b ≤ phiN b / b ^ 2 := by
  unfold muN
  have h := millsN_ge_two_term hb
  unfold millsN at h
  rw [le_div_iff₀ (phiN_pos b)] at h
  have hmul : b * ((1 / b - 1 / b ^ 3) * phiN b) = phiN b - phiN b / b ^ 2 := by
    field_simp [hb.ne']
  nlinarith

private noncomputable def steinF (b x : ℝ) : ℝ :=
  if x ≤ b then -muN b * (PhiN x / phiN x)
  else -1 + (b + muN b) * (PhiBarN x / phiN x)

private noncomputable def steinF1 (b x : ℝ) : ℝ :=
  x * steinF b x + silvaHinge b x - muN b

private noncomputable def steinG (b x : ℝ) : ℝ :=
  x * steinF1 b x + steinF b x

private lemma hasDerivAt_PhiN_div_phiN (x : ℝ) :
    HasDerivAt (fun t => PhiN t / phiN t) (1 + x * (PhiN x / phiN x)) x := by
  have h := (hasDerivAt_PhiN x).div (hasDerivAt_phiN x) (phiN_pos x).ne'
  convert h using 1
  field_simp [(phiN_pos x).ne']
  ring

private lemma hasDerivAt_PhiBarN_div_phiN (x : ℝ) :
    HasDerivAt (fun t => PhiBarN t / phiN t) (-1 + x * (PhiBarN x / phiN x)) x := by
  have h := (hasDerivAt_PhiBarN x).div (hasDerivAt_phiN x) (phiN_pos x).ne'
  convert h using 1
  field_simp [(phiN_pos x).ne']
  ring

private lemma steinF_branch_eq (b : ℝ) :
    -muN b * (PhiN b / phiN b) = -1 + (b + muN b) * (PhiBarN b / phiN b) := by
  have hsum := PhiN_add_PhiBarN b
  have hphi := (phiN_pos b).ne'
  unfold muN
  rw [show PhiN b = 1 - PhiBarN b by linarith]
  field_simp [hphi]
  ring

private lemma hasDerivAt_steinF (b x : ℝ) :
    HasDerivAt (steinF b) (steinF1 b x) x := by
  let L : ℝ → ℝ := fun t => -muN b * (PhiN t / phiN t)
  let R : ℝ → ℝ := fun t => -1 + (b + muN b) * (PhiBarN t / phiN t)
  have hL : ∀ t, HasDerivAt L (t * L t - muN b) t := fun t => by
    have h := (hasDerivAt_PhiN_div_phiN t).const_mul (-muN b)
    convert h using 1
    dsimp [L]; try ring
  have hR : ∀ t, HasDerivAt R (t * R t + (t - b) - muN b) t := fun t => by
    have h := (hasDerivAt_const t (-1 : ℝ)).add ((hasDerivAt_PhiBarN_div_phiN t).const_mul (b + muN b))
    convert h using 1
    dsimp [R]; try ring
  rcases lt_trichotomy x b with hlt | rfl | hgt
  · have hEq : steinF b =ᶠ[nhds x] L := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      unfold steinF; dsimp [L]; simp only [(Set.mem_Iio.mp ht).le, ↓reduceIte]
    have hd := (hL x).congr_of_eventuallyEq hEq
    convert hd using 1
    unfold steinF1 steinF silvaHinge
    simp only [hlt.le, ↓reduceIte]
    rw [max_eq_right (by linarith)]
    dsimp [L]; ring
  · have hL_val : L x = steinF x x := by unfold steinF; simp only [le_rfl, ↓reduceIte]; rfl
    have hR_val : R x = steinF x x := by
      unfold steinF; simp only [le_rfl, ↓reduceIte]; exact (steinF_branch_eq x).symm
    have hEqL : steinF x =ᶠ[nhdsWithin x (Set.Iic x)] L := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      unfold steinF; dsimp [L]; simp only [Set.mem_Iic.mp ht, ↓reduceIte]
    have hEqR : steinF x =ᶠ[nhdsWithin x (Set.Ici x)] R := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      unfold steinF; dsimp [R]
      by_cases htx : t ≤ x
      · have : t = x := le_antisymm htx ht
        subst this; simp only [le_rfl, ↓reduceIte]; exact steinF_branch_eq t
      · simp only [htx, ↓reduceIte]
    have hdL : HasDerivWithinAt (steinF x) (steinF1 x x) (Set.Iic x) x := by
      have h1 := (hL x).hasDerivWithinAt.congr_of_eventuallyEq hEqL hL_val.symm
      convert h1 using 1
      unfold steinF1 silvaHinge
      rw [hL_val, sub_self, max_self]; try ring
    have hdR : HasDerivWithinAt (steinF x) (steinF1 x x) (Set.Ici x) x := by
      have h1 := (hR x).hasDerivWithinAt.congr_of_eventuallyEq hEqR hR_val.symm
      convert h1 using 1
      unfold steinF1 silvaHinge
      rw [hR_val, sub_self, max_self]
    have hunion : HasDerivWithinAt (steinF x) (steinF1 x x) (Set.Iic x ∪ Set.Ici x) x :=
      hdL.union hdR
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · have hEq : steinF b =ᶠ[nhds x] R := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      unfold steinF; dsimp [R]; simp only [not_le.mpr (Set.mem_Ioi.mp ht), ↓reduceIte]
    have hd := (hR x).congr_of_eventuallyEq hEq
    convert hd using 1
    unfold steinF1 steinF silvaHinge
    simp only [not_le.mpr hgt, ↓reduceIte]
    rw [max_eq_left (by linarith)]

private lemma continuous_steinF (b : ℝ) : Continuous (steinF b) :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_steinF b x).continuousAt)

private lemma continuous_steinF1 (b : ℝ) : Continuous (steinF1 b) := by
  unfold steinF1 silvaHinge
  exact (continuous_id.mul (continuous_steinF b)).add
    ((continuous_id.sub continuous_const).max continuous_const) |>.sub continuous_const

private lemma continuous_steinG (b : ℝ) : Continuous (steinG b) := by
  unfold steinG
  exact (continuous_id.mul (continuous_steinF1 b)).add (continuous_steinF b)

private lemma hasDerivAt_steinF1 {b x : ℝ} (hxb : x ≠ b) :
    HasDerivAt (steinF1 b) (steinG b x + if x ≤ b then 0 else 1) x := by
  have h1 : HasDerivAt (fun t => t * steinF b t) (1 * steinF b x + x * steinF1 b x) x :=
    (hasDerivAt_id x).mul (hasDerivAt_steinF b x)
  rcases lt_or_gt_of_ne hxb with hlt | hgt
  · have hhinge : HasDerivAt (silvaHinge b) 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with t ht
      unfold silvaHinge; rw [max_eq_right (by linarith [Set.mem_Iio.mp ht])]
    have hd := (h1.add hhinge).sub (hasDerivAt_const x (muN b))
    have hfn : steinF1 b = ((fun t => t * steinF b t) + silvaHinge b) - (fun _ => muN b) := by
      ext t; rfl
    rw [hfn]
    convert hd using 1
    unfold steinG; simp only [hlt.le, ↓reduceIte]; ring
  · have hhinge : HasDerivAt (silvaHinge b) 1 x := by
      have hsub : HasDerivAt (fun t => t - b) 1 x := by
        simpa using (hasDerivAt_id x).sub_const b
      refine hsub.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      unfold silvaHinge; rw [max_eq_left (by linarith [Set.mem_Ioi.mp ht])]
    have hd := (h1.add hhinge).sub (hasDerivAt_const x (muN b))
    have hfn : steinF1 b = ((fun t => t * steinF b t) + silvaHinge b) - (fun _ => muN b) := by
      ext t; rfl
    rw [hfn]
    convert hd using 1
    unfold steinG; simp only [not_le.mpr hgt, ↓reduceIte]; ring

private lemma hasDerivAt_steinG {b x : ℝ} (hxb : x ≠ b) :
    HasDerivAt (steinG b)
      (2 * steinF1 b x + x * steinG b x + if x ≤ b then 0 else x) x := by
  have h1 := ((hasDerivAt_id x).mul (hasDerivAt_steinF1 hxb)).add (hasDerivAt_steinF b x)
  have hfn : id * steinF1 b + steinF b = steinG b := by ext t; rfl
  rw [hfn] at h1
  convert h1 using 1
  by_cases h : x ≤ b
  · simp only [h, ↓reduceIte, id_eq]; ring
  · simp only [h, ↓reduceIte, id_eq]; ring

private lemma steinG_deriv_bound {b x : ℝ} (hb : 0 ≤ b) (hxb : x ≠ b) :
    |2 * steinF1 b x + x * steinG b x + if x ≤ b then 0 else x| ≤ 54 + 2 * x ^ 2 := by
  have hmu := muN_bounds hb
  have hphi_le : phiN b ≤ 1 := phiN_le_one b
  rcases lt_or_gt_of_ne hxb with hlt | hgt
  · simp only [hlt.le, ↓reduceIte, add_zero]
    have hval : 2 * steinF1 b x + x * steinG b x =
        -muN b * ((x ^ 3 + 3 * x) * (PhiN x / phiN x) + (x ^ 2 + 2)) := by
      unfold steinG steinF1 steinF silvaHinge
      simp only [hlt.le, ↓reduceIte]
      rw [max_eq_right (by linarith)]
      ring
    rw [hval, abs_mul, abs_neg, abs_of_nonneg hmu.1]
    by_cases hx0 : x ≤ 0
    · set u := -x with hu_def
      have hu : 0 ≤ u := by linarith
      have hPhi : PhiN x / phiN x = millsN u := by
        unfold millsN
        rw [show x = -u by linarith, PhiN_neg, phiN_even]
      rw [hPhi]
      have hrew : (x ^ 3 + 3 * x) * millsN u + (x ^ 2 + 2) =
          -((u ^ 3 + 3 * u) * millsN u - (u ^ 2 + 2)) := by
        rw [hu_def]; ring
      rw [hrew, abs_neg]
      have hbd := (millsN_third_bound hu).1
      nlinarith
    · push Not at hx0
      have hPhi : PhiN x / phiN x = (1 - PhiBarN x) / phiN x := by
        rw [show PhiN x = 1 - PhiBarN x by linarith [PhiN_add_PhiBarN x]]
      have hrew : (x ^ 3 + 3 * x) * (PhiN x / phiN x) + (x ^ 2 + 2) =
          (x ^ 3 + 3 * x) / phiN x - ((x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)) := by
        rw [hPhi]; unfold millsN; field_simp [(phiN_pos x).ne']; ring
      rw [hrew]
      have htri : |(x ^ 3 + 3 * x) / phiN x - ((x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2))| ≤
          (x ^ 3 + 3 * x) / phiN x + |(x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)| := by
        have hpos : 0 ≤ (x ^ 3 + 3 * x) / phiN x := div_nonneg (by positivity) (phiN_nonneg x)
        calc |(x ^ 3 + 3 * x) / phiN x - ((x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2))|
            ≤ |(x ^ 3 + 3 * x) / phiN x| + |(x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)| := abs_sub _ _
          _ = (x ^ 3 + 3 * x) / phiN x + _ := by rw [abs_of_nonneg hpos]
      have hbd := (millsN_third_bound hx0.le).1
      have hphi_ratio : phiN b / phiN x ≤ 1 := by
        rw [div_le_one (phiN_pos x), phiN_eq, phiN_eq]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hterm1 : muN b * ((x ^ 3 + 3 * x) / phiN x) ≤ 4 + x ^ 2 := by
        have hx3_nonneg : 0 ≤ x ^ 3 + 3 * x := by positivity
        by_cases hb1 : b ≤ 1
        · have hmu1 : muN b ≤ phiN b := hmu.2
          have hx_le1 : x ≤ 1 := by linarith
          have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
          have hx3 : x ^ 3 + 3 * x ≤ 4 := by nlinarith
          have h1 : muN b * ((x ^ 3 + 3 * x) / phiN x) ≤ (phiN b / phiN x) * (x ^ 3 + 3 * x) := by
            have : (phiN b / phiN x) * (x ^ 3 + 3 * x) = phiN b * ((x ^ 3 + 3 * x) / phiN x) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hmu1 (div_nonneg hx3_nonneg (phiN_nonneg x))
          nlinarith
        · push Not at hb1
          have hmu2 := muN_le_phiN_div_sq (by linarith : 0 < b)
          have h1 : muN b * ((x ^ 3 + 3 * x) / phiN x) ≤ (phiN b / phiN x) * ((x ^ 3 + 3 * x) / b ^ 2) := by
            have hEq : (phiN b / phiN x) * ((x ^ 3 + 3 * x) / b ^ 2) =
                (phiN b / b ^ 2) * ((x ^ 3 + 3 * x) / phiN x) := by ring
            rw [hEq]
            exact mul_le_mul_of_nonneg_right hmu2 (div_nonneg hx3_nonneg (phiN_nonneg x))
          have hxb2 : (x ^ 3 + 3 * x) / b ^ 2 ≤ x + 3 := by
            rw [div_le_iff₀ (by positivity)]
            have hx2b : x ^ 2 ≤ b ^ 2 := by nlinarith
            have hxb3 : x ≤ b ^ 2 := by nlinarith
            nlinarith
          have hx_sq : x + 3 ≤ 4 + x ^ 2 := by nlinarith
          nlinarith [div_nonneg hx3_nonneg (show (0 : ℝ) ≤ b ^ 2 by positivity)]
      calc muN b * |(x ^ 3 + 3 * x) / phiN x - ((x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2))|
          ≤ muN b * ((x ^ 3 + 3 * x) / phiN x + |(x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)|) :=
            mul_le_mul_of_nonneg_left htri hmu.1
        _ = muN b * ((x ^ 3 + 3 * x) / phiN x) + muN b * |(x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)| := by ring
        _ ≤ (4 + x ^ 2) + 1 * 27 := by nlinarith
        _ ≤ 54 + 2 * x ^ 2 := by nlinarith
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hx_pos : 0 < x := lt_of_le_of_lt hb hgt
    have hval : 2 * steinF1 b x + x * steinG b x + x =
        (b + muN b) * ((x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)) := by
      unfold steinG steinF1 steinF silvaHinge millsN
      simp only [not_le.mpr hgt, ↓reduceIte]
      rw [max_eq_left (by linarith)]
      ring
    rw [hval, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b + muN b)]
    have hbd := millsN_third_bound hx_pos.le
    have hpart1 : b * |(x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)| ≤ 27 := by
      have : b * |(x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)| ≤
          x * |(x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)| :=
        mul_le_mul_of_nonneg_right hgt.le (abs_nonneg _)
      have h2 : x * |(x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)| =
          |x * ((x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2))| := by
        rw [abs_mul, abs_of_pos hx_pos]
      linarith [hbd.2]
    have hpart2 : muN b * |(x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2)| ≤ 27 := by
      nlinarith [hbd.1, abs_nonneg ((x ^ 3 + 3 * x) * millsN x - (x ^ 2 + 2))]
    nlinarith

private lemma le_of_hasDerivAt_nonneg_open {F : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hcont : ContinuousOn F (Set.Icc a c))
    (hderiv : ∀ t ∈ Set.Ioo a c, ∃ d, 0 ≤ d ∧ HasDerivAt F d t) :
    F a ≤ F c := by
  have hmono : MonotoneOn F (Set.Icc a c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a c) hcont
    · intro t ht
      rw [interior_Icc] at ht
      rcases hderiv t ht with ⟨d, _, hd⟩
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rcases hderiv t ht with ⟨d, hd0, hd⟩
      rw [hd.deriv]
      exact hd0
  exact hmono (Set.left_mem_Icc.mpr hac) (Set.right_mem_Icc.mpr hac) hac

private lemma le_of_hasDerivAt_nonneg_except_one {F : ℝ → ℝ} {a c p : ℝ} (hac : a ≤ c)
    (hcont : ContinuousOn F (Set.Icc a c))
    (hderiv : ∀ t ∈ Set.Ioo a c, t ≠ p → ∃ d, 0 ≤ d ∧ HasDerivAt F d t) :
    F a ≤ F c := by
  by_cases hp : p ∈ Set.Ioo a c
  · have h1 : F a ≤ F p := le_of_hasDerivAt_nonneg_open hp.1.le
      (hcont.mono (Set.Icc_subset_Icc_right hp.2.le))
      (fun t ht => hderiv t ⟨ht.1, lt_trans ht.2 hp.2⟩ ht.2.ne)
    have h2 : F p ≤ F c := le_of_hasDerivAt_nonneg_open hp.2.le
      (hcont.mono (Set.Icc_subset_Icc_left hp.1.le))
      (fun t ht => hderiv t ⟨lt_trans hp.1 ht.1, ht.2⟩ ht.1.ne')
    exact le_trans h1 h2
  · exact le_of_hasDerivAt_nonneg_open hac hcont
      (fun t ht => hderiv t ht (fun htp => hp (htp ▸ ht)))

private lemma le_of_hasDerivAt_nonneg_except_two {F : ℝ → ℝ} {a c p q : ℝ} (hac : a ≤ c)
    (hcont : ContinuousOn F (Set.Icc a c))
    (hderiv : ∀ t ∈ Set.Ioo a c, t ≠ p → t ≠ q → ∃ d, 0 ≤ d ∧ HasDerivAt F d t) :
    F a ≤ F c := by
  by_cases hp : p ∈ Set.Ioo a c
  · have h1 : F a ≤ F p := le_of_hasDerivAt_nonneg_except_one (p := q) hp.1.le
      (hcont.mono (Set.Icc_subset_Icc_right hp.2.le))
      (fun t ht htq => hderiv t ⟨ht.1, lt_trans ht.2 hp.2⟩ ht.2.ne htq)
    have h2 : F p ≤ F c := le_of_hasDerivAt_nonneg_except_one (p := q) hp.2.le
      (hcont.mono (Set.Icc_subset_Icc_left hp.1.le))
      (fun t ht htq => hderiv t ⟨lt_trans hp.1 ht.1, ht.2⟩ ht.1.ne' htq)
    exact le_trans h1 h2
  · exact le_of_hasDerivAt_nonneg_except_one (p := q) hac hcont
      (fun t ht htq => hderiv t ht (fun htp => hp (htp ▸ ht)) htq)

private lemma steinG_lipschitz {b w h t : ℝ} (hb : 0 ≤ b) (ht0 : 0 ≤ t) (hth : t ≤ h) :
    |steinG b (w + t) - steinG b (w - t)| ≤ 2 * t * (54 + 4 * w ^ 2 + 4 * h ^ 2) := by
  set M := 54 + 4 * w ^ 2 + 4 * h ^ 2
  have hle : w - t ≤ w + t := by linarith
  have hbound : ∀ u ∈ Set.Ioo (w - t) (w + t), u ≠ b →
      ∃ d, |d| ≤ M ∧ HasDerivAt (steinG b) d u := by
    intro u hu hub
    refine ⟨_, ?_, hasDerivAt_steinG hub⟩
    have hu_abs : |u| ≤ |w| + h := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, le_abs_self w, neg_le_abs w]
    have hu_sq : u ^ 2 ≤ 2 * w ^ 2 + 2 * h ^ 2 := by
      have h1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      have h2 : (|w| + h) ^ 2 ≤ 2 * |w| ^ 2 + 2 * h ^ 2 := by nlinarith [sq_nonneg (|w| - h)]
      have h3 : |u| ^ 2 ≤ (|w| + h) ^ 2 := by nlinarith [abs_nonneg u]
      rw [h1, sq_abs] at *
      linarith
    exact le_trans (steinG_deriv_bound hb hub) (by dsimp [M]; linarith)
  have hupper : steinG b (w + t) - steinG b (w - t) ≤ M * ((w + t) - (w - t)) := by
    have hF := le_of_hasDerivAt_nonneg_except_one (F := fun u => M * u - steinG b u) (p := b) hle
      ((continuous_const.mul continuous_id).sub (continuous_steinG b)).continuousOn
      (fun u hu hub => by
        rcases hbound u hu hub with ⟨d, hd, hdu⟩
        refine ⟨M - d, by linarith [(abs_le.mp hd).2], ?_⟩
        have hhd := ((hasDerivAt_id u).const_mul M).sub hdu
        have hfn : ((fun y => M * id y) - steinG b) = (fun u => M * u - steinG b u) := by ext y; rfl
        rw [hfn] at hhd
        convert hhd using 1
        ring)
    linarith
  have hlower : -(M * ((w + t) - (w - t))) ≤ steinG b (w + t) - steinG b (w - t) := by
    have hF := le_of_hasDerivAt_nonneg_except_one (F := fun u => M * u + steinG b u) (p := b) hle
      ((continuous_const.mul continuous_id).add (continuous_steinG b)).continuousOn
      (fun u hu hub => by
        rcases hbound u hu hub with ⟨d, hd, hdu⟩
        refine ⟨M + d, by linarith [(abs_le.mp hd).1], ?_⟩
        have hhd := ((hasDerivAt_id u).const_mul M).add hdu
        have hfn : ((fun y => M * id y) + steinG b) = (fun u => M * u + steinG b u) := by ext y; rfl
        rw [hfn] at hhd
        convert hhd using 1
        ring)
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma trapezoid_bound {b w h : ℝ} (hb : 0 ≤ b) (hh : 0 < h) :
    |(steinF1 b (w + h) + steinF1 b (w - h)) / 2 -
      (steinF b (w + h) - steinF b (w - h)) / (2 * h)| ≤
    h ^ 2 / 3 * (54 + 4 * w ^ 2 + 4 * h ^ 2) + if |w - b| ≤ h then h else 0 := by
  let K : ℝ → ℝ := fun t => t * steinF1 b (w + t) - steinF b (w + t) + steinF b w
  let D : ℝ → ℝ := fun t => K t - K (-t)
  set M := 54 + 4 * w ^ 2 + 4 * h ^ 2
  set I : ℝ := if |w - b| ≤ h then 1 else 0
  let B : ℝ → ℝ := fun t => (2 / 3 : ℝ) * M * t ^ 3 + (1 / 2 : ℝ) * I * t ^ 2
  have hcontD : Continuous D := by
    have hK : Continuous K :=
      ((continuous_id.mul ((continuous_steinF1 b).comp (continuous_const.add continuous_id))).sub
        ((continuous_steinF b).comp (continuous_const.add continuous_id))).add continuous_const
    exact hK.sub (hK.comp continuous_neg)
  have hcontB : Continuous B := by
    dsimp [B]; fun_prop
  have hderivB : ∀ t, HasDerivAt B (2 * M * t ^ 2 + I * t) t := fun t => by
    have h1 := ((hasDerivAt_pow 3 t).const_mul ((2 / 3 : ℝ) * M)).add
      ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * I))
    convert h1 using 1; ring
  have hderivK : ∀ t, w + t ≠ b →
      HasDerivAt K (t * (steinG b (w + t) + if w + t ≤ b then 0 else 1)) t := by
    intro t hwt
    have hadd : HasDerivAt (fun s => w + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add w
    have hF1 : HasDerivAt (fun s => steinF1 b (w + s))
        ((steinG b (w + t) + if w + t ≤ b then 0 else 1) * 1) t :=
      (hasDerivAt_steinF1 hwt).comp t hadd
    have hF : HasDerivAt (fun s => steinF b (w + s)) (steinF1 b (w + t) * 1) t :=
      (hasDerivAt_steinF b (w + t)).comp t hadd
    have hprod := (hasDerivAt_id t).mul hF1
    have hfull := (hprod.sub hF).add (hasDerivAt_const t (steinF b w))
    have hfn : K = ((id * fun s => steinF1 b (w + s)) - fun s => steinF b (w + s)) + fun _ => steinF b w := by
      ext s; rfl
    rw [hfn]
    convert hfull using 1
    simp only [id_eq]; ring
  have hderivD : ∀ t ∈ Set.Ioo 0 h, t ≠ b - w → t ≠ w - b →
      ∃ d, |d| ≤ 2 * M * t ^ 2 + I * t ∧ HasDerivAt D d t := by
    intro t ht hp hq
    have hwt1 : w + t ≠ b := fun heq => hp (by linarith)
    have hwt2 : w + (-t) ≠ b := fun heq => hq (by linarith)
    have hd1 := hderivK t hwt1
    have hd2 : HasDerivAt (fun s => K (-s))
        (((-t) * (steinG b (w + -t) + if w + -t ≤ b then 0 else 1)) * (-1)) t :=
      (hderivK (-t) hwt2).comp t (hasDerivAt_id t).neg
    refine ⟨t * (steinG b (w + t) - steinG b (w - t)) +
      t * ((if w + t ≤ b then (0 : ℝ) else 1) - (if w - t ≤ b then 0 else 1)), ?_, ?_⟩
    · have hlip := steinG_lipschitz (w := w) hb ht.1.le ht.2.le
      have hind : |(if w + t ≤ b then (0 : ℝ) else 1) - (if w - t ≤ b then 0 else 1)| ≤ I := by
        by_cases hwb : |w - b| ≤ h
        · dsimp [I]; simp only [hwb, ↓reduceIte]
          by_cases h1 : w + t ≤ b <;> by_cases h2 : w - t ≤ b <;> simp [h1, h2]
        · dsimp [I]; simp only [hwb, ↓reduceIte]
          have hgt : h < |w - b| := not_le.mp hwb
          rcases lt_or_gt_of_ne (show w - b ≠ 0 by intro h0; rw [h0, abs_zero] at hgt; linarith) with hlt | hgt2
          · have h1 : w + t ≤ b := by
              rw [abs_of_neg hlt] at hgt; linarith [ht.2]
            have h2 : w - t ≤ b := by linarith [ht.1]
            simp [h1, h2]
          · have h1 : ¬ (w + t ≤ b) := by
              rw [abs_of_pos hgt2] at hgt; linarith [ht.1]
            have h2 : ¬ (w - t ≤ b) := by
              rw [abs_of_pos hgt2] at hgt; linarith [ht.2]
            simp [h1, h2]
      calc |t * (steinG b (w + t) - steinG b (w - t)) +
              t * ((if w + t ≤ b then (0 : ℝ) else 1) - (if w - t ≤ b then 0 else 1))|
          ≤ |t * (steinG b (w + t) - steinG b (w - t))| +
            |t * ((if w + t ≤ b then (0 : ℝ) else 1) - (if w - t ≤ b then 0 else 1))| := abs_add_le _ _
        _ = t * |steinG b (w + t) - steinG b (w - t)| +
            t * |(if w + t ≤ b then (0 : ℝ) else 1) - (if w - t ≤ b then 0 else 1)| := by
              rw [abs_mul, abs_mul, abs_of_pos ht.1]
        _ ≤ t * (2 * t * M) + t * I := by
              nlinarith [ht.1]
        _ = 2 * M * t ^ 2 + I * t := by ring
    · convert hd1.sub hd2 using 1
      rw [show w + -t = w - t by ring]
      ring
  have hD0 : D 0 = 0 := by dsimp [D, K]; ring
  have hB0 : B 0 = 0 := by dsimp [B]; ring
  have hsub : D h ≤ B h := by
    have h := le_of_hasDerivAt_nonneg_except_two (F := fun t => B t - D t)
      (p := b - w) (q := w - b) hh.le (hcontB.sub hcontD).continuousOn
      (fun t ht hp hq => by
        rcases hderivD t ht hp hq with ⟨d, hd, hdt⟩
        exact ⟨(2 * M * t ^ 2 + I * t) - d, by linarith [(abs_le.mp hd).2], (hderivB t).sub hdt⟩)
    linarith
  have hadd : -B h ≤ D h := by
    have h := le_of_hasDerivAt_nonneg_except_two (F := fun t => B t + D t)
      (p := b - w) (q := w - b) hh.le (hcontB.add hcontD).continuousOn
      (fun t ht hp hq => by
        rcases hderivD t ht hp hq with ⟨d, hd, hdt⟩
        exact ⟨(2 * M * t ^ 2 + I * t) + d, by linarith [(abs_le.mp hd).1], (hderivB t).add hdt⟩)
    linarith
  have hDabs : |D h| ≤ B h := abs_le.mpr ⟨hadd, hsub⟩
  have hDeq : (steinF1 b (w + h) + steinF1 b (w - h)) / 2 -
      (steinF b (w + h) - steinF b (w - h)) / (2 * h) = D h / (2 * h) := by
    dsimp [D, K]
    rw [show w + -h = w - h by ring]
    field_simp [hh.ne']
    ring
  rw [hDeq, abs_div, abs_of_pos (by linarith : 0 < 2 * h)]
  have hdiv : |D h| / (2 * h) ≤ B h / (2 * h) :=
    div_le_div_of_nonneg_right hDabs (by linarith)
  have hBdiv : B h / (2 * h) = h ^ 2 / 3 * M + (1 / 4 : ℝ) * I * h := by
    dsimp [B]; field_simp [hh.ne']; ring
  have hIterm : (1 / 4 : ℝ) * I * h ≤ if |w - b| ≤ h then h else 0 := by
    dsimp [I]
    by_cases hwb : |w - b| ≤ h
    · simp only [hwb, ↓reduceIte]; linarith
    · simp only [hwb, ↓reduceIte]; linarith
  linarith

private lemma choose_mul_succ (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 := Nat.choose_succ_succ (n + 1) (k + 1)
      have h4 := Nat.choose_succ_succ n k
      nlinarith

private lemma central_choose_sq_le (r : ℕ) :
    ((Nat.choose (2 * r) r : ℝ) ^ 2) * (2 * r + 1 : ℝ) ≤ ((2 : ℝ) ^ (2 * r)) ^ 2 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hrec : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * (r + 1 : ℝ) =
        2 * (2 * r + 1 : ℝ) * (Nat.choose (2 * r) r : ℝ) := by
      have h1 : Nat.choose (2 * r + 2) (r + 1) * (r + 1) =
          (2 * r + 2) * Nat.choose (2 * r + 1) r :=
        (choose_mul_succ (2 * r + 1) r).symm
      have h2 : Nat.choose (2 * r + 1) r * (r + 1) =
          (2 * r + 1) * Nat.choose (2 * r) r := by
        have := choose_mul_succ (2 * r) r
        have hsym : Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * r + 1) r := by
          rw [show 2 * r + 1 = r + (r + 1) by omega, Nat.choose_symm_add]
        rw [hsym] at this
        linarith
      have h3 : Nat.choose (2 * (r + 1)) (r + 1) * (r + 1) =
          2 * (2 * r + 1) * Nat.choose (2 * r) r := by
        have h2r2 : 2 * (r + 1) = 2 * r + 2 := by ring
        rw [h2r2]
        have hmul : Nat.choose (2 * r + 2) (r + 1) * (r + 1) * (r + 1) =
            2 * (2 * r + 1) * Nat.choose (2 * r) r * (r + 1) := by
          calc Nat.choose (2 * r + 2) (r + 1) * (r + 1) * (r + 1)
              = (2 * r + 2) * (Nat.choose (2 * r + 1) r * (r + 1)) := by rw [h1]; ring
            _ = (2 * r + 2) * ((2 * r + 1) * Nat.choose (2 * r) r) := by rw [h2]
            _ = 2 * (2 * r + 1) * Nat.choose (2 * r) r * (r + 1) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) hmul
      exact_mod_cast h3
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hpow : ((2 : ℝ) ^ (2 * (r + 1))) ^ 2 = 16 * ((2 : ℝ) ^ (2 * r)) ^ 2 := by
      rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]; ring
    rw [hpow]
    have hstep : ((Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ^ 2) * (2 * ((r : ℝ) + 1) + 1) *
        ((r : ℝ) + 1) ^ 2 =
        4 * (2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 3) *
        (((Nat.choose (2 * r) r : ℝ) ^ 2) * (2 * (r : ℝ) + 1)) := by
      have hsq : ((Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * ((r : ℝ) + 1)) ^ 2 =
          (2 * (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ)) ^ 2 := by rw [hrec]
      nlinarith
    have hcoef : 4 * (2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 3) ≤ 16 * ((r : ℝ) + 1) ^ 2 := by
      nlinarith
    have hmul : ((Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ^ 2) * (2 * ((r : ℝ) + 1) + 1) *
        ((r : ℝ) + 1) ^ 2 ≤ 16 * ((2 : ℝ) ^ (2 * r)) ^ 2 * ((r : ℝ) + 1) ^ 2 := by
      rw [hstep]
      calc 4 * (2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 3) *
            (((Nat.choose (2 * r) r : ℝ) ^ 2) * (2 * (r : ℝ) + 1))
          ≤ 4 * (2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 3) * ((2 : ℝ) ^ (2 * r)) ^ 2 :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ 16 * ((r : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (2 * r)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = 16 * ((2 : ℝ) ^ (2 * r)) ^ 2 * ((r : ℝ) + 1) ^ 2 := by ring
    have hcast : (2 * ((r + 1 : ℕ) : ℝ) + 1) = 2 * ((r : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith [sq_pos_of_pos hr1]

private lemma choose_le_two_pow_div_sqrt (m k : ℕ) :
    (Nat.choose m k : ℝ) ≤ (2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1) := by
  have hmax : Nat.choose m k ≤ Nat.choose m (m / 2) := Nat.choose_le_middle k m
  have hcast : (Nat.choose m k : ℝ) ≤ (Nat.choose m (m / 2) : ℝ) := Nat.cast_le.mpr hmax
  refine le_trans hcast ?_
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq : ((Nat.choose m (m / 2) : ℝ) * Real.sqrt ((m : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hr : r + r = 2 * r := by ring
      rw [hr, show 2 * r / 2 = r by omega]
      simpa [Nat.cast_mul, Nat.cast_ofNat] using central_choose_sq_le r
    · have hdiv : (2 * r + 1) / 2 = r := by omega
      rw [hdiv]
      have hrel : (Nat.choose (2 * r + 1) r : ℝ) * (r + 1 : ℝ) =
          (2 * r + 1 : ℝ) * (Nat.choose (2 * r) r : ℝ) := by
        have h1 := choose_mul_succ (2 * r) r
        have hsym : Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * r + 1) r := by
          rw [show 2 * r + 1 = r + (r + 1) by omega, Nat.choose_symm_add]
        rw [hsym] at h1
        have h2 : Nat.choose (2 * r + 1) r * (r + 1) = (2 * r + 1) * Nat.choose (2 * r) r := by
          linarith
        exact_mod_cast h2
      have ih := central_choose_sq_le r
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hpow : ((2 : ℝ) ^ (2 * r + 1)) ^ 2 = 4 * ((2 : ℝ) ^ (2 * r)) ^ 2 := by
        rw [pow_succ]; ring
      rw [hpow]
      have hcast2 : (((2 * r + 1 : ℕ) : ℝ) + 1) = 2 * ((r : ℝ) + 1) := by push_cast; ring
      rw [hcast2]
      have hstep : ((Nat.choose (2 * r + 1) r : ℝ) ^ 2) * (2 * ((r : ℝ) + 1)) * ((r : ℝ) + 1) ^ 2 =
          2 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) *
          (((Nat.choose (2 * r) r : ℝ) ^ 2) * (2 * (r : ℝ) + 1)) := by
        have hsq2 : ((Nat.choose (2 * r + 1) r : ℝ) * ((r : ℝ) + 1)) ^ 2 =
            ((2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ)) ^ 2 := by rw [hrel]
        nlinarith
      have hcoef : 2 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) ≤ 4 * ((r : ℝ) + 1) ^ 2 := by nlinarith
      have hmul : ((Nat.choose (2 * r + 1) r : ℝ) ^ 2) * (2 * ((r : ℝ) + 1)) * ((r : ℝ) + 1) ^ 2 ≤
          4 * ((2 : ℝ) ^ (2 * r)) ^ 2 * ((r : ℝ) + 1) ^ 2 := by
        rw [hstep]
        calc 2 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) *
              (((Nat.choose (2 * r) r : ℝ) ^ 2) * (2 * (r : ℝ) + 1))
            ≤ 2 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) * ((2 : ℝ) ^ (2 * r)) ^ 2 :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ ≤ 4 * ((r : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (2 * r)) ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = 4 * ((2 : ℝ) ^ (2 * r)) ^ 2 * ((r : ℝ) + 1) ^ 2 := by ring
      nlinarith [sq_pos_of_pos hr1]
  nlinarith [sq_nonneg ((Nat.choose m (m / 2) : ℝ) * Real.sqrt ((m : ℝ) + 1)),
    show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity,
    show (0 : ℝ) ≤ (Nat.choose m (m / 2) : ℝ) * Real.sqrt ((m : ℝ) + 1) by positivity]

private def sgnBool (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma sgnBool_not (b : Bool) : sgnBool (!b) = -sgnBool b := by
  cases b <;> simp [sgnBool]

private lemma sgnBool_sq (b : Bool) : sgnBool b ^ 2 = 1 := by
  cases b <;> simp [sgnBool]

private lemma silvaSpinSum_eq (n : ℕ) (σ : Fin n → Bool) :
    silvaSpinSum n σ = (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, sgnBool (σ i) := rfl

private lemma silvaSpinSum_not (n : ℕ) (σ : Fin n → Bool) :
    silvaSpinSum n (fun i => !σ i) = -silvaSpinSum n σ := by
  simp only [silvaSpinSum_eq, sgnBool_not, Finset.sum_neg_distrib, mul_neg]

private lemma silvaSpinHingeMean_neg (n : ℕ) (b : ℝ) :
    silvaSpinHingeMean n (-b) - silvaSpinHingeMean n b = b := by
  unfold silvaSpinHingeMean
  have hflip : ∑ σ : Fin n → Bool, silvaHinge b (silvaSpinSum n σ) =
      ∑ σ : Fin n → Bool, silvaHinge b (-silvaSpinSum n σ) := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      Equiv.ofBijective (fun σ i => !σ i)
        ⟨fun σ₁ σ₂ h => by
          ext i
          have := congr_fun h i
          simpa using this,
         fun σ => ⟨fun i => !σ i, by ext i; simp⟩⟩
    rw [← Equiv.sum_comp e (fun σ => silvaHinge b (silvaSpinSum n σ))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change silvaHinge b (silvaSpinSum n (fun i => !σ i)) = silvaHinge b (-silvaSpinSum n σ)
    rw [silvaSpinSum_not]
  rw [hflip, ← sub_div, ← Finset.sum_sub_distrib]
  have hdiff : ∀ σ : Fin n → Bool,
      silvaHinge (-b) (silvaSpinSum n σ) - silvaHinge b (-silvaSpinSum n σ) =
      silvaSpinSum n σ + b := fun σ => by
    unfold silvaHinge
    have h1 : silvaSpinSum n σ - -b = silvaSpinSum n σ + b := by ring
    have h2 : -silvaSpinSum n σ - b = -(silvaSpinSum n σ + b) := by ring
    rw [h1, h2]
    rcases le_total (silvaSpinSum n σ + b) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have hsum0 : ∑ σ : Fin n → Bool, silvaSpinSum n σ = 0 := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      Equiv.ofBijective (fun σ i => !σ i)
        ⟨fun σ₁ σ₂ h => by ext i; simpa using congr_fun h i,
         fun σ => ⟨fun i => !σ i, by ext i; simp⟩⟩
    have h1 := Equiv.sum_comp e (fun σ => silvaSpinSum n σ)
    have h2 : ∑ σ : Fin n → Bool, silvaSpinSum n (e σ) = -∑ σ : Fin n → Bool, silvaSpinSum n σ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact silvaSpinSum_not n σ
    linarith
  rw [hsum0, zero_add]
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  push_cast
  field_simp [h2n]

private noncomputable def leaveOneOut (n : ℕ) (i : Fin n) (σ : Fin n → Bool) : ℝ :=
  silvaSpinSum n σ - (Real.sqrt (n : ℝ))⁻¹ * sgnBool (σ i)

private lemma leaveOneOut_update (n : ℕ) (i : Fin n) (σ : Fin n → Bool) (v : Bool) :
    leaveOneOut n i (Function.update σ i v) = leaveOneOut n i σ := by
  unfold leaveOneOut
  simp only [silvaSpinSum_eq, Function.update_self]
  have hsum : (∑ j : Fin n, sgnBool (Function.update σ i v j)) - sgnBool v =
      (∑ j : Fin n, sgnBool (σ j)) - sgnBool (σ i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  calc (Real.sqrt (n : ℝ))⁻¹ * ∑ j : Fin n, sgnBool (Function.update σ i v j) -
        (Real.sqrt (n : ℝ))⁻¹ * sgnBool v
      = (Real.sqrt (n : ℝ))⁻¹ * ((∑ j : Fin n, sgnBool (Function.update σ i v j)) - sgnBool v) := by ring
    _ = (Real.sqrt (n : ℝ))⁻¹ * ((∑ j : Fin n, sgnBool (σ j)) - sgnBool (σ i)) := by rw [hsum]
    _ = (Real.sqrt (n : ℝ))⁻¹ * ∑ j : Fin n, sgnBool (σ j) - (Real.sqrt (n : ℝ))⁻¹ * sgnBool (σ i) := by ring

private lemma leaveOneOut_eq_erase (n : ℕ) (i : Fin n) (σ : Fin n → Bool) :
    leaveOneOut n i σ = (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.univ.erase i, sgnBool (σ j) := by
  unfold leaveOneOut
  rw [silvaSpinSum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

private lemma sum_update_pair {n : ℕ} (i : Fin n) (F : (Fin n → Bool) → ℝ) :
    ∑ σ : Fin n → Bool, F σ =
      ∑ σ : Fin n → Bool, (F (Function.update σ i true) + F (Function.update σ i false)) / 2 := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.ofBijective (fun σ => Function.update σ i (!σ i))
      ⟨fun σ₁ σ₂ h => by
        ext j
        have hj := congr_fun h j
        by_cases hji : j = i
        · subst hji; simpa using hj
        · simpa [Function.update_of_ne hji] using hj,
       fun σ => ⟨Function.update σ i (!σ i), by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji]⟩⟩
  have h1 : ∑ σ : Fin n → Bool, F σ = ∑ σ : Fin n → Bool, F (e σ) :=
    (Equiv.sum_comp e F).symm
  have h2 : ∀ σ : Fin n → Bool,
      F σ + F (e σ) = F (Function.update σ i true) + F (Function.update σ i false) := fun σ => by
    change F σ + F (Function.update σ i (!σ i)) = _
    cases hσ : σ i
    · have hu : Function.update σ i false = σ := by
        ext j; by_cases hji : j = i <;> simp [hji, hσ]
      simp [hu, add_comm]
    · have hu : Function.update σ i true = σ := by
        ext j; by_cases hji : j = i <;> simp [hji, hσ]
      simp [hu]
  have h3 : 2 * ∑ σ : Fin n → Bool, F σ =
      ∑ σ : Fin n → Bool, (F (Function.update σ i true) + F (Function.update σ i false)) := by
    calc 2 * ∑ σ : Fin n → Bool, F σ
        = (∑ σ, F σ) + (∑ σ, F (e σ)) := by rw [← h1]; ring
      _ = ∑ σ, (F σ + F (e σ)) := (Finset.sum_add_distrib).symm
      _ = ∑ σ, (F (Function.update σ i true) + F (Function.update σ i false)) :=
          Finset.sum_congr rfl fun σ _ => h2 σ
  rw [← Finset.sum_div]
  linarith

private lemma leaveOneOut_sq_mean {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (∑ σ : Fin n → Bool, leaveOneOut n i σ ^ 2) / (2 : ℝ) ^ n ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : ∀ σ : Fin n → Bool,
      leaveOneOut n i σ ^ 2 =
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          sgnBool (σ j) * sgnBool (σ k) := fun σ => by
    rw [leaveOneOut_eq_erase, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le,
      sq, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  simp_rw [hsq]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.univ.erase i,
      ∑ σ : Fin n → Bool, ∑ k ∈ Finset.univ.erase i, sgnBool (σ j) * sgnBool (σ k) =
      (2 : ℝ) ^ n := by
    intro j _
    rw [Finset.sum_comm]
    have hterm : ∀ k ∈ Finset.univ.erase i,
        ∑ σ : Fin n → Bool, sgnBool (σ j) * sgnBool (σ k) = if k = j then (2 : ℝ) ^ n else 0 := by
      intro k _
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, ← sq, sgnBool_sq, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; ring
      · simp only [hkj, ↓reduceIte]
        rw [sum_update_pair k]
        refine Finset.sum_eq_zero fun σ _ => ?_
        simp only [Function.update_self, Function.update_of_ne (Ne.symm hkj), sgnBool,
          ↓reduceIte, Bool.false_eq_true]
        try ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [‹j ∈ Finset.univ.erase i›]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_one h2n]
  have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact Nat.cast_le.mpr (Nat.sub_le n 1)
  calc (n : ℝ)⁻¹ * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n)
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle h2n.le) (inv_nonneg.mpr hn_pos.le)
    _ = (2 : ℝ) ^ n := by field_simp [hn_pos.ne']

private lemma leaveOneOut_hit_mean {n : ℕ} (hn : 0 < n) (i : Fin n) (b : ℝ) :
    (∑ σ : Fin n → Bool, if |leaveOneOut n i σ - b| ≤ (Real.sqrt (n : ℝ))⁻¹ then (1 : ℝ) else 0) /
      (2 : ℝ) ^ n ≤ 2 * (Real.sqrt (n : ℝ))⁻¹ := by
  set h := (Real.sqrt (n : ℝ))⁻¹
  have hh : 0 < h := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  let countTrue : (Fin n → Bool) → ℕ := fun σ =>
    ((Finset.univ.erase i).filter (fun j => σ j = true)).card
  have hW_eq : ∀ σ : Fin n → Bool,
      leaveOneOut n i σ = h * (2 * (countTrue σ : ℝ) - ((n - 1 : ℕ) : ℝ)) := fun σ => by
    rw [leaveOneOut_eq_erase]
    congr 1
    have hsplit : ∑ j ∈ Finset.univ.erase i, sgnBool (σ j) =
        ∑ j ∈ (Finset.univ.erase i).filter (fun j => σ j = true), sgnBool (σ j) +
        ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ (σ j = true)), sgnBool (σ j) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have h1 : ∑ j ∈ (Finset.univ.erase i).filter (fun j => σ j = true), sgnBool (σ j) =
        (countTrue σ : ℝ) := by
      have : ∀ j ∈ (Finset.univ.erase i).filter (fun j => σ j = true), sgnBool (σ j) = 1 := by
        intro j hj; simp [sgnBool, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ (σ j = true)), sgnBool (σ j) =
        -(((Finset.univ.erase i).filter (fun j => ¬ (σ j = true))).card : ℝ) := by
      have : ∀ j ∈ (Finset.univ.erase i).filter (fun j => ¬ (σ j = true)), sgnBool (σ j) = -1 := by
        intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        cases hσj : σ j
        · rfl
        · exact absurd hσj hne
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    have hcard : countTrue σ + ((Finset.univ.erase i).filter (fun j => ¬ (σ j = true))).card = n - 1 := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase i) (p := fun j => σ j = true)
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hcardR : (countTrue σ : ℝ) +
        (((Finset.univ.erase i).filter (fun j => ¬ (σ j = true))).card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [h1, h2]; linarith
  let goodK : Finset ℕ := (Finset.range n).filter (fun k =>
    |h * (2 * (k : ℝ) - ((n - 1 : ℕ) : ℝ)) - b| ≤ h)
  have hgood_card : goodK.card ≤ 2 := by
    by_cases hne : goodK.Nonempty
    · set kmin := goodK.min' hne
      have hkmin : kmin ∈ goodK := Finset.min'_mem goodK hne
      have hsub : goodK ⊆ {kmin, kmin + 1} := by
        intro k hk
        have hge : kmin ≤ k := Finset.min'_le goodK k hk
        have h1 := (Finset.mem_filter.mp hkmin).2
        have h2 := (Finset.mem_filter.mp hk).2
        have hdiff : |h * (2 * (k : ℝ) - 2 * (kmin : ℝ))| ≤ 2 * h := by
          have : h * (2 * (k : ℝ) - 2 * (kmin : ℝ)) =
              (h * (2 * (k : ℝ) - ((n - 1 : ℕ) : ℝ)) - b) -
              (h * (2 * (kmin : ℝ) - ((n - 1 : ℕ) : ℝ)) - b) := by ring
          rw [this]
          exact le_trans (abs_sub _ _) (by linarith)
        rw [abs_mul, abs_of_pos hh] at hdiff
        have hle1 : (k : ℝ) - (kmin : ℝ) ≤ 1 := by
          have : 2 * (k : ℝ) - 2 * (kmin : ℝ) ≤ |2 * (k : ℝ) - 2 * (kmin : ℝ)| := le_abs_self _
          nlinarith
        have hnat : k ≤ kmin + 1 := by
          have : (k : ℝ) ≤ ((kmin + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact le_trans (Finset.card_le_card hsub) (by exact Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hfiber : ∀ k : ℕ,
      (Finset.univ.filter (fun σ : Fin n → Bool => countTrue σ = k)).card =
      2 * Nat.choose (n - 1) k := fun k => by
    let e : (Fin n → Bool) ≃ Bool × ({j : Fin n // j ≠ i} → Bool) :=
      { toFun := fun σ => (σ i, fun j => σ j.1)
        invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
        left_inv := fun σ => by
          ext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun p => by
          ext
          · simp
          · rename_i j; simp [j.2] }
    have hcard_eq : (Finset.univ.filter (fun σ : Fin n → Bool => countTrue σ = k)).card =
        (Finset.univ.filter (fun p : Bool × ({j : Fin n // j ≠ i} → Bool) =>
          (Finset.univ.filter (fun j : {j : Fin n // j ≠ i} => p.2 j = true)).card = k)).card := by
      refine Finset.card_bij (fun σ _ => e σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [← hσ]
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, hj⟩
        · intro j₁ _ j₂ _ heq; exact Subtype.ext heq
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hje, hjt⟩
          exact ⟨⟨j, (Finset.mem_erase.mp hje).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt⟩, rfl⟩
      · intro σ₁ _ σ₂ _ heq; exact e.injective heq
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp]
        refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1⟩) ?_ ?_ ?_
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hje, hjt⟩
          have hjne := (Finset.mem_erase.mp hje).1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [e, hjne] using hjt
        · intro j₁ _ j₂ _ heq; exact congr_arg Subtype.val heq
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩,
            by simpa [e, j.2] using hj⟩, Subtype.eta j j.2⟩
    rw [hcard_eq]
    have hprod : Finset.univ.filter (fun p : Bool × ({j : Fin n // j ≠ i} → Bool) =>
        (Finset.univ.filter (fun j : {j : Fin n // j ≠ i} => p.2 j = true)).card = k) =
        (Finset.univ : Finset Bool) ×ˢ
        (Finset.univ.filter (fun f : {j : Fin n // j ≠ i} → Bool =>
          (Finset.univ.filter (fun j => f j = true)).card = k)) := by
      ext p; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    congr 1
    let toSet : ({j : Fin n // j ≠ i} → Bool) → Finset {j : Fin n // j ≠ i} :=
      fun f => Finset.univ.filter (fun j => f j = true)
    have hbij : (Finset.univ.filter (fun f : {j : Fin n // j ≠ i} → Bool => (toSet f).card = k)).card =
        (Finset.powersetCard k (Finset.univ : Finset {j : Fin n // j ≠ i})).card := by
      refine Finset.card_bij (fun f _ => toSet f) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
      · intro f₁ _ f₂ _ heq
        ext j
        have hj : j ∈ toSet f₁ ↔ j ∈ toSet f₂ := by rw [heq]
        simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases h1 : f₁ j <;> cases h2 : f₂ j <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun j => decide (j ∈ s), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, toSet]
          have : Finset.univ.filter (fun j => decide (j ∈ s) = true) = s := by ext j; simp
          rw [this, hs.2]
        · ext j; simp [toSet]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  have hsum_eq :
      (∑ σ : Fin n → Bool, if |leaveOneOut n i σ - b| ≤ h then (1 : ℝ) else 0) =
      ∑ k ∈ goodK, ((Finset.univ.filter (fun σ : Fin n → Bool => countTrue σ = k)).card : ℝ) := by
    rw [Finset.sum_boole]
    have hpart : (Finset.univ.filter (fun σ : Fin n → Bool => |leaveOneOut n i σ - b| ≤ h)).card =
        ∑ k ∈ goodK, (Finset.univ.filter (fun σ : Fin n → Bool => countTrue σ = k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, goodK,
          Finset.mem_range]
        constructor
        · intro hσ
          refine ⟨countTrue σ, ⟨?_, ?_⟩, rfl⟩
          · have hle : countTrue σ ≤ n - 1 := by
              calc countTrue σ ≤ (Finset.univ.erase i).card := Finset.card_filter_le _ _
                _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          · rwa [← hW_eq σ]
        · rintro ⟨k, ⟨_, hk⟩, rfl⟩
          rwa [hW_eq σ]
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_filter.mpr fun σ _ h1 h2 => hne (h1.symm.trans h2)
    exact_mod_cast hpart
  rw [hsum_eq]
  have hterm_le : ∀ k ∈ goodK,
      ((Finset.univ.filter (fun σ : Fin n → Bool => countTrue σ = k)).card : ℝ) ≤
      (2 : ℝ) ^ n * h := by
    intro k _
    rw [hfiber k]
    push_cast
    have hch := choose_le_two_pow_div_sqrt (n - 1) k
    have hsqrt : Real.sqrt (((n - 1 : ℕ) : ℝ) + 1) = Real.sqrt (n : ℝ) := by
      congr 1; exact_mod_cast Nat.sub_add_cancel hn
    rw [hsqrt] at hch
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    calc 2 * (Nat.choose (n - 1) k : ℝ)
        ≤ 2 * ((2 : ℝ) ^ (n - 1) / Real.sqrt (n : ℝ)) := by linarith
      _ = (2 * (2 : ℝ) ^ (n - 1)) * h := by rw [div_eq_mul_inv]; ring
      _ = (2 : ℝ) ^ n * h := by rw [h2pow]
  have hsum_le :
      (∑ k ∈ goodK, ((Finset.univ.filter (fun σ : Fin n → Bool => countTrue σ = k)).card : ℝ)) ≤
      (goodK.card : ℝ) * ((2 : ℝ) ^ n * h) := by
    calc ∑ k ∈ goodK, ((Finset.univ.filter (fun σ : Fin n → Bool => countTrue σ = k)).card : ℝ)
        ≤ ∑ _k ∈ goodK, ((2 : ℝ) ^ n * h) := Finset.sum_le_sum hterm_le
      _ = (goodK.card : ℝ) * ((2 : ℝ) ^ n * h) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ h2n]
  have hg : (goodK.card : ℝ) ≤ 2 := Nat.cast_le.mpr hgood_card
  nlinarith [mul_pos h2n hh]

private lemma spin_gaussian_bound_nonneg {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) :
    |silvaSpinHingeMean n b - silvaGaussianHingeMean b| ≤ 25 / (n : ℝ) := by
  rw [silvaGaussianHingeMean_eq_muN]
  set h := (Real.sqrt (n : ℝ))⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh : 0 < h := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hh2 : h ^ 2 = (n : ℝ)⁻¹ := by
    dsimp [h]; rw [inv_pow, Real.sq_sqrt hn_pos.le]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiff : silvaSpinHingeMean n b - muN b =
      (∑ σ : Fin n → Bool, (steinF1 b (silvaSpinSum n σ) -
        silvaSpinSum n σ * steinF b (silvaSpinSum n σ))) / (2 : ℝ) ^ n := by
    unfold silvaSpinHingeMean
    have hpt : ∀ σ : Fin n → Bool,
        steinF1 b (silvaSpinSum n σ) - silvaSpinSum n σ * steinF b (silvaSpinSum n σ) =
        silvaHinge b (silvaSpinSum n σ) - muN b := fun σ => by unfold steinF1; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [h2n.ne']
  have hrep : ∑ σ : Fin n → Bool, (steinF1 b (silvaSpinSum n σ) -
        silvaSpinSum n σ * steinF b (silvaSpinSum n σ)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ σ : Fin n → Bool,
        ((steinF1 b (leaveOneOut n i σ + h) + steinF1 b (leaveOneOut n i σ - h)) / 2 -
         (steinF b (leaveOneOut n i σ + h) - steinF b (leaveOneOut n i σ - h)) / (2 * h)) := by
    have h1 : ∀ i : Fin n,
        ∑ σ : Fin n → Bool, steinF1 b (silvaSpinSum n σ) =
        ∑ σ : Fin n → Bool,
          (steinF1 b (leaveOneOut n i σ + h) + steinF1 b (leaveOneOut n i σ - h)) / 2 := fun i => by
      rw [sum_update_pair i]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have ht : silvaSpinSum n (Function.update σ i true) = leaveOneOut n i σ + h := by
        rw [← leaveOneOut_update n i σ true]
        unfold leaveOneOut
        simp only [Function.update_self, sgnBool, ↓reduceIte, mul_one]
        dsimp [h]; ring
      have hf : silvaSpinSum n (Function.update σ i false) = leaveOneOut n i σ - h := by
        rw [← leaveOneOut_update n i σ false]
        unfold leaveOneOut
        simp only [Function.update_self, sgnBool, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
        dsimp [h]; ring
      rw [ht, hf]
    have h2 : ∀ i : Fin n,
        ∑ σ : Fin n → Bool, (h * sgnBool (σ i) * steinF b (silvaSpinSum n σ)) =
        (n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          (steinF b (leaveOneOut n i σ + h) - steinF b (leaveOneOut n i σ - h)) / (2 * h) := fun i => by
      rw [sum_update_pair i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have ht : silvaSpinSum n (Function.update σ i true) = leaveOneOut n i σ + h := by
        rw [← leaveOneOut_update n i σ true]
        unfold leaveOneOut
        simp only [Function.update_self, sgnBool, ↓reduceIte, mul_one]
        dsimp [h]; ring
      have hf : silvaSpinSum n (Function.update σ i false) = leaveOneOut n i σ - h := by
        rw [← leaveOneOut_update n i σ false]
        unfold leaveOneOut
        simp only [Function.update_self, sgnBool, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
        dsimp [h]; ring
      simp only [Function.update_self, sgnBool, ↓reduceIte, Bool.false_eq_true, ht, hf]
      have hnh : (n : ℝ)⁻¹ / (2 * h) = h / 2 := by
        rw [← hh2]; field_simp [hh.ne']
      calc (h * 1 * steinF b (leaveOneOut n i σ + h) + h * -1 * steinF b (leaveOneOut n i σ - h)) / 2
          = (h / 2) * (steinF b (leaveOneOut n i σ + h) - steinF b (leaveOneOut n i σ - h)) := by ring
        _ = ((n : ℝ)⁻¹ / (2 * h)) * (steinF b (leaveOneOut n i σ + h) - steinF b (leaveOneOut n i σ - h)) := by
            rw [hnh]
        _ = (n : ℝ)⁻¹ * ((steinF b (leaveOneOut n i σ + h) - steinF b (leaveOneOut n i σ - h)) / (2 * h)) := by
            ring
    have hA : ∑ σ : Fin n → Bool, steinF1 b (silvaSpinSum n σ) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ σ : Fin n → Bool,
          (steinF1 b (leaveOneOut n i σ + h) + steinF1 b (leaveOneOut n i σ - h)) / 2 := by
      have : ∑ i : Fin n, ∑ σ : Fin n → Bool,
          (steinF1 b (leaveOneOut n i σ + h) + steinF1 b (leaveOneOut n i σ - h)) / 2 =
          (n : ℝ) * ∑ σ : Fin n → Bool, steinF1 b (silvaSpinSum n σ) := by
        simp_rw [← h1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [this]; field_simp [hn_pos.ne']
    have hB : ∑ σ : Fin n → Bool, silvaSpinSum n σ * steinF b (silvaSpinSum n σ) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ σ : Fin n → Bool,
          (steinF b (leaveOneOut n i σ + h) - steinF b (leaveOneOut n i σ - h)) / (2 * h) := by
      have hexp : ∀ σ : Fin n → Bool,
          silvaSpinSum n σ * steinF b (silvaSpinSum n σ) =
          ∑ i : Fin n, h * sgnBool (σ i) * steinF b (silvaSpinSum n σ) := fun σ => by
        rw [silvaSpinSum_eq, Finset.mul_sum, Finset.sum_mul]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      simp_rw [h2, ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, hA, hB, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_sub_distrib]
  rw [hdiff, hrep, abs_div, abs_of_pos h2n, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  have hsum_abs :
      |∑ i : Fin n, ∑ σ : Fin n → Bool,
        ((steinF1 b (leaveOneOut n i σ + h) + steinF1 b (leaveOneOut n i σ - h)) / 2 -
         (steinF b (leaveOneOut n i σ + h) - steinF b (leaveOneOut n i σ - h)) / (2 * h))| ≤
      ∑ i : Fin n, ∑ σ : Fin n → Bool,
        (h ^ 2 / 3 * (54 + 4 * leaveOneOut n i σ ^ 2 + 4 * h ^ 2) +
          if |leaveOneOut n i σ - b| ≤ h then h else 0) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun σ _ => trapezoid_bound hb hh)
  have hper_i : ∀ i : Fin n,
      (∑ σ : Fin n → Bool,
        (h ^ 2 / 3 * (54 + 4 * leaveOneOut n i σ ^ 2 + 4 * h ^ 2) +
          if |leaveOneOut n i σ - b| ≤ h then h else 0)) / (2 : ℝ) ^ n ≤ 25 / (n : ℝ) := by
    intro i
    have hsq := leaveOneOut_sq_mean hn i
    have hhit := leaveOneOut_hit_mean hn i b
    have hh2_le1 : h ^ 2 ≤ 1 := by
      rw [hh2]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    have hsplit :
        (∑ σ : Fin n → Bool,
          (h ^ 2 / 3 * (54 + 4 * leaveOneOut n i σ ^ 2 + 4 * h ^ 2) +
            if |leaveOneOut n i σ - b| ≤ h then h else 0)) / (2 : ℝ) ^ n =
        h ^ 2 / 3 * (54 + 4 * ((∑ σ, leaveOneOut n i σ ^ 2) / (2 : ℝ) ^ n) + 4 * h ^ 2) +
        h * ((∑ σ, if |leaveOneOut n i σ - b| ≤ h then (1 : ℝ) else 0) / (2 : ℝ) ^ n) := by
      rw [Finset.sum_add_distrib, add_div]
      congr 1
      · have hconst : ∑ _σ : Fin n → Bool, (54 + 4 * h ^ 2) = (2 : ℝ) ^ n * (54 + 4 * h ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        have hrew : ∑ σ : Fin n → Bool, h ^ 2 / 3 * (54 + 4 * leaveOneOut n i σ ^ 2 + 4 * h ^ 2) =
            h ^ 2 / 3 * ((∑ _σ : Fin n → Bool, (54 + 4 * h ^ 2)) + 4 * ∑ σ : Fin n → Bool, leaveOneOut n i σ ^ 2) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ _ => by ring
        rw [hrew, hconst]
        field_simp [h2n.ne']
        ring
      · have hite : ∀ σ : Fin n → Bool,
            (if |leaveOneOut n i σ - b| ≤ h then h else 0) =
            h * (if |leaveOneOut n i σ - b| ≤ h then (1 : ℝ) else 0) := fun σ => by
          by_cases hc : |leaveOneOut n i σ - b| ≤ h <;> simp [hc]
        simp_rw [hite, ← Finset.mul_sum]
        ring
    rw [hsplit]
    have h1 : h ^ 2 / 3 * (54 + 4 * ((∑ σ, leaveOneOut n i σ ^ 2) / (2 : ℝ) ^ n) + 4 * h ^ 2) ≤
        h ^ 2 / 3 * 62 := by
      nlinarith [show 0 ≤ h ^ 2 / 3 by positivity]
    have h2 : h * ((∑ σ, if |leaveOneOut n i σ - b| ≤ h then (1 : ℝ) else 0) / (2 : ℝ) ^ n) ≤
        2 * h ^ 2 := by
      nlinarith [hh]
    rw [show (25 : ℝ) / (n : ℝ) = 25 * h ^ 2 by rw [div_eq_mul_inv, ← hh2]]
    have h62 : h ^ 2 / 3 * 62 + 2 * h ^ 2 ≤ 25 * h ^ 2 := by nlinarith [sq_nonneg h]
    linarith
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, ∑ σ : Fin n → Bool,
        ((steinF1 b (leaveOneOut n i σ + h) + steinF1 b (leaveOneOut n i σ - h)) / 2 -
         (steinF b (leaveOneOut n i σ + h) - steinF b (leaveOneOut n i σ - h)) / (2 * h))| / (2 : ℝ) ^ n
      ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, ∑ σ : Fin n → Bool,
          (h ^ 2 / 3 * (54 + 4 * leaveOneOut n i σ ^ 2 + 4 * h ^ 2) +
            if |leaveOneOut n i σ - b| ≤ h then h else 0)) / (2 : ℝ) ^ n := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hn_pos.le)) h2n.le
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ((∑ σ : Fin n → Bool,
          (h ^ 2 / 3 * (54 + 4 * leaveOneOut n i σ ^ 2 + 4 * h ^ 2) +
            if |leaveOneOut n i σ - b| ≤ h then h else 0)) / (2 : ℝ) ^ n) := by
        rw [← Finset.sum_div]; ring
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (25 / (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper_i i)
          (inv_nonneg.mpr hn_pos.le)
    _ = 25 / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨25, by norm_num, fun n hn b => ?_⟩
  rcases le_total 0 b with hb | hb
  · exact spin_gaussian_bound_nonneg hn hb
  · have hsym : silvaSpinHingeMean n b - silvaGaussianHingeMean b =
        silvaSpinHingeMean n (-b) - silvaGaussianHingeMean (-b) := by
      rw [silvaGaussianHingeMean_eq_muN, silvaGaussianHingeMean_eq_muN]
      have h1 := silvaSpinHingeMean_neg n b
      have h2 := muN_neg b
      linarith
    rw [hsym]
    exact spin_gaussian_bound_nonneg hn (by linarith)
