import OMAStatements.S_mo_503862

-- Problem: Is area controlled by total absolute Gauss curvature?
-- Upstream: formal-conjectures statements/mo-503862.lean:0 (declaration OMA.S_mo_503862.main)
-- Credit: @nnkostov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped ContDiff ENNReal Topology Matrix
open MeasureTheory Set Filter

namespace OMA.Disproof_mo_503862

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev R3 := Fin 3 → ℝ

/-! ### Section 1: Basic projections, smooth bump, and corrugated pillbox family -/

/-- Projection onto the first three coordinates, valued in `Fin 3 → ℝ`. -/
noncomputable def proj3L : E4 →L[ℝ] R3 :=
  ContinuousLinearMap.pi fun i : Fin 3 =>
    (EuclideanSpace.proj (𝕜 := ℝ) (i.castSucc))

/-- Projection onto the last three coordinates, valued in `Fin 3 → ℝ`. -/
def projLast3 (x : E4) : R3 := fun i : Fin 3 => x i.succ

lemma lipschitzWith_projLast3 : LipschitzWith 1 projLast3 := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  simpa [projLast3, dist_eq_norm] using PiLp.norm_apply_le (x - y) i.succ

/-- Euclidean squared norm on `Fin 3 → ℝ`. -/
def rSq3 (y : R3) : ℝ := (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2

/-- Squared norm of the first three coordinates of `x : E4`. -/
noncomputable def rSq (x : E4) : ℝ := rSq3 (proj3L x)

lemma rSq_eq (x : E4) : rSq x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := rfl

lemma rSq3_nonneg (y : R3) : 0 ≤ rSq3 y := by
  unfold rSq3; positivity

lemma rSq_nonneg (x : E4) : 0 ≤ rSq x := rSq3_nonneg _

lemma norm_sq_E4 (x : E4) : ‖x‖ ^ 2 = rSq x + (x 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [rSq_eq, Real.norm_eq_abs, sq_abs]

/-- Smooth bump function on `R3`: equals `1` for `rSq3 y ≤ 1/400` and `0` for `rSq3 y ≥ 1/100`. -/
noncomputable def bump (y : R3) : ℝ :=
  Real.smoothTransition (400 * (1 / 100 - rSq3 y) / 3)

lemma contDiff_rSq3 : ContDiff ℝ ∞ rSq3 := by
  unfold rSq3
  fun_prop

lemma contDiff_rSq : ContDiff ℝ ∞ rSq :=
  contDiff_rSq3.comp proj3L.contDiff

lemma contDiff_bump : ContDiff ℝ ∞ bump := by
  unfold bump
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp (by
    have h := contDiff_rSq3
    fun_prop)

lemma bump_nonneg (y : R3) : 0 ≤ bump y := Real.smoothTransition.nonneg _
lemma bump_le_one (y : R3) : bump y ≤ 1 := Real.smoothTransition.le_one _

lemma bump_eq_one {y : R3} (hy : rSq3 y ≤ 1 / 400) : bump y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

lemma bump_eq_zero {y : R3} (hy : 1 / 100 ≤ rSq3 y) : bump y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

/-- Scale parameter `M = m + 4 ≥ 4`. -/
def scaleM (m : ℕ) : ℝ := (m : ℝ) + 4

lemma two_le_scaleM (m : ℕ) : (2 : ℝ) ≤ scaleM m := by
  unfold scaleM; linarith [Nat.cast_nonneg (α := ℝ) m]

lemma four_le_scaleM (m : ℕ) : (4 : ℝ) ≤ scaleM m := by
  unfold scaleM; linarith [Nat.cast_nonneg (α := ℝ) m]

lemma scaleM_pos (m : ℕ) : 0 < scaleM m := by
  linarith [two_le_scaleM m]

lemma one_le_scaleM (m : ℕ) : (1 : ℝ) ≤ scaleM m := by
  linarith [two_le_scaleM m]

/-- Amplitude `M⁻⁷` and frequency `M⁸`. -/
noncomputable def amp (m : ℕ) : ℝ := ((scaleM m) ^ 7)⁻¹
noncomputable def freq (m : ℕ) : ℝ := (scaleM m) ^ 8

lemma amp_pos (m : ℕ) : 0 < amp m := inv_pos.mpr (pow_pos (scaleM_pos m) 7)
lemma freq_pos (m : ℕ) : 0 < freq m := pow_pos (scaleM_pos m) 8

lemma amp_le (m : ℕ) : amp m ≤ 1 / 128 := by
  unfold amp
  have h1 : (128 : ℝ) ≤ (scaleM m) ^ 7 := by
    have h2 : (2 : ℝ) ^ 7 ≤ (scaleM m) ^ 7 := pow_le_pow_left₀ (by norm_num) (two_le_scaleM m) 7
    norm_num at h2 ⊢; exact h2
  rw [one_div]
  exact inv_anti₀ (by norm_num) h1

lemma amp_mul_freq (m : ℕ) : amp m * freq m = scaleM m := by
  unfold amp freq
  have hM : scaleM m ≠ 0 := (scaleM_pos m).ne'
  field_simp

/-- The smooth corrugation `corr m y = M⁻⁷ sin(M⁸ y₀) bump(y)`. -/
noncomputable def corr (m : ℕ) (y : R3) : ℝ :=
  amp m * Real.sin (freq m * y 0) * bump y

lemma contDiff_corr (m : ℕ) : ContDiff ℝ ∞ (corr m) := by
  unfold corr
  have h0 : ContDiff ℝ ∞ (fun y : R3 => y 0) := contDiff_apply ℝ ℝ 0
  have hsin : ContDiff ℝ ∞ (fun y : R3 => Real.sin (freq m * y 0)) :=
    Real.contDiff_sin.comp (contDiff_const.mul h0)
  exact (contDiff_const.mul hsin).mul contDiff_bump

lemma abs_corr_le (m : ℕ) (y : R3) : |corr m y| ≤ amp m := by
  unfold corr
  rw [abs_mul, abs_mul, abs_of_pos (amp_pos m), abs_of_nonneg (bump_nonneg y)]
  have ha := (amp_pos m).le
  have hs := Real.abs_sin_le_one (freq m * y 0)
  have hs0 := abs_nonneg (Real.sin (freq m * y 0))
  have hb0 := bump_nonneg y
  have hb1 := bump_le_one y
  have h1 : amp m * |Real.sin (freq m * y 0)| ≤ amp m := by nlinarith
  nlinarith

lemma corr_eq_zero_of_ge {m : ℕ} {y : R3} (hy : 1 / 100 ≤ rSq3 y) : corr m y = 0 := by
  simp [corr, bump_eq_zero hy]

/-- Constant `c₀ = expNegInvGlue (1/16) > 0`. -/
noncomputable def c0 : ℝ := expNegInvGlue (1 / 16)

lemma c0_pos : 0 < c0 := expNegInvGlue.pos_of_pos (by norm_num)

lemma c0_lt_one : c0 < 1 := by
  unfold c0 expNegInvGlue
  rw [if_neg (by norm_num)]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- Height constant `c₁ = √(1/8)` for the flat top and bottom of the pillbox. -/
noncomputable def c1 : ℝ := Real.sqrt (1 / 8)

lemma c1_sq : c1 ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
lemma c1_pos : 0 < c1 := Real.sqrt_pos.mpr (by norm_num)

/-- Smooth pillbox defining function, optionally corrugated by `h : R3 → ℝ`. -/
noncomputable def pillbox (h : R3 → ℝ) (x : E4) : ℝ :=
  expNegInvGlue (rSq x - 1 / 16) +
    expNegInvGlue ((x 3 - h (proj3L x)) ^ 2 - 1 / 16) - c0

noncomputable def phi0 : E4 → ℝ := pillbox (fun _ => 0)
noncomputable def phi (m : ℕ) : E4 → ℝ := pillbox (corr m)

lemma contDiff_pillbox {h : R3 → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (pillbox h) := by
  unfold pillbox
  have h1 : ContDiff ℝ ∞ (fun x : E4 => expNegInvGlue (rSq x - 1 / 16)) :=
    (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_rSq.sub contDiff_const)
  have hx3 : ContDiff ℝ ∞ (fun x : E4 => x 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have h2 : ContDiff ℝ ∞ (fun x : E4 => expNegInvGlue ((x 3 - h (proj3L x)) ^ 2 - 1 / 16)) :=
    (expNegInvGlue.contDiff (n := ⊤)).comp (((hx3.sub (hh.comp proj3L.contDiff)).pow 2).sub contDiff_const)
  exact (h1.add h2).sub contDiff_const

lemma contDiff_phi0 : ContDiff ℝ ∞ phi0 := contDiff_pillbox contDiff_const
lemma contDiff_phi (m : ℕ) : ContDiff ℝ ∞ (phi m) := contDiff_pillbox (contDiff_corr m)

/-! ### Section 2: Elementary properties of `expNegInvGlue` and `pillbox` -/

lemma expNegInvGlue_strictMonoOn : StrictMonoOn expNegInvGlue (Ici 0) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [expNegInvGlue.zero]; exact expNegInvGlue.pos_of_pos hab
  · have hb' : 0 < b := ha'.trans hab
    simp only [expNegInvGlue, not_le.mpr ha', not_le.mpr hb', ↓reduceIte]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ ha' hab))

lemma expNegInvGlue_le_iff_of_pos {a b : ℝ} (hb : 0 < b) :
    expNegInvGlue a ≤ expNegInvGlue b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := expNegInvGlue_strictMonoOn (le_of_lt hb) (le_of_lt (hb.trans hlt)) hlt
    linarith
  · exact fun h => expNegInvGlue.monotone h

lemma expNegInvGlue_eq_iff_of_pos {a b : ℝ} (hb : 0 < b) :
    expNegInvGlue a = expNegInvGlue b ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases le_or_gt a 0 with ha | ha
      · rw [expNegInvGlue.zero_of_nonpos ha] at h
        linarith [expNegInvGlue.pos_of_pos hb]
      · exact (expNegInvGlue_strictMonoOn ha.le hb.le hlt).ne h
    · exact (expNegInvGlue_strictMonoOn hb.le (hb.trans hgt).le hgt).ne' h
  · intro h; rw [h]

lemma hasDerivAt_expNegInvGlue_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt expNegInvGlue ((t ^ 2)⁻¹ * Real.exp (-t⁻¹)) t := by
  have hev : expNegInvGlue =ᶠ[𝓝 t] fun s => Real.exp (-s⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [mem_Ioi] at hs
    simp [expNegInvGlue, not_le.mpr hs]
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    have h1 : HasDerivAt (fun s : ℝ => -s⁻¹) (t ^ 2)⁻¹ t := by
      have h0 := (hasDerivAt_inv ht.ne').neg
      simpa [Pi.neg_def] using h0
    exact h1.exp
  rw [mul_comm] at hd
  exact hd.congr_of_eventuallyEq hev

lemma deriv_expNegInvGlue_pos {t : ℝ} (ht : 0 < t) : 0 < deriv expNegInvGlue t := by
  rw [(hasDerivAt_expNegInvGlue_pos ht).deriv]
  positivity

/-- Containment of the zero set of `pillbox h` inside the closed unit ball whenever `|h| ≤ 1/10`. -/
lemma pillbox_zero_subset_closedBall {h : R3 → ℝ} (hh : ∀ y, |h y| ≤ 1 / 10) :
    pillbox h ⁻¹' {0} ⊆ Metric.closedBall 0 1 := by
  intro x hx
  simp only [mem_preimage, mem_singleton_iff, pillbox, c0, sub_eq_zero] at hx
  have h1 : expNegInvGlue (rSq x - 1 / 16) ≤ expNegInvGlue (1 / 16) := by
    linarith [expNegInvGlue.nonneg ((x 3 - h (proj3L x)) ^ 2 - 1 / 16)]
  have hr : rSq x ≤ 1 / 8 := by
    have := (expNegInvGlue_le_iff_of_pos (by norm_num)).mp h1
    linarith
  have h2 : expNegInvGlue ((x 3 - h (proj3L x)) ^ 2 - 1 / 16) ≤ expNegInvGlue (1 / 16) := by
    linarith [expNegInvGlue.nonneg (rSq x - 1 / 16)]
  have hu : (x 3 - h (proj3L x)) ^ 2 ≤ 1 / 8 := by
    have := (expNegInvGlue_le_iff_of_pos (by norm_num)).mp h2
    linarith
  have hu_abs : |x 3 - h (proj3L x)| ≤ 1 / 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    linarith
  have hx3 : |x 3| ≤ 3 / 5 := by
    have htri : |x 3| ≤ |x 3 - h (proj3L x)| + |h (proj3L x)| := by
      simpa using abs_add_le (x 3 - h (proj3L x)) (h (proj3L x))
    linarith [hh (proj3L x)]
  have hx3sq : (x 3) ^ 2 ≤ 9 / 25 := by
    have := sq_le_sq₀ (abs_nonneg (x 3)) (by norm_num) |>.mpr hx3
    rw [sq_abs] at this
    linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [← sq_le_sq₀ (norm_nonneg x) (by norm_num), norm_sq_E4]
  linarith

lemma phi_zero_subset_closedBall (m : ℕ) : phi m ⁻¹' {0} ⊆ Metric.closedBall 0 1 :=
  pillbox_zero_subset_closedBall fun y => (abs_corr_le m y).trans ((amp_le m).trans (by norm_num))

lemma phi0_zero_subset_closedBall : phi0 ⁻¹' {0} ⊆ Metric.closedBall 0 1 :=
  pillbox_zero_subset_closedBall fun _ => by norm_num

/-- Regularity: `fderiv ℝ (pillbox h) x ≠ 0` on the zero set whenever `h = 0` for `rSq3 ≥ 1/100`. -/
lemma pillbox_fderiv_ne_zero {h : R3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ y, 1 / 100 ≤ rSq3 y → h y = 0)
    {x : E4} (hx : pillbox h x = 0) :
    fderiv ℝ (pillbox h) x ≠ 0 := by
  have hdiff : DifferentiableAt ℝ (pillbox h) x :=
    (contDiff_pillbox hh).differentiable (by simp) x
  have hsum : expNegInvGlue (rSq x - 1 / 16) +
      expNegInvGlue ((x 3 - h (proj3L x)) ^ 2 - 1 / 16) = c0 := by
    unfold pillbox at hx; linarith
  by_cases hu : 0 < (x 3 - h (proj3L x)) ^ 2 - 1 / 16
  · -- Directional derivative along e_3 is nonzero
    set e3 : E4 := EuclideanSpace.single 3 1
    set u : ℝ := x 3 - h (proj3L x)
    have hline : ∀ t : ℝ, pillbox h (x + t • e3) =
        expNegInvGlue (rSq x - 1 / 16) +
        expNegInvGlue ((u + t) ^ 2 - 1 / 16) - c0 := by
      intro t
      have hproj : proj3L (x + t • e3) = proj3L x := by
        ext i
        have hi : (i.castSucc : Fin 4) ≠ 3 := Fin.castSucc_lt_last i |>.ne
        simp [proj3L, e3, PiLp.single_apply, hi]
      have hx3t : (x + t • e3) 3 = x 3 + t := by
        simp [e3, PiLp.single_apply]
      simp only [pillbox, rSq, hproj, hx3t, u]
      ring_nf
    have hderiv_comp : HasDerivAt (fun t : ℝ => pillbox h (x + t • e3))
        (fderiv ℝ (pillbox h) x e3) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => x + t • e3) e3 (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e3).const_add x
      have hdiff' : HasFDerivAt (pillbox h) (fderiv ℝ (pillbox h) x) (x + (0 : ℝ) • e3) := by
        simpa using hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt (0 : ℝ) h0
    have hderiv_exp : HasDerivAt (fun t : ℝ => pillbox h (x + t • e3))
        (deriv expNegInvGlue (u ^ 2 - 1 / 16) * (2 * u)) 0 := by
      have hinner : HasDerivAt (fun t : ℝ => (u + t) ^ 2 - 1 / 16) (2 * u) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ => u + t) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add u
        have h2 := (h1.pow 2).sub_const (1 / 16 : ℝ)
        simpa [mul_comm] using h2
      have hval : (u + (0 : ℝ)) ^ 2 - 1 / 16 = u ^ 2 - 1 / 16 := by ring
      have houter : HasDerivAt expNegInvGlue (deriv expNegInvGlue (u ^ 2 - 1 / 16))
          ((u + (0 : ℝ)) ^ 2 - 1 / 16) := by
        rw [hval, (hasDerivAt_expNegInvGlue_pos hu).deriv]
        exact hasDerivAt_expNegInvGlue_pos hu
      have h2 := houter.comp (0 : ℝ) hinner
      have h3 := (h2.const_add (expNegInvGlue (rSq x - 1 / 16))).sub_const c0
      exact h3.congr_of_eventuallyEq (Eventually.of_forall hline)
    have heq : fderiv ℝ (pillbox h) x e3 = deriv expNegInvGlue (u ^ 2 - 1 / 16) * (2 * u) :=
      hderiv_comp.unique hderiv_exp
    have hu_ne : u ≠ 0 := by
      intro hu0; rw [hu0] at hu; norm_num at hu
    have hne : fderiv ℝ (pillbox h) x e3 ≠ 0 := by
      rw [heq]
      exact mul_ne_zero (deriv_expNegInvGlue_pos hu).ne' (mul_ne_zero (by norm_num) hu_ne)
    intro hf0; rw [hf0] at hne; simp at hne
  · -- Otherwise rSq x = 1/8 > 1/100, so h = 0 in a neighborhood of x, and ∂_i ≠ 0 for some i < 3
    push Not at hu
    rw [expNegInvGlue.zero_of_nonpos hu, add_zero] at hsum
    have hr : rSq x = 1 / 8 := by
      have := (expNegInvGlue_eq_iff_of_pos (by norm_num)).mp hsum
      linarith
    have hxi : ∃ i : Fin 3, x i.castSucc ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : x 0 = 0 := hall 0
      have h1 : x 1 = 0 := hall 1
      have h2 : x 2 = 0 := hall 2
      rw [rSq_eq, h0, h1, h2] at hr
      norm_num at hr
    obtain ⟨i, hi⟩ := hxi
    set ei : E4 := EuclideanSpace.single i.castSucc 1
    have hline_ev : (fun t : ℝ => pillbox h (x + t • ei)) =ᶠ[𝓝 0]
        fun t : ℝ => expNegInvGlue (rSq x + 2 * x i.castSucc * t + t ^ 2 - 1 / 16) +
          expNegInvGlue ((x 3) ^ 2 - 1 / 16) - c0 := by
      have hcont : Continuous (fun t : ℝ => rSq (x + t • ei)) :=
        contDiff_rSq.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hopen : IsOpen {t : ℝ | 1 / 100 < rSq (x + t • ei)} :=
        isOpen_lt continuous_const hcont
      have hmem : (0 : ℝ) ∈ {t : ℝ | 1 / 100 < rSq (x + t • ei)} := by
        show 1 / 100 < rSq (x + (0 : ℝ) • ei)
        simp only [zero_smul, add_zero, hr]
        norm_num
      filter_upwards [hopen.mem_nhds hmem] with t ht
      have hh_zero : h (proj3L (x + t • ei)) = 0 := hh0 _ (le_of_lt ht)
      have hx3t : (x + t • ei) 3 = x 3 := by
        have hne3 : (3 : Fin 4) ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
        simp [ei, PiLp.single_apply, hne3]
      have hrsqt : rSq (x + t • ei) = rSq x + 2 * x i.castSucc * t + t ^ 2 := by
        simp only [rSq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ei, PiLp.single_apply]
        fin_cases i <;> simp <;> ring
      simp only [pillbox, hh_zero, hx3t, hrsqt, sub_zero]
    have hderiv_comp : HasDerivAt (fun t : ℝ => pillbox h (x + t • ei))
        (fderiv ℝ (pillbox h) x ei) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => x + t • ei) ei (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
      have hdiff' : HasFDerivAt (pillbox h) (fderiv ℝ (pillbox h) x) (x + (0 : ℝ) • ei) := by
        simpa using hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt (0 : ℝ) h0
    have hderiv_exp : HasDerivAt (fun t : ℝ => pillbox h (x + t • ei))
        (deriv expNegInvGlue (1 / 16) * (2 * x i.castSucc)) 0 := by
      have hinner : HasDerivAt (fun t : ℝ => rSq x + 2 * x i.castSucc * t + t ^ 2 - 1 / 16)
          (2 * x i.castSucc) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ => 2 * x i.castSucc * t) (2 * x i.castSucc) (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * x i.castSucc)
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 (0 : ℝ) := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        simpa using ((h1.const_add (rSq x)).add h2).sub_const (1 / 16 : ℝ)
      have hval : rSq x + 2 * x i.castSucc * (0 : ℝ) + (0 : ℝ) ^ 2 - 1 / 16 = 1 / 16 := by linarith
      have houter : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 / 16))
          (rSq x + 2 * x i.castSucc * (0 : ℝ) + (0 : ℝ) ^ 2 - 1 / 16) := by
        rw [hval, (hasDerivAt_expNegInvGlue_pos (by norm_num)).deriv]
        exact hasDerivAt_expNegInvGlue_pos (by norm_num)
      have h2 := houter.comp (0 : ℝ) hinner
      have h3 := (h2.add_const (expNegInvGlue ((x 3) ^ 2 - 1 / 16))).sub_const c0
      exact h3.congr_of_eventuallyEq hline_ev
    have heq : fderiv ℝ (pillbox h) x ei = deriv expNegInvGlue (1 / 16) * (2 * x i.castSucc) :=
      hderiv_comp.unique hderiv_exp
    have hne : fderiv ℝ (pillbox h) x ei ≠ 0 := by
      rw [heq]
      exact mul_ne_zero (deriv_expNegInvGlue_pos (by norm_num)).ne'
        (mul_ne_zero (by norm_num) hi)
    intro hf0; rw [hf0] at hne; simp at hne

lemma phi_fderiv_ne_zero (m : ℕ) {x : E4} (hx : phi m x = 0) : fderiv ℝ (phi m) x ≠ 0 :=
  pillbox_fderiv_ne_zero (contDiff_corr m) (fun _ hy => corr_eq_zero_of_ge hy) hx

lemma phi0_fderiv_ne_zero {x : E4} (hx : phi0 x = 0) : fderiv ℝ phi0 x ≠ 0 :=
  pillbox_fderiv_ne_zero contDiff_const (fun _ _ => rfl) hx

/-! ### Section 3: Compact `C^1` images have finite `μH[3]` and outer pillbox bound `C_out < ⊤` -/

lemma hausdorffMeasure_image_lt_top_of_contDiffOn {U K : Set R3} {f : R3 → E4}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    μH[(3 : ℝ)] (f '' K) < ⊤ := by
  have hball : ∀ y ∈ K, ∃ r > 0, Metric.closedBall y r ⊆ U ∧
      ∃ L : NNReal, LipschitzOnWith L f (Metric.closedBall y r) := by
    intro y hy
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU y (hKU hy)
    refine ⟨δ / 2, by linarith, ?_, ?_⟩
    · exact Metric.closedBall_subset_ball (by linarith) |>.trans hδU
    · have hcb_sub : Metric.closedBall y (δ / 2) ⊆ U :=
        Metric.closedBall_subset_ball (by linarith) |>.trans hδU
      have hdiff_on : ∀ z ∈ Metric.closedBall y (δ / 2), DifferentiableAt ℝ f z := fun z hz =>
        (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hcb_sub hz))
      have hcont_fd : ContinuousOn (fderiv ℝ f) (Metric.closedBall y (δ / 2)) := by
        have h1 := hf.continuousOn_fderiv_of_isOpen hU (by simp)
        exact h1.mono hcb_sub
      obtain ⟨C, hC⟩ := (isCompact_closedBall y (δ / 2)).exists_bound_of_continuousOn hcont_fd
      refine ⟨Real.toNNReal (max C 0), ?_⟩
      refine (convex_closedBall y (δ / 2)).lipschitzOnWith_of_nnnorm_fderiv_le hdiff_on ?_
      intro z hz
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hC z hz).trans (le_max_left _ _)
  choose r hr_pos hr_sub L hL using hball
  have hcov : K ⊆ ⋃ y : K, Metric.ball y.1 (r y.1 y.2) := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos y hy)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K => Metric.ball y.1 (r y.1 y.2))
    (fun _ => Metric.isOpen_ball) hcov
  have hsub : f '' K ⊆ ⋃ y ∈ t, f '' Metric.closedBall y.1 (r y.1 y.2) := by
    intro z hz
    obtain ⟨w, hwK, rfl⟩ := hz
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.mp (ht hwK)
    exact mem_iUnion₂.mpr ⟨y, hy, w, Metric.ball_subset_closedBall hwy, rfl⟩
  calc μH[(3 : ℝ)] (f '' K)
      ≤ μH[(3 : ℝ)] (⋃ y ∈ t, f '' Metric.closedBall y.1 (r y.1 y.2)) := measure_mono hsub
    _ ≤ ∑ y ∈ t, μH[(3 : ℝ)] (f '' Metric.closedBall y.1 (r y.1 y.2)) := measure_biUnion_finset_le _ _
    _ < ⊤ := by
      refine ENNReal.sum_lt_top.mpr fun y _ => ?_
      have hle := (hL y.1 y.2).hausdorffMeasure_image_le (d := 3) (by norm_num)
      refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ ?_)
      · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
      · have hpi : (μH[(3 : ℝ)] : Measure R3) = volume := by
          simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 3))
        rw [hpi]
        exact (isCompact_closedBall y.1 (r y.1 y.2)).measure_lt_top

/-- Helper smooth inverse of `expNegInvGlue (t - 1/16) = c0 - expNegInvGlue (s - 1/16)`. -/
noncomputable def invProfile (s : ℝ) : ℝ :=
  1 / 16 - (Real.log (c0 - expNegInvGlue (s - 1 / 16)))⁻¹

lemma invProfile_ge {s : ℝ} (hs : expNegInvGlue (s - 1 / 16) < c0) :
    1 / 16 < invProfile s := by
  unfold invProfile
  have hpos : 0 < c0 - expNegInvGlue (s - 1 / 16) := by linarith
  have hlt1 : c0 - expNegInvGlue (s - 1 / 16) < 1 := by
    linarith [c0_lt_one, expNegInvGlue.nonneg (s - 1 / 16)]
  have hlog : Real.log (c0 - expNegInvGlue (s - 1 / 16)) < 0 := Real.log_neg hpos hlt1
  have hinv : (Real.log (c0 - expNegInvGlue (s - 1 / 16)))⁻¹ < 0 := inv_lt_zero.mpr hlog
  linarith

lemma contDiffOn_invProfile : ContDiffOn ℝ 1 invProfile {s : ℝ | expNegInvGlue (s - 1 / 16) < c0} := by
  unfold invProfile
  have h1 : ContDiff ℝ 1 (fun s : ℝ => c0 - expNegInvGlue (s - 1 / 16)) :=
    contDiff_const.sub ((expNegInvGlue.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const))
  have hlog : ContDiffOn ℝ 1 (fun s : ℝ => Real.log (c0 - expNegInvGlue (s - 1 / 16)))
      {s : ℝ | expNegInvGlue (s - 1 / 16) < c0} := by
    refine h1.contDiffOn.log fun s hs => ?_
    exact (sub_pos.mpr hs).ne'
  have hinv : ContDiffOn ℝ 1 (fun s : ℝ => (Real.log (c0 - expNegInvGlue (s - 1 / 16)))⁻¹)
      {s : ℝ | expNegInvGlue (s - 1 / 16) < c0} := by
    refine hlog.inv fun s hs => ?_
    have hpos : 0 < c0 - expNegInvGlue (s - 1 / 16) := sub_pos.mpr hs
    have hlt1 : c0 - expNegInvGlue (s - 1 / 16) < 1 := by
      linarith [c0_lt_one, expNegInvGlue.nonneg (s - 1 / 16)]
    exact (Real.log_neg hpos hlt1).ne
  exact contDiffOn_const.sub hinv

lemma eq_invProfile_of_pillbox_eq {a b : ℝ}
    (hsum : expNegInvGlue (a - 1 / 16) + expNegInvGlue (b - 1 / 16) = c0)
    (hb : 0 < expNegInvGlue (b - 1 / 16)) :
    b = invProfile a := by
  have hb_pos : 0 < b - 1 / 16 := by
    by_contra hle; push Not at hle
    rw [expNegInvGlue.zero_of_nonpos hle] at hb; exact lt_irrefl 0 hb
  have heq : Real.exp (-(b - 1 / 16)⁻¹) = c0 - expNegInvGlue (a - 1 / 16) := by
    have hsub : expNegInvGlue (b - 1 / 16) = c0 - expNegInvGlue (a - 1 / 16) := by linarith
    rw [expNegInvGlue, if_neg (not_le.mpr hb_pos)] at hsub
    exact hsub
  have hlog : -(b - 1 / 16)⁻¹ = Real.log (c0 - expNegInvGlue (a - 1 / 16)) := by
    rw [← heq, Real.log_exp]
  unfold invProfile
  rw [← hlog, neg_inv, inv_inv]
  ring

lemma hausdorffMeasure_phi0_lt_top : μH[(3 : ℝ)] (phi0 ⁻¹' {0}) < ⊤ := by
  have hcont_glue : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := ⊤)).continuous
  let cap (sgn : ℝ) (y : R3) : E4 :=
    WithLp.toLp 2 (fun k : Fin 4 =>
      match k with
      | ⟨0, _⟩ => y 0
      | ⟨1, _⟩ => y 1
      | ⟨2, _⟩ => y 2
      | ⟨3, _⟩ => sgn * Real.sqrt (invProfile (rSq3 y)))
  let Ucap : Set R3 := {y : R3 | expNegInvGlue (rSq3 y - 1 / 16) < c0}
  let Kcap : Set R3 := {y : R3 | expNegInvGlue (rSq3 y - 1 / 16) ≤ c0 / 2}
  have hUcap : IsOpen Ucap :=
    isOpen_lt (hcont_glue.comp (contDiff_rSq3.continuous.sub continuous_const)) continuous_const
  have hKcap_sub : Kcap ⊆ Ucap := fun y hy => by
    change expNegInvGlue (rSq3 y - 1 / 16) ≤ c0 / 2 at hy
    show expNegInvGlue (rSq3 y - 1 / 16) < c0
    linarith [c0_pos]
  have hKcap_compact : IsCompact Kcap := by
    have hcl : IsClosed Kcap :=
      isClosed_le (hcont_glue.comp (contDiff_rSq3.continuous.sub continuous_const)) continuous_const
    have hbdd : Kcap ⊆ Metric.closedBall 0 1 := by
      intro y hy
      have hle : expNegInvGlue (rSq3 y - 1 / 16) ≤ expNegInvGlue (1 / 16) := by
        change expNegInvGlue (rSq3 y - 1 / 16) ≤ c0 / 2 at hy
        unfold c0 at hy
        linarith [expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 16 by norm_num)]
      have hr : rSq3 y ≤ 1 / 8 := by
        have := (expNegInvGlue_le_iff_of_pos (by norm_num)).mp hle; linarith
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have hsq : (y i) ^ 2 ≤ 1 / 8 := by
        unfold rSq3 at hr
        fin_cases i
        · show (y 0) ^ 2 ≤ 1 / 8; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
        · show (y 1) ^ 2 ≤ 1 / 8; nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
        · show (y 2) ^ 2 ≤ 1 / 8; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
      linarith
    exact (isCompact_closedBall (0 : R3) 1).of_isClosed_subset hcl hbdd
  have hcap_fin : ∀ sgn : ℝ, μH[(3 : ℝ)] (cap sgn '' Kcap) < ⊤ := by
    intro sgn
    refine hausdorffMeasure_image_lt_top_of_contDiffOn hUcap hKcap_compact hKcap_sub ?_
    have hprof : ContDiffOn ℝ 1 (fun y : R3 => invProfile (rSq3 y)) Ucap :=
      contDiffOn_invProfile.comp (contDiff_rSq3.of_le (by simp)).contDiffOn fun y hy => hy
    have hsqrt : ContDiffOn ℝ 1 (fun y : R3 => Real.sqrt (invProfile (rSq3 y))) Ucap :=
      hprof.sqrt fun y hy => (lt_trans (by norm_num) (invProfile_ge hy)).ne'
    have hcoord : ∀ j : Fin 4, ContDiffOn ℝ 1 (fun y : R3 => (cap sgn y) j) Ucap := by
      intro j
      fin_cases j
      · exact (contDiff_apply ℝ ℝ 0).contDiffOn
      · exact (contDiff_apply ℝ ℝ 1).contDiffOn
      · exact (contDiff_apply ℝ ℝ 2).contDiffOn
      · exact contDiffOn_const.mul hsqrt
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffOn.comp
      (contDiffOn_pi.mpr hcoord) (mapsTo_univ _ _)
  let side (j : Fin 3) (sgn : ℝ) (y : R3) : E4 :=
    let w := sgn * Real.sqrt (invProfile ((y 2) ^ 2) - (y 0) ^ 2 - (y 1) ^ 2)
    WithLp.toLp 2 (fun k : Fin 4 =>
      match j, k with
      | ⟨0, _⟩, ⟨0, _⟩ => w
      | ⟨0, _⟩, ⟨1, _⟩ => y 0
      | ⟨0, _⟩, ⟨2, _⟩ => y 1
      | ⟨0, _⟩, ⟨3, _⟩ => y 2
      | ⟨1, _⟩, ⟨0, _⟩ => y 0
      | ⟨1, _⟩, ⟨1, _⟩ => w
      | ⟨1, _⟩, ⟨2, _⟩ => y 1
      | ⟨1, _⟩, ⟨3, _⟩ => y 2
      | ⟨2, _⟩, ⟨0, _⟩ => y 0
      | ⟨2, _⟩, ⟨1, _⟩ => y 1
      | ⟨2, _⟩, ⟨2, _⟩ => w
      | ⟨2, _⟩, ⟨3, _⟩ => y 2)
  let Uside : Set R3 := {y : R3 | expNegInvGlue ((y 2) ^ 2 - 1 / 16) < c0 ∧
    (y 0) ^ 2 + (y 1) ^ 2 < invProfile ((y 2) ^ 2)}
  let Kside : Set R3 := {y : R3 | expNegInvGlue ((y 2) ^ 2 - 1 / 16) ≤ c0 / 2 ∧
    (y 0) ^ 2 + (y 1) ^ 2 ≤ invProfile ((y 2) ^ 2) - 1 / 64}
  have hUside1 : IsOpen {y : R3 | expNegInvGlue ((y 2) ^ 2 - 1 / 16) < c0} :=
    isOpen_lt (hcont_glue.comp (((continuous_apply 2).pow 2).sub continuous_const)) continuous_const
  have hcont_prof2 : ContinuousOn (fun y : R3 => invProfile ((y 2) ^ 2))
      {y : R3 | expNegInvGlue ((y 2) ^ 2 - 1 / 16) < c0} :=
    (contDiffOn_invProfile.continuousOn).comp ((continuous_apply 2).pow 2).continuousOn fun _ hy => hy
  have hUside : IsOpen Uside := by
    have hdiff : ContinuousOn (fun y : R3 => (y 0) ^ 2 + (y 1) ^ 2 - invProfile ((y 2) ^ 2))
        {y : R3 | expNegInvGlue ((y 2) ^ 2 - 1 / 16) < c0} :=
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).continuousOn.sub hcont_prof2
    have h := hdiff.isOpen_inter_preimage hUside1 (isOpen_Iio (a := (0 : ℝ)))
    convert h using 1
    ext y; simp [Uside, sub_lt_zero]
  have hKside_sub : Kside ⊆ Uside := fun y ⟨h1, h2⟩ =>
    ⟨lt_of_le_of_lt h1 (by linarith [c0_pos]), by linarith⟩
  have hKside_compact : IsCompact Kside := by
    have hcl1 : IsClosed {y : R3 | expNegInvGlue ((y 2) ^ 2 - 1 / 16) ≤ c0 / 2} :=
      isClosed_le (hcont_glue.comp (((continuous_apply 2).pow 2).sub continuous_const)) continuous_const
    have hcl : IsClosed Kside := by
      have hsub1 : {y : R3 | expNegInvGlue ((y 2) ^ 2 - 1 / 16) ≤ c0 / 2} ⊆
          {y : R3 | expNegInvGlue ((y 2) ^ 2 - 1 / 16) < c0} := fun y hy => by
            change expNegInvGlue ((y 2) ^ 2 - 1 / 16) ≤ c0 / 2 at hy
            show expNegInvGlue ((y 2) ^ 2 - 1 / 16) < c0
            linarith [c0_pos]
      have hdiff : ContinuousOn (fun y : R3 => (y 0) ^ 2 + (y 1) ^ 2 - invProfile ((y 2) ^ 2))
          {y : R3 | expNegInvGlue ((y 2) ^ 2 - 1 / 16) ≤ c0 / 2} :=
        (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).continuousOn.sub
          (hcont_prof2.mono hsub1)
      have h := hdiff.preimage_isClosed_of_isClosed hcl1 (isClosed_Iic (a := (-1 / 64 : ℝ)))
      convert h using 1
      ext y
      simp only [Kside, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Iic]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    have hbdd : Kside ⊆ Metric.closedBall 0 2 := by
      intro y ⟨h1, h2⟩
      have hy2sq : (y 2) ^ 2 ≤ 1 / 8 := by
        have hle : expNegInvGlue ((y 2) ^ 2 - 1 / 16) ≤ expNegInvGlue (1 / 16) := by
          unfold c0 at h1
          linarith [expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 16 by norm_num)]
        have := (expNegInvGlue_le_iff_of_pos (by norm_num)).mp hle; linarith
      have hprof_le : invProfile ((y 2) ^ 2) ≤ 1 := by
        unfold invProfile
        have hle_c0 : c0 - expNegInvGlue ((y 2) ^ 2 - 1 / 16) ≤ c0 := by
          linarith [expNegInvGlue.nonneg ((y 2) ^ 2 - 1 / 16)]
        have hlog_le16 : Real.log (c0 - expNegInvGlue ((y 2) ^ 2 - 1 / 16)) ≤ -16 := by
          calc Real.log (c0 - expNegInvGlue ((y 2) ^ 2 - 1 / 16))
              ≤ Real.log c0 := Real.log_le_log (by linarith [c0_pos]) hle_c0
            _ = -16 := by
                unfold c0 expNegInvGlue
                rw [if_neg (by norm_num), Real.log_exp]; norm_num
        have hinv_ge : -(1 / 16 : ℝ) ≤ (Real.log (c0 - expNegInvGlue ((y 2) ^ 2 - 1 / 16)))⁻¹ := by
          have hpos_inv : (-Real.log (c0 - expNegInvGlue ((y 2) ^ 2 - 1 / 16)))⁻¹ ≤ (16 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) (by linarith)
          rw [inv_neg] at hpos_inv
          linarith
        linarith
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
      fin_cases i
      · show (y 0) ^ 2 ≤ 2 ^ 2; nlinarith [sq_nonneg (y 1)]
      · show (y 1) ^ 2 ≤ 2 ^ 2; nlinarith [sq_nonneg (y 0)]
      · show (y 2) ^ 2 ≤ 2 ^ 2; linarith
    exact (isCompact_closedBall (0 : R3) 2).of_isClosed_subset hcl hbdd
  have hside_fin : ∀ (j : Fin 3) (sgn : ℝ), μH[(3 : ℝ)] (side j sgn '' Kside) < ⊤ := by
    intro j sgn
    refine hausdorffMeasure_image_lt_top_of_contDiffOn hUside hKside_compact hKside_sub ?_
    have hprof : ContDiffOn ℝ 1 (fun y : R3 => invProfile ((y 2) ^ 2)) Uside :=
      contDiffOn_invProfile.comp (((contDiff_apply ℝ ℝ 2).pow 2).contDiffOn) fun _ hy => hy.1
    have hrad : ContDiffOn ℝ 1 (fun y : R3 => invProfile ((y 2) ^ 2) - (y 0) ^ 2 - (y 1) ^ 2) Uside :=
      (hprof.sub ((contDiff_apply ℝ ℝ 0).pow 2).contDiffOn).sub ((contDiff_apply ℝ ℝ 1).pow 2).contDiffOn
    have hsqrt : ContDiffOn ℝ 1
        (fun y : R3 => Real.sqrt (invProfile ((y 2) ^ 2) - (y 0) ^ 2 - (y 1) ^ 2)) Uside :=
      hrad.sqrt fun y hy => by linarith [hy.2]
    have hw : ContDiffOn ℝ 1
        (fun y : R3 => sgn * Real.sqrt (invProfile ((y 2) ^ 2) - (y 0) ^ 2 - (y 1) ^ 2)) Uside :=
      contDiffOn_const.mul hsqrt
    have hcoord : ∀ k : Fin 4, ContDiffOn ℝ 1 (fun y : R3 => (side j sgn y) k) Uside := by
      intro k
      fin_cases j <;> fin_cases k <;>
        first
        | exact (contDiff_apply ℝ ℝ 0).contDiffOn
        | exact (contDiff_apply ℝ ℝ 1).contDiffOn
        | exact (contDiff_apply ℝ ℝ 2).contDiffOn
        | exact hw
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffOn.comp
      (contDiffOn_pi.mpr hcoord) (mapsTo_univ _ _)
  let cover : Set E4 :=
    (cap 1 '' Kcap) ∪ (cap (-1) '' Kcap) ∪
    (side 0 1 '' Kside) ∪ (side 0 (-1) '' Kside) ∪
    (side 1 1 '' Kside) ∪ (side 1 (-1) '' Kside) ∪
    (side 2 1 '' Kside) ∪ (side 2 (-1) '' Kside)
  have hsub : phi0 ⁻¹' {0} ⊆ cover := by
    intro x hx
    simp only [mem_preimage, mem_singleton_iff, phi0, pillbox, sub_zero, sub_eq_zero] at hx
    rcases le_or_gt (expNegInvGlue (rSq x - 1 / 16)) (c0 / 2) with hcap | hside
    · have hx3pos : 0 < expNegInvGlue ((x 3) ^ 2 - 1 / 16) := by linarith [c0_pos]
      have hx3sq : (x 3) ^ 2 = invProfile (rSq x) := eq_invProfile_of_pillbox_eq hx hx3pos
      have hsq : |x 3| = Real.sqrt (invProfile (rSq x)) := by
        rw [← hx3sq, Real.sqrt_sq_eq_abs]
      rcases le_or_gt 0 (x 3) with hpos | hneg
      · left; left; left; left; left; left; left
        refine ⟨proj3L x, hcap, ?_⟩
        ext k; fin_cases k
        · rfl
        · rfl
        · rfl
        · show 1 * Real.sqrt (invProfile (rSq x)) = x 3
          rw [one_mul, ← hsq, abs_of_nonneg hpos]
      · left; left; left; left; left; left; right
        refine ⟨proj3L x, hcap, ?_⟩
        ext k; fin_cases k
        · rfl
        · rfl
        · rfl
        · show (-1) * Real.sqrt (invProfile (rSq x)) = x 3
          rw [← hsq, abs_of_neg hneg]; ring
    · have ht_le : expNegInvGlue ((x 3) ^ 2 - 1 / 16) ≤ c0 / 2 := by linarith
      have hr_pos : 0 < expNegInvGlue (rSq x - 1 / 16) := by linarith [c0_pos]
      have hrsq_eq : rSq x = invProfile ((x 3) ^ 2) :=
        eq_invProfile_of_pillbox_eq (by linarith) hr_pos
      have hrsq_gt : 1 / 16 < rSq x := by
        rw [hrsq_eq]; exact invProfile_ge (by linarith [c0_pos])
      have hmax : (1 / 64 : ℝ) ≤ (x 0) ^ 2 ∨ (1 / 64 : ℝ) ≤ (x 1) ^ 2 ∨ (1 / 64 : ℝ) ≤ (x 2) ^ 2 := by
        rw [rSq_eq] at hrsq_gt
        by_contra h; push Not at h; linarith
      rcases hmax with hx0 | hx1 | hx2
      · have hyK : (![x 1, x 2, x 3] : R3) ∈ Kside := by
          refine ⟨ht_le, ?_⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          rw [← hrsq_eq, rSq_eq]; linarith
        have hw : invProfile ((x 3) ^ 2) - (x 1) ^ 2 - (x 2) ^ 2 = (x 0) ^ 2 := by
          rw [← hrsq_eq, rSq_eq]; ring
        rcases le_or_gt 0 (x 0) with hpos | hneg
        · left; left; left; left; left; right
          refine ⟨![x 1, x 2, x 3], hyK, ?_⟩
          ext k; fin_cases k <;> simp [side, hw, Real.sqrt_sq hpos]
        · left; left; left; left; right
          refine ⟨![x 1, x 2, x 3], hyK, ?_⟩
          ext k; fin_cases k <;> simp [side, hw, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      · have hyK : (![x 0, x 2, x 3] : R3) ∈ Kside := by
          refine ⟨ht_le, ?_⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          rw [← hrsq_eq, rSq_eq]; linarith
        have hw : invProfile ((x 3) ^ 2) - (x 0) ^ 2 - (x 2) ^ 2 = (x 1) ^ 2 := by
          rw [← hrsq_eq, rSq_eq]; ring
        rcases le_or_gt 0 (x 1) with hpos | hneg
        · left; left; left; right
          refine ⟨![x 0, x 2, x 3], hyK, ?_⟩
          ext k; fin_cases k <;> simp [side, hw, Real.sqrt_sq hpos]
        · left; left; right
          refine ⟨![x 0, x 2, x 3], hyK, ?_⟩
          ext k; fin_cases k <;> simp [side, hw, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      · have hyK : (![x 0, x 1, x 3] : R3) ∈ Kside := by
          refine ⟨ht_le, ?_⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          rw [← hrsq_eq, rSq_eq]; linarith
        have hw : invProfile ((x 3) ^ 2) - (x 0) ^ 2 - (x 1) ^ 2 = (x 2) ^ 2 := by
          rw [← hrsq_eq, rSq_eq]; ring
        rcases le_or_gt 0 (x 2) with hpos | hneg
        · left; right
          refine ⟨![x 0, x 1, x 3], hyK, ?_⟩
          ext k; fin_cases k <;> simp [side, hw, Real.sqrt_sq hpos]
        · right
          refine ⟨![x 0, x 1, x 3], hyK, ?_⟩
          ext k; fin_cases k <;> simp [side, hw, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
  have hcov_lt : μH[(3 : ℝ)] cover < ⊤ := by
    have hunion : ∀ {A B : Set E4}, μH[(3 : ℝ)] A < ⊤ → μH[(3 : ℝ)] B < ⊤ →
        μH[(3 : ℝ)] (A ∪ B) < ⊤ := fun {A B} hA hB =>
      lt_of_le_of_lt (measure_union_le A B) (ENNReal.add_lt_top.mpr ⟨hA, hB⟩)
    exact hunion (hunion (hunion (hunion (hunion (hunion (hunion
      (hcap_fin 1) (hcap_fin (-1))) (hside_fin 0 1)) (hside_fin 0 (-1)))
      (hside_fin 1 1)) (hside_fin 1 (-1))) (hside_fin 2 1)) (hside_fin 2 (-1))
  exact lt_of_le_of_lt (measure_mono hsub) hcov_lt

/-- Total absolute Gauss curvature of the unperturbed pillbox `phi0` is finite. -/
lemma outer_curvature_lt_top :
    ∫⁻ x in phi0 ⁻¹' {0}, ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature phi0 x) ∂μH[(3 : ℝ)] < ⊤ := by
  have hcomp : IsCompact (phi0 ⁻¹' {0}) :=
    (isCompact_closedBall (0 : E4) 1).of_isClosed_subset
      (isClosed_singleton.preimage contDiff_phi0.continuous) phi0_zero_subset_closedBall
  have hcont_fd : Continuous (fderiv ℝ phi0) :=
    contDiff_phi0.continuous_fderiv (by simp)
  have hcont_fd2 : Continuous (fderiv ℝ (fderiv ℝ phi0)) :=
    (contDiff_phi0.fderiv_right (m := 1) (by decide)).continuous_fderiv (by simp)
  have hcont_bh : Continuous (OMA.S_mo_503862.borderedHessian phi0) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    cases a with
    | none =>
      cases b with
      | none => exact continuous_const
      | some j => exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp hcont_fd
    | some i =>
      cases b with
      | none => exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp hcont_fd
      | some j =>
        have h1 := (ContinuousLinearMap.apply ℝ (E4 →L[ℝ] ℝ)
          (EuclideanSpace.single i 1)).continuous.comp hcont_fd2
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp h1
  have hcont_K : ContinuousOn (OMA.S_mo_503862.absGaussCurvature phi0) (phi0 ⁻¹' {0}) := by
    unfold OMA.S_mo_503862.absGaussCurvature
    refine (hcont_bh.matrix_det.abs.continuousOn).div
      ((hcont_fd.norm.pow 5).continuousOn) fun x hx => ?_
    exact pow_ne_zero 5 (norm_ne_zero_iff.mpr (phi0_fderiv_ne_zero hx))
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont_K
  calc ∫⁻ x in phi0 ⁻¹' {0}, ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature phi0 x) ∂μH[(3 : ℝ)]
      ≤ ∫⁻ _ in phi0 ⁻¹' {0}, ENNReal.ofReal B ∂μH[(3 : ℝ)] := by
        refine setLIntegral_mono' (isClosed_singleton.preimage contDiff_phi0.continuous).measurableSet ?_
        intro x hx
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB x hx))
    _ = ENNReal.ofReal B * μH[(3 : ℝ)] (phi0 ⁻¹' {0}) := by
        rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hausdorffMeasure_phi0_lt_top

/-! ### Section 4: Bordered Hessian identity for a smooth graph and inner curvature bound -/

/-- Pure linear algebra: determinant of the 5×5 bordered Hessian of `h(x₃ - g(x₀,x₁,x₂))`. -/
lemma det_bordered_graph (a b : ℝ) (v : Fin 4 → ℝ) (hv3 : v 3 = 1)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    let M4 : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      if hi : i.1 < 3 then if hj : j.1 < 3 then -H ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
    let B : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ := fun r c =>
      match r, c with
      | some i, some j => a * M4 i j + b * v i * v j
      | some i, none => a * v i
      | none, some j => a * v j
      | none, none => 0
    B.det = a ^ 5 * H.det := by
  intro M4 B
  by_cases ha : a = 0
  · subst ha
    have hrow : ∀ c, B none c = 0 := by intro c; cases c <;> simp [B]
    rw [Matrix.det_eq_zero_of_row_eq_zero none hrow]
    ring
  · -- Step 1: Subtract (b / a * v i) times row `none` from each row `some i`
    let B1 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ := fun r c =>
      match r, c with
      | some i, some j => a * M4 i j
      | some i, none => a * v i
      | none, some j => a * v j
      | none, none => 0
    have hdet1 : B.det = B1.det := by
      have step : ∀ (i : Fin 4) (A : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ),
          (A.updateRow (some i) (A (some i) + (-(b / a * v i)) • A none)).det = A.det :=
        fun i A => Matrix.det_updateRow_add_smul_self A (Option.some_ne_none i) _
      let A0 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ := B
      let A1 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
        A0.updateRow (some 0) (A0 (some 0) + (-(b / a * v 0)) • A0 none)
      let A2 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
        A1.updateRow (some 1) (A1 (some 1) + (-(b / a * v 1)) • A1 none)
      let A3 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
        A2.updateRow (some 2) (A2 (some 2) + (-(b / a * v 2)) • A2 none)
      let A4 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
        A3.updateRow (some 3) (A3 (some 3) + (-(b / a * v 3)) • A3 none)
      have hupd : ∀ (A : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ)
          (i r c : Option (Fin 4)) (row : Option (Fin 4) → ℝ),
          A.updateRow i row r c = if r = i then row c else A r c := fun A i r c row => by
        by_cases h : r = i <;> simp [h]
      have hA1 : ∀ r c, A1 r c = if r = some 0 then B (some 0) c + (-(b / a * v 0)) * B none c else B r c := by
        intro r c; dsimp only [A1]; rw [hupd]; simp [A0]
      have hA2 : ∀ r c, A2 r c = if r = some 1 then B (some 1) c + (-(b / a * v 1)) * B none c else A1 r c := by
        intro r c; dsimp only [A2]; rw [hupd]; simp [hA1]
      have hA3 : ∀ r c, A3 r c = if r = some 2 then B (some 2) c + (-(b / a * v 2)) * B none c else A2 r c := by
        intro r c; dsimp only [A3]; rw [hupd]; simp [hA2, hA1]
      have hA4' : ∀ r c, A4 r c = if r = some 3 then B (some 3) c + (-(b / a * v 3)) * B none c else A3 r c := by
        intro r c; dsimp only [A4]; rw [hupd]; simp [hA3, hA2, hA1]
      have hA4 : A4 = B1 := by
        ext r c
        rw [hA4', hA3, hA2, hA1]
        cases r with
        | none =>
          simp only [reduceCtorEq, ↓reduceIte]
          cases c <;> rfl
        | some i =>
          fin_cases i <;> (cases c with
            | none => simp [B, B1]
            | some j => simp [B, B1]; field_simp; ring)
      rw [← hA4, step 3 A3, step 2 A2, step 1 A1, step 0 A0]
    -- Step 2: Subtract (v i) times row `some 3` from rows `some 0, some 1, some 2`.
    let B2 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ := fun r c =>
      match r, c with
      | some i, some j => a * M4 i j
      | some i, none => if i = 3 then a else 0
      | none, some j => a * v j
      | none, none => 0
    have hdet2 : B1.det = B2.det := by
      have hupd : ∀ (A : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ)
          (i r c : Option (Fin 4)) (row : Option (Fin 4) → ℝ),
          A.updateRow i row r c = if r = i then row c else A r c := fun A i r c row => by
        by_cases h : r = i <;> simp [h]
      have step : ∀ (i : Fin 4) (hi : i ≠ 3) (A : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ),
          (A.updateRow (some i) (A (some i) + (-v i) • A (some 3))).det = A.det :=
        fun i hi A => Matrix.det_updateRow_add_smul_self A (Option.some_injective _ |>.ne hi) _
      let C0 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ := B1
      let C1 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
        C0.updateRow (some 0) (C0 (some 0) + (-v 0) • C0 (some 3))
      let C2 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
        C1.updateRow (some 1) (C1 (some 1) + (-v 1) • C1 (some 3))
      let C3 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
        C2.updateRow (some 2) (C2 (some 2) + (-v 2) • C2 (some 3))
      have hC1 : ∀ r c, C1 r c = if r = some 0 then B1 (some 0) c + (-v 0) * B1 (some 3) c else B1 r c := by
        intro r c; dsimp only [C1]; rw [hupd]; simp [C0]
      have hC2 : ∀ r c, C2 r c = if r = some 1 then B1 (some 1) c + (-v 1) * B1 (some 3) c else C1 r c := by
        intro r c; dsimp only [C2]; rw [hupd]; simp [hC1]
      have hC3' : ∀ r c, C3 r c = if r = some 2 then B1 (some 2) c + (-v 2) * B1 (some 3) c else C2 r c := by
        intro r c; dsimp only [C3]; rw [hupd]; simp [hC2, hC1]
      have hC3 : C3 = B2 := by
        ext r c
        rw [hC3', hC2, hC1]
        cases r with
        | none => simp only [reduceCtorEq, ↓reduceIte]; cases c <;> rfl
        | some i =>
          fin_cases i <;> (cases c with
            | none => simp [B1, B2, hv3]; try ring
            | some j => simp [B1, B2, M4]; try ring)
      rw [← hC3, step 2 (by decide) C2, step 1 (by decide) C1, step 0 (by decide) C0]
    -- Step 3: Transpose and repeat to kill `(none, some j)` for j < 3.
    let B3 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ := fun r c =>
      match r, c with
      | some i, some j => a * M4 i j
      | some i, none => if i = 3 then a else 0
      | none, some j => if j = 3 then a else 0
      | none, none => 0
    have hdet3 : B2.det = B3.det := by
      have hupd : ∀ (A : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ)
          (i r c : Option (Fin 4)) (row : Option (Fin 4) → ℝ),
          A.updateRow i row r c = if r = i then row c else A r c := fun A i r c row => by
        by_cases h : r = i <;> simp [h]
      rw [← Matrix.det_transpose B2, ← Matrix.det_transpose B3]
      have step : ∀ (j : Fin 4) (hj : j ≠ 3) (A : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ),
          (A.updateRow (some j) (A (some j) + (-v j) • A (some 3))).det = A.det :=
        fun j hj A => Matrix.det_updateRow_add_smul_self A (Option.some_injective _ |>.ne hj) _
      let D0 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ := B2ᵀ
      let D1 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
        D0.updateRow (some 0) (D0 (some 0) + (-v 0) • D0 (some 3))
      let D2 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
        D1.updateRow (some 1) (D1 (some 1) + (-v 1) • D1 (some 3))
      let D3 : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
        D2.updateRow (some 2) (D2 (some 2) + (-v 2) • D2 (some 3))
      have hD1 : ∀ r c, D1 r c = if r = some 0 then B2ᵀ (some 0) c + (-v 0) * B2ᵀ (some 3) c else B2ᵀ r c := by
        intro r c; dsimp only [D1]; rw [hupd]; simp [D0]
      have hD2 : ∀ r c, D2 r c = if r = some 1 then B2ᵀ (some 1) c + (-v 1) * B2ᵀ (some 3) c else D1 r c := by
        intro r c; dsimp only [D2]; rw [hupd]; simp [hD1]
      have hD3' : ∀ r c, D3 r c = if r = some 2 then B2ᵀ (some 2) c + (-v 2) * B2ᵀ (some 3) c else D2 r c := by
        intro r c; dsimp only [D3]; rw [hupd]; simp [hD2, hD1]
      have hD3 : D3 = B3ᵀ := by
        ext r c
        rw [hD3', hD2, hD1]
        cases r with
        | none =>
          simp only [reduceCtorEq, ↓reduceIte, Matrix.transpose_apply]
          cases c with
          | none => rfl
          | some j => fin_cases j <;> simp [B2, B3]
        | some i =>
          fin_cases i <;> (cases c with
            | none => simp only [Matrix.transpose_apply]; simp [B2, B3, hv3]; try ring
            | some j => fin_cases j <;> (simp only [Matrix.transpose_apply]; simp [B2, B3, M4]; try ring))
      rw [← hD3, step 2 (by decide) D2, step 1 (by decide) D1, step 0 (by decide) D0]
    -- Step 4: Reindex `Option (Fin 4)` to `Fin 3 ⊕ Fin 2` and apply `Matrix.det_fromBlocks_zero₁₂`!
    let e : Option (Fin 4) ≃ Fin 3 ⊕ Fin 2 :=
      { toFun := fun o => match o with
          | some ⟨0, _⟩ => Sum.inl 0
          | some ⟨1, _⟩ => Sum.inl 1
          | some ⟨2, _⟩ => Sum.inl 2
          | some ⟨3, _⟩ => Sum.inr 0
          | none => Sum.inr 1
        invFun := fun s => match s with
          | Sum.inl i => some i.castSucc
          | Sum.inr ⟨0, _⟩ => some 3
          | Sum.inr ⟨1, _⟩ => none
        left_inv := fun o => by rcases o with _ | ⟨i, hi⟩; rfl; interval_cases i <;> rfl
        right_inv := fun s => by
          rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
          · interval_cases i <;> rfl
          · interval_cases i <;> rfl }
    let J2 : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else a
    have hdet4 : B3.det = a ^ 5 * H.det := by
      rw [← Matrix.det_reindex_self e B3]
      have hblk : Matrix.reindex e e B3 = Matrix.fromBlocks ((-a) • H) 0 0 J2 := by
        ext r c
        rcases r with i | i <;> rcases c with j | j
        · rw [Matrix.fromBlocks_apply₁₁, Matrix.reindex_apply, Matrix.submatrix_apply]
          fin_cases i <;> fin_cases j <;> simp [e, B3, M4]
        · rw [Matrix.fromBlocks_apply₁₂, Matrix.reindex_apply, Matrix.submatrix_apply]
          fin_cases i <;> fin_cases j <;> simp [e, B3, M4]
        · rw [Matrix.fromBlocks_apply₂₁, Matrix.reindex_apply, Matrix.submatrix_apply]
          fin_cases i <;> fin_cases j <;> simp [e, B3, M4]
        · rw [Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply, Matrix.submatrix_apply]
          fin_cases i <;> fin_cases j <;> simp [e, B3, M4, J2]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin,
        Matrix.det_fin_two]
      simp only [J2, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    rw [hdet1, hdet2, hdet3, hdet4]

/-- Coordinate basis vector in `R3 = Fin 3 → ℝ`. -/
def basis3 (i : Fin 3) : R3 := Pi.single i 1

lemma proj3L_single_castSucc (i : Fin 3) :
    proj3L (EuclideanSpace.single i.castSucc (1 : ℝ)) = basis3 i := by
  ext j
  by_cases h : j = i
  · subst h; simp [proj3L, basis3, PiLp.single_apply, Pi.single_apply]
  · have h' : j.castSucc ≠ i.castSucc := fun hc => h (Fin.castSucc_injective 3 hc)
    simp [proj3L, basis3, PiLp.single_apply, Pi.single_apply, h, h']

lemma proj3L_single_three : proj3L (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = 0 := by
  ext j
  have h' : (j.castSucc : Fin 4) ≠ 3 := (Fin.castSucc_lt_last j).ne
  simp [proj3L, PiLp.single_apply, h']

/-- The `absGaussCurvature` of `phi m` on `{x | rSq x < 1/16}` is bounded by
    `|det (Hessian (corr m) (proj3L x))|`. -/
lemma absGaussCurvature_phi_le_det_hessian (m : ℕ) {x : E4}
    (hx_in : rSq x < 1 / 16) (hx0 : phi m x = 0) :
    OMA.S_mo_503862.absGaussCurvature (phi m) x ≤
      |(Matrix.of fun i j : Fin 3 =>
        fderiv ℝ (fderiv ℝ (corr m)) (proj3L x) (basis3 i) (basis3 j)).det| := by
  let h : ℝ → ℝ := fun u => expNegInvGlue (u ^ 2 - 1 / 16) - c0
  let ψ : E4 → ℝ := fun z => z 3 - corr m (proj3L z)
  have hU_open : IsOpen {z : E4 | rSq z < 1 / 16} :=
    isOpen_lt contDiff_rSq.continuous continuous_const
  have hev : phi m =ᶠ[𝓝 x] (h ∘ ψ) := by
    filter_upwards [hU_open.mem_nhds hx_in] with z hz
    simp only [phi, pillbox, Function.comp_apply, h, ψ]
    rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_add]
  have hfd_eq : fderiv ℝ (phi m) x = fderiv ℝ (h ∘ ψ) x := hev.fderiv_eq
  have hfd2_eq : fderiv ℝ (fderiv ℝ (phi m)) x = fderiv ℝ (fderiv ℝ (h ∘ ψ)) x := by
    have hev_fd : fderiv ℝ (phi m) =ᶠ[𝓝 x] fderiv ℝ (h ∘ ψ) := by
      filter_upwards [hU_open.mem_nhds hx_in] with z hz
      have hev_z : phi m =ᶠ[𝓝 z] (h ∘ ψ) := by
        filter_upwards [hU_open.mem_nhds hz] with w hw
        simp only [phi, pillbox, Function.comp_apply, h, ψ]
        rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_add]
      exact hev_z.fderiv_eq
    exact hev_fd.fderiv_eq
  have hcd_h : ContDiff ℝ ∞ h :=
    ((expNegInvGlue.contDiff (n := ⊤)).comp ((contDiff_id.pow 2).sub contDiff_const)).sub contDiff_const
  have hcd_ψ : ContDiff ℝ ∞ ψ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.sub ((contDiff_corr m).comp proj3L.contDiff)
  have hfd_comp : ∀ z : E4, fderiv ℝ (h ∘ ψ) z = (deriv h (ψ z)) • fderiv ℝ ψ z := by
    intro z
    have hd1 : HasDerivAt h (deriv h (ψ z)) (ψ z) :=
      (hcd_h.differentiable (by simp) (ψ z)).hasDerivAt
    have hd2 : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
      (hcd_ψ.differentiable (by simp) z).hasFDerivAt
    exact (hd1.comp_hasFDerivAt z hd2).fderiv
  have hfd2_comp : ∀ w₁ w₂ : E4,
      fderiv ℝ (fderiv ℝ (h ∘ ψ)) x w₁ w₂ =
        deriv h (ψ x) * fderiv ℝ (fderiv ℝ ψ) x w₁ w₂ +
        deriv (deriv h) (ψ x) * fderiv ℝ ψ x w₁ * fderiv ℝ ψ x w₂ := by
    intro w₁ w₂
    have hfun : fderiv ℝ (h ∘ ψ) = (fun z => deriv h (ψ z)) • (fderiv ℝ ψ) := funext hfd_comp
    rw [hfun]
    have hd_dh : HasFDerivAt (fun z => deriv h (ψ z))
        (deriv (deriv h) (ψ x) • fderiv ℝ ψ x) x := by
      have hcd_dh' : ContDiff ℝ 1 (deriv h) := by
        have h1 : ContDiff ℝ 1 (fderiv ℝ h) := hcd_h.fderiv_right (m := 1) (by decide)
        have h2 : ContDiff ℝ 1 (fun t => fderiv ℝ h t 1) :=
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := 1)).comp h1
        have hfun_eq : (fun t => fderiv ℝ h t 1) = deriv h := funext fun t =>
          ((hcd_h.differentiable (by simp) t).hasFDerivAt.hasDerivAt).deriv.symm
        rwa [← hfun_eq]
      have hcd_dh : DifferentiableAt ℝ (deriv h) (ψ x) := hcd_dh'.differentiable (by simp) (ψ x)
      exact hcd_dh.hasDerivAt.comp_hasFDerivAt x (hcd_ψ.differentiable (by simp) x).hasFDerivAt
    have hd_fψ : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x :=
      ((hcd_ψ.fderiv_right (m := 1) (by decide)).differentiable (by simp) x).hasFDerivAt
    have hsmul := hd_dh.smul hd_fψ
    rw [hsmul.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hfd_ψ : ∀ z : E4, fderiv ℝ ψ z =
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) -
        (fderiv ℝ (corr m) (proj3L z)).comp proj3L := by
    intro z
    have h1 : HasFDerivAt (fun w : E4 => w 3) (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : E4 => corr m (proj3L w))
        ((fderiv ℝ (corr m) (proj3L z)).comp proj3L) z :=
      ((contDiff_corr m).differentiable (by simp) (proj3L z)).hasFDerivAt.comp z proj3L.hasFDerivAt
    exact (h1.sub h2).fderiv
  have hfd2_ψ : ∀ w₁ w₂ : E4,
      fderiv ℝ (fderiv ℝ ψ) x w₁ w₂ =
        - fderiv ℝ (fderiv ℝ (corr m)) (proj3L x) (proj3L w₁) (proj3L w₂) := by
    intro w₁ w₂
    let Lcomp : (R3 →L[ℝ] ℝ) →L[ℝ] (E4 →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E4 R3 ℝ).flip proj3L
    have hfun : fderiv ℝ ψ =
        (fun _ : E4 => EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) -
          (Lcomp ∘ fun z : E4 => fderiv ℝ (corr m) (proj3L z)) := by
      ext z w; simp [hfd_ψ, Lcomp]
    rw [hfun]
    have hd_g2 : HasFDerivAt (fun z : E4 => fderiv ℝ (corr m) (proj3L z))
        ((fderiv ℝ (fderiv ℝ (corr m)) (proj3L x)).comp proj3L) x :=
      (((contDiff_corr m).fderiv_right (m := 1) (by decide)).differentiable (by simp) (proj3L x)).hasFDerivAt.comp
        x proj3L.hasFDerivAt
    have hd_comp := Lcomp.hasFDerivAt.comp x hd_g2
    have hsub := (hasFDerivAt_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) x).sub hd_comp
    rw [hsub.fderiv]
    simp [Lcomp]
  set a : ℝ := deriv h (ψ x)
  set b : ℝ := deriv (deriv h) (ψ x)
  set v : Fin 4 → ℝ := fun i => fderiv ℝ ψ x (EuclideanSpace.single i 1)
  set H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 =>
    fderiv ℝ (fderiv ℝ (corr m)) (proj3L x) (basis3 i) (basis3 j)
  have hv3 : v 3 = 1 := by
    simp [v, hfd_ψ, proj3L_single_three, PiLp.single_apply]
  have hbh_eq : OMA.S_mo_503862.borderedHessian (phi m) x = fun r c =>
      match r, c with
      | some i, some j => a * (if hi : i.1 < 3 then if hj : j.1 < 3 then
          -H ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0) + b * v i * v j
      | some i, none => a * v i
      | none, some j => a * v j
      | none, none => 0 := by
    ext r c
    cases r with
    | none =>
      cases c with
      | none => rfl
      | some j =>
        simp [OMA.S_mo_503862.borderedHessian, hfd_eq, hfd_comp, a, v]
    | some i =>
      cases c with
      | none =>
        simp [OMA.S_mo_503862.borderedHessian, hfd_eq, hfd_comp, a, v]
      | some j =>
        simp only [OMA.S_mo_503862.borderedHessian, hfd2_eq, hfd2_comp, hfd2_ψ, a, b, v]
        congr 1
        congr 1
        have hp0 : proj3L (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = basis3 0 := proj3L_single_castSucc 0
        have hp1 : proj3L (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = basis3 1 := proj3L_single_castSucc 1
        have hp2 : proj3L (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = basis3 2 := proj3L_single_castSucc 2
        have hp3 : proj3L (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = 0 := proj3L_single_three
        fin_cases i <;> fin_cases j <;> simp [H, hp0, hp1, hp2, hp3]
  have hdet : (OMA.S_mo_503862.borderedHessian (phi m) x).det = a ^ 5 * H.det := by
    rw [hbh_eq]
    exact det_bordered_graph a b v hv3 H
  have ha_ne : a ≠ 0 := by
    have hsum : expNegInvGlue ((ψ x) ^ 2 - 1 / 16) = c0 := by
      have hx' := hx0
      simp only [phi, pillbox, expNegInvGlue.zero_of_nonpos (show rSq x - 1 / 16 ≤ 0 by linarith),
        zero_add, sub_eq_zero] at hx'
      exact hx'
    have hu_pos : 0 < (ψ x) ^ 2 - 1 / 16 := by
      have := (expNegInvGlue_eq_iff_of_pos (by norm_num)).mp hsum
      linarith
    have hψ_ne : ψ x ≠ 0 := by
      intro h0; rw [h0] at hu_pos; norm_num at hu_pos
    have hd_h : HasDerivAt h (deriv expNegInvGlue ((ψ x) ^ 2 - 1 / 16) * (2 * ψ x)) (ψ x) := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - 1 / 16) (2 * ψ x) (ψ x) := by
        simpa using (hasDerivAt_pow 2 (ψ x)).sub_const (1 / 16 : ℝ)
      have h2 : HasDerivAt expNegInvGlue (deriv expNegInvGlue ((ψ x) ^ 2 - 1 / 16))
          ((ψ x) ^ 2 - 1 / 16) := by
        rw [(hasDerivAt_expNegInvGlue_pos hu_pos).deriv]
        exact hasDerivAt_expNegInvGlue_pos hu_pos
      exact (h2.comp (ψ x) h1).sub_const c0
    rw [show a = deriv expNegInvGlue ((ψ x) ^ 2 - 1 / 16) * (2 * ψ x) from hd_h.deriv]
    exact mul_ne_zero (deriv_expNegInvGlue_pos hu_pos).ne' (mul_ne_zero (by norm_num) hψ_ne)
  have ha_le_norm : |a| ≤ ‖fderiv ℝ (phi m) x‖ := by
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (phi m) x) (EuclideanSpace.single (3 : Fin 4) 1)
    have hnorm1 : ‖EuclideanSpace.single (3 : Fin 4) (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.norm_single]
    rw [hnorm1, mul_one] at h1
    have heval : fderiv ℝ (phi m) x (EuclideanSpace.single (3 : Fin 4) 1) = a := by
      rw [hfd_eq, hfd_comp, ContinuousLinearMap.smul_apply, smul_eq_mul]
      change a * v 3 = a
      rw [hv3, mul_one]
    rw [heval, Real.norm_eq_abs] at h1
    exact h1
  unfold OMA.S_mo_503862.absGaussCurvature
  rw [hdet, abs_mul, abs_pow]
  have ha5_pos : 0 < |a| ^ 5 := pow_pos (abs_pos.mpr ha_ne) 5
  have hnorm5 : |a| ^ 5 ≤ ‖fderiv ℝ (phi m) x‖ ^ 5 :=
    pow_le_pow_left₀ (abs_nonneg a) ha_le_norm 5
  calc |a| ^ 5 * |H.det| / ‖fderiv ℝ (phi m) x‖ ^ 5
      ≤ |a| ^ 5 * |H.det| / |a| ^ 5 :=
        div_le_div_of_nonneg_left (mul_nonneg ha5_pos.le (abs_nonneg _)) ha5_pos hnorm5
    _ = |H.det| := by field_simp [ha5_pos.ne']

/-! ### Section 5: Uniform bounds on `bump`, `∇ corr`, `D² corr`, and inner curvature integral -/

/-- Global uniform bound on `bump` and its first and second derivatives on `R3`. -/
lemma exists_bump_bounds :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y : R3,
      |bump y| ≤ B ∧
      (∀ i : Fin 3, |fderiv ℝ bump y (basis3 i)| ≤ B) ∧
      (∀ i j : Fin 3, |fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 j)| ≤ B) := by
  have hcont1 : ∀ i : Fin 3, Continuous (fun y : R3 => fderiv ℝ bump y (basis3 i)) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).continuous.comp
      (contDiff_bump.continuous_fderiv (by simp))
  have hcont2 : ∀ i j : Fin 3,
      Continuous (fun y : R3 => fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 j)) := fun i j =>
    (ContinuousLinearMap.apply ℝ ℝ (basis3 j)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (R3 →L[ℝ] ℝ) (basis3 i)).continuous.comp
        ((contDiff_bump.fderiv_right (m := 1) (by decide)).continuous_fderiv (by simp)))
  have hK : IsCompact (Metric.closedBall (0 : R3) 1) := isCompact_closedBall 0 1
  have hb1 : ∀ i : Fin 3, ∃ C : ℝ, ∀ y ∈ Metric.closedBall (0 : R3) 1,
      |fderiv ℝ bump y (basis3 i)| ≤ C := fun i => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont1 i).continuousOn
    exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y hy⟩
  have hb2 : ∀ i j : Fin 3, ∃ C : ℝ, ∀ y ∈ Metric.closedBall (0 : R3) 1,
      |fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 j)| ≤ C := fun i j => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont2 i j).continuousOn
    exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y hy⟩
  choose C1 hC1 using hb1
  choose C2 hC2 using hb2
  let B : ℝ := max 1 (max (Finset.univ.sup' Finset.univ_nonempty C1)
    (Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 3 × Fin 3 => C2 p.1 p.2)))
  refine ⟨B, le_max_left _ _, fun y => ?_⟩
  have hB1 : ∀ i, C1 i ≤ B := fun i =>
    (Finset.le_sup' C1 (Finset.mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB2 : ∀ i j, C2 i j ≤ B := fun i j =>
    (Finset.le_sup' (fun p : Fin 3 × Fin 3 => C2 p.1 p.2) (Finset.mem_univ (i, j))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  by_cases hy : y ∈ Metric.closedBall (0 : R3) 1
  · refine ⟨?_, fun i => (hC1 i y hy).trans (hB1 i), fun i j => (hC2 i j y hy).trans (hB2 i j)⟩
    rw [abs_of_nonneg (bump_nonneg y)]
    exact (bump_le_one y).trans (le_max_left _ _)
  · have hgt : 1 / 100 < rSq3 y := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, 1 < ‖y i‖ := by
        by_contra h; push Not at h
        exact hy.not_ge ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr h)
      rw [Real.norm_eq_abs] at hi
      have hsq : 1 < (y i) ^ 2 := by nlinarith [sq_abs (y i)]
      unfold rSq3
      revert hsq
      fin_cases i
      · intro hsq; change 1 < (y 0) ^ 2 at hsq; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
      · intro hsq; change 1 < (y 1) ^ 2 at hsq; nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
      · intro hsq; change 1 < (y 2) ^ 2 at hsq; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have hU : IsOpen {z : R3 | 1 / 100 < rSq3 z} := isOpen_lt continuous_const contDiff_rSq3.continuous
    have hev0 : bump =ᶠ[𝓝 y] (0 : R3 → ℝ) := by
      filter_upwards [hU.mem_nhds hgt] with z hz
      exact bump_eq_zero (le_of_lt hz)
    have hfd0 : fderiv ℝ bump y = 0 := by rw [hev0.fderiv_eq]; simp
    have hfd20 : fderiv ℝ (fderiv ℝ bump) y = 0 := by
      have hev_fd : fderiv ℝ bump =ᶠ[𝓝 y] 0 := by
        filter_upwards [hU.mem_nhds hgt] with z hz
        have hev_z : bump =ᶠ[𝓝 z] (0 : R3 → ℝ) := by
          filter_upwards [hU.mem_nhds hz] with w hw; exact bump_eq_zero (le_of_lt hw)
        rw [hev_z.fderiv_eq]; simp
      rw [hev_fd.fderiv_eq]; simp
    have hBpos : 0 ≤ B := le_trans (by norm_num) (le_max_left _ _)
    refine ⟨?_, fun i => by simp [hfd0, hBpos], fun i j => by simp [hfd20, hBpos]⟩
    rw [bump_eq_zero (le_of_lt hgt), abs_zero]; exact hBpos

/-- Exact first partial derivative of `corr m` along `basis3 i`. -/
lemma fderiv_corr_apply (m : ℕ) (y : R3) (i : Fin 3) :
    fderiv ℝ (corr m) y (basis3 i) =
      amp m * (if i = 0 then freq m * Real.cos (freq m * y 0) * bump y else 0) +
      amp m * Real.sin (freq m * y 0) * fderiv ℝ bump y (basis3 i) := by
  let p0 : R3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let s : R3 → ℝ := fun z => amp m * Real.sin (freq m * z 0)
  have hds : HasFDerivAt s (amp m • ((Real.cos (freq m * y 0) * freq m) • p0)) y := by
    have h0 : HasFDerivAt (fun z : R3 => z 0) p0 y := p0.hasFDerivAt
    have ha : HasDerivAt (fun t : ℝ => freq m * t) (freq m) (y 0) := by
      simpa using (hasDerivAt_id (y 0)).const_mul (freq m)
    exact ((ha.sin).comp_hasFDerivAt y h0).const_mul (amp m)
  have hdb : HasFDerivAt bump (fderiv ℝ bump y) y :=
    (contDiff_bump.differentiable (by simp) y).hasFDerivAt
  have hmul := hds.mul hdb
  have heq : corr m = s * bump := rfl
  rw [heq, hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    p0, ContinuousLinearMap.proj_apply, smul_eq_mul, s, basis3, Pi.single_apply]
  by_cases hi : i = 0
  · subst hi; simp; ring
  · have hne : ¬ (0 : Fin 3) = i := fun h => hi h.symm
    simp [hi, hne]

/-- Exact second partial derivative of `corr m` along `basis3 i, basis3 j`. -/
lemma fderiv2_corr_apply (m : ℕ) (y : R3) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ (corr m)) y (basis3 i) (basis3 j) =
      amp m * (if j = 0 then
        (if i = 0 then -(freq m) ^ 2 * Real.sin (freq m * y 0) * bump y else 0) +
        freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 i)
      else 0) +
      amp m * (if i = 0 then freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 j) else 0) +
      amp m * Real.sin (freq m * y 0) * fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 j) := by
  let p0 : R3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  have hcd_j : DifferentiableAt ℝ (fderiv ℝ (corr m)) y :=
    ((contDiff_corr m).fderiv_right (m := 1) (by decide)).differentiable (by simp) y
  have heval : HasFDerivAt (fun z : R3 => fderiv ℝ (corr m) z (basis3 j))
      ((ContinuousLinearMap.apply ℝ ℝ (basis3 j)).comp (fderiv ℝ (fderiv ℝ (corr m)) y)) y :=
    (ContinuousLinearMap.apply ℝ ℝ (basis3 j)).hasFDerivAt.comp y hcd_j.hasFDerivAt
  have hEq : (fun z : R3 => fderiv ℝ (corr m) z (basis3 j)) =
      fun z : R3 =>
        amp m * (if j = 0 then freq m * Real.cos (freq m * z 0) * bump z else 0) +
        amp m * Real.sin (freq m * z 0) * fderiv ℝ bump z (basis3 j) :=
    funext fun z => fderiv_corr_apply m z j
  have h0 : HasFDerivAt (fun z : R3 => z 0) p0 y := p0.hasFDerivAt
  have hdb : HasFDerivAt bump (fderiv ℝ bump y) y :=
    (contDiff_bump.differentiable (by simp) y).hasFDerivAt
  have hdbj : HasFDerivAt (fun z : R3 => fderiv ℝ bump z (basis3 j))
      ((ContinuousLinearMap.apply ℝ ℝ (basis3 j)).comp (fderiv ℝ (fderiv ℝ bump) y)) y :=
    (ContinuousLinearMap.apply ℝ ℝ (basis3 j)).hasFDerivAt.comp y
      (((contDiff_bump.fderiv_right (m := 1) (by decide)).differentiable (by simp) y).hasFDerivAt)
  have hd_cos : HasFDerivAt (fun z : R3 => Real.cos (freq m * z 0))
      ((-Real.sin (freq m * y 0) * freq m) • p0) y := by
    have ha : HasDerivAt (fun t : ℝ => freq m * t) (freq m) (y 0) := by
      simpa using (hasDerivAt_id (y 0)).const_mul (freq m)
    exact (ha.cos).comp_hasFDerivAt y h0
  have hd_sin : HasFDerivAt (fun z : R3 => amp m * Real.sin (freq m * z 0))
      (amp m • ((Real.cos (freq m * y 0) * freq m) • p0)) y := by
    have ha : HasDerivAt (fun t : ℝ => freq m * t) (freq m) (y 0) := by
      simpa using (hasDerivAt_id (y 0)).const_mul (freq m)
    exact ((ha.sin).comp_hasFDerivAt y h0).const_mul (amp m)
  have hterm2 := hd_sin.mul hdbj
  have hterm1 : HasFDerivAt
      (fun z : R3 => amp m * (if j = 0 then freq m * Real.cos (freq m * z 0) * bump z else 0))
      (if j = 0 then
        amp m • ((freq m * Real.cos (freq m * y 0)) • fderiv ℝ bump y +
          bump y • (freq m • ((-Real.sin (freq m * y 0) * freq m) • p0)))
      else 0) y := by
    split_ifs with hj
    · exact ((hd_cos.const_mul (freq m)).mul hdb).const_mul (amp m)
    · simpa using hasFDerivAt_const (0 : ℝ) y
  have heval' : HasFDerivAt
      ((fun z => amp m * (if j = 0 then freq m * Real.cos (freq m * z 0) * bump z else 0)) +
       ((fun z => amp m * Real.sin (freq m * z 0)) * (fun z => fderiv ℝ bump z (basis3 j))))
      ((ContinuousLinearMap.apply ℝ ℝ (basis3 j)).comp (fderiv ℝ (fderiv ℝ (corr m)) y)) y := by
    convert heval using 1
    exact hEq.symm
  have huniq := congr_arg (fun L : R3 →L[ℝ] ℝ => L (basis3 i)) (heval'.unique (hterm1.add hterm2))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    p0, ContinuousLinearMap.proj_apply, smul_eq_mul] at huniq
  rw [huniq]
  by_cases hj : j = 0 <;> by_cases hi : i = 0 <;>
    simp [hj, hi, basis3] <;> ring

/-- Pointwise bound on `|det (Hessian (corr m) y)|`: `O(M⁻⁵)`. -/
lemma det_hessian_corr_le {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ y : R3, |bump y| ≤ B ∧ (∀ i, |fderiv ℝ bump y (basis3 i)| ≤ B) ∧
      (∀ i j, |fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 j)| ≤ B))
    (m : ℕ) (y : R3) :
    |(Matrix.of fun i j : Fin 3 =>
        fderiv ℝ (fderiv ℝ (corr m)) y (basis3 i) (basis3 j)).det| ≤
      384 * B ^ 3 * ((scaleM m) ^ 5)⁻¹ := by
  set M := scaleM m
  have hM1 : 1 ≤ M := one_le_scaleM m
  have hMpos : 0 < M := scaleM_pos m
  have hBpos : 0 ≤ B := by linarith
  have hH := fun i j => fderiv2_corr_apply m y i j
  set H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 =>
    fderiv ℝ (fderiv ℝ (corr m)) y (basis3 i) (basis3 j)
  have hsin := Real.abs_sin_le_one (freq m * y 0)
  have hcos := Real.abs_cos_le_one (freq m * y 0)
  have hamp_f : amp m * freq m = M := amp_mul_freq m
  have hamp_le1 : amp m ≤ 1 := (amp_le m).trans (by norm_num)
  have ha := (amp_pos m).le
  have hf := (freq_pos m).le
  have h00 : |H 0 0| ≤ 4 * B * M ^ 9 := by
    change |fderiv ℝ (fderiv ℝ (corr m)) y (basis3 0) (basis3 0)| ≤ _
    rw [hH 0 0]; simp only [↓reduceIte]
    have hb0 := (hB y).1
    have hb1 := (hB y).2.1 0
    have hb2 := (hB y).2.2 0 0
    have hamp_f2 : amp m * (freq m) ^ 2 = M ^ 9 := by
      unfold amp freq; change (M ^ 7)⁻¹ * (M ^ 8) ^ 2 = M ^ 9; field_simp [hMpos.ne']
    have hM_le9 : M ≤ M ^ 9 := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ 9 := pow_le_pow_right₀ hM1 (by decide)
    have hamp_le9 : amp m ≤ M ^ 9 := hamp_le1.trans (one_le_pow₀ hM1)
    have hmul_split :
        amp m * (-(freq m) ^ 2 * Real.sin (freq m * y 0) * bump y +
            freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 0)) =
        amp m * (-(freq m) ^ 2 * Real.sin (freq m * y 0) * bump y) +
        amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 0)) := mul_add _ _ _
    rw [hmul_split]
    have ht1 : |amp m * (-(freq m) ^ 2 * Real.sin (freq m * y 0) * bump y)| ≤ B * M ^ 9 := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_pow, abs_of_nonneg ha, abs_of_nonneg hf]
      have h1 : |Real.sin (freq m * y 0)| * |bump y| ≤ 1 * B :=
        mul_le_mul hsin hb0 (abs_nonneg _) (by norm_num)
      have h2 : amp m * (freq m) ^ 2 * (|Real.sin (freq m * y 0)| * |bump y|) ≤ amp m * (freq m) ^ 2 * (1 * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [hamp_f2] at h2
      calc amp m * ((freq m) ^ 2 * |Real.sin (freq m * y 0)| * |bump y|)
          = amp m * (freq m) ^ 2 * (|Real.sin (freq m * y 0)| * |bump y|) := by ring
        _ = M ^ 9 * (|Real.sin (freq m * y 0)| * |bump y|) := by rw [hamp_f2]
        _ ≤ B * M ^ 9 := by linarith
    have ht2 : |amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 0))| ≤ B * M ^ 9 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hf]
      have h1 : |Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 0)| ≤ 1 * B :=
        mul_le_mul hcos hb1 (abs_nonneg _) (by norm_num)
      have h2 : amp m * freq m * (|Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 0)|) ≤
          amp m * freq m * (1 * B) := mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [hamp_f] at h2
      calc amp m * (freq m * |Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 0)|)
          = amp m * freq m * (|Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 0)|) := by ring
        _ = M * (|Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 0)|) := by rw [hamp_f]
        _ ≤ B * M ^ 9 := by nlinarith [hM_le9]
    have ht4 : |amp m * Real.sin (freq m * y 0) * fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 0)| ≤
        B * M ^ 9 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      have h1 : |Real.sin (freq m * y 0)| * |fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 0)| ≤ 1 * B :=
        mul_le_mul hsin hb2 (abs_nonneg _) (by norm_num)
      have h2 : amp m * (|Real.sin (freq m * y 0)| *
          |fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 0)|) ≤ amp m * (1 * B) :=
        mul_le_mul_of_nonneg_left h1 ha
      calc amp m * |Real.sin (freq m * y 0)| * |fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 0)|
          = amp m * (|Real.sin (freq m * y 0)| * |fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 0)|) := by ring
        _ ≤ B * M ^ 9 := by nlinarith [hamp_le9]
    have tA := abs_add_le
      (amp m * (-(freq m) ^ 2 * Real.sin (freq m * y 0) * bump y) +
        amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 0)) +
        amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 0)))
      (amp m * Real.sin (freq m * y 0) * fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 0))
    have tB := abs_add_le
      (amp m * (-(freq m) ^ 2 * Real.sin (freq m * y 0) * bump y) +
        amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 0)))
      (amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 0)))
    have tC := abs_add_le
      (amp m * (-(freq m) ^ 2 * Real.sin (freq m * y 0) * bump y))
      (amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 0)))
    linarith
  have h0j : ∀ j : Fin 3, j ≠ 0 → |H 0 j| ≤ 2 * B * M := by
    intro j hj
    change |fderiv ℝ (fderiv ℝ (corr m)) y (basis3 0) (basis3 j)| ≤ _
    rw [hH 0 j]; simp only [hj, ↓reduceIte, mul_zero, zero_add]
    have hb1 := (hB y).2.1 j
    have hb2 := (hB y).2.2 0 j
    have hamp_leM : amp m ≤ M := hamp_le1.trans hM1
    have ht1 : |amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 j))| ≤ B * M := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hf]
      have h1 : |Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 j)| ≤ 1 * B :=
        mul_le_mul hcos hb1 (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hf)
      rw [hamp_f] at h2
      calc amp m * (freq m * |Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 j)|)
          = M * (|Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 j)|) := by rw [← hamp_f]; ring
        _ ≤ B * M := by linarith
    have ht2 : |amp m * Real.sin (freq m * y 0) * fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 j)| ≤
        B * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      have h1 : |Real.sin (freq m * y 0)| * |fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 j)| ≤ 1 * B :=
        mul_le_mul hsin hb2 (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 ha
      calc amp m * |Real.sin (freq m * y 0)| * |fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 j)|
          = amp m * (|Real.sin (freq m * y 0)| * |fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 j)|) := by ring
        _ ≤ B * M := by nlinarith [hamp_leM]
    linarith [abs_add_le
      (amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 j)))
      (amp m * Real.sin (freq m * y 0) * fderiv ℝ (fderiv ℝ bump) y (basis3 0) (basis3 j))]
  have hi0 : ∀ i : Fin 3, i ≠ 0 → |H i 0| ≤ 2 * B * M := by
    intro i hi
    change |fderiv ℝ (fderiv ℝ (corr m)) y (basis3 i) (basis3 0)| ≤ _
    rw [hH i 0]; simp only [hi, ↓reduceIte, zero_add, mul_zero, add_zero]
    have hb1 := (hB y).2.1 i
    have hb2 := (hB y).2.2 i 0
    have hamp_leM : amp m ≤ M := hamp_le1.trans hM1
    have ht1 : |amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 i))| ≤ B * M := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hf]
      have h1 : |Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 i)| ≤ 1 * B :=
        mul_le_mul hcos hb1 (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hf)
      rw [hamp_f] at h2
      calc amp m * (freq m * |Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 i)|)
          = M * (|Real.cos (freq m * y 0)| * |fderiv ℝ bump y (basis3 i)|) := by rw [← hamp_f]; ring
        _ ≤ B * M := by linarith
    have ht2 : |amp m * Real.sin (freq m * y 0) * fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 0)| ≤
        B * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      have h1 : |Real.sin (freq m * y 0)| * |fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 0)| ≤ 1 * B :=
        mul_le_mul hsin hb2 (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 ha
      calc amp m * |Real.sin (freq m * y 0)| * |fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 0)|
          = amp m * (|Real.sin (freq m * y 0)| * |fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 0)|) := by ring
        _ ≤ B * M := by nlinarith [hamp_leM]
    linarith [abs_add_le
      (amp m * (freq m * Real.cos (freq m * y 0) * fderiv ℝ bump y (basis3 i)))
      (amp m * Real.sin (freq m * y 0) * fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 0))]
  have hij : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → |H i j| ≤ B * (M ^ 7)⁻¹ := by
    intro i j hi hj
    change |fderiv ℝ (fderiv ℝ (corr m)) y (basis3 i) (basis3 j)| ≤ _
    rw [hH i j]; simp only [hi, hj, ↓reduceIte, mul_zero, add_zero, zero_add]
    have hb2 := (hB y).2.2 i j
    rw [abs_mul, abs_mul, abs_of_nonneg ha]
    have h1 : |Real.sin (freq m * y 0)| * |fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 j)| ≤ 1 * B :=
      mul_le_mul hsin hb2 (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have hamp_eq : amp m = (M ^ 7)⁻¹ := rfl
    rw [hamp_eq] at h2 ⊢
    linarith
  have mul3 : ∀ {x₁ x₂ x₃ u₁ u₂ u₃ : ℝ},
      |x₁| ≤ u₁ → |x₂| ≤ u₂ → |x₃| ≤ u₃ → |x₁ * x₂ * x₃| ≤ u₁ * u₂ * u₃ := by
    intro x₁ x₂ x₃ u₁ u₂ u₃ h1 h2 h3
    rw [abs_mul, abs_mul]
    have h12 : |x₁| * |x₂| ≤ u₁ * u₂ := mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
    exact mul_le_mul h12 h3 (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) h1) (le_trans (abs_nonneg _) h2))
  have h1 : |H 0 0 * H 1 1 * H 2 2| ≤ 4 * B ^ 3 * (M ^ 5)⁻¹ :=
    (mul3 h00 (hij 1 1 (by decide) (by decide)) (hij 2 2 (by decide) (by decide))).trans_eq
      (by field_simp [hMpos.ne'])
  have h2 : |H 0 1 * H 1 2 * H 2 0| ≤ 4 * B ^ 3 * (M ^ 5)⁻¹ :=
    (mul3 (h0j 1 (by decide)) (hij 1 2 (by decide) (by decide)) (hi0 2 (by decide))).trans_eq
      (by field_simp [hMpos.ne']; ring)
  have h3 : |H 0 2 * H 1 0 * H 2 1| ≤ 4 * B ^ 3 * (M ^ 5)⁻¹ :=
    (mul3 (h0j 2 (by decide)) (hi0 1 (by decide)) (hij 2 1 (by decide) (by decide))).trans_eq
      (by field_simp [hMpos.ne']; ring)
  have h4 : |H 0 0 * H 1 2 * H 2 1| ≤ 4 * B ^ 3 * (M ^ 5)⁻¹ :=
    (mul3 h00 (hij 1 2 (by decide) (by decide)) (hij 2 1 (by decide) (by decide))).trans_eq
      (by field_simp [hMpos.ne'])
  have h5 : |H 0 1 * H 1 0 * H 2 2| ≤ 4 * B ^ 3 * (M ^ 5)⁻¹ :=
    (mul3 (h0j 1 (by decide)) (hi0 1 (by decide)) (hij 2 2 (by decide) (by decide))).trans_eq
      (by field_simp [hMpos.ne']; ring)
  have h6 : |H 0 2 * H 1 1 * H 2 0| ≤ 4 * B ^ 3 * (M ^ 5)⁻¹ :=
    (mul3 (h0j 2 (by decide)) (hij 1 1 (by decide) (by decide)) (hi0 2 (by decide))).trans_eq
      (by field_simp [hMpos.ne']; ring)
  have hdet_eq : H.det =
      H 0 0 * H 1 1 * H 2 2 + H 0 1 * H 1 2 * H 2 0 + H 0 2 * H 1 0 * H 2 1 -
      H 0 0 * H 1 2 * H 2 1 - H 0 1 * H 1 0 * H 2 2 - H 0 2 * H 1 1 * H 2 0 := by
    rw [Matrix.det_fin_three]; ring
  change |H.det| ≤ _
  rw [hdet_eq]
  have htri : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      |a1 + a2 + a3 - a4 - a5 - a6| ≤ |a1| + |a2| + |a3| + |a4| + |a5| + |a6| := by
    intro a1 a2 a3 a4 a5 a6
    have t1 := abs_sub (a1 + a2 + a3 - a4 - a5) a6
    have t2 := abs_sub (a1 + a2 + a3 - a4) a5
    have t3 := abs_sub (a1 + a2 + a3) a4
    have t4 := abs_add_le (a1 + a2) a3
    have t5 := abs_add_le a1 a2
    linarith
  have hsum_le := htri (H 0 0 * H 1 1 * H 2 2) (H 0 1 * H 1 2 * H 2 0)
    (H 0 2 * H 1 0 * H 2 1) (H 0 0 * H 1 2 * H 2 1) (H 0 1 * H 1 0 * H 2 2)
    (H 0 2 * H 1 1 * H 2 0)
  have hnonneg : 0 ≤ B ^ 3 * (M ^ 5)⁻¹ := by positivity
  linarith

/-- The graph map `y ↦ (y 0, y 1, y 2, sgn * c1 + corr m y)` from `R3` to `E4`. -/
noncomputable def graphMap (m : ℕ) (sgn : ℝ) (y : R3) : E4 :=
  WithLp.toLp 2 (fun k : Fin 4 =>
    match k with
    | ⟨0, _⟩ => y 0
    | ⟨1, _⟩ => y 1
    | ⟨2, _⟩ => y 2
    | ⟨3, _⟩ => sgn * c1 + corr m y)

lemma lipschitzWith_graphMap {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ y : R3, |bump y| ≤ B ∧ (∀ i, |fderiv ℝ bump y (basis3 i)| ≤ B) ∧
      (∀ i j, |fderiv ℝ (fderiv ℝ bump) y (basis3 i) (basis3 j)| ≤ B))
    (m : ℕ) (sgn : ℝ) :
    LipschitzWith (Real.toNNReal (10 * B * scaleM m)) (graphMap m sgn) := by
  set M := scaleM m
  have hM1 : 1 ≤ M := one_le_scaleM m
  have hMpos : 0 < M := scaleM_pos m
  have hBpos : 0 ≤ B := by linarith
  have hfd_corr : ∀ y : R3, ‖fderiv ℝ (corr m) y‖ ≤ 6 * B * M := by
    intro y
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv_decomp : v = v 0 • basis3 0 + v 1 • basis3 1 + v 2 • basis3 2 := by
      ext i; fin_cases i <;> simp [basis3]
    have hvi : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    have hbi : ∀ i : Fin 3, |fderiv ℝ (corr m) y (basis3 i)| ≤ 2 * B * M := by
      intro i
      rw [fderiv_corr_apply]
      have hsin := Real.abs_sin_le_one (freq m * y 0)
      have hcos := Real.abs_cos_le_one (freq m * y 0)
      have hamp_f : amp m * freq m = M := amp_mul_freq m
      have hamp_leM : amp m ≤ M := ((amp_le m).trans (by norm_num)).trans hM1
      have ha := (amp_pos m).le
      have hf := (freq_pos m).le
      split_ifs with hi
      · have ht1 : |amp m * (freq m * Real.cos (freq m * y 0) * bump y)| ≤ B * M := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hf]
          have h1 : |Real.cos (freq m * y 0)| * |bump y| ≤ 1 * B :=
            mul_le_mul hcos (hB y).1 (abs_nonneg _) (by norm_num)
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hf)
          rw [hamp_f] at h2
          calc amp m * (freq m * |Real.cos (freq m * y 0)| * |bump y|)
              = M * (|Real.cos (freq m * y 0)| * |bump y|) := by rw [← hamp_f]; ring
            _ ≤ B * M := by linarith
        have ht2 : |amp m * Real.sin (freq m * y 0) * fderiv ℝ bump y (basis3 i)| ≤ B * M := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha]
          have h1 : |Real.sin (freq m * y 0)| * |fderiv ℝ bump y (basis3 i)| ≤ 1 * B :=
            mul_le_mul hsin ((hB y).2.1 i) (abs_nonneg _) (by norm_num)
          have h2 := mul_le_mul_of_nonneg_left h1 ha
          nlinarith [hamp_leM]
        linarith [abs_add_le
          (amp m * (freq m * Real.cos (freq m * y 0) * bump y))
          (amp m * Real.sin (freq m * y 0) * fderiv ℝ bump y (basis3 i))]
      · rw [mul_zero, zero_add, abs_mul, abs_mul, abs_of_nonneg ha]
        have h1 : |Real.sin (freq m * y 0)| * |fderiv ℝ bump y (basis3 i)| ≤ 1 * B :=
          mul_le_mul hsin ((hB y).2.1 i) (abs_nonneg _) (by norm_num)
        have h2 := mul_le_mul_of_nonneg_left h1 ha
        nlinarith [hamp_leM]
    conv_lhs => rw [hv_decomp]
    simp only [map_add, map_smul, smul_eq_mul, Real.norm_eq_abs]
    have t1 := abs_add_le (v 0 * fderiv ℝ (corr m) y (basis3 0) +
      v 1 * fderiv ℝ (corr m) y (basis3 1)) (v 2 * fderiv ℝ (corr m) y (basis3 2))
    have t2 := abs_add_le (v 0 * fderiv ℝ (corr m) y (basis3 0))
      (v 1 * fderiv ℝ (corr m) y (basis3 1))
    simp only [abs_mul] at t1 t2
    have hm0 := mul_le_mul (hvi 0) (hbi 0) (abs_nonneg _) (norm_nonneg v)
    have hm1 := mul_le_mul (hvi 1) (hbi 1) (abs_nonneg _) (norm_nonneg v)
    have hm2 := mul_le_mul (hvi 2) (hbi 2) (abs_nonneg _) (norm_nonneg v)
    linarith
  have hlip_corr : LipschitzWith (Real.toNNReal (6 * B * M)) (corr m) := by
    have h := Convex.lipschitzOnWith_of_nnnorm_fderiv_le (C := Real.toNNReal (6 * B * M))
      (fun y _ => (contDiff_corr m).differentiable (by simp) y)
      (fun y _ => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]
        exact hfd_corr y)
      convex_univ
    simpa [lipschitzOnWith_univ] using h
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  have hc : |corr m y₁ - corr m y₂| ≤ 6 * B * M * ‖y₁ - y₂‖ := by
    have h := hlip_corr.dist_le_mul y₁ y₂
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
    exact h
  have hcoord : ∀ i : Fin 3, |y₁ i - y₂ i| ≤ ‖y₁ - y₂‖ := fun i => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (y₁ - y₂) i
  have hsq : ‖graphMap m sgn y₁ - graphMap m sgn y₂‖ ^ 2 ≤ (10 * B * M * ‖y₁ - y₂‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, graphMap, Real.norm_eq_abs, sq_abs]
    have h0sq : (y₁ 0 - y₂ 0) ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
    have h1sq : (y₁ 1 - y₂ 1) ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
    have h2sq : (y₁ 2 - y₂ 2) ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2
    have h3eq : (sgn * c1 + corr m y₁ - (sgn * c1 + corr m y₂)) ^ 2 = (corr m y₁ - corr m y₂) ^ 2 := by
      ring
    have h3sq : (corr m y₁ - corr m y₂) ^ 2 ≤ (6 * B * M * ‖y₁ - y₂‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    change (y₁ 0 - y₂ 0) ^ 2 + (y₁ 1 - y₂ 1) ^ 2 + (y₁ 2 - y₂ 2) ^ 2 +
      (sgn * c1 + corr m y₁ - (sgn * c1 + corr m y₂)) ^ 2 ≤ _
    rw [h3eq]
    have hBM : 1 ≤ B * M := by nlinarith
    have hn : 0 ≤ ‖y₁ - y₂‖ ^ 2 := sq_nonneg _
    have hBM2 : 1 ≤ (B * M) ^ 2 := by nlinarith
    have hnorm_le : ‖y₁ - y₂‖ ^ 2 ≤ (B * M) ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hBM2 hn
    have h36 : (6 * B * M * ‖y₁ - y₂‖) ^ 2 = 36 * ((B * M) ^ 2 * ‖y₁ - y₂‖ ^ 2) := by ring
    have h100 : (10 * B * M * ‖y₁ - y₂‖) ^ 2 = 100 * ((B * M) ^ 2 * ‖y₁ - y₂‖ ^ 2) := by ring
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Uniform upper bound on the total absolute Gauss curvature of `phi m` for all `m : ℕ`. -/
lemma exists_uniform_curvature_bound :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ m : ℕ,
      ∫⁻ x in phi m ⁻¹' {0}, ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature (phi m) x) ∂μH[(3 : ℝ)] ≤ C := by
  obtain ⟨B, hB1, hB⟩ := exists_bump_bounds
  have hBpos : 0 ≤ B := by linarith
  let C_out := ∫⁻ x in phi0 ⁻¹' {0}, ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature phi0 x) ∂μH[(3 : ℝ)]
  let C_in : ℝ≥0∞ := ENNReal.ofReal (2 * (384 * B ^ 3) * (10 * B) ^ 3)
  refine ⟨C_out + C_in, ENNReal.add_lt_top.mpr ⟨outer_curvature_lt_top, ENNReal.ofReal_lt_top⟩, ?_⟩
  intro m
  have hMpos : 0 < scaleM m := scaleM_pos m
  have hM1 : 1 ≤ scaleM m := one_le_scaleM m
  let Kout : Set E4 := {x : E4 | 1 / 64 ≤ rSq x}
  let Kin : Set E4 := {x : E4 | rSq x ≤ 1 / 64}
  have hsplit : phi m ⁻¹' {0} ⊆ (phi m ⁻¹' {0} ∩ Kout) ∪ (phi m ⁻¹' {0} ∩ Kin) := by
    intro x hx
    rcases le_total (1 / 64) (rSq x) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have h1 : ∫⁻ x in phi m ⁻¹' {0}, ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature (phi m) x) ∂μH[(3 : ℝ)] ≤
      (∫⁻ x in phi m ⁻¹' {0} ∩ Kout, ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature (phi m) x) ∂μH[(3 : ℝ)]) +
      (∫⁻ x in phi m ⁻¹' {0} ∩ Kin, ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature (phi m) x) ∂μH[(3 : ℝ)]) :=
    (lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)
  -- Part A: Outer region agrees with `phi0` on an open neighborhood
  have hUout : IsOpen {z : E4 | 1 / 100 < rSq z} := isOpen_lt continuous_const contDiff_rSq.continuous
  have hout_sub : phi m ⁻¹' {0} ∩ Kout ⊆ phi0 ⁻¹' {0} := by
    intro x ⟨hx0, hxout⟩
    have hge : 1 / 100 ≤ rSq x := le_trans (by norm_num) hxout
    simpa [phi, phi0, pillbox, corr_eq_zero_of_ge hge] using hx0
  have hout_eq : ∀ x ∈ phi m ⁻¹' {0} ∩ Kout,
      OMA.S_mo_503862.absGaussCurvature (phi m) x = OMA.S_mo_503862.absGaussCurvature phi0 x := by
    intro x ⟨_, hxout⟩
    have hlt : 1 / 100 < rSq x := lt_of_lt_of_le (by norm_num) hxout
    have hev : phi m =ᶠ[𝓝 x] phi0 := by
      filter_upwards [hUout.mem_nhds hlt] with z hz
      simp [phi, phi0, pillbox, corr_eq_zero_of_ge (le_of_lt hz)]
    have hfd_eq : fderiv ℝ (phi m) x = fderiv ℝ phi0 x := hev.fderiv_eq
    have hfd2_eq : fderiv ℝ (fderiv ℝ (phi m)) x = fderiv ℝ (fderiv ℝ phi0) x := by
      have hev_fd : fderiv ℝ (phi m) =ᶠ[𝓝 x] fderiv ℝ phi0 := by
        filter_upwards [hUout.mem_nhds hlt] with z hz
        have hev_z : phi m =ᶠ[𝓝 z] phi0 := by
          filter_upwards [hUout.mem_nhds hz] with w hw
          simp [phi, phi0, pillbox, corr_eq_zero_of_ge (le_of_lt hw)]
        exact hev_z.fderiv_eq
      exact hev_fd.fderiv_eq
    unfold OMA.S_mo_503862.absGaussCurvature OMA.S_mo_503862.borderedHessian
    simp only [hfd_eq, hfd2_eq]
  have hpartA : ∫⁻ x in phi m ⁻¹' {0} ∩ Kout,
      ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature (phi m) x) ∂μH[(3 : ℝ)] ≤ C_out := by
    have hmeas : MeasurableSet (phi m ⁻¹' {0} ∩ Kout) :=
      (isClosed_singleton.preimage (contDiff_phi m).continuous).measurableSet.inter
        (isClosed_le continuous_const contDiff_rSq.continuous).measurableSet
    calc ∫⁻ x in phi m ⁻¹' {0} ∩ Kout,
          ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature (phi m) x) ∂μH[(3 : ℝ)]
        = ∫⁻ x in phi m ⁻¹' {0} ∩ Kout,
          ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature phi0 x) ∂μH[(3 : ℝ)] :=
          setLIntegral_congr_fun hmeas fun x hx => by rw [hout_eq x hx]
      _ ≤ C_out := lintegral_mono_set hout_sub
  -- Part B: Inner region is covered by 2 graphs over `Bin = [-1/8, 1/8]^3`
  let Bin : Set R3 := Set.pi Set.univ fun _ => Icc (-1 / 8 : ℝ) (1 / 8)
  have hin_sub : phi m ⁻¹' {0} ∩ Kin ⊆ graphMap m 1 '' Bin ∪ graphMap m (-1) '' Bin := by
    intro x ⟨hx0, hxin⟩
    have hr_lt : rSq x < 1 / 16 := lt_of_le_of_lt hxin (by norm_num)
    have hsum : expNegInvGlue ((x 3 - corr m (proj3L x)) ^ 2 - 1 / 16) = c0 := by
      have hx' := hx0
      simp only [mem_preimage, mem_singleton_iff, phi, pillbox,
        expNegInvGlue.zero_of_nonpos (show rSq x - 1 / 16 ≤ 0 by linarith),
        zero_add, sub_eq_zero] at hx'
      exact hx'
    have hu_sq : (x 3 - corr m (proj3L x)) ^ 2 = 1 / 8 := by
      have := (expNegInvGlue_eq_iff_of_pos (by norm_num)).mp hsum; linarith
    have hy_in : proj3L x ∈ Bin := by
      intro i _
      have hsq : (x i.castSucc) ^ 2 ≤ 1 / 64 := by
        have h' : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ 1 / 64 := hxin
        fin_cases i
        · show (x 0) ^ 2 ≤ 1 / 64; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
        · show (x 1) ^ 2 ≤ 1 / 64; nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
        · show (x 2) ^ 2 ≤ 1 / 64; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have habs : |x i.castSucc| ≤ 1 / 8 := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; linarith
      have habs' := abs_le.mp habs
      show (-1 / 8 : ℝ) ≤ x i.castSucc ∧ x i.castSucc ≤ 1 / 8
      exact ⟨by linarith [habs'.1], by linarith [habs'.2]⟩
    have habs_u : |x 3 - corr m (proj3L x)| = c1 := by
      rw [c1, ← hu_sq, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (x 3 - corr m (proj3L x)) with hpos | hneg
    · left
      refine ⟨proj3L x, hy_in, ?_⟩
      ext k; fin_cases k
      · rfl
      · rfl
      · rfl
      · show 1 * c1 + corr m (proj3L x) = x 3
        rw [← habs_u, abs_of_nonneg hpos]; ring
    · right
      refine ⟨proj3L x, hy_in, ?_⟩
      ext k; fin_cases k
      · rfl
      · rfl
      · rfl
      · show (-1) * c1 + corr m (proj3L x) = x 3
        rw [← habs_u, abs_of_neg hneg]; ring
  have hBin_meas : μH[(3 : ℝ)] Bin ≤ 1 := by
    have hpi : (μH[(3 : ℝ)] : Measure R3) = volume := by
      simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 3))
    rw [hpi, volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    rw [← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  have hgraph_meas : ∀ sgn : ℝ,
      μH[(3 : ℝ)] (graphMap m sgn '' Bin) ≤ ENNReal.ofReal ((10 * B * scaleM m) ^ 3) := by
    intro sgn
    have hlip := lipschitzWith_graphMap hB1 hB m sgn
    have hle := hlip.hausdorffMeasure_image_le (d := 3) (by norm_num) Bin
    calc μH[(3 : ℝ)] (graphMap m sgn '' Bin)
        ≤ (Real.toNNReal (10 * B * scaleM m) : ℝ≥0∞) ^ (3 : ℝ) * μH[(3 : ℝ)] Bin := hle
      _ ≤ (Real.toNNReal (10 * B * scaleM m) : ℝ≥0∞) ^ (3 : ℝ) * 1 := by gcongr
      _ = ENNReal.ofReal ((10 * B * scaleM m) ^ 3) := by
        rw [mul_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal]
  have hmeas_in : μH[(3 : ℝ)] (phi m ⁻¹' {0} ∩ Kin) ≤
      ENNReal.ofReal (2 * (10 * B * scaleM m) ^ 3) := by
    calc μH[(3 : ℝ)] (phi m ⁻¹' {0} ∩ Kin)
        ≤ μH[(3 : ℝ)] (graphMap m 1 '' Bin ∪ graphMap m (-1) '' Bin) := measure_mono hin_sub
      _ ≤ μH[(3 : ℝ)] (graphMap m 1 '' Bin) + μH[(3 : ℝ)] (graphMap m (-1) '' Bin) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ((10 * B * scaleM m) ^ 3) + ENNReal.ofReal ((10 * B * scaleM m) ^ 3) :=
          add_le_add (hgraph_meas 1) (hgraph_meas (-1))
      _ = ENNReal.ofReal (2 * (10 * B * scaleM m) ^ 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hmeas_set_in : MeasurableSet (phi m ⁻¹' {0} ∩ Kin) :=
    (isClosed_singleton.preimage (contDiff_phi m).continuous).measurableSet.inter
      (isClosed_le contDiff_rSq.continuous continuous_const).measurableSet
  have hpartB : ∫⁻ x in phi m ⁻¹' {0} ∩ Kin,
      ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature (phi m) x) ∂μH[(3 : ℝ)] ≤ C_in := by
    set M := scaleM m
    calc ∫⁻ x in phi m ⁻¹' {0} ∩ Kin,
          ENNReal.ofReal (OMA.S_mo_503862.absGaussCurvature (phi m) x) ∂μH[(3 : ℝ)]
        ≤ ∫⁻ _ in phi m ⁻¹' {0} ∩ Kin,
          ENNReal.ofReal (384 * B ^ 3 * (M ^ 5)⁻¹) ∂μH[(3 : ℝ)] := by
            refine setLIntegral_mono' hmeas_set_in fun x ⟨hx0, hxin⟩ => ?_
            refine ENNReal.ofReal_le_ofReal ?_
            exact (absGaussCurvature_phi_le_det_hessian m (lt_of_le_of_lt hxin (by norm_num)) hx0).trans
              (det_hessian_corr_le hB1 hB m (proj3L x))
      _ = ENNReal.ofReal (384 * B ^ 3 * (M ^ 5)⁻¹) * μH[(3 : ℝ)] (phi m ⁻¹' {0} ∩ Kin) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (384 * B ^ 3 * (M ^ 5)⁻¹) * ENNReal.ofReal (2 * (10 * B * M) ^ 3) := by
          gcongr
      _ = ENNReal.ofReal (384 * B ^ 3 * (M ^ 5)⁻¹ * (2 * (10 * B * M) ^ 3)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ C_in := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hMne : M ≠ 0 := hMpos.ne'
          have heq : 384 * B ^ 3 * (M ^ 5)⁻¹ * (2 * (10 * B * M) ^ 3) =
              2 * (384 * B ^ 3) * (10 * B) ^ 3 * (M ^ 2)⁻¹ := by
            field_simp [hMne]
          rw [heq]
          have hinv : (M ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hM1)
          have hc_nonneg : 0 ≤ 2 * (384 * B ^ 3) * (10 * B) ^ 3 := by positivity
          nlinarith
  exact h1.trans (add_le_add hpartA hpartB)

/-! ### Section 6: Lower bound `μH[3] (phi m ⁻¹' {0}) → ∞` via 1-Lipschitz projection of oscillation strips -/

lemma hausdorffMeasure_phi_ge (m : ℕ) :
    ENNReal.ofReal (scaleM m / 400000) ≤ μH[(3 : ℝ)] (phi m ⁻¹' {0}) := by
  set M := scaleM m
  have hM4 : 4 ≤ M := four_le_scaleM m
  have hMpos : 0 < M := scaleM_pos m
  have hM8_pos : 0 < M ^ 8 := pow_pos hMpos 8
  have hM8_eq : (M ^ 8 : ℝ) = (((m + 4) ^ 8 : ℕ) : ℝ) := by
    unfold M scaleM; push_cast; rfl
  let N : ℕ := (m + 4) ^ 8 / 1000
  have hN_ge : M ^ 8 / 2000 ≤ (N : ℝ) := by
    have hge : 2000 ≤ (m + 4) ^ 8 := by
      have : 4 ^ 8 ≤ (m + 4) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      omega
    have hdiv : (m + 4) ^ 8 ≤ 2000 * N := by
      have h1 : (m + 4) ^ 8 < 1000 * (N + 1) := by dsimp only [N]; omega
      have h2 : 1 ≤ N := by dsimp only [N]; omega
      omega
    have hcast : (((m + 4) ^ 8 : ℕ) : ℝ) ≤ 2000 * (N : ℝ) := by exact_mod_cast hdiv
    rw [← hM8_eq] at hcast
    linarith
  have hN_le : (N : ℝ) ≤ M ^ 8 / 1000 := by
    have h1 : 1000 * N ≤ (m + 4) ^ 8 := by dsimp only [N]; omega
    have hcast : 1000 * (N : ℝ) ≤ (((m + 4) ^ 8 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [← hM8_eq] at hcast
    linarith
  let I (j : Fin N) : Set ℝ :=
    Icc (((4 * (j.1 : ℝ) - 1 / 2) * Real.pi) / M ^ 8)
        (((4 * (j.1 : ℝ) + 1 / 2) * Real.pi) / M ^ 8)
  have hI_sub : ∀ j : Fin N, I j ⊆ Icc (-1 / 40 : ℝ) (1 / 40) := by
    intro j x ⟨hx1, hx2⟩
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_le : Real.pi < 4 := Real.pi_lt_four
    have hM8_ge : (65536 : ℝ) ≤ M ^ 8 := by
      have : (4 : ℝ) ^ 8 ≤ M ^ 8 := pow_le_pow_left₀ (by norm_num) hM4 8
      norm_num at this ⊢; exact this
    constructor
    · have hlo : (-1 / 40 : ℝ) ≤ ((-1 / 2) * Real.pi) / M ^ 8 := by
        rw [le_div_iff₀ hM8_pos]; nlinarith
      have hj0 : 0 ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
      have hmon : ((-1 / 2) * Real.pi) / M ^ 8 ≤ ((4 * (j.1 : ℝ) - 1 / 2) * Real.pi) / M ^ 8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpi_pos.le) hM8_pos.le
      linarith
    · have hj_lt : (j.1 : ℝ) ≤ (N : ℝ) := le_of_lt (Nat.cast_lt.mpr j.2)
      have hhi : ((4 * (j.1 : ℝ) + 1 / 2) * Real.pi) / M ^ 8 ≤ 1 / 40 := by
        rw [div_le_iff₀ hM8_pos]
        have h1 : 4 * (j.1 : ℝ) + 1 / 2 ≤ 4 * (M ^ 8 / 1000) + 1 / 2 := by linarith
        nlinarith
      linarith
  have hI_disj : Pairwise fun j₁ j₂ : Fin N => Disjoint (I j₁) (I j₂) := by
    intro j₁ j₂ hne
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h.symm)))).symm
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hlt_end : ((4 * (j₁.1 : ℝ) + 1 / 2) * Real.pi) / M ^ 8 <
        ((4 * (j₂.1 : ℝ) - 1 / 2) * Real.pi) / M ^ 8 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos) hM8_pos
    linarith [hx1.2, hx2.1]
  let Box (j : Fin N) : Set R3 :=
    Set.pi Set.univ fun i : Fin 3 => if i = 0 then I j else Icc (-1 / 40 : ℝ) (1 / 40)
  let S (j : Fin N) : Set E4 := graphMap m 1 '' Box j
  have hS_sub : ∀ j : Fin N, S j ⊆ phi m ⁻¹' {0} := by
    intro j x hx
    obtain ⟨y, hyB, rfl⟩ := hx
    have hy0 : y 0 ∈ Icc (-1 / 40 : ℝ) (1 / 40) := hI_sub j (by simpa [Box] using hyB 0 (mem_univ 0))
    have hy1 : y 1 ∈ Icc (-1 / 40 : ℝ) (1 / 40) := by simpa [Box] using hyB 1 (mem_univ 1)
    have hy2 : y 2 ∈ Icc (-1 / 40 : ℝ) (1 / 40) := by simpa [Box] using hyB 2 (mem_univ 2)
    have hsq : rSq3 y ≤ 1 / 400 := by
      unfold rSq3
      have h0 : (y 0) ^ 2 ≤ (1 / 40) ^ 2 := by nlinarith [hy0.1, hy0.2]
      have h1 : (y 1) ^ 2 ≤ (1 / 40) ^ 2 := by nlinarith [hy1.1, hy1.2]
      have h2 : (y 2) ^ 2 ≤ (1 / 40) ^ 2 := by nlinarith [hy2.1, hy2.2]
      linarith
    have hproj : proj3L (graphMap m 1 y) = y := by
      ext i; fin_cases i <;> rfl
    have hx3 : (graphMap m 1 y) 3 = c1 + corr m y := by
      show 1 * c1 + corr m y = c1 + corr m y; ring
    simp only [mem_preimage, mem_singleton_iff, phi, pillbox, rSq, hproj, hx3]
    rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_add]
    have hsub : (c1 + corr m y - corr m y) ^ 2 - 1 / 16 = 1 / 16 := by
      have := c1_sq; linarith
    rw [hsub]; unfold c0; ring
  have hS_meas : ∀ j : Fin N, MeasurableSet (S j) := by
    intro j
    have hBcomp : IsCompact (Box j) := by
      refine isCompact_univ_pi fun i => ?_
      split_ifs <;> exact isCompact_Icc
    have hcont : Continuous (graphMap m 1) := by
      have hcoord : ∀ k : Fin 4, Continuous (fun y : R3 => (graphMap m 1 y) k) := by
        intro k; fin_cases k
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_apply 2
        · show Continuous (fun y : R3 => 1 * c1 + corr m y)
          exact continuous_const.add (contDiff_corr m).continuous
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi hcoord)
    exact (hBcomp.image hcont).isClosed.measurableSet
  have hS_disj : Pairwise fun j₁ j₂ : Fin N => Disjoint (S j₁) (S j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨y₁, hy₁, rfl⟩ := hx1
    obtain ⟨y₂, hy₂, heq⟩ := hx2
    have hy0 : y₁ 0 = y₂ 0 := by
      have := congr_arg (fun z : E4 => z 0) heq.symm
      exact this
    have h1 : y₁ 0 ∈ I j₁ := by simpa [Box] using hy₁ 0 (mem_univ 0)
    have h2 : y₁ 0 ∈ I j₂ := by rw [hy0]; simpa [Box] using hy₂ 0 (mem_univ 0)
    exact Set.disjoint_left.mp (hI_disj hne) h1 h2
  let Target : Set R3 :=
    Set.pi Set.univ fun i : Fin 3 =>
      if i = 2 then Icc (c1 - amp m) (c1 + amp m) else Icc (-1 / 40 : ℝ) (1 / 40)
  have hTarget_sub : ∀ j : Fin N, Target ⊆ projLast3 '' S j := by
    intro j z hz
    have hz0 : z 0 ∈ Icc (-1 / 40 : ℝ) (1 / 40) := by simpa [Target] using hz 0 (mem_univ 0)
    have hz1 : z 1 ∈ Icc (-1 / 40 : ℝ) (1 / 40) := by simpa [Target] using hz 1 (mem_univ 1)
    have hz2 : z 2 ∈ Icc (c1 - amp m) (c1 + amp m) := by simpa [Target] using hz 2 (mem_univ 2)
    set s : ℝ := (z 2 - c1) / amp m
    have hs_mem : s ∈ Icc (-1 : ℝ) 1 := by
      have ha := amp_pos m
      constructor
      · rw [le_div_iff₀ ha]; linarith [hz2.1]
      · rw [div_le_iff₀ ha]; linarith [hz2.2]
    set t : ℝ := Real.arcsin s
    have ht_mem : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := Real.arcsin_mem_Icc s
    set y0 : ℝ := (4 * (j.1 : ℝ) * Real.pi + t) / M ^ 8
    have hy0_mem : y0 ∈ I j := by
      constructor
      · exact div_le_div_of_nonneg_right (by linarith [ht_mem.1]) hM8_pos.le
      · exact div_le_div_of_nonneg_right (by linarith [ht_mem.2]) hM8_pos.le
    let y : R3 := fun i => match i with | ⟨0, _⟩ => y0 | ⟨1, _⟩ => z 0 | ⟨2, _⟩ => z 1
    have hyB : y ∈ Box j := by
      intro i _; fin_cases i
      · simpa [Box, y] using hy0_mem
      · simpa [Box, y] using hz0
      · simpa [Box, y] using hz1
    have hy_rSq : rSq3 y ≤ 1 / 400 := by
      have hy0' := hI_sub j hy0_mem
      show y0 ^ 2 + (z 0) ^ 2 + (z 1) ^ 2 ≤ 1 / 400
      have h0 : y0 ^ 2 ≤ (1 / 40) ^ 2 := by nlinarith [hy0'.1, hy0'.2]
      have h1 : (z 0) ^ 2 ≤ (1 / 40) ^ 2 := by nlinarith [hz0.1, hz0.2]
      have h2 : (z 1) ^ 2 ≤ (1 / 40) ^ 2 := by nlinarith [hz1.1, hz1.2]
      linarith
    have hcorr_y : corr m y = z 2 - c1 := by
      unfold corr
      rw [bump_eq_one hy_rSq, mul_one]
      have harg : freq m * y 0 = t + (2 * j.1 : ℕ) * (2 * Real.pi) := by
        change M ^ 8 * ((4 * (j.1 : ℝ) * Real.pi + t) / M ^ 8) = _
        rw [mul_div_cancel₀ _ hM8_pos.ne']
        push_cast; ring
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hs_mem.1 hs_mem.2]
      dsimp only [s]
      exact mul_div_cancel₀ _ (amp_pos m).ne'
    refine ⟨graphMap m 1 y, ⟨y, hyB, rfl⟩, ?_⟩
    ext i; fin_cases i
    · rfl
    · rfl
    · show 1 * c1 + corr m y = z 2
      rw [hcorr_y]; ring
  have hTarget_meas : μH[(3 : ℝ)] Target = ENNReal.ofReal (amp m / 200) := by
    have hpi : (μH[(3 : ℝ)] : Measure R3) = volume := by
      simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 3))
    rw [hpi, volume_pi_pi, Fin.prod_univ_three]
    simp only [Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte, Real.volume_Icc]
    have ha := (amp_pos m).le
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hS_ge : ∀ j : Fin N, ENNReal.ofReal (amp m / 200) ≤ μH[(3 : ℝ)] (S j) := by
    intro j
    calc ENNReal.ofReal (amp m / 200)
        = μH[(3 : ℝ)] Target := hTarget_meas.symm
      _ ≤ μH[(3 : ℝ)] (projLast3 '' S j) := measure_mono (hTarget_sub j)
      _ ≤ (1 : ℝ≥0∞) ^ (3 : ℝ) * μH[(3 : ℝ)] (S j) := by
          simpa using lipschitzWith_projLast3.hausdorffMeasure_image_le (d := 3) (by norm_num) (S j)
      _ = μH[(3 : ℝ)] (S j) := by simp
  have hunion_sub : (⋃ j ∈ (Finset.univ : Finset (Fin N)), S j) ⊆ phi m ⁻¹' {0} :=
    iUnion₂_subset fun j _ => hS_sub j
  have hdisj_fin : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint S :=
    fun j₁ _ j₂ _ hne => hS_disj hne
  calc ENNReal.ofReal (M / 400000)
      ≤ ENNReal.ofReal ((N : ℝ) * (amp m / 200)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : M ^ 8 / 2000 * (amp m / 200) = M / 400000 := by
          have := amp_mul_freq m; unfold freq at this
          calc M ^ 8 / 2000 * (amp m / 200) = (amp m * M ^ 8) / 400000 := by ring
            _ = M / 400000 := by rw [this]
        rw [← h1]
        exact mul_le_mul_of_nonneg_right hN_ge (by positivity [amp_pos m])
    _ = (N : ℝ≥0∞) * ENNReal.ofReal (amp m / 200) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    _ = ∑ _j : Fin N, ENNReal.ofReal (amp m / 200) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j : Fin N, μH[(3 : ℝ)] (S j) := Finset.sum_le_sum fun j _ => hS_ge j
    _ = μH[(3 : ℝ)] (⋃ j ∈ (Finset.univ : Finset (Fin N)), S j) :=
        (measure_biUnion_finset hdisj_fin fun j _ => hS_meas j).symm
    _ ≤ μH[(3 : ℝ)] (phi m ⁻¹' {0}) := measure_mono hunion_sub

end OMA.Disproof_mo_503862

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503862.main) := by
  intro hmain
  obtain ⟨C, hC_lt, hC_bound⟩ := OMA.Disproof_mo_503862.exists_uniform_curvature_bound
  obtain ⟨A, hA_lt, hA_bound⟩ := hmain 4 C hC_lt
  obtain ⟨m, hm⟩ := exists_nat_gt (400000 * A.toReal)
  have hA_le := hA_bound (OMA.Disproof_mo_503862.phi m)
    (OMA.Disproof_mo_503862.contDiff_phi m)
    (fun x hx => OMA.Disproof_mo_503862.phi_fderiv_ne_zero m hx)
    (OMA.Disproof_mo_503862.phi_zero_subset_closedBall m)
    (by
      have h3 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
      rw [h3]
      exact hC_bound m)
  have h3 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  rw [h3] at hA_le
  have hge := OMA.Disproof_mo_503862.hausdorffMeasure_phi_ge m
  have hle : ENNReal.ofReal (OMA.Disproof_mo_503862.scaleM m / 400000) ≤ A := hge.trans hA_le
  have hlt : A < ENNReal.ofReal (OMA.Disproof_mo_503862.scaleM m / 400000) := by
    rw [← ENNReal.ofReal_toReal hA_lt.ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity [OMA.Disproof_mo_503862.scaleM_pos m])).mpr ?_
    unfold OMA.Disproof_mo_503862.scaleM
    linarith
  exact not_le_of_gt hlt hle
