import OMAStatements.S_mo_472744
import Mathlib

namespace OMA.Proof_mo_472744

noncomputable section

open OMA.S_mo_472744

section Part1_AlgebraAndCancellation

variable {X : Type} [TopologicalSpace X]

private def mkW2 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Weights 2 :=
  ⟨![1 - t, t], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_two]⟩

private def mkW3 (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hsum : a + b + d = 1) : Weights 3 :=
  ⟨![a, b, d], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [*]
    · simp [Fin.sum_univ_three, hsum]⟩

private def mkW4 (a b d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hsum : a + b + d + e = 1) : Weights 4 :=
  ⟨![a, b, d, e], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [*]
    · simp [Fin.sum_univ_four, hsum]⟩

private def mix (c : ConvexOperations X) (t : Set.Icc (0 : ℝ) 1) (x y : X) : X :=
  c.combine 2 (mkW2 t.1 t.2.1 t.2.2) ![x, y]

private lemma mix_congr (c : ConvexOperations X) {s t : Set.Icc (0 : ℝ) 1}
    (h : s.1 = t.1) (x y : X) : mix c s x y = mix c t x y := by
  have hs : s = t := Subtype.ext h
  subst hs
  rfl

private lemma mix_zero (c : ConvexOperations X) (t : Set.Icc (0 : ℝ) 1)
    (ht : t.1 = 0) (x y : X) : mix c t x y = x := by
  have h1 : (mkW2 t.1 t.2.1 t.2.2).val 0 = 1 := by simp [mkW2, ht]
  simpa [mix] using c.endpoint (mkW2 t.1 t.2.1 t.2.2) ![x, y] h1

private lemma mix_symm (c : ConvexOperations X) (t : Set.Icc (0 : ℝ) 1) (x y : X) :
    mix c t x y = mix c ⟨1 - t.1, by linarith [t.2.2], by linarith [t.2.1]⟩ y x := by
  have hp := c.permute 2 (Equiv.swap (0 : Fin 2) 1)
    (mkW2 t.1 t.2.1 t.2.2)
    (mkW2 (1 - t.1) (by linarith [t.2.2]) (by linarith [t.2.1]))
    ![x, y] (by
      intro i
      fin_cases i <;> simp [mkW2])
  have hcomp : (![x, y] : Fin 2 → X) ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    funext i
    fin_cases i <;> simp
  rw [hcomp] at hp
  exact hp.symm

private lemma mix_one (c : ConvexOperations X) (t : Set.Icc (0 : ℝ) 1)
    (ht : t.1 = 1) (x y : X) : mix c t x y = y := by
  rw [mix_symm]
  exact mix_zero c _ (by simp [ht]) y x

private lemma mix_self (c : ConvexOperations X) (t : Set.Icc (0 : ℝ) 1) (x : X) :
    mix c t x x = x := by
  have hfun : (![x, x] : Fin 2 → X) = fun _ => x := by
    funext i
    fin_cases i <;> rfl
  rw [mix, hfun]
  exact c.idempotent _ x

private lemma continuous_mix (c : ConvexOperations X) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × X × X => mix c p.1 p.2.1 p.2.2) := by
  have h1 : Continuous (fun p : Set.Icc (0 : ℝ) 1 × X × X =>
      (mkW2 p.1.1 p.1.2.1 p.1.2.2, (![p.2.1, p.2.2] : Fin 2 → X))) := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i => ?_
      fin_cases i
      · change Continuous (fun p : Set.Icc (0 : ℝ) 1 × X × X => 1 - p.1.1)
        exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
      · change Continuous (fun p : Set.Icc (0 : ℝ) 1 × X × X => p.1.1)
        exact continuous_subtype_val.comp continuous_fst
    · refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
  exact (c.continuous_combine 2 le_rfl).comp h1

private lemma combine3_eq_mix_left (c : ConvexOperations X) (a b d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hsum : a + b + d = 1)
    (hab : 0 < a + b) (x y z : X) :
    c.combine 3 (mkW3 a b d ha hb hd hsum) ![x, y, z] =
      mix c ⟨d, hd, by linarith⟩
        (mix c ⟨b / (a + b), div_nonneg hb hab.le, (div_le_one hab).2 (by linarith)⟩ x y) z := by
  have hfl := c.flatten 2
    (mkW2 d hd (by linarith))
    (mkW2 (b / (a + b)) (div_nonneg hb hab.le) ((div_le_one hab).2 (by linarith)))
    (mkW3 a b d ha hb hd hsum)
    ![x, y] z
    (by
      intro i
      have h1d : 1 - d = a + b := by linarith
      fin_cases i
      · simp [mkW2, mkW3, h1d]
        field_simp [hab.ne']
        ring
      · simp [mkW2, mkW3, h1d]
        field_simp [hab.ne'])
    (by simp [mkW2, mkW3])
  have hsnoc : Fin.snoc (![x, y] : Fin 2 → X) z = ![x, y, z] := by
    funext i
    fin_cases i <;> rfl
  rw [hsnoc] at hfl
  exact hfl.symm

private lemma combine3_eq_mix_right (c : ConvexOperations X) (a b d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hsum : a + b + d = 1)
    (hbd : 0 < b + d) (x y z : X) :
    c.combine 3 (mkW3 a b d ha hb hd hsum) ![x, y, z] =
      mix c ⟨b + d, by linarith, by linarith⟩ x
        (mix c ⟨d / (b + d), div_nonneg hd hbd.le, (div_le_one hbd).2 (by linarith)⟩ y z) := by
  have hperm := c.permute 3 (Equiv.swap (0 : Fin 3) 2)
    (mkW3 a b d ha hb hd hsum)
    (mkW3 d b a hd hb ha (by linarith))
    ![x, y, z] (by
      intro i
      fin_cases i <;> simp [mkW3, Equiv.swap_apply_def])
  have hcomp : (![x, y, z] : Fin 3 → X) ∘ Equiv.swap (0 : Fin 3) 2 = ![z, y, x] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hcomp] at hperm
  rw [← hperm]
  rw [combine3_eq_mix_left c d b a hd hb ha (by linarith) (by linarith) z y x]
  rw [mix_symm]
  have h1 : (⟨1 - a, by linarith, by linarith⟩ : Set.Icc (0 : ℝ) 1).1 =
      (⟨b + d, by linarith, by linarith⟩ : Set.Icc (0 : ℝ) 1).1 := by
    dsimp; linarith
  refine Eq.trans (mix_congr c h1 x _) ?_
  congr 1
  rw [mix_symm]
  refine mix_congr c ?_ y z
  dsimp
  have hdb : d + b ≠ 0 := by linarith
  field_simp [hbd.ne', hdb]
  ring

private lemma combine3_zero_mid (c : ConvexOperations X) (a d : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hsum : a + d = 1) (x y z : X) :
    c.combine 3 (mkW3 a 0 d ha le_rfl hd (by linarith)) ![x, y, z] =
      mix c ⟨d, hd, by linarith⟩ x z := by
  by_cases ha0 : 0 < a
  · rw [combine3_eq_mix_left c a 0 d ha le_rfl hd (by linarith) (by linarith) x y z]
    congr 1
    exact mix_zero c _ (by simp) x y
  · have ha' : a = 0 := le_antisymm (not_lt.1 ha0) ha
    have hd' : d = 1 := by linarith
    rw [combine3_eq_mix_right c a 0 d ha le_rfl hd (by linarith) (by linarith) x y z]
    rw [mix_one c _ (by dsimp; linarith), mix_one c _ (by dsimp; simp [hd']),
      mix_one c _ (by dsimp; simp [hd'])]

private lemma combine3_zero_first (c : ConvexOperations X) (b d : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hsum : b + d = 1) (x y z : X) :
    c.combine 3 (mkW3 0 b d le_rfl hb hd (by linarith)) ![x, y, z] =
      mix c ⟨d, hd, by linarith⟩ y z := by
  have hperm := c.permute 3 (Equiv.swap (0 : Fin 3) 1)
    (mkW3 0 b d le_rfl hb hd (by linarith))
    (mkW3 b 0 d hb le_rfl hd (by linarith))
    ![x, y, z] (by
      intro i
      fin_cases i <;> simp [mkW3, Equiv.swap_apply_def])
  have hcomp : (![x, y, z] : Fin 3 → X) ∘ Equiv.swap (0 : Fin 3) 1 = ![y, x, z] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hcomp] at hperm
  rw [← hperm]
  exact combine3_zero_mid c b d hb hd hsum y x z

private lemma mix_mix_right (c : ConvexOperations X) (s t : Set.Icc (0 : ℝ) 1) (x y : X) :
    mix c s (mix c t x y) y =
      mix c ⟨1 - (1 - s.1) * (1 - t.1),
        by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2],
        by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩ x y := by
  have ha : 0 ≤ (1 - s.1) * (1 - t.1) := mul_nonneg (by linarith [s.2.2]) (by linarith [t.2.2])
  have hb : 0 ≤ (1 - s.1) * t.1 := mul_nonneg (by linarith [s.2.2]) t.2.1
  have hsum : (1 - s.1) * (1 - t.1) + (1 - s.1) * t.1 + s.1 = 1 := by ring
  have hfl := c.flatten 2
    (mkW2 s.1 s.2.1 s.2.2) (mkW2 t.1 t.2.1 t.2.2)
    (mkW3 ((1 - s.1) * (1 - t.1)) ((1 - s.1) * t.1) s.1 ha hb s.2.1 hsum)
    ![x, y] y
    (by intro i; fin_cases i <;> simp [mkW2, mkW3])
    (by simp [mkW2, mkW3])
  have hsnoc : Fin.snoc (![x, y] : Fin 2 → X) y = ![x, y, y] := by
    funext i; fin_cases i <;> rfl
  rw [hsnoc] at hfl
  have hstart : mix c s (mix c t x y) y =
      c.combine 3 (mkW3 ((1 - s.1) * (1 - t.1)) ((1 - s.1) * t.1) s.1 ha hb s.2.1 hsum)
        ![x, y, y] := hfl
  rw [hstart]
  by_cases hbd : 0 < (1 - s.1) * t.1 + s.1
  · rw [combine3_eq_mix_right c _ _ _ ha hb s.2.1 hsum hbd x y y]
    rw [mix_self]
    refine mix_congr c (by dsimp; ring) x y
  · have hb0 : (1 - s.1) * t.1 = 0 := by linarith [s.2.1]
    have hs0 : s.1 = 0 := by linarith [s.2.1]
    have ht0 : t.1 = 0 := by
      rcases mul_eq_zero.1 hb0 with h | h
      · linarith
      · exact h
    have hw : mkW3 ((1 - s.1) * (1 - t.1)) ((1 - s.1) * t.1) s.1 ha hb s.2.1 hsum =
        mkW3 ((1 - s.1) * (1 - t.1)) 0 s.1 ha le_rfl s.2.1 (by linarith) := by
      apply Subtype.ext; funext i; fin_cases i <;> simp [mkW3, hb0]
    rw [hw, combine3_zero_mid c _ _ ha s.2.1 (by linarith) x y y]
    rw [mix_zero c _ hs0, mix_zero c _ (by dsimp; simp [hs0, ht0])]

private lemma mix_assoc (c : ConvexOperations X) (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (x y z : X) :
    mix c ⟨t / (r + s + t), div_nonneg ht.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      (mix c ⟨s / (r + s), div_nonneg hs.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩ x y) z =
    mix c ⟨(s + t) / (r + s + t), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩
      x (mix c ⟨t / (s + t), div_nonneg ht.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩ y z) := by
  have hN : 0 < r + s + t := by linarith
  have ha : 0 ≤ r / (r + s + t) := div_nonneg hr.le hN.le
  have hb : 0 ≤ s / (r + s + t) := div_nonneg hs.le hN.le
  have hd : 0 ≤ t / (r + s + t) := div_nonneg ht.le hN.le
  have hsum : r / (r + s + t) + s / (r + s + t) + t / (r + s + t) = 1 := by
    field_simp [hN.ne']
  have hL := combine3_eq_mix_left c (r / (r + s + t)) (s / (r + s + t)) (t / (r + s + t))
    ha hb hd hsum (by positivity) x y z
  have hR := combine3_eq_mix_right c (r / (r + s + t)) (s / (r + s + t)) (t / (r + s + t))
    ha hb hd hsum (by positivity) x y z
  have h1 : (s / (r + s + t)) / (r / (r + s + t) + s / (r + s + t)) = s / (r + s) := by
    field_simp [hN.ne', (show r + s ≠ 0 by linarith)]
  have h2 : s / (r + s + t) + t / (r + s + t) = (s + t) / (r + s + t) := by
    field_simp [hN.ne']
  have h3 : (t / (r + s + t)) / (s / (r + s + t) + t / (r + s + t)) = t / (s + t) := by
    field_simp [hN.ne', (show s + t ≠ 0 by linarith)]
  calc
    _ = c.combine 3 (mkW3 (r / (r + s + t)) (s / (r + s + t)) (t / (r + s + t)) ha hb hd hsum) ![x, y, z] := by
        rw [hL]; congr 1; exact mix_congr c (by dsimp; exact h1.symm) x y
    _ = mix c ⟨(s + t) / (r + s + t), div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩
          x (mix c ⟨t / (s + t), div_nonneg ht.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩ y z) := by
        rw [hR]
        have hstep1 := mix_congr c (s := ⟨s / (r + s + t) + t / (r + s + t), by positivity, by linarith⟩)
          (t := ⟨(s + t) / (r + s + t), div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).2 (by linarith)⟩)
          (by dsimp; exact h2) x
          (mix c ⟨(t / (r + s + t)) / (s / (r + s + t) + t / (r + s + t)),
            div_nonneg hd (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩ y z)
        rw [hstep1]
        congr 1
        exact mix_congr c (by dsimp; exact h3) y z

private lemma combine4_dup_01 (c : ConvexOperations X) (a b d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hsum : a + b + d + e = 1)
    (x y z : X) :
    c.combine 4 (mkW4 a b d e ha hb hd he hsum) ![x, x, y, z] =
      c.combine 3 (mkW3 (a + b) d e (by linarith) hd he (by linarith)) ![x, y, z] := by
  by_cases he1 : e = 1
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hd0 : d = 0 := by linarith
    have hfl4 := c.flatten 3 (mkW2 1 zero_le_one le_rfl)
      (mkW3 1 0 0 zero_le_one le_rfl le_rfl (by norm_num))
      (mkW4 a b d e ha hb hd he hsum) ![x, x, y] z
      (by intro i; fin_cases i <;> simp [mkW2, mkW3, mkW4, ha0, hb0, hd0])
      (by simp [mkW2, mkW4, he1])
    have hfl3 := c.flatten 2 (mkW2 1 zero_le_one le_rfl)
      (mkW2 0 le_rfl zero_le_one)
      (mkW3 (a + b) d e (by linarith) hd he (by linarith)) ![x, y] z
      (by intro i; fin_cases i <;> simp [mkW2, mkW3, ha0, hb0, hd0])
      (by simp [mkW2, mkW3, he1])
    have hs4 : Fin.snoc (![x, x, y] : Fin 3 → X) z = ![x, x, y, z] := by
      funext i; fin_cases i <;> rfl
    have hs3 : Fin.snoc (![x, y] : Fin 2 → X) z = ![x, y, z] := by
      funext i; fin_cases i <;> rfl
    rw [hs4] at hfl4; rw [hs3] at hfl3
    rw [← hfl4, ← hfl3]
    change mix c ⟨1, zero_le_one, le_rfl⟩ _ z = mix c ⟨1, zero_le_one, le_rfl⟩ _ z
    rw [mix_one c _ rfl, mix_one c _ rfl]
  · have h1e : 0 < 1 - e := by
      have : e ≤ 1 := by linarith
      exact sub_pos.2 (lt_of_le_of_ne this he1)
    have hsum3 : a / (1 - e) + b / (1 - e) + d / (1 - e) = 1 := by
      field_simp [h1e.ne']; linarith
    have hfl4 := c.flatten 3 (mkW2 e he (by linarith))
      (mkW3 (a / (1 - e)) (b / (1 - e)) (d / (1 - e))
        (div_nonneg ha h1e.le) (div_nonneg hb h1e.le) (div_nonneg hd h1e.le) hsum3)
      (mkW4 a b d e ha hb hd he hsum) ![x, x, y] z
      (by
        intro i; fin_cases i <;> simp [mkW2, mkW3, mkW4] <;> field_simp [h1e.ne'])
      (by simp [mkW2, mkW4])
    have hs4 : Fin.snoc (![x, x, y] : Fin 3 → X) z = ![x, x, y, z] := by
      funext i; fin_cases i <;> rfl
    rw [hs4] at hfl4
    rw [← hfl4]
    have hmid : c.combine 3 (mkW3 (a / (1 - e)) (b / (1 - e)) (d / (1 - e))
        (div_nonneg ha h1e.le) (div_nonneg hb h1e.le) (div_nonneg hd h1e.le) hsum3) ![x, x, y] =
        mix c ⟨d / (1 - e), div_nonneg hd h1e.le, (div_le_one h1e).2 (by linarith)⟩ x y := by
      by_cases hab : 0 < a / (1 - e) + b / (1 - e)
      · rw [combine3_eq_mix_left c _ _ _ _ _ _ hsum3 hab x x y, mix_self]
      · have ha0 : a / (1 - e) = 0 := by linarith [div_nonneg ha h1e.le, div_nonneg hb h1e.le]
        have hb0 : b / (1 - e) = 0 := by linarith [div_nonneg ha h1e.le, div_nonneg hb h1e.le]
        have hd1 : d / (1 - e) = 1 := by linarith
        rw [combine3_eq_mix_right c _ _ _ _ _ _ hsum3 (by linarith) x x y]
        rw [mix_one c _ (by dsimp; linarith), mix_one c _ (by dsimp; rw [hb0, hd1]; norm_num),
          mix_one c _ (by dsimp; exact hd1)]
    rw [hmid]
    have hfl3 := c.flatten 2 (mkW2 e he (by linarith))
      (mkW2 (d / (1 - e)) (div_nonneg hd h1e.le) ((div_le_one h1e).2 (by linarith)))
      (mkW3 (a + b) d e (by linarith) hd he (by linarith)) ![x, y] z
      (by
        intro i; fin_cases i <;> simp [mkW2, mkW3]
        · field_simp [h1e.ne']; linarith
        · field_simp [h1e.ne'])
      (by simp [mkW2, mkW3])
    have hs3 : Fin.snoc (![x, y] : Fin 2 → X) z = ![x, y, z] := by
      funext i; fin_cases i <;> rfl
    rw [hs3] at hfl3
    exact hfl3

private lemma combine3_shift_step (c : ConvexOperations X) (x y z : X)
    (a b δ Δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) (hΔ : 0 ≤ Δ)
    (hΔa : Δ ≤ a) (hsum : a + b + δ = 1)
    (hxy : mix c ⟨δ / (Δ + δ), div_nonneg hδ.le (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩ x z =
      mix c ⟨δ / (Δ + δ), div_nonneg hδ.le (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩ y z) :
    c.combine 3 (mkW3 a b δ ha hb hδ.le hsum) ![x, y, z] =
      c.combine 3 (mkW3 (a - Δ) (b + Δ) δ (by linarith) (by linarith) hδ.le (by linarith))
        ![x, y, z] := by
  have hΔδ : 0 < Δ + δ := by linarith
  have hfl_aux : ∀ w : X,
      c.combine 4 (mkW4 (a - Δ) b Δ δ (by linarith) hb hΔ hδ.le (by linarith)) ![x, y, w, z] =
        c.combine 3 (mkW3 (a - Δ) b (Δ + δ) (by linarith) hb hΔδ.le (by linarith))
          ![x, y, mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le,
            (div_le_one hΔδ).2 (by linarith)⟩ w z] := by
    intro w
    let σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3
    have hperm := c.permute 4 σ
      (mkW4 (a - Δ) b Δ δ (by linarith) hb hΔ hδ.le (by linarith))
      (mkW4 Δ δ (a - Δ) b hΔ hδ.le (by linarith) hb (by linarith))
      ![x, y, w, z] (by intro i; fin_cases i <;> simp [σ, mkW4, Equiv.swap_apply_def])
    have hcomp : (![x, y, w, z] : Fin 4 → X) ∘ σ = ![w, z, x, y] := by
      funext i; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
    rw [hcomp] at hperm
    rw [← hperm]
    have h1b : 0 < 1 - b := by linarith
    have hsum3 : Δ / (1 - b) + δ / (1 - b) + (a - Δ) / (1 - b) = 1 := by
      field_simp [h1b.ne']; linarith
    have hfl4 := c.flatten 3 (mkW2 b hb (by linarith))
      (mkW3 (Δ / (1 - b)) (δ / (1 - b)) ((a - Δ) / (1 - b))
        (div_nonneg hΔ h1b.le) (div_nonneg hδ.le h1b.le)
        (div_nonneg (by linarith) h1b.le) hsum3)
      (mkW4 Δ δ (a - Δ) b hΔ hδ.le (by linarith) hb (by linarith))
      ![w, z, x] y
      (by intro i; fin_cases i <;> simp [mkW2, mkW3, mkW4] <;> field_simp [h1b.ne'])
      (by simp [mkW2, mkW4])
    have hs4 : Fin.snoc (![w, z, x] : Fin 3 → X) y = ![w, z, x, y] := by
      funext i; fin_cases i <;> rfl
    rw [hs4] at hfl4
    rw [← hfl4]
    rw [combine3_eq_mix_left c _ _ _ _ _ _ hsum3 (by positivity) w z x]
    have hratio : (δ / (1 - b)) / (Δ / (1 - b) + δ / (1 - b)) = δ / (Δ + δ) := by
      field_simp [h1b.ne', hΔδ.ne']
    have hcongr := mix_congr c (s := ⟨(δ / (1 - b)) / (Δ / (1 - b) + δ / (1 - b)),
      div_nonneg (div_nonneg hδ.le h1b.le) (by positivity),
      (div_le_one (by positivity)).2 (by linarith [div_nonneg hΔ h1b.le])⟩)
      (t := ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le, (div_le_one hΔδ).2 (by linarith)⟩)
      (by dsimp; exact hratio) w z
    rw [hcongr]
    have hfl3 := c.flatten 2 (mkW2 b hb (by linarith))
      (mkW2 ((a - Δ) / (1 - b)) (div_nonneg (by linarith) h1b.le)
        ((div_le_one h1b).2 (by linarith)))
      (mkW3 (Δ + δ) (a - Δ) b hΔδ.le (by linarith) hb (by linarith))
      ![mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le, (div_le_one hΔδ).2 (by linarith)⟩ w z, x] y
      (by
        intro i; fin_cases i <;> simp [mkW2, mkW3]
        · field_simp [h1b.ne']; linarith
        · field_simp [h1b.ne'])
      (by simp [mkW2, mkW3])
    have hs3 : Fin.snoc (![mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le,
        (div_le_one hΔδ).2 (by linarith)⟩ w z, x] : Fin 2 → X) y =
        ![mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le,
        (div_le_one hΔδ).2 (by linarith)⟩ w z, x, y] := by
      funext i; fin_cases i <;> rfl
    rw [hs3] at hfl3
    have hmid : c.combine 2 (mkW2 b hb (by linarith))
        ![mix c ⟨(a - Δ) / (1 - b), div_nonneg (by linarith) h1b.le,
          (div_le_one h1b).2 (by linarith)⟩
          (mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le, (div_le_one hΔδ).2 (by linarith)⟩ w z) x, y] =
        c.combine 3 (mkW3 (Δ + δ) (a - Δ) b hΔδ.le (by linarith) hb (by linarith))
          ![mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le,
            (div_le_one hΔδ).2 (by linarith)⟩ w z, x, y] := hfl3
    rw [hmid]
    let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2
    have hperm3 := c.permute 3 τ
      (mkW3 (a - Δ) b (Δ + δ) (by linarith) hb hΔδ.le (by linarith))
      (mkW3 (Δ + δ) (a - Δ) b hΔδ.le (by linarith) hb (by linarith))
      ![x, y, mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le,
        (div_le_one hΔδ).2 (by linarith)⟩ w z]
      (by intro i; fin_cases i <;> simp [τ, mkW3, Equiv.swap_apply_def])
    have hcomp3 : (![x, y, mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le,
        (div_le_one hΔδ).2 (by linarith)⟩ w z] : Fin 3 → X) ∘ τ =
        ![mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le,
        (div_le_one hΔδ).2 (by linarith)⟩ w z, x, y] := by
      funext i; fin_cases i <;> simp [τ, Equiv.swap_apply_def]
    rw [hcomp3] at hperm3
    exact hperm3
  have hL : c.combine 4 (mkW4 (a - Δ) b Δ δ (by linarith) hb hΔ hδ.le (by linarith)) ![x, y, x, z] =
      c.combine 3 (mkW3 a b δ ha hb hδ.le hsum) ![x, y, z] := by
    have hperm := c.permute 4 (Equiv.swap (1 : Fin 4) 2)
      (mkW4 (a - Δ) b Δ δ (by linarith) hb hΔ hδ.le (by linarith))
      (mkW4 (a - Δ) Δ b δ (by linarith) hΔ hb hδ.le (by linarith))
      ![x, y, x, z] (by intro i; fin_cases i <;> simp [mkW4, Equiv.swap_apply_def])
    have hcomp : (![x, y, x, z] : Fin 4 → X) ∘ Equiv.swap (1 : Fin 4) 2 = ![x, x, y, z] := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hcomp] at hperm
    rw [← hperm, combine4_dup_01]
    congr 1
    apply Subtype.ext; funext i; fin_cases i <;> simp [mkW3]
  have hR : c.combine 4 (mkW4 (a - Δ) b Δ δ (by linarith) hb hΔ hδ.le (by linarith)) ![x, y, y, z] =
      c.combine 3 (mkW3 (a - Δ) (b + Δ) δ (by linarith) (by linarith) hδ.le (by linarith))
        ![x, y, z] := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2
    have hperm := c.permute 4 σ
      (mkW4 (a - Δ) b Δ δ (by linarith) hb hΔ hδ.le (by linarith))
      (mkW4 Δ b (a - Δ) δ hΔ hb (by linarith) hδ.le (by linarith))
      ![x, y, y, z] (by intro i; fin_cases i <;> simp [σ, mkW4, Equiv.swap_apply_def])
    have hcomp : (![x, y, y, z] : Fin 4 → X) ∘ σ = ![y, y, x, z] := by
      funext i; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
    rw [hcomp] at hperm
    rw [← hperm, combine4_dup_01]
    have hperm3 := c.permute 3 (Equiv.swap (0 : Fin 3) 1)
      (mkW3 (a - Δ) (b + Δ) δ (by linarith) (by linarith) hδ.le (by linarith))
      (mkW3 (Δ + b) (a - Δ) δ (by linarith) (by linarith) hδ.le (by linarith))
      ![x, y, z] (by intro i; fin_cases i <;> simp [mkW3, Equiv.swap_apply_def] <;> ring)
    have hcomp3 : (![x, y, z] : Fin 3 → X) ∘ Equiv.swap (0 : Fin 3) 1 = ![y, x, z] := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hcomp3] at hperm3
    exact hperm3
  calc
    c.combine 3 (mkW3 a b δ ha hb hδ.le hsum) ![x, y, z]
        = c.combine 4 (mkW4 (a - Δ) b Δ δ (by linarith) hb hΔ hδ.le (by linarith)) ![x, y, x, z] := hL.symm
    _ = c.combine 3 (mkW3 (a - Δ) b (Δ + δ) (by linarith) hb hΔδ.le (by linarith))
          ![x, y, mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le,
            (div_le_one hΔδ).2 (by linarith)⟩ x z] := hfl_aux x
    _ = c.combine 3 (mkW3 (a - Δ) b (Δ + δ) (by linarith) hb hΔδ.le (by linarith))
          ![x, y, mix c ⟨δ / (Δ + δ), div_nonneg hδ.le hΔδ.le,
            (div_le_one hΔδ).2 (by linarith)⟩ y z] := by rw [hxy]
    _ = c.combine 4 (mkW4 (a - Δ) b Δ δ (by linarith) hb hΔ hδ.le (by linarith)) ![x, y, y, z] := (hfl_aux y).symm
    _ = _ := hR

/-- Binary cancellation in any T2 continuous convex space. -/
private lemma mix_cancel_right [T2Space X] (c : ConvexOperations X)
    {t : Set.Icc (0 : ℝ) 1} (ht : t.1 < 1) {x y z : X}
    (h : mix c t x z = mix c t y z) : x = y := by
  by_cases ht0 : t.1 = 0
  · rw [mix_zero c t ht0, mix_zero c t ht0] at h
    exact h
  have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  have hu : 0 < 1 - t.1 := by linarith
  have hge : ∀ (t' : Set.Icc (0 : ℝ) 1), t.1 ≤ t'.1 → mix c t' x z = mix c t' y z := by
    intro t' htt'
    let s : Set.Icc (0 : ℝ) 1 := ⟨1 - (1 - t'.1) / (1 - t.1), by
      have : (1 - t'.1) / (1 - t.1) ≤ 1 := (div_le_one hu).2 (by linarith)
      linarith, by
      have : 0 ≤ (1 - t'.1) / (1 - t.1) := div_nonneg (by linarith [t'.2.2]) hu.le
      linarith⟩
    have hcalc : 1 - (1 - s.1) * (1 - t.1) = t'.1 := by
      simp only [s]
      field_simp [hu.ne']
      ring
    calc
      mix c t' x z = mix c s (mix c t x z) z := by
        rw [mix_mix_right]; exact mix_congr c (by dsimp; exact hcalc.symm) x z
      _ = mix c s (mix c t y z) z := by rw [h]
      _ = mix c t' y z := by
        rw [mix_mix_right]; exact mix_congr c (by dsimp; exact hcalc) y z
  have hall : ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1),
      mix c ⟨δ, hδ0.le, hδ1.le⟩ x z = mix c ⟨δ, hδ0.le, hδ1.le⟩ y z := by
    intro δ hδ0 hδ1
    let step : ℝ := (1 - t.1) / t.1 * δ
    have hstep : 0 < step := by positivity
    have hind : ∀ k : ℕ,
        let b : ℝ := min (1 - δ) ((k : ℝ) * step)
        c.combine 3 (mkW3 ((1 - δ) - b) b δ
          (sub_nonneg.2 (min_le_left _ _))
          (le_min (by linarith) (mul_nonneg (Nat.cast_nonneg k) hstep.le))
          hδ0.le (by ring)) ![x, y, z] =
        mix c ⟨δ, hδ0.le, hδ1.le⟩ x z := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul]
        have hm : min (1 - δ) 0 = 0 := min_eq_right (by linarith)
        have h1 : mkW3 ((1 - δ) - min (1 - δ) 0) (min (1 - δ) 0) δ
            (sub_nonneg.2 (min_le_left _ _)) (le_min (by linarith) le_rfl) hδ0.le (by ring) =
            mkW3 (1 - δ) 0 δ (by linarith) le_rfl hδ0.le (by ring) := by
          apply Subtype.ext; funext i; fin_cases i <;> simp [mkW3, hm]
        rw [h1]
        exact combine3_zero_mid c (1 - δ) δ (by linarith) hδ0.le (by ring) x y z
      | succ k ih =>
        dsimp only at ih ⊢
        set b0 : ℝ := min (1 - δ) ((k : ℝ) * step)
        set b1 : ℝ := min (1 - δ) (((k + 1 : ℕ) : ℝ) * step)
        set Δ : ℝ := b1 - b0
        have hb0_le_b1 : b0 ≤ b1 := by
          apply min_le_min_left
          have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          nlinarith
        have hΔ0 : 0 ≤ Δ := sub_nonneg.2 hb0_le_b1
        have hΔa : Δ ≤ (1 - δ) - b0 := by
          have : b1 ≤ 1 - δ := min_le_left _ _
          linarith
        have hΔstep : Δ ≤ step := by
          have h1 : b1 ≤ ((k + 1 : ℕ) : ℝ) * step := min_le_right _ _
          have h2 : ((k + 1 : ℕ) : ℝ) * step = (k : ℝ) * step + step := by push_cast; ring
          by_cases hcase : 1 - δ ≤ (k : ℝ) * step
          · have : b0 = 1 - δ := min_eq_left hcase
            have : b1 = 1 - δ := min_eq_left (by linarith)
            linarith
          · have : b0 = (k : ℝ) * step := min_eq_right (le_of_not_ge hcase)
            linarith
        have htle : t.1 ≤ δ / (Δ + δ) := by
          rw [le_div_iff₀ (by linarith)]
          have : t.1 * Δ ≤ t.1 * step := mul_le_mul_of_nonneg_left hΔstep htpos.le
          have hts : t.1 * step = (1 - t.1) * δ := by
            simp only [step]; field_simp [htpos.ne']
          linarith
        have hxy : mix c ⟨δ / (Δ + δ), div_nonneg hδ0.le (by linarith),
            (div_le_one (by linarith)).2 (by linarith)⟩ x z =
            mix c ⟨δ / (Δ + δ), div_nonneg hδ0.le (by linarith),
            (div_le_one (by linarith)).2 (by linarith)⟩ y z := hge _ htle
        have hshift := combine3_shift_step c x y z ((1 - δ) - b0) b0 δ Δ
          (sub_nonneg.2 (min_le_left _ _))
          (le_min (by linarith) (mul_nonneg (Nat.cast_nonneg k) hstep.le))
          hδ0 hΔ0 hΔa (by ring) hxy
        rw [← ih, hshift]
        congr 1
        apply Subtype.ext; funext i
        fin_cases i
        · simp only [mkW3, Fin.zero_eta, Matrix.cons_val_zero, Δ, b1]
          ring
        · simp only [mkW3, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Δ, b1]
          ring
        · simp [mkW3]
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 - δ) / step)
    have hk' : 1 - δ ≤ (k : ℝ) * step := by
      have := (div_lt_iff₀ hstep).1 hk
      linarith
    have hspec := hind k
    dsimp only at hspec
    have hm : min (1 - δ) ((k : ℝ) * step) = 1 - δ := min_eq_left hk'
    have h1 : mkW3 ((1 - δ) - min (1 - δ) ((k : ℝ) * step))
        (min (1 - δ) ((k : ℝ) * step)) δ
        (sub_nonneg.2 (min_le_left _ _))
        (le_min (by linarith) (mul_nonneg (Nat.cast_nonneg k) hstep.le))
        hδ0.le (by ring) =
        mkW3 0 (1 - δ) δ le_rfl (by linarith) hδ0.le (by ring) := by
      apply Subtype.ext; funext i; fin_cases i <;> simp [mkW3, hm]
    rw [h1] at hspec
    exact hspec.symm.trans (combine3_zero_first c (1 - δ) δ (by linarith) hδ0.le (by ring) x y z)
  let δseq : ℕ → Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨1 / ((n : ℝ) + 2), by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hlim : Filter.Tendsto δseq Filter.atTop (nhds (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) := by
    rw [tendsto_subtype_rng]
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have h2 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [δseq, one_div] using h2
  have hfx : Filter.Tendsto (fun n => mix c (δseq n) x z) Filter.atTop (nhds x) := by
    have hcont : Continuous (fun s : Set.Icc (0 : ℝ) 1 => mix c s x z) :=
      (continuous_mix c).comp (continuous_id.prodMk (continuous_const : Continuous fun _ : Set.Icc (0 : ℝ) 1 => (x, z)))
    have h := (hcont.tendsto ⟨0, le_rfl, zero_le_one⟩).comp hlim
    have h0 : mix c ⟨0, le_rfl, zero_le_one⟩ x z = x := mix_zero c ⟨0, le_rfl, zero_le_one⟩ rfl x z
    rw [h0] at h
    exact h
  have hfy : Filter.Tendsto (fun n => mix c (δseq n) y z) Filter.atTop (nhds y) := by
    have hcont : Continuous (fun s : Set.Icc (0 : ℝ) 1 => mix c s y z) :=
      (continuous_mix c).comp (continuous_id.prodMk (continuous_const : Continuous fun _ : Set.Icc (0 : ℝ) 1 => (y, z)))
    have h := (hcont.tendsto ⟨0, le_rfl, zero_le_one⟩).comp hlim
    have h0 : mix c ⟨0, le_rfl, zero_le_one⟩ y z = y := mix_zero c ⟨0, le_rfl, zero_le_one⟩ rfl y z
    rw [h0] at h
    exact h
  have heq : (fun n => mix c (δseq n) x z) = (fun n => mix c (δseq n) y z) := by
    funext n
    exact hall (1 / ((n : ℝ) + 2)) (by positivity) (by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [heq] at hfx
  exact tendsto_nhds_unique hfx hfy

end Part1_AlgebraAndCancellation

section Part2_StoneKneser

variable {X : Type} [TopologicalSpace X] [T2Space X]

private inductive PosCone (X : Type)
  | zero : PosCone X
  | ray (r : ℝ) (hr : 0 < r) (x : X) : PosCone X

private lemma PosCone.ray_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r = s)
    {x y : X} (hxy : x = y) : PosCone.ray r hr x = PosCone.ray s hs y := by
  subst h; subst hxy; rfl

private def coneAdd (c : ConvexOperations X) : PosCone X → PosCone X → PosCone X
  | .zero, b => b
  | a, .zero => a
  | .ray r hr x, .ray s hs y =>
      .ray (r + s) (by linarith)
        (mix c ⟨s / (r + s), div_nonneg hs.le (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩ x y)

private lemma coneAdd_zero_left (c : ConvexOperations X) (a : PosCone X) :
    coneAdd c .zero a = a := rfl

private lemma coneAdd_zero_right (c : ConvexOperations X) (a : PosCone X) :
    coneAdd c a .zero = a := by cases a <;> rfl

private lemma coneAdd_comm (c : ConvexOperations X) (a b : PosCone X) :
    coneAdd c a b = coneAdd c b a := by
  cases a with
  | zero => cases b <;> rfl
  | ray r hr x =>
    cases b with
    | zero => rfl
    | ray s hs y =>
      refine PosCone.ray_eq _ _ (add_comm r s) ?_
      rw [mix_symm]
      refine mix_congr c ?_ y x
      dsimp
      field_simp [(show r + s ≠ 0 by linarith), (show s + r ≠ 0 by linarith)]
      ring

private lemma coneAdd_assoc (c : ConvexOperations X) (a b d : PosCone X) :
    coneAdd c (coneAdd c a b) d = coneAdd c a (coneAdd c b d) := by
  cases a with
  | zero => rfl
  | ray r hr x =>
    cases b with
    | zero => rfl
    | ray s hs y =>
      cases d with
      | zero => rfl
      | ray t ht z =>
        refine PosCone.ray_eq _ _ (add_assoc r s t) ?_
        rw [mix_assoc c r s t hr hs ht x y z]
        refine mix_congr c ?_ x _
        dsimp
        rw [add_assoc]

private lemma coneAdd_cancel_right (c : ConvexOperations X) {a b d : PosCone X}
    (h : coneAdd c a d = coneAdd c b d) : a = b := by
  cases d with
  | zero => simpa [coneAdd_zero_right] using h
  | ray t ht z =>
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | ray s hs y =>
        simp only [coneAdd, PosCone.ray.injEq] at h
        linarith [h.1]
    | ray r hr x =>
      cases b with
      | zero =>
        simp only [coneAdd, PosCone.ray.injEq] at h
        linarith [h.1]
      | ray s hs y =>
        simp only [coneAdd, PosCone.ray.injEq] at h
        have hrs : r = s := by linarith [h.1]
        subst hrs
        have hlt : t / (r + t) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        have hxy : x = y := mix_cancel_right c hlt h.2
        subst hxy
        rfl

private def coneSmul (a : NNReal) : PosCone X → PosCone X
  | .zero => .zero
  | .ray r hr x => if ha : 0 < (a : ℝ) then .ray ((a : ℝ) * r) (mul_pos ha hr) x else .zero

private lemma coneSmul_zero_scalar (u : PosCone X) : coneSmul (0 : NNReal) u = .zero := by
  cases u <;> simp [coneSmul]

private lemma coneSmul_one_scalar (u : PosCone X) : coneSmul (1 : NNReal) u = u := by
  cases u with
  | zero => rfl
  | ray r hr x => simp [coneSmul]

private lemma coneSmul_zero_vec (a : NNReal) : coneSmul a (.zero : PosCone X) = .zero := rfl

private lemma coneSmul_mul (a b : NNReal) (u : PosCone X) :
    coneSmul (a * b) u = coneSmul a (coneSmul b u) := by
  cases u with
  | zero => rfl
  | ray r hr x =>
    by_cases ha : 0 < (a : ℝ) <;> by_cases hb : 0 < (b : ℝ)
    · have hab : 0 < ((a * b : NNReal) : ℝ) := mul_pos ha hb
      simp only [coneSmul, ha, hb, hab, ↓reduceDIte]
      exact PosCone.ray_eq _ _ (by simp [mul_assoc]) rfl
    · have hb0 : (b : ℝ) = 0 := le_antisymm (not_lt.1 hb) b.2
      have hab : ¬ 0 < ((a * b : NNReal) : ℝ) := by simp [hb0]
      simp only [coneSmul, hb, hab, ↓reduceDIte]
    · have ha0 : (a : ℝ) = 0 := le_antisymm (not_lt.1 ha) a.2
      have hab : ¬ 0 < ((a * b : NNReal) : ℝ) := by simp [ha0]
      simp only [coneSmul, ha, hb, hab, ↓reduceDIte]
    · have ha0 : (a : ℝ) = 0 := le_antisymm (not_lt.1 ha) a.2
      have hab : ¬ 0 < ((a * b : NNReal) : ℝ) := by simp [ha0]
      simp only [coneSmul, ha, hb, hab, ↓reduceDIte]

private lemma coneSmul_add (c : ConvexOperations X) (a : NNReal) (u v : PosCone X) :
    coneSmul a (coneAdd c u v) = coneAdd c (coneSmul a u) (coneSmul a v) := by
  by_cases ha : 0 < (a : ℝ)
  · cases u with
    | zero => rfl
    | ray r hr x =>
      cases v with
      | zero => simp only [coneAdd_zero_right, coneSmul_zero_vec]
      | ray s hs y =>
        simp only [coneAdd, coneSmul, ha, ↓reduceDIte]
        refine PosCone.ray_eq _ _ (mul_add _ _ _) ?_
        refine mix_congr c ?_ x y
        dsimp
        rw [← mul_add, mul_div_mul_left _ _ ha.ne']
  · have ha0 : a = 0 := by ext; exact le_antisymm (not_lt.1 ha) a.2
    subst ha0
    simp only [coneSmul_zero_scalar, coneAdd_zero_left]

private lemma coneAdd_smul (c : ConvexOperations X) (a b : NNReal) (u : PosCone X) :
    coneSmul (a + b) u = coneAdd c (coneSmul a u) (coneSmul b u) := by
  cases u with
  | zero => rfl
  | ray r hr x =>
    by_cases ha : 0 < (a : ℝ) <;> by_cases hb : 0 < (b : ℝ)
    · have hab : 0 < ((a + b : NNReal) : ℝ) := by simp; linarith
      simp only [coneSmul, ha, hb, hab, ↓reduceDIte, coneAdd]
      exact PosCone.ray_eq _ _ (by simp [add_mul]) (mix_self c _ x).symm
    · have hb0 : (b : ℝ) = 0 := le_antisymm (not_lt.1 hb) b.2
      have hab : 0 < ((a + b : NNReal) : ℝ) := by simp [hb0, ha]
      simp only [coneSmul, ha, hb, hab, ↓reduceDIte, coneAdd_zero_right]
      exact PosCone.ray_eq _ _ (by simp [hb0]) rfl
    · have ha0 : (a : ℝ) = 0 := le_antisymm (not_lt.1 ha) a.2
      have hab : 0 < ((a + b : NNReal) : ℝ) := by simp [ha0, hb]
      simp only [coneSmul, ha, hb, hab, ↓reduceDIte, coneAdd_zero_left]
      exact PosCone.ray_eq _ _ (by simp [ha0]) rfl
    · have ha0 : (a : ℝ) = 0 := le_antisymm (not_lt.1 ha) a.2
      have hb0 : (b : ℝ) = 0 := le_antisymm (not_lt.1 hb) b.2
      have hab : ¬ 0 < ((a + b : NNReal) : ℝ) := by simp [ha0, hb0]
      simp only [coneSmul, ha, hb, hab, ↓reduceDIte, coneAdd_zero_left]

private def coneSetoid (c : ConvexOperations X) : Setoid (PosCone X × PosCone X) where
  r p q := coneAdd c p.1 q.2 = coneAdd c q.1 p.2
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {p q r} hpq hqr => by
      have h1 : coneAdd c (coneAdd c p.1 r.2) q.2 = coneAdd c (coneAdd c r.1 p.2) q.2 := by
        calc
          coneAdd c (coneAdd c p.1 r.2) q.2
              = coneAdd c (coneAdd c p.1 q.2) r.2 := by
                rw [coneAdd_assoc, coneAdd_comm c r.2 q.2, ← coneAdd_assoc]
          _ = coneAdd c (coneAdd c q.1 p.2) r.2 := by rw [hpq]
          _ = coneAdd c (coneAdd c q.1 r.2) p.2 := by
                rw [coneAdd_assoc, coneAdd_comm c p.2 r.2, ← coneAdd_assoc]
          _ = coneAdd c (coneAdd c r.1 q.2) p.2 := by rw [hqr]
          _ = coneAdd c (coneAdd c r.1 p.2) q.2 := by
                rw [coneAdd_assoc, coneAdd_comm c q.2 p.2, ← coneAdd_assoc]
      exact coneAdd_cancel_right c h1
  }

private def ConeVec (c : ConvexOperations X) := Quotient (coneSetoid c)

private def vecZero (c : ConvexOperations X) : ConeVec c :=
  Quotient.mk (coneSetoid c) (.zero, .zero)

private def vecAdd (c : ConvexOperations X) : ConeVec c → ConeVec c → ConeVec c :=
  Quotient.lift₂ (fun p q => Quotient.mk (coneSetoid c) (coneAdd c p.1 q.1, coneAdd c p.2 q.2))
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      apply Quotient.sound
      change coneAdd c (coneAdd c p₁.1 q₁.1) (coneAdd c p₂.2 q₂.2) =
        coneAdd c (coneAdd c p₂.1 q₂.1) (coneAdd c p₁.2 q₁.2)
      calc
        coneAdd c (coneAdd c p₁.1 q₁.1) (coneAdd c p₂.2 q₂.2)
            = coneAdd c (coneAdd c p₁.1 p₂.2) (coneAdd c q₁.1 q₂.2) := by
              rw [coneAdd_assoc, ← coneAdd_assoc c q₁.1, coneAdd_comm c q₁.1 p₂.2,
                coneAdd_assoc, ← coneAdd_assoc]
        _ = coneAdd c (coneAdd c p₂.1 p₁.2) (coneAdd c q₂.1 q₁.2) := by rw [hp, hq]
        _ = coneAdd c (coneAdd c p₂.1 q₂.1) (coneAdd c p₁.2 q₁.2) := by
              rw [coneAdd_assoc, ← coneAdd_assoc c p₁.2, coneAdd_comm c p₁.2 q₂.1,
                coneAdd_assoc, ← coneAdd_assoc])

private def vecNeg (c : ConvexOperations X) : ConeVec c → ConeVec c :=
  Quotient.lift (fun p => Quotient.mk (coneSetoid c) (p.2, p.1))
    (by
      intro p q hp
      apply Quotient.sound
      change coneAdd c p.2 q.1 = coneAdd c q.2 p.1
      rw [coneAdd_comm c p.2 q.1, coneAdd_comm c q.2 p.1]
      exact hp.symm)

private def vecNNRealSmul (c : ConvexOperations X) (a : NNReal) : ConeVec c → ConeVec c :=
  Quotient.lift (fun p => Quotient.mk (coneSetoid c) (coneSmul a p.1, coneSmul a p.2))
    (by
      intro p q hp
      apply Quotient.sound
      change coneAdd c (coneSmul a p.1) (coneSmul a q.2) =
        coneAdd c (coneSmul a q.1) (coneSmul a p.2)
      rw [← coneSmul_add, ← coneSmul_add, hp])

private def vecSmul (c : ConvexOperations X) (t : ℝ) (v : ConeVec c) : ConeVec c :=
  if 0 ≤ t then vecNNRealSmul c (Real.toNNReal t) v
  else vecNeg c (vecNNRealSmul c (Real.toNNReal (-t)) v)

private instance (c : ConvexOperations X) : AddCommGroup (ConeVec c) :=
  letI : Add (ConeVec c) := ⟨vecAdd c⟩
  letI : Zero (ConeVec c) := ⟨vecZero c⟩
  letI : Neg (ConeVec c) := ⟨vecNeg c⟩
  { add := vecAdd c
    zero := vecZero c
    neg := vecNeg c
    add_assoc := by
      intro a b d
      refine Quotient.inductionOn₃ a b d fun p q r => ?_
      apply Quotient.sound
      change coneAdd c (coneAdd c (coneAdd c p.1 q.1) r.1) (coneAdd c p.2 (coneAdd c q.2 r.2)) =
        coneAdd c (coneAdd c p.1 (coneAdd c q.1 r.1)) (coneAdd c (coneAdd c p.2 q.2) r.2)
      rw [coneAdd_assoc c p.1 q.1 r.1, coneAdd_assoc c p.2 q.2 r.2]
    zero_add := by
      intro a
      refine Quotient.inductionOn a fun p => ?_
      apply Quotient.sound
      change coneAdd c (coneAdd c .zero p.1) p.2 = coneAdd c p.1 (coneAdd c .zero p.2)
      simp [coneAdd_zero_left]
    add_zero := by
      intro a
      refine Quotient.inductionOn a fun p => ?_
      apply Quotient.sound
      change coneAdd c (coneAdd c p.1 .zero) p.2 = coneAdd c p.1 (coneAdd c p.2 .zero)
      simp [coneAdd_zero_right]
    add_comm := by
      intro a b
      refine Quotient.inductionOn₂ a b fun p q => ?_
      apply Quotient.sound
      change coneAdd c (coneAdd c p.1 q.1) (coneAdd c q.2 p.2) =
        coneAdd c (coneAdd c q.1 p.1) (coneAdd c p.2 q.2)
      rw [coneAdd_comm c p.1 q.1, coneAdd_comm c q.2 p.2]
    neg_add_cancel := by
      intro a
      refine Quotient.inductionOn a fun p => ?_
      apply Quotient.sound
      change coneAdd c (coneAdd c p.2 p.1) .zero = coneAdd c .zero (coneAdd c p.1 p.2)
      rw [coneAdd_zero_right, coneAdd_zero_left, coneAdd_comm]
    nsmul := nsmulRec
    zsmul := zsmulRec }

private lemma vecNNRealSmul_add (c : ConvexOperations X) (a : NNReal) (u v : ConeVec c) :
    vecNNRealSmul c a (u + v) = vecNNRealSmul c a u + vecNNRealSmul c a v := by
  refine Quotient.inductionOn₂ u v fun p q => ?_
  apply Quotient.sound
  change coneAdd c (coneSmul a (coneAdd c p.1 q.1)) (coneAdd c (coneSmul a p.2) (coneSmul a q.2)) =
    coneAdd c (coneAdd c (coneSmul a p.1) (coneSmul a q.1)) (coneSmul a (coneAdd c p.2 q.2))
  rw [coneSmul_add, coneSmul_add]

private lemma vecNNRealSmul_neg (c : ConvexOperations X) (a : NNReal) (u : ConeVec c) :
    vecNNRealSmul c a (-u) = -vecNNRealSmul c a u := by
  refine Quotient.inductionOn u fun p => rfl

private lemma vecNNRealSmul_zero (c : ConvexOperations X) (u : ConeVec c) :
    vecNNRealSmul c 0 u = 0 := by
  refine Quotient.inductionOn u fun p => ?_
  apply Quotient.sound
  change coneAdd c (coneSmul 0 p.1) .zero = coneAdd c .zero (coneSmul 0 p.2)
  simp [coneSmul_zero_scalar, coneAdd_zero_left]

private lemma vecNNRealSmul_add_scalar (c : ConvexOperations X) (a b : NNReal) (u : ConeVec c) :
    vecNNRealSmul c (a + b) u = vecNNRealSmul c a u + vecNNRealSmul c b u := by
  refine Quotient.inductionOn u fun p => ?_
  apply Quotient.sound
  change coneAdd c (coneSmul (a + b) p.1) (coneAdd c (coneSmul a p.2) (coneSmul b p.2)) =
    coneAdd c (coneAdd c (coneSmul a p.1) (coneSmul b p.1)) (coneSmul (a + b) p.2)
  rw [coneAdd_smul, coneAdd_smul]

private lemma vecNNRealSmul_mul (c : ConvexOperations X) (a b : NNReal) (u : ConeVec c) :
    vecNNRealSmul c (a * b) u = vecNNRealSmul c a (vecNNRealSmul c b u) := by
  refine Quotient.inductionOn u fun p => ?_
  apply Quotient.sound
  change coneAdd c (coneSmul (a * b) p.1) (coneSmul a (coneSmul b p.2)) =
    coneAdd c (coneSmul a (coneSmul b p.1)) (coneSmul (a * b) p.2)
  rw [coneSmul_mul, coneSmul_mul]

private lemma vecNNRealSmul_one (c : ConvexOperations X) (u : ConeVec c) :
    vecNNRealSmul c 1 u = u := by
  refine Quotient.inductionOn u fun p => ?_
  apply Quotient.sound
  change coneAdd c (coneSmul 1 p.1) p.2 = coneAdd c p.1 (coneSmul 1 p.2)
  rw [coneSmul_one_scalar, coneSmul_one_scalar]

private lemma vecSmul_eq_sub (c : ConvexOperations X) (t : ℝ) (a b : NNReal)
    (h : t = (a : ℝ) - (b : ℝ)) (u : ConeVec c) :
    vecSmul c t u = vecNNRealSmul c a u - vecNNRealSmul c b u := by
  by_cases ht : 0 ≤ t
  · simp only [vecSmul, ht, ↓reduceIte]
    have hab : a = Real.toNNReal t + b := by
      apply Subtype.ext; change (a : ℝ) = (Real.toNNReal t : ℝ) + (b : ℝ)
      rw [Real.coe_toNNReal t ht]; linarith
    rw [hab, vecNNRealSmul_add_scalar, add_sub_cancel_right]
  · simp only [vecSmul, ht, ↓reduceIte]
    have hba : b = Real.toNNReal (-t) + a := by
      apply Subtype.ext; change (b : ℝ) = (Real.toNNReal (-t) : ℝ) + (a : ℝ)
      rw [Real.coe_toNNReal (-t) (by linarith)]; linarith
    rw [hba, vecNNRealSmul_add_scalar]
    change -(vecNNRealSmul c (Real.toNNReal (-t)) u) = _
    abel

private instance (c : ConvexOperations X) : Module ℝ (ConeVec c) where
  smul := vecSmul c
  one_smul u := by
    change vecSmul c 1 u = u
    simp only [vecSmul, zero_le_one, ↓reduceIte, Real.toNNReal_one]
    exact vecNNRealSmul_one c u
  mul_smul r s u := by
    change vecSmul c (r * s) u = vecSmul c r (vecSmul c s u)
    by_cases hr : 0 ≤ r <;> by_cases hs : 0 ≤ s
    · have hrs : 0 ≤ r * s := mul_nonneg hr hs
      simp only [vecSmul, hr, hs, hrs, ↓reduceIte]
      have h1 : Real.toNNReal (r * s) = Real.toNNReal r * Real.toNNReal s := by
        apply Subtype.ext
        change (Real.toNNReal (r * s) : ℝ) = (Real.toNNReal r : ℝ) * (Real.toNNReal s : ℝ)
        rw [Real.coe_toNNReal _ hrs, Real.coe_toNNReal _ hr, Real.coe_toNNReal _ hs]
      rw [h1]
      exact vecNNRealSmul_mul c (Real.toNNReal r) (Real.toNNReal s) u
    · have hs' : 0 ≤ -s := by linarith
      have hrs : r * s = ((0 : NNReal) : ℝ) - ((Real.toNNReal r * Real.toNNReal (-s) : NNReal) : ℝ) := by
        simp [Real.coe_toNNReal _ hr, Real.coe_toNNReal _ hs']
      rw [vecSmul_eq_sub c (r * s) 0 (Real.toNNReal r * Real.toNNReal (-s)) hrs]
      simp only [vecSmul, hr, hs, ↓reduceIte, vecNNRealSmul_zero, zero_sub]
      rw [vecNNRealSmul_mul c (Real.toNNReal r) (Real.toNNReal (-s)) u]
      change -(vecNNRealSmul c (Real.toNNReal r) (vecNNRealSmul c (Real.toNNReal (-s)) u)) =
        vecNNRealSmul c (Real.toNNReal r) (-(vecNNRealSmul c (Real.toNNReal (-s)) u))
      exact (vecNNRealSmul_neg c (Real.toNNReal r) _).symm
    · have hr' : 0 ≤ -r := by linarith
      have hrs : r * s = ((0 : NNReal) : ℝ) - ((Real.toNNReal (-r) * Real.toNNReal s : NNReal) : ℝ) := by
        simp [Real.coe_toNNReal _ hr', Real.coe_toNNReal _ hs]
      rw [vecSmul_eq_sub c (r * s) 0 (Real.toNNReal (-r) * Real.toNNReal s) hrs]
      simp only [vecSmul, hr, hs, ↓reduceIte, vecNNRealSmul_zero, zero_sub]
      rw [vecNNRealSmul_mul c (Real.toNNReal (-r)) (Real.toNNReal s) u]
      rfl
    · have hr' : 0 ≤ -r := by linarith
      have hs' : 0 ≤ -s := by linarith
      have hrs : 0 ≤ r * s := by nlinarith
      simp only [vecSmul, hr, hs, hrs, ↓reduceIte]
      have h1 : Real.toNNReal (r * s) = Real.toNNReal (-r) * Real.toNNReal (-s) := by
        apply Subtype.ext
        change (Real.toNNReal (r * s) : ℝ) = (Real.toNNReal (-r) : ℝ) * (Real.toNNReal (-s) : ℝ)
        rw [Real.coe_toNNReal _ hrs, Real.coe_toNNReal _ hr', Real.coe_toNNReal _ hs']; ring
      rw [h1, vecNNRealSmul_mul c (Real.toNNReal (-r)) (Real.toNNReal (-s)) u]
      change vecNNRealSmul c (Real.toNNReal (-r)) (vecNNRealSmul c (Real.toNNReal (-s)) u) =
        -(vecNNRealSmul c (Real.toNNReal (-r)) (-(vecNNRealSmul c (Real.toNNReal (-s)) u)))
      rw [vecNNRealSmul_neg, neg_neg]
  smul_zero r := by
    change vecSmul c r 0 = 0
    have h0 : ∀ a : NNReal, vecNNRealSmul c a (0 : ConeVec c) = 0 := fun a => by
      apply Quotient.sound
      change coneAdd c (coneSmul a .zero) .zero = coneAdd c .zero (coneSmul a .zero)
      rfl
    by_cases hr : 0 ≤ r
    · simp only [vecSmul, hr, ↓reduceIte]; exact h0 _
    · simp only [vecSmul, hr, ↓reduceIte]
      change -(vecNNRealSmul c (Real.toNNReal (-r)) 0) = 0
      rw [h0]; exact neg_zero
  smul_add r u v := by
    change vecSmul c r (u + v) = vecSmul c r u + vecSmul c r v
    by_cases hr : 0 ≤ r
    · simp only [vecSmul, hr, ↓reduceIte]
      exact vecNNRealSmul_add c (Real.toNNReal r) u v
    · simp only [vecSmul, hr, ↓reduceIte]
      change -(vecNNRealSmul c (Real.toNNReal (-r)) (u + v)) =
        -(vecNNRealSmul c (Real.toNNReal (-r)) u) + -(vecNNRealSmul c (Real.toNNReal (-r)) v)
      rw [vecNNRealSmul_add, neg_add]
  add_smul r s u := by
    change vecSmul c (r + s) u = vecSmul c r u + vecSmul c s u
    let rp : NNReal := Real.toNNReal r
    let rm : NNReal := Real.toNNReal (-r)
    let sp : NNReal := Real.toNNReal s
    let sm : NNReal := Real.toNNReal (-s)
    have hr : r = (rp : ℝ) - (rm : ℝ) := by
      simp only [rp, rm, Real.coe_toNNReal']
      rcases le_total r 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hs : s = (sp : ℝ) - (sm : ℝ) := by
      simp only [sp, sm, Real.coe_toNNReal']
      rcases le_total s 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hrs : r + s = ((rp + sp : NNReal) : ℝ) - ((rm + sm : NNReal) : ℝ) := by
      simp only [NNReal.coe_add]; linarith
    rw [vecSmul_eq_sub c r rp rm hr, vecSmul_eq_sub c s sp sm hs,
      vecSmul_eq_sub c (r + s) (rp + sp) (rm + sm) hrs,
      vecNNRealSmul_add_scalar, vecNNRealSmul_add_scalar]
    abel
  zero_smul u := by
    change vecSmul c 0 u = 0
    simp only [vecSmul, le_rfl, ↓reduceIte, Real.toNNReal_zero]
    exact vecNNRealSmul_zero c u

private def coneEmbed (c : ConvexOperations X) (x : X) : ConeVec c :=
  Quotient.mk (coneSetoid c) (.ray 1 zero_lt_one x, .zero)

private lemma coneEmbed_injective (c : ConvexOperations X) :
    Function.Injective (coneEmbed c) := by
  intro x y h
  have hrel := Quotient.exact h
  change coneAdd c (.ray 1 zero_lt_one x) .zero = coneAdd c (.ray 1 zero_lt_one y) .zero at hrel
  simp only [coneAdd_zero_right, PosCone.ray.injEq] at hrel
  exact hrel.2

private lemma coneEmbed_mix (c : ConvexOperations X) (t : Set.Icc (0 : ℝ) 1) (x y : X) :
    coneEmbed c (mix c t x y) = (1 - t.1) • coneEmbed c x + t.1 • coneEmbed c y := by
  have h0 : 0 ≤ 1 - t.1 := by linarith [t.2.2]
  have h1 : 0 ≤ t.1 := t.2.1
  change coneEmbed c (mix c t x y) =
    vecSmul c (1 - t.1) (coneEmbed c x) + vecSmul c t.1 (coneEmbed c y)
  simp only [vecSmul, h0, h1, ↓reduceIte]
  apply Quotient.sound
  change coneAdd c (.ray 1 zero_lt_one (mix c t x y))
      (coneAdd c (coneSmul (Real.toNNReal (1 - t.1)) .zero) (coneSmul (Real.toNNReal t.1) .zero)) =
    coneAdd c (coneAdd c (coneSmul (Real.toNNReal (1 - t.1)) (.ray 1 zero_lt_one x))
      (coneSmul (Real.toNNReal t.1) (.ray 1 zero_lt_one y))) .zero
  simp only [coneAdd_zero_right]
  dsimp only [coneSmul]
  split_ifs with h1p ht0' ht0''
  · refine PosCone.ray_eq _ _ (by rw [Real.coe_toNNReal _ h0, Real.coe_toNNReal _ h1]; ring) ?_
    refine mix_congr c ?_ x y
    dsimp
    rw [max_eq_left h0, max_eq_left h1]
    ring
  · have ht0 : t.1 = 0 := by
      rw [Real.coe_toNNReal _ h1] at ht0'
      exact le_antisymm (not_lt.1 ht0') h1
    rw [coneAdd_zero_right]
    exact PosCone.ray_eq _ _ (by rw [Real.coe_toNNReal _ h0]; linarith) (mix_zero c t ht0 x y)
  · have ht1 : t.1 = 1 := by
      rw [Real.coe_toNNReal _ h0] at h1p
      linarith
    rw [coneAdd_zero_left]
    exact PosCone.ray_eq _ _ (by rw [Real.coe_toNNReal _ h1]; linarith) (mix_one c t ht1 x y)
  · exfalso
    rw [Real.coe_toNNReal _ h0] at h1p
    rw [Real.coe_toNNReal _ h1] at ht0''
    linarith

private lemma coneEmbed_combine3 (c : ConvexOperations X) (a b d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hsum : a + b + d = 1) (x y z : X) :
    coneEmbed c (c.combine 3 (mkW3 a b d ha hb hd hsum) ![x, y, z]) =
      a • coneEmbed c x + b • coneEmbed c y + d • coneEmbed c z := by
  by_cases hab : 0 < a + b
  · rw [combine3_eq_mix_left c a b d ha hb hd hsum hab x y z, coneEmbed_mix, coneEmbed_mix]
    dsimp only
    have h1d : 1 - d = a + b := by linarith
    rw [h1d, smul_add, smul_smul, smul_smul]
    have hA : (a + b) * (1 - b / (a + b)) = a := by field_simp [hab.ne']; ring
    have hB : (a + b) * (b / (a + b)) = b := by field_simp [hab.ne']
    rw [hA, hB]
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hd1 : d = 1 := by linarith
    rw [combine3_eq_mix_right c a b d ha hb hd hsum (by linarith) x y z]
    rw [mix_one c _ (by dsimp; linarith), mix_one c _ (by dsimp; simp [hb0, hd1])]
    simp [ha0, hb0, hd1]

end Part2_StoneKneser

section Part3_InvarianceOfDomain2D

private def exp2pi (θ : ℝ) : ℂ := Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)

private lemma exp2pi_add (a b : ℝ) : exp2pi (a + b) = exp2pi a * exp2pi b := by
  simp only [exp2pi, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma exp2pi_sub (a b : ℝ) : exp2pi (a - b) = exp2pi a / exp2pi b := by
  simp only [exp2pi, ← Complex.exp_sub]
  congr 1; push_cast; ring

private lemma norm_exp2pi (θ : ℝ) : ‖exp2pi θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)

private lemma continuous_exp2pi : Continuous exp2pi := by
  unfold exp2pi
  fun_prop

private lemma exp2pi_eq_one_iff (θ : ℝ) : exp2pi θ = 1 ↔ ∃ k : ℤ, θ = (k : ℝ) := by
  rw [exp2pi, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * (Real.pi : ℂ)) * Complex.I ≠ 0 := by
      have h1 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
      have h2 : (2 * (Real.pi : ℂ)) ≠ 0 := by simpa using h1
      exact mul_ne_zero h2 Complex.I_ne_zero
    have h1 : (θ : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
        (n : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
      push_cast at hn ⊢
      linear_combination hn
    exact Complex.ofReal_injective (mul_right_cancel₀ hpi h1)
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

private lemma exp2pi_half : exp2pi (1 / 2) = -1 := by
  unfold exp2pi
  have : (2 * Real.pi * (1 / 2) : ℝ) = Real.pi := by ring
  rw [this]
  exact Complex.exp_pi_mul_I

private lemma exp2pi_eq_neg_one_iff (θ : ℝ) :
    exp2pi θ = -1 ↔ ∃ k : ℤ, θ = (k : ℝ) + 1 / 2 := by
  have h1 : exp2pi θ = -1 ↔ exp2pi (θ - 1 / 2) = 1 := by
    rw [exp2pi_sub, exp2pi_half, div_neg, div_one]
    constructor <;> intro h <;> linear_combination -h
  rw [h1, exp2pi_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩

/-- An integer-valued continuous function on a closed interval `[a, b]` is constant. -/
private lemma const_of_int_valued {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc a b))
    (hint : ∀ t ∈ Set.Icc a b, ∃ k : ℤ, h t = (k : ℝ)) :
    ∀ t ∈ Set.Icc a b, h t = h a := by
  intro t ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k₁, hk₁⟩ := hint a ⟨le_rfl, hab⟩
    obtain ⟨k₂, hk₂⟩ := hint t ht
    have hklt : k₂ < k₁ := by exact_mod_cast (show (k₂ : ℝ) < (k₁ : ℝ) by linarith)
    have hmid : (k₂ : ℝ) + 1 / 2 ∈ Set.Icc (h t) (h a) := by
      have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hklt
      exact ⟨by linarith, by linarith⟩
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' ht.1 (hcont.mono hsub) hmid
    obtain ⟨m, hm⟩ := hint c (hsub hc)
    have : (m : ℝ) = (k₂ : ℝ) + 1 / 2 := by linarith
    have h2 : (2 * m : ℤ) = 2 * k₂ + 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * k₂ + 1)
    omega
  · obtain ⟨k₁, hk₁⟩ := hint a ⟨le_rfl, hab⟩
    obtain ⟨k₂, hk₂⟩ := hint t ht
    have hklt : k₁ < k₂ := by exact_mod_cast (show (k₁ : ℝ) < (k₂ : ℝ) by linarith)
    have hmid : (k₁ : ℝ) + 1 / 2 ∈ Set.Icc (h a) (h t) := by
      have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hklt
      exact ⟨by linarith, by linarith⟩
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc ht.1 (hcont.mono hsub) hmid
    obtain ⟨m, hm⟩ := hint c (hsub hc)
    have : (m : ℝ) = (k₁ : ℝ) + 1 / 2 := by linarith
    have h2 : (2 * m : ℤ) = 2 * k₁ + 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * k₁ + 1)
    omega

private lemma mem_slitPlane_of_norm_sub_one_lt {w : ℂ} (h : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
    simpa using Complex.abs_re_le_norm (w - 1)
  have h2 : -(w.re - 1) ≤ |w.re - 1| := neg_le_abs _
  linarith

private lemma norm_mul_exp2pi_arg (w : ℂ) :
    (‖w‖ : ℂ) * exp2pi (Complex.arg w / (2 * Real.pi)) = w := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold exp2pi
  have : 2 * Real.pi * (Complex.arg w / (2 * Real.pi)) = Complex.arg w := by
    field_simp [h2pi]
  rw [this]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- Continuous angle lifting on `[0, 1]` for any continuous nonzero complex curve. -/
private lemma exists_angle_lift {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = (‖g t‖ : ℂ) * exp2pi (φ t) := by
  have hne_Icc : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne_Icc hg.norm
  set m : ℝ := ‖g t₀‖
  have hm : 0 < m := norm_pos_iff.2 (hne t₀ ht₀)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc m hm
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have : (0 : ℝ) < 1 / δ := by positivity
    linarith
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have hinv_lt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNreal]
    have := (div_lt_iff₀ hδ).1 hN
    linarith
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc 0 ((k : ℝ) / N)) ∧
        ∀ t ∈ Set.Icc 0 ((k : ℝ) / N), g t = (‖g t‖ : ℂ) * exp2pi (φ t) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => Complex.arg (g 0) / (2 * Real.pi), continuousOn_const, ?_⟩
      intro t ht
      have ht0 : t = 0 := by
        simp only [Nat.cast_zero, zero_div, Set.mem_Icc] at ht
        linarith
      subst ht0
      exact (norm_mul_exp2pi_arg (g 0)).symm
    | succ k ih =>
      obtain ⟨φ, hφcont, hφeq⟩ := ih (Nat.le_of_succ_le hk)
      set a : ℝ := (k : ℝ) / N
      set b : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hNreal.le
      have hab : a ≤ b := by
        apply div_le_div_of_nonneg_right _ hNreal.le
        exact_mod_cast Nat.le_succ k
      have hb1 : b ≤ 1 := by
        rw [div_le_one hNreal]
        exact_mod_cast hk
      have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
      have hba : b - a = 1 / (N : ℝ) := by
        simp only [a, b]; push_cast; ring
      let step : ℝ → ℝ := fun t => Complex.arg (g t / g a) / (2 * Real.pi)
      have hstep_slit : ∀ t ∈ Set.Icc a b, g t / g a ∈ Complex.slitPlane := by
        intro t ht
        apply mem_slitPlane_of_norm_sub_one_lt
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
        have hga : g a ≠ 0 := hne a ha_mem
        have hga_m : m ≤ ‖g a‖ := hmin ha_mem
        have hdist : dist t a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
          linarith [ht.2, hba, hinv_lt]
        have hgt : ‖g t - g a‖ < m := by
          simpa [dist_eq_norm] using hδ_spec t ht_mem a ha_mem hdist
        have hsub : g t / g a - 1 = (g t - g a) / g a := by field_simp [hga]
        rw [hsub, norm_div, div_lt_one (norm_pos_iff.2 hga)]
        linarith
      have hstep_cont : ContinuousOn step (Set.Icc a b) := by
        have hdiv : ContinuousOn (fun t => g t / g a) (Set.Icc a b) :=
          (hg.mono (Set.Icc_subset_Icc ha0 hb1)).div_const (g a)
        have harg : ContinuousOn (fun t => Complex.arg (g t / g a)) (Set.Icc a b) := by
          intro t ht
          exact (Complex.continuousAt_arg (hstep_slit t ht)).comp_continuousWithinAt
            (f := fun t => g t / g a) (hdiv t ht)
        exact harg.div_const (2 * Real.pi)
      have hstep_a : step a = 0 := by
        simp [step, div_self (hne a ha_mem)]
      let φ' : ℝ → ℝ := fun t => if t ≤ a then φ t else φ a + step t
      have hφ'_left : Set.EqOn φ' φ (Set.Icc 0 a) := by
        intro t ht; simp [φ', ht.2]
      have hφ'_right : Set.EqOn φ' (fun t => φ a + step t) (Set.Icc a b) := by
        intro t ht
        by_cases hta : t ≤ a
        · have heq : t = a := le_antisymm hta ht.1
          subst heq
          simp [φ', hstep_a]
        · simp [φ', hta]
      have hcont' : ContinuousOn φ' (Set.Icc 0 b) := by
        have hunion : Set.Icc (0 : ℝ) b = Set.Icc 0 a ∪ Set.Icc a b :=
          (Set.Icc_union_Icc_eq_Icc ha0 hab).symm
        rw [hunion]
        exact ContinuousOn.union_of_isClosed
          (hφcont.congr hφ'_left)
          ((continuousOn_const.add hstep_cont).congr hφ'_right)
          isClosed_Icc isClosed_Icc
      refine ⟨φ', hcont', ?_⟩
      intro t ht
      by_cases hta : t ≤ a
      · rw [hφ'_left ⟨ht.1, hta⟩]
        exact hφeq t ⟨ht.1, hta⟩
      · have ht_ab : t ∈ Set.Icc a b := ⟨le_of_not_ge hta, ht.2⟩
        rw [hφ'_right ht_ab, exp2pi_add]
        have hga : g a ≠ 0 := hne a ha_mem
        have hga_eq : g a = (‖g a‖ : ℂ) * exp2pi (φ a) := hφeq a ⟨ha0, le_rfl⟩
        have hnorm_ga : (‖g a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hga)
        have hexp_a : exp2pi (φ a) = g a / (‖g a‖ : ℂ) :=
          eq_div_of_mul_eq hnorm_ga (by rw [mul_comm, ← hga_eq])
        have hstep_eq := norm_mul_exp2pi_arg (g t / g a)
        have hnorm_div : (‖g t / g a‖ : ℂ) = (‖g t‖ : ℂ) / (‖g a‖ : ℂ) := by
          rw [norm_div]; push_cast; rfl
        rw [hnorm_div] at hstep_eq
        calc
          g t = (g t / g a) * g a := by field_simp [hga]
          _ = ((‖g t‖ : ℂ) / (‖g a‖ : ℂ) * exp2pi (step t)) * g a := by rw [← hstep_eq]
          _ = (‖g t‖ : ℂ) * ((g a / (‖g a‖ : ℂ)) * exp2pi (step t)) := by ring
          _ = (‖g t‖ : ℂ) * (exp2pi (φ a) * exp2pi (step t)) := by rw [← hexp_a]
  simpa [div_self hNreal.ne'] using hind N le_rfl

/-- Any two continuous angle lifts of the same curve on `[0, 1]` differ by an integer constant. -/
private lemma angle_lift_diff_eq {g : ℝ → ℂ} (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0)
    {φ₁ φ₂ : ℝ → ℝ} (h1 : ContinuousOn φ₁ (Set.Icc 0 1)) (h2 : ContinuousOn φ₂ (Set.Icc 0 1))
    (heq1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = (‖g t‖ : ℂ) * exp2pi (φ₁ t))
    (heq2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = (‖g t‖ : ℂ) * exp2pi (φ₂ t)) :
    φ₁ 1 - φ₁ 0 = φ₂ 1 - φ₂ 0 := by
  have hint : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, (φ₁ t - φ₂ t) = (k : ℝ) := by
    intro t ht
    have hnorm : (‖g t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne t ht))
    have hexp : exp2pi (φ₁ t) = exp2pi (φ₂ t) := mul_left_cancel₀ hnorm ((heq1 t ht).symm.trans (heq2 t ht))
    have hsub : exp2pi (φ₁ t - φ₂ t) = 1 := by
      rw [exp2pi_sub, hexp, div_self]
      intro hz
      have := norm_exp2pi (φ₂ t)
      rw [hz, norm_zero] at this
      norm_num at this
    exact (exp2pi_eq_one_iff _).1 hsub
  have hconst := const_of_int_valued zero_le_one (h1.sub h2) hint 1 ⟨zero_le_one, le_rfl⟩
  simp only [Pi.sub_apply] at hconst
  linarith

private lemma loop_lift_int {g : ℝ → ℂ} (h0 : g 0 ≠ 0) (hloop : g 1 = g 0)
    {φ : ℝ → ℝ} (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = (‖g t‖ : ℂ) * exp2pi (φ t)) :
    ∃ k : ℤ, φ 1 - φ 0 = (k : ℝ) := by
  have hnorm : (‖g 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  have h1 := heq 1 ⟨zero_le_one, le_rfl⟩
  have h2 := heq 0 ⟨le_rfl, zero_le_one⟩
  rw [hloop] at h1
  have hexp : exp2pi (φ 1) = exp2pi (φ 0) := mul_left_cancel₀ hnorm (h1.symm.trans h2)
  have hsub : exp2pi (φ 1 - φ 0) = 1 := by
    rw [exp2pi_sub, hexp, div_self]
    intro hz
    have := norm_exp2pi (φ 0)
    rw [hz, norm_zero] at this
    norm_num at this
  exact (exp2pi_eq_one_iff _).1 hsub

/-- Homotopy invariance of the winding number of nonzero loops on `[0, 1]`. -/
private lemma winding_homotopy {H : ℝ × ℝ → ℂ}
    (hH : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ≠ 0)
    (hloop : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0))
    {φ₀ φ₁ : ℝ → ℝ}
    (hφ₀c : ContinuousOn φ₀ (Set.Icc 0 1)) (hφ₁c : ContinuousOn φ₁ (Set.Icc 0 1))
    (hφ₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) = (‖H (0, t)‖ : ℂ) * exp2pi (φ₀ t))
    (hφ₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (1, t) = (‖H (1, t)‖ : ℂ) * exp2pi (φ₁ t)) :
    φ₀ 1 - φ₀ 0 = φ₁ 1 - φ₁ 0 := by
  have hS_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hS_ne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hS_comp.exists_isMinOn hS_ne hH.norm
  set m : ℝ := ‖H p₀‖
  have hm : 0 < m := norm_pos_iff.2 (hne p₀.1 hp₀.1 p₀.2 hp₀.2)
  have huc := hS_comp.uniformContinuousOn_of_continuous hH
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc m hm
  have hlift : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) = (‖H (s, t)‖ : ℂ) * exp2pi (φ t) := by
    intro s hs
    apply exists_angle_lift
    · exact hH.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs, ht⟩)
    · exact fun t ht => hne s hs t ht
  let W : ℝ → ℝ := fun s =>
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then (hlift s hs).choose 1 - (hlift s hs).choose 0 else 0
  have hW_eq : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ → ℝ),
      ContinuousOn φ (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) = (‖H (s, t)‖ : ℂ) * exp2pi (φ t)) →
      W s = φ 1 - φ 0 := by
    intro s hs φ hφc hφe
    simp only [W, hs, ↓reduceDIte]
    exact angle_lift_diff_eq (fun t ht => hne s hs t ht)
      (hlift s hs).choose_spec.1 hφc (hlift s hs).choose_spec.2 hφe
  have hW_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, W s = (k : ℝ) := by
    intro s hs
    simp only [W, hs, ↓reduceDIte]
    exact loop_lift_int (hne s hs 0 ⟨le_rfl, zero_le_one⟩) (hloop s hs) (hlift s hs).choose_spec.2
  have hW_cont : ContinuousOn W (Set.Icc 0 1) := by
    intro s₀ hs₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨δ, hδ, fun s hs hdist => ?_⟩
    have hloc : W s = W s₀ := by
      set φs₀ := (hlift s₀ hs₀).choose
      have hφs₀c := (hlift s₀ hs₀).choose_spec.1
      have hφs₀e := (hlift s₀ hs₀).choose_spec.2
      let ψ : ℝ → ℝ := fun t => Complex.arg (H (s, t) / H (s₀, t)) / (2 * Real.pi)
      have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) / H (s₀, t) ∈ Complex.slitPlane := by
        intro t ht
        apply mem_slitPlane_of_norm_sub_one_lt
        have h0ne := hne s₀ hs₀ t ht
        have hdistp : dist (s, t) (s₀, t) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hdist
        have hlt : ‖H (s, t) - H (s₀, t)‖ < m := by
          simpa [dist_eq_norm] using hδ_spec (s, t) ⟨hs, ht⟩ (s₀, t) ⟨hs₀, ht⟩ hdistp
        have hmle : m ≤ ‖H (s₀, t)‖ := hmin ⟨hs₀, ht⟩
        have hsub : H (s, t) / H (s₀, t) - 1 = (H (s, t) - H (s₀, t)) / H (s₀, t) := by
          field_simp [h0ne]
        rw [hsub, norm_div, div_lt_one (norm_pos_iff.2 h0ne)]
        linarith
      have hψc : ContinuousOn ψ (Set.Icc 0 1) := by
        have hHs : ContinuousOn (fun t => H (s, t)) (Set.Icc 0 1) :=
          hH.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs, ht⟩)
        have hHs₀ : ContinuousOn (fun t => H (s₀, t)) (Set.Icc 0 1) :=
          hH.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs₀, ht⟩)
        have hdiv : ContinuousOn (fun t => H (s, t) / H (s₀, t)) (Set.Icc 0 1) :=
          hHs.div hHs₀ (fun t ht => hne s₀ hs₀ t ht)
        have harg : ContinuousOn (fun t => Complex.arg (H (s, t) / H (s₀, t))) (Set.Icc 0 1) := by
          intro t ht
          exact (Complex.continuousAt_arg (hslit t ht)).comp_continuousWithinAt
            (f := fun t => H (s, t) / H (s₀, t)) (hdiv t ht)
        exact harg.div_const (2 * Real.pi)
      have hψeq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          H (s, t) = (‖H (s, t)‖ : ℂ) * exp2pi (φs₀ t + ψ t) := by
        intro t ht
        have h0ne := hne s₀ hs₀ t ht
        have hnorm0 : (‖H (s₀, t)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0ne)
        have hexp0 : exp2pi (φs₀ t) = H (s₀, t) / (‖H (s₀, t)‖ : ℂ) :=
          eq_div_of_mul_eq hnorm0 (by rw [mul_comm, ← hφs₀e t ht])
        have hstep_eq := norm_mul_exp2pi_arg (H (s, t) / H (s₀, t))
        have hnorm_div : (‖H (s, t) / H (s₀, t)‖ : ℂ) = (‖H (s, t)‖ : ℂ) / (‖H (s₀, t)‖ : ℂ) := by
          rw [norm_div]; push_cast; rfl
        rw [hnorm_div] at hstep_eq
        rw [exp2pi_add, hexp0]
        calc
          H (s, t) = (H (s, t) / H (s₀, t)) * H (s₀, t) := by field_simp [h0ne]
          _ = ((‖H (s, t)‖ : ℂ) / (‖H (s₀, t)‖ : ℂ) * exp2pi (ψ t)) * H (s₀, t) := by rw [← hstep_eq]
          _ = (‖H (s, t)‖ : ℂ) * ((H (s₀, t) / (‖H (s₀, t)‖ : ℂ)) * exp2pi (ψ t)) := by ring
      have hψloop : ψ 1 = ψ 0 := by simp [ψ, hloop s hs, hloop s₀ hs₀]
      rw [hW_eq s hs (fun t => φs₀ t + ψ t) (hφs₀c.add hψc) hψeq,
        hW_eq s₀ hs₀ φs₀ hφs₀c hφs₀e]
      linarith
    rw [hloc, dist_self]
    exact hε
  have hconst := const_of_int_valued zero_le_one hW_cont hW_int 1 ⟨zero_le_one, le_rfl⟩
  rw [hW_eq 1 ⟨zero_le_one, le_rfl⟩ φ₁ hφ₁c hφ₁,
    hW_eq 0 ⟨le_rfl, zero_le_one⟩ φ₀ hφ₀c hφ₀] at hconst
  exact hconst.symm

/-- Odd-loop lemma: a nonzero loop satisfying `g(t + 1/2) = -g(t)` has nonzero winding number. -/
private lemma odd_loop_winding_ne_zero {g : ℝ → ℂ}
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0)
    (hodd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), g (t + 1 / 2) = -g t)
    {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Set.Icc 0 1))
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = (‖g t‖ : ℂ) * exp2pi (φ t)) :
    φ 1 - φ 0 ≠ 0 := by
  have hsub1 : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right (by norm_num)
  have hshift_cont : ContinuousOn (fun t => φ (t + 1 / 2) - φ t - 1 / 2) (Set.Icc 0 (1 / 2)) := by
    have h1 : ContinuousOn (fun t => φ (t + 1 / 2)) (Set.Icc 0 (1 / 2)) :=
      hφc.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact (h1.sub (hφc.mono hsub1)).sub continuousOn_const
  have hshift_int : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∃ k : ℤ, φ (t + 1 / 2) - φ t - 1 / 2 = (k : ℝ) := by
    intro t ht
    have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := hsub1 ht
    have ht2 : t + 1 / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hφ (t + 1 / 2) ht2
    have h2 := hφ t ht1
    rw [hodd t ht, norm_neg] at h1
    have hnorm : (‖g t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne t ht1))
    have hexp : exp2pi (φ (t + 1 / 2)) = -exp2pi (φ t) := by
      apply mul_left_cancel₀ hnorm
      rw [← h1, mul_neg, ← h2]
    have hdiv : exp2pi (φ (t + 1 / 2) - φ t) = -1 := by
      rw [exp2pi_sub, hexp, neg_div, div_self]
      intro hz
      have := norm_exp2pi (φ t)
      rw [hz, norm_zero] at this
      norm_num at this
    obtain ⟨k, hk⟩ := (exp2pi_eq_neg_one_iff _).1 hdiv
    exact ⟨k, by linarith⟩
  have hconst := const_of_int_valued (by norm_num : (0 : ℝ) ≤ 1 / 2) hshift_cont hshift_int
    (1 / 2) ⟨by norm_num, le_rfl⟩
  obtain ⟨k, hk⟩ := hshift_int 0 ⟨le_rfl, by norm_num⟩
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h0half : (0 : ℝ) + 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, h0half] at hconst
  rw [h0half] at hk
  have hdiff : φ 1 - φ 0 = 2 * (k : ℝ) + 1 := by linarith
  intro hzero
  have h2k : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (k : ℝ) + 1) = 0)
  omega

/-- Self-contained 2D Invariance of Domain in `ℂ`: a continuous injection on a closed ball
maps its center into the interior of the image. -/
private theorem invariance_of_domain_2d {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (Metric.closedBall z₀ r))
    (hf_inj : Set.InjOn f (Metric.closedBall z₀ r)) :
    f z₀ ∈ interior (f '' Metric.closedBall z₀ r) := by
  have hcirc_mem : ∀ t : ℝ, z₀ + (r : ℂ) * exp2pi t ∈ Metric.closedBall z₀ r := by
    intro t
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp2pi, mul_one]
  have hrad_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      z₀ + (s * r : ℂ) * exp2pi t ∈ Metric.closedBall z₀ r := by
    intro s hs t
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_exp2pi, mul_one]
    have hsr : ‖(s * r : ℂ)‖ = s * r := by
      have : (s * r : ℂ) = ((s * r : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.1 hr.le)]
    rw [hsr]
    nlinarith [hs.2]
  have hneg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      z₀ - (s * r : ℂ) * exp2pi t ∈ Metric.closedBall z₀ r := by
    intro s hs t
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
      norm_exp2pi, mul_one]
    have hsr : ‖(s * r : ℂ)‖ = s * r := by
      have : (s * r : ℂ) = ((s * r : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.1 hr.le)]
    rw [hsr]
    nlinarith [hs.2]
  -- Step 1: Antipodal homotopy H(s, t) = f(z₀ + r e^{2πit}) - f(z₀ - s r e^{2πit})
  let H : ℝ × ℝ → ℂ := fun p =>
    f (z₀ + (r : ℂ) * exp2pi p.2) - f (z₀ - (p.1 * r : ℂ) * exp2pi p.2)
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => z₀ + (r : ℂ) * exp2pi p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (continuous_const.add (continuous_const.mul (continuous_exp2pi.comp continuous_snd))).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ => z₀ - (p.1 * r : ℂ) * exp2pi p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hc : Continuous (fun p : ℝ × ℝ => z₀ - ((p.1 : ℂ) * (r : ℂ)) * exp2pi p.2) :=
        continuous_const.sub (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).mul
          (continuous_exp2pi.comp continuous_snd))
      exact hc.continuousOn
    exact (hf_cont.comp h1 (fun p _ => hcirc_mem p.2)).sub
      (hf_cont.comp h2 (fun p hp => hneg_mem p.1 hp.1 p.2))
  have hH_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ≠ 0 := by
    intro s hs t _ hzero
    have heq := sub_eq_zero.1 hzero
    have hinj := hf_inj (hcirc_mem t) (hneg_mem s hs t) heq
    have hdiff : ((1 + s) * r : ℂ) * exp2pi t = 0 := by linear_combination hinj
    have h1sr : ((1 + s) * r : ℂ) ≠ 0 := by
      have : (1 + s) * r ≠ 0 := by nlinarith [hs.1]
      exact_mod_cast this
    have hexp0 : exp2pi t = 0 := (mul_eq_zero.1 hdiff).resolve_left h1sr
    have := norm_exp2pi t
    rw [hexp0, norm_zero] at this
    norm_num at this
  have hH_loop : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := by
    intro s _
    have he1 : exp2pi 1 = exp2pi 0 := by
      have h1 : exp2pi 1 = 1 := (exp2pi_eq_one_iff 1).2 ⟨1, by simp⟩
      have h0 : exp2pi 0 = 1 := (exp2pi_eq_one_iff 0).2 ⟨0, by simp⟩
      rw [h1, h0]
    simp [H, he1]
  -- Angle lifts for s = 0 and s = 1
  obtain ⟨φ₀, hφ₀c, hφ₀⟩ := exists_angle_lift
    (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩))
    (fun t ht => hH_ne 0 ⟨le_rfl, zero_le_one⟩ t ht)
  obtain ⟨φ₁, hφ₁c, hφ₁⟩ := exists_angle_lift
    (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩))
    (fun t ht => hH_ne 1 ⟨zero_le_one, le_rfl⟩ t ht)
  have hodd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), H (1, t + 1 / 2) = -H (1, t) := by
    intro t _
    have he : exp2pi (t + 1 / 2) = -exp2pi t := by
      rw [exp2pi_add, exp2pi_half]; ring
    simp only [H, he, mul_neg, sub_neg_eq_add, Complex.ofReal_one, one_mul]
    ring
  have hφ₁_ne : φ₁ 1 - φ₁ 0 ≠ 0 :=
    odd_loop_winding_ne_zero
      (fun t ht => hH_ne 1 ⟨zero_le_one, le_rfl⟩ t ht)
      hodd hφ₁c hφ₁
  have hφ₀_ne : φ₀ 1 - φ₀ 0 ≠ 0 := by
    rw [winding_homotopy hH_cont hH_ne hH_loop hφ₀c hφ₁c hφ₀ hφ₁]
    exact hφ₁_ne
  -- Step 2: Positive distance ε from f z₀ to the boundary circle f(z₀ + r e^{2πit})
  have hγ_cont : ContinuousOn (fun t : ℝ => f (z₀ + (r : ℂ) * exp2pi t) - f z₀) (Set.Icc 0 1) := by
    have heq : (fun t : ℝ => f (z₀ + (r : ℂ) * exp2pi t) - f z₀) = fun t => H (0, t) := by
      funext t; simp [H]
    rw [heq]
    exact hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩)
  obtain ⟨t₁, ht₁, hmin_γ⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hγ_cont.norm
  set ε : ℝ := ‖f (z₀ + (r : ℂ) * exp2pi t₁) - f z₀‖
  have hε : 0 < ε := by
    have : H (0, t₁) ≠ 0 := hH_ne 0 ⟨le_rfl, zero_le_one⟩ t₁ ht₁
    simpa [ε, H] using norm_pos_iff.2 this
  -- Step 3: Every w ∈ ball (f z₀) ε lies in f '' closedBall z₀ r
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε, hε, fun w hw => ?_⟩
  by_contra hw_not
  -- Homotopy K₁ from γ(t) = f(z₀ + r e^{2πit}) - f z₀ to f(z₀ + r e^{2πit}) - w
  let K₁ : ℝ × ℝ → ℂ := fun p =>
    f (z₀ + (r : ℂ) * exp2pi p.2) - ((1 - (p.1 : ℂ)) * f z₀ + (p.1 : ℂ) * w)
  have hK₁_cont : ContinuousOn K₁ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => z₀ + (r : ℂ) * exp2pi p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (continuous_const.add (continuous_const.mul (continuous_exp2pi.comp continuous_snd))).continuousOn
    have h2 : Continuous (fun p : ℝ × ℝ => (1 - (p.1 : ℂ)) * f z₀ + (p.1 : ℂ) * w) := by fun_prop
    exact (hf_cont.comp h1 (fun p _ => hcirc_mem p.2)).sub h2.continuousOn
  have hK₁_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, K₁ (s, t) ≠ 0 := by
    intro s hs t ht hzero
    have heq : f (z₀ + (r : ℂ) * exp2pi t) - f z₀ = (s : ℂ) * (w - f z₀) := by
      linear_combination hzero
    have hnorm_eq := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1] at hnorm_eq
    have hge : ε ≤ ‖f (z₀ + (r : ℂ) * exp2pi t) - f z₀‖ := hmin_γ ht
    have hlt : ‖w - f z₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have : s * ‖w - f z₀‖ < ε := by nlinarith [hs.2, norm_nonneg (w - f z₀)]
    linarith
  have hK₁_loop : ∀ s ∈ Set.Icc (0 : ℝ) 1, K₁ (s, 1) = K₁ (s, 0) := by
    intro s _
    have he1 : exp2pi 1 = exp2pi 0 := by
      rw [(exp2pi_eq_one_iff 1).2 ⟨1, by simp⟩, (exp2pi_eq_one_iff 0).2 ⟨0, by simp⟩]
    simp [K₁, he1]
  -- Homotopy K₂ from f(z₀) - w (constant) to f(z₀ + r e^{2πit}) - w
  let K₂ : ℝ × ℝ → ℂ := fun p => f (z₀ + (p.1 * r : ℂ) * exp2pi p.2) - w
  have hK₂_cont : ContinuousOn K₂ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1 : Continuous (fun p : ℝ × ℝ => z₀ + ((p.1 : ℂ) * (r : ℂ)) * exp2pi p.2) :=
      continuous_const.add (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).mul
        (continuous_exp2pi.comp continuous_snd))
    exact (hf_cont.comp h1.continuousOn (fun p hp => hrad_mem p.1 hp.1 p.2)).sub continuousOn_const
  have hK₂_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, K₂ (s, t) ≠ 0 := by
    intro s hs t _ hzero
    exact hw_not ⟨z₀ + (s * r : ℂ) * exp2pi t, hrad_mem s hs t, sub_eq_zero.1 hzero⟩
  have hK₂_loop : ∀ s ∈ Set.Icc (0 : ℝ) 1, K₂ (s, 1) = K₂ (s, 0) := by
    intro s _
    have he1 : exp2pi 1 = exp2pi 0 := by
      rw [(exp2pi_eq_one_iff 1).2 ⟨1, by simp⟩, (exp2pi_eq_one_iff 0).2 ⟨0, by simp⟩]
    simp [K₂, he1]
  obtain ⟨ψ, hψc, hψ⟩ := exists_angle_lift
    (hK₁_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩))
    (fun t ht => hK₁_ne 1 ⟨zero_le_one, le_rfl⟩ t ht)
  have hK₁0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, K₁ (0, t) = (‖K₁ (0, t)‖ : ℂ) * exp2pi (φ₀ t) := by
    intro t ht; simpa [K₁, H] using hφ₀ t ht
  have hK₂1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, K₂ (1, t) = (‖K₂ (1, t)‖ : ℂ) * exp2pi (ψ t) := by
    intro t ht; simpa [K₂, K₁] using hψ t ht
  have hK₂0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      K₂ (0, t) = (‖K₂ (0, t)‖ : ℂ) * exp2pi (Complex.arg (f z₀ - w) / (2 * Real.pi)) := by
    intro t _
    simpa [K₂] using (norm_mul_exp2pi_arg (f z₀ - w)).symm
  have hW1 := winding_homotopy hK₁_cont hK₁_ne hK₁_loop hφ₀c hψc hK₁0 hψ
  have hW2 := winding_homotopy hK₂_cont hK₂_ne hK₂_loop continuousOn_const hψc hK₂0 hK₂1
  exact hφ₀_ne (by linarith)

end Part3_InvarianceOfDomain2D

section Part4_LocalPlanarCharts

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(Metric.sphere (0 : E3) 1)

private def mkE3 (a b c : ℝ) : E3 :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1

private lemma mkE3_apply_0 (a b c : ℝ) : (mkE3 a b c) 0 = a := by
  simp [mkE3, EuclideanSpace.single_apply]

private lemma mkE3_apply_1 (a b c : ℝ) : (mkE3 a b c) 1 = b := by
  simp [mkE3, EuclideanSpace.single_apply]

private lemma mkE3_apply_2 (a b c : ℝ) : (mkE3 a b c) 2 = c := by
  simp [mkE3, EuclideanSpace.single_apply]

private lemma inner_e3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma norm_sq_e3 (u : E3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e3]
  ring

private lemma sphere_norm_sq (p : S2) : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
  have h1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have h2 := norm_sq_e3 p.1
  rw [h1, one_pow] at h2
  exact h2.symm

private def frameE1 (p : S2) : E3 :=
  let x := p.1 0; let y := p.1 1
  if 0 < x ^ 2 + y ^ 2 then
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    mkE3 (-y / r) (x / r) 0
  else mkE3 1 0 0

private def frameE2 (p : S2) : E3 :=
  let x := p.1 0; let y := p.1 1; let z := p.1 2
  if 0 < x ^ 2 + y ^ 2 then
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    mkE3 (-x * z / r) (-y * z / r) r
  else mkE3 0 1 0

private lemma frame_orthonormal (p : S2) :
    inner ℝ (frameE1 p) (frameE1 p) = 1 ∧
    inner ℝ (frameE2 p) (frameE2 p) = 1 ∧
    inner ℝ (frameE1 p) (frameE2 p) = 0 ∧
    inner ℝ (frameE1 p) p.1 = 0 ∧
    inner ℝ (frameE2 p) p.1 = 0 := by
  have hp := sphere_norm_sq p
  by_cases hxy : 0 < p.1 0 ^ 2 + p.1 1 ^ 2
  · set r := Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2)
    have hrpos : 0 < r := Real.sqrt_pos.2 hxy
    have hr2 : r ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 := Real.sq_sqrt hxy.le
    have h1 : frameE1 p = mkE3 (-p.1 1 / r) (p.1 0 / r) 0 := by simp [frameE1, r, hxy]
    have h2 : frameE2 p = mkE3 (-p.1 0 * p.1 2 / r) (-p.1 1 * p.1 2 / r) r := by
      simp [frameE2, r, hxy]
    rw [h1, h2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [inner_e3, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      field_simp [hrpos.ne']; linarith [hr2]
    · simp only [inner_e3, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      field_simp [hrpos.ne']
      nlinarith [hr2, hp]
    · simp only [inner_e3, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      field_simp [hrpos.ne']; ring
    · simp only [inner_e3, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      field_simp [hrpos.ne']; ring
    · simp only [inner_e3, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      field_simp [hrpos.ne']; rw [hr2]; ring
  · have hx0 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    have hy0 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    have h1 : frameE1 p = mkE3 1 0 0 := by simp [frameE1, hxy]
    have h2 : frameE2 p = mkE3 0 1 0 := by simp [frameE2, hxy]
    rw [h1, h2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [inner_e3, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2] <;> simp [hx0, hy0]

private lemma frame_parseval (p : S2) (q : E3) :
    q = (inner ℝ q (frameE1 p)) • frameE1 p +
        (inner ℝ q (frameE2 p)) • frameE2 p +
        (inner ℝ q p.1) • p.1 := by
  have hp := sphere_norm_sq p
  ext i
  by_cases hxy : 0 < p.1 0 ^ 2 + p.1 1 ^ 2
  · set r := Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2)
    have hrpos : 0 < r := Real.sqrt_pos.2 hxy
    have hr2 : r ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 := Real.sq_sqrt hxy.le
    have hrz : r ^ 2 + p.1 2 ^ 2 = 1 := by linarith [hr2, hp]
    have h1 : frameE1 p = mkE3 (-p.1 1 / r) (p.1 0 / r) 0 := by simp [frameE1, r, hxy]
    have h2 : frameE2 p = mkE3 (-p.1 0 * p.1 2 / r) (-p.1 1 * p.1 2 / r) r := by
      simp [frameE2, r, hxy]
    rw [h1, h2]
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_e3,
        mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      have h_alg : (q 0 * (-(p.1 1) / r) + q 1 * (p.1 0 / r) + q 2 * 0) * (-(p.1 1) / r) +
          (q 0 * (-(p.1 0) * p.1 2 / r) + q 1 * (-(p.1 1) * p.1 2 / r) + q 2 * r) * (-(p.1 0) * p.1 2 / r) +
          (q 0 * p.1 0 + q 1 * p.1 1 + q 2 * p.1 2) * p.1 0 =
          q 0 * ((p.1 1 ^ 2 + p.1 0 ^ 2 * (r ^ 2 + p.1 2 ^ 2)) / r ^ 2) +
          q 1 * (p.1 0 * p.1 1 * (r ^ 2 + p.1 2 ^ 2 - 1) / r ^ 2) := by
        field_simp [hrpos.ne']; ring
      rw [h_alg, hrz]
      have hnum : p.1 1 ^ 2 + p.1 0 ^ 2 * 1 = r ^ 2 := by linarith [hr2]
      rw [hnum, div_self (pow_ne_zero 2 hrpos.ne')]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_e3,
        mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      have h_alg : (q 0 * (-(p.1 1) / r) + q 1 * (p.1 0 / r) + q 2 * 0) * (p.1 0 / r) +
          (q 0 * (-(p.1 0) * p.1 2 / r) + q 1 * (-(p.1 1) * p.1 2 / r) + q 2 * r) * (-(p.1 1) * p.1 2 / r) +
          (q 0 * p.1 0 + q 1 * p.1 1 + q 2 * p.1 2) * p.1 1 =
          q 1 * ((p.1 0 ^ 2 + p.1 1 ^ 2 * (r ^ 2 + p.1 2 ^ 2)) / r ^ 2) +
          q 0 * (p.1 0 * p.1 1 * (r ^ 2 + p.1 2 ^ 2 - 1) / r ^ 2) := by
        field_simp [hrpos.ne']; ring
      rw [h_alg, hrz]
      have hnum : p.1 0 ^ 2 + p.1 1 ^ 2 * 1 = r ^ 2 := by linarith [hr2]
      rw [hnum, div_self (pow_ne_zero 2 hrpos.ne')]
      ring
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_e3,
        mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      have h_alg : (q 0 * (-(p.1 1) / r) + q 1 * (p.1 0 / r) + q 2 * 0) * 0 +
          (q 0 * (-(p.1 0) * p.1 2 / r) + q 1 * (-(p.1 1) * p.1 2 / r) + q 2 * r) * r +
          (q 0 * p.1 0 + q 1 * p.1 1 + q 2 * p.1 2) * p.1 2 =
          q 2 * (r ^ 2 + p.1 2 ^ 2) := by
        field_simp [hrpos.ne']; ring
      rw [h_alg, hrz, mul_one]
  · have hx0 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    have hy0 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    have hz2 : p.1 2 ^ 2 = 1 := by nlinarith
    have h1 : frameE1 p = mkE3 1 0 0 := by simp [frameE1, hxy]
    have h2 : frameE2 p = mkE3 0 1 0 := by simp [frameE2, hxy]
    rw [h1, h2]
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_e3,
        mkE3_apply_0, mkE3_apply_1, mkE3_apply_2, hx0, hy0]; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_e3,
        mkE3_apply_0, mkE3_apply_1, mkE3_apply_2, hx0, hy0]; ring
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_e3,
        mkE3_apply_0, mkE3_apply_1, mkE3_apply_2, hx0, hy0]; linear_combination -q 2 * hz2

private lemma norm_sq_lincomb_frame (p : S2) (a b c : ℝ) :
    ‖a • frameE1 p + b • frameE2 p + c • p.1‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have ⟨he1, he2, he12, he1p, he2p⟩ := frame_orthonormal p
  have hpp : inner ℝ p.1 p.1 = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.2, one_pow]
  have he21 : inner ℝ (frameE2 p) (frameE1 p) = 0 := by rw [real_inner_comm]; exact he12
  have hpe1 : inner ℝ p.1 (frameE1 p) = 0 := by rw [real_inner_comm]; exact he1p
  have hpe2 : inner ℝ p.1 (frameE2 p) = 0 := by rw [real_inner_comm]; exact he2p
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    he1, he2, he12, he1p, he2p, hpp, he21, hpe1, hpe2]
  ring

private def stereoInv (p : S2) (w : ℂ) : S2 :=
  ⟨(2 * w.re / (1 + ‖w‖ ^ 2)) • frameE1 p +
   (2 * w.im / (1 + ‖w‖ ^ 2)) • frameE2 p +
   ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) • p.1, by
    rw [mem_sphere_zero_iff_norm]
    have hpos : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq : ‖(2 * w.re / (1 + ‖w‖ ^ 2)) • frameE1 p +
        (2 * w.im / (1 + ‖w‖ ^ 2)) • frameE2 p +
        ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) • p.1‖ ^ 2 = 1 := by
      rw [norm_sq_lincomb_frame]
      field_simp [hpos.ne']
      nlinarith [hw2]
    nlinarith [norm_nonneg ((2 * w.re / (1 + ‖w‖ ^ 2)) • frameE1 p +
      (2 * w.im / (1 + ‖w‖ ^ 2)) • frameE2 p + ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) • p.1)]⟩

private def stereoFwd (p : S2) (q : S2) : ℂ :=
  ((inner ℝ q.1 (frameE1 p) / (1 + inner ℝ q.1 p.1) : ℝ) : ℂ) +
  ((inner ℝ q.1 (frameE2 p) / (1 + inner ℝ q.1 p.1) : ℝ) : ℂ) * Complex.I

private lemma stereoInv_zero (p : S2) : stereoInv p 0 = p := by
  apply Subtype.ext
  simp [stereoInv]

private lemma continuous_stereoInv (p : S2) : Continuous (stereoInv p) := by
  refine Continuous.subtype_mk ?_ _
  have hden : ∀ w : ℂ, 1 + ‖w‖ ^ 2 ≠ 0 := fun w => by positivity
  have hc1 : Continuous (fun w : ℂ => 2 * w.re / (1 + ‖w‖ ^ 2)) :=
    (continuous_const.mul Complex.continuous_re).div
      (continuous_const.add (continuous_norm.pow 2)) hden
  have hc2 : Continuous (fun w : ℂ => 2 * w.im / (1 + ‖w‖ ^ 2)) :=
    (continuous_const.mul Complex.continuous_im).div
      (continuous_const.add (continuous_norm.pow 2)) hden
  have hc3 : Continuous (fun w : ℂ => (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) :=
    (continuous_const.sub (continuous_norm.pow 2)).div
      (continuous_const.add (continuous_norm.pow 2)) hden
  exact ((hc1.smul continuous_const).add (hc2.smul continuous_const)).add (hc3.smul continuous_const)

private lemma one_add_inner_pos {p q : S2} (hne : q.1 ≠ -p.1) : 0 < 1 + inner ℝ q.1 p.1 := by
  have hne0 : q.1 + p.1 ≠ 0 := by
    intro h
    exact hne (eq_neg_of_add_eq_zero_left h)
  have hpos : 0 < ‖q.1 + p.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne0)
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.1 q.2, mem_sphere_zero_iff_norm.1 p.2] at hpos
  have hcomm : inner ℝ p.1 q.1 = inner ℝ q.1 p.1 := real_inner_comm q.1 p.1
  linarith

private lemma continuousOn_stereoFwd (p : S2) :
    ContinuousOn (stereoFwd p) {q : S2 | q.1 ≠ -p.1} := by
  have hden : ∀ q ∈ {q : S2 | q.1 ≠ -p.1}, 1 + inner ℝ q.1 p.1 ≠ 0 :=
    fun q hq => (one_add_inner_pos hq).ne'
  have hi1 : Continuous (fun q : S2 => inner ℝ q.1 (frameE1 p)) :=
    continuous_subtype_val.inner continuous_const
  have hi2 : Continuous (fun q : S2 => inner ℝ q.1 (frameE2 p)) :=
    continuous_subtype_val.inner continuous_const
  have hip : Continuous (fun q : S2 => 1 + inner ℝ q.1 p.1) :=
    continuous_const.add (continuous_subtype_val.inner continuous_const)
  have hc1 : ContinuousOn (fun q : S2 => inner ℝ q.1 (frameE1 p) / (1 + inner ℝ q.1 p.1))
      {q : S2 | q.1 ≠ -p.1} := hi1.continuousOn.div hip.continuousOn hden
  have hc2 : ContinuousOn (fun q : S2 => inner ℝ q.1 (frameE2 p) / (1 + inner ℝ q.1 p.1))
      {q : S2 | q.1 ≠ -p.1} := hi2.continuousOn.div hip.continuousOn hden
  exact (Complex.continuous_ofReal.comp_continuousOn hc1).add
    ((Complex.continuous_ofReal.comp_continuousOn hc2).mul continuousOn_const)

private lemma stereoFwd_stereoInv (p : S2) (w : ℂ) : stereoFwd p (stereoInv p w) = w := by
  have hpos : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have ⟨he1, he2, he12, he1p, he2p⟩ := frame_orthonormal p
  have hpp : inner ℝ p.1 p.1 = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.2, one_pow]
  have he21 : inner ℝ (frameE2 p) (frameE1 p) = 0 := by rw [real_inner_comm]; exact he12
  have hpe1 : inner ℝ p.1 (frameE1 p) = 0 := by rw [real_inner_comm]; exact he1p
  have hpe2 : inner ℝ p.1 (frameE2 p) = 0 := by rw [real_inner_comm]; exact he2p
  have h1 : inner ℝ (stereoInv p w).1 (frameE1 p) = 2 * w.re / (1 + ‖w‖ ^ 2) := by
    simp only [stereoInv, inner_add_left, inner_smul_left, conj_trivial, he1, he21, hpe1]
    ring
  have h2 : inner ℝ (stereoInv p w).1 (frameE2 p) = 2 * w.im / (1 + ‖w‖ ^ 2) := by
    simp only [stereoInv, inner_add_left, inner_smul_left, conj_trivial, he2, he12, hpe2]
    ring
  have h3 : inner ℝ (stereoInv p w).1 p.1 = (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) := by
    simp only [stereoInv, inner_add_left, inner_smul_left, conj_trivial, he1p, he2p, hpp]
    ring
  have hden : 1 + (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) = 2 / (1 + ‖w‖ ^ 2) := by
    field_simp [hpos.ne']; ring
  apply Complex.ext
  · simp only [stereoFwd, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      h1, h3, hden]
    field_simp [hpos.ne']
  · simp only [stereoFwd, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add,
      h2, h3, hden]
    field_simp [hpos.ne']

private lemma stereoInv_injective (p : S2) : Function.Injective (stereoInv p) :=
  Function.LeftInverse.injective (stereoFwd_stereoInv p)

private lemma stereoInv_stereoFwd {p q : S2} (hq : q.1 ≠ -p.1) :
    stereoInv p (stereoFwd p q) = q := by
  have hpos : 0 < 1 + inner ℝ q.1 p.1 := one_add_inner_pos hq
  set a := inner ℝ q.1 (frameE1 p)
  set b := inner ℝ q.1 (frameE2 p)
  set c := inner ℝ q.1 p.1
  have hpars := frame_parseval p q.1
  have habc : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have hq1 : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 q.2, one_pow]
    conv_lhs at hq1 => rw [hpars]
    rw [norm_sq_lincomb_frame] at hq1
    exact hq1
  have hw_re : (stereoFwd p q).re = a / (1 + c) := by
    simp only [stereoFwd, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, a, c]
  have hw_im : (stereoFwd p q).im = b / (1 + c) := by
    simp only [stereoFwd, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add, b, c]
  have hw_sq : ‖stereoFwd p q‖ ^ 2 = (1 - c) / (1 + c) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]
    field_simp [hpos.ne']
    nlinarith [habc]
  apply Subtype.ext
  change _ = q.1
  conv_rhs => rw [hpars]
  simp only [stereoInv, hw_re, hw_im, hw_sq]
  have h1 : 2 * (a / (1 + c)) / (1 + (1 - c) / (1 + c)) = a := by
    field_simp [hpos.ne']; ring
  have h2 : 2 * (b / (1 + c)) / (1 + (1 - c) / (1 + c)) = b := by
    field_simp [hpos.ne']; ring
  have h3 : (1 - (1 - c) / (1 + c)) / (1 + (1 - c) / (1 + c)) = c := by
    field_simp [hpos.ne']; ring
  rw [h1, h2, h3]

/-- 2D Invariance of Domain into `S2`. -/
private lemma invariance_of_domain_to_S2 {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → S2}
    (hf_cont : ContinuousOn f (Metric.closedBall z₀ r))
    (hf_inj : Set.InjOn f (Metric.closedBall z₀ r)) :
    f z₀ ∈ interior (f '' Metric.closedBall z₀ r) := by
  set p := f z₀
  have hopen_dom : IsOpen {q : S2 | q.1 ≠ -p.1} :=
    isOpen_ne.preimage continuous_subtype_val
  have hp_mem : p ∈ {q : S2 | q.1 ≠ -p.1} := by
    intro h
    have h0 : p.1 = 0 := by
      have h2 : p.1 + p.1 = 0 := by
        have hadd := congrArg (· + p.1) h
        simpa [neg_add_cancel] using hadd
      exact (smul_eq_zero.1 (by rwa [← two_smul ℝ] at h2)).resolve_left (by norm_num)
    have := mem_sphere_zero_iff_norm.1 p.2
    rw [h0, norm_zero] at this
    norm_num at this
  have hcont_at : ContinuousWithinAt f (Metric.closedBall z₀ r) z₀ :=
    hf_cont z₀ (Metric.mem_closedBall_self hr.le)
  have hnhds : f ⁻¹' {q : S2 | q.1 ≠ -p.1} ∈ nhdsWithin z₀ (Metric.closedBall z₀ r) :=
    hcont_at.preimage_mem_nhdsWithin (hopen_dom.mem_nhds hp_mem)
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨δ, hδ, hδ_sub⟩ := hnhds
  set r' := min r (δ / 2)
  have hr' : 0 < r' := lt_min hr (by positivity)
  have hsub_ball : Metric.closedBall z₀ r' ⊆ Metric.closedBall z₀ r :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hsub_dom : ∀ z ∈ Metric.closedBall z₀ r', (f z).1 ≠ -p.1 := by
    intro z hz
    have h1 : z ∈ Metric.ball z₀ δ := by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz
      have : r' ≤ δ / 2 := min_le_right _ _
      linarith
    exact hδ_sub ⟨h1, hsub_ball hz⟩
  let g : ℂ → ℂ := fun z => stereoFwd p (f z)
  have hg_cont : ContinuousOn g (Metric.closedBall z₀ r') :=
    (continuousOn_stereoFwd p).comp (hf_cont.mono hsub_ball) hsub_dom
  have hg_inj : Set.InjOn g (Metric.closedBall z₀ r') := by
    intro z₁ hz₁ z₂ hz₂ heq
    change stereoFwd p (f z₁) = stereoFwd p (f z₂) at heq
    have hf12 : f z₁ = f z₂ := by
      rw [← stereoInv_stereoFwd (hsub_dom z₁ hz₁), ← stereoInv_stereoFwd (hsub_dom z₂ hz₂), heq]
    exact hf_inj (hsub_ball hz₁) (hsub_ball hz₂) hf12
  have hint := invariance_of_domain_2d hr' hg_cont hg_inj
  rw [mem_interior_iff_mem_nhds] at hint ⊢
  have hpre : (stereoFwd p) ⁻¹' (g '' Metric.closedBall z₀ r') ∩ {q : S2 | q.1 ≠ -p.1} ⊆
      f '' Metric.closedBall z₀ r := by
    rintro q ⟨⟨z, hz, hgz⟩, hqdom⟩
    change stereoFwd p (f z) = stereoFwd p q at hgz
    refine ⟨z, hsub_ball hz, ?_⟩
    rw [← stereoInv_stereoFwd (hsub_dom z hz), ← stereoInv_stereoFwd hqdom, hgz]
  have hcont_p : ContinuousAt (stereoFwd p) p :=
    (continuousOn_stereoFwd p).continuousAt (hopen_dom.mem_nhds hp_mem)
  exact Filter.mem_of_superset
    (Filter.inter_mem (hcont_p.preimage_mem_nhds hint) (hopen_dom.mem_nhds hp_mem)) hpre

/-- Any continuous injection from an open set `U ⊆ S2` to `ℂ` is an open map. -/
private lemma isOpenMap_from_S2_to_C {U : Set S2} (hU : IsOpen U) {g : ↥U → ℂ}
    (hg_cont : Continuous g) (hg_inj : Function.Injective g) : IsOpenMap g := by
  classical
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨x, hxV, rfl⟩
  have hV_S2 : IsOpen (Subtype.val '' V) := hU.isOpenMap_subtype_val V hV
  have hx_mem : x.1 ∈ Subtype.val '' V := ⟨x, hxV, rfl⟩
  have hpre_open : IsOpen ((stereoInv x.1) ⁻¹' (Subtype.val '' V)) :=
    hV_S2.preimage (continuous_stereoInv x.1)
  have h0_mem : (0 : ℂ) ∈ (stereoInv x.1) ⁻¹' (Subtype.val '' V) := by
    simpa [stereoInv_zero] using hx_mem
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hpre_open 0 h0_mem
  have hr2 : 0 < r / 2 := by positivity
  have hcb_sub : ∀ z ∈ Metric.closedBall (0 : ℂ) (r / 2), stereoInv x.1 z ∈ Subtype.val '' V := by
    intro z hz
    apply hr_sub
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz; linarith
  have hball_U : ∀ z ∈ Metric.ball (0 : ℂ) r, stereoInv x.1 z ∈ U := by
    intro z hz
    obtain ⟨y, _, hy⟩ := hr_sub hz
    rw [← hy]; exact y.2
  let f : ℂ → ℂ := fun z =>
    if hz : stereoInv x.1 z ∈ U then g ⟨stereoInv x.1 z, hz⟩ else 0
  have hf_cont_ball : ContinuousOn f (Metric.ball (0 : ℂ) r) := by
    intro z hz
    have hcont_at : ContinuousAt f z := by
      have hlift : Continuous (fun p : Metric.ball (0 : ℂ) r =>
          g ⟨stereoInv x.1 p.1, hball_U p.1 p.2⟩) :=
        hg_cont.comp (Continuous.subtype_mk ((continuous_stereoInv x.1).comp continuous_subtype_val) _)
      have hopenB : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
      have hca := hlift.continuousAt (x := ⟨z, hz⟩)
      rw [Metric.continuousAt_iff] at hca ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := hca ε hε
      obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.isOpen_iff.1 hopenB z hz
      refine ⟨min δ δ', lt_min hδ hδ', fun w hw => ?_⟩
      have hwB : w ∈ Metric.ball (0 : ℂ) r := hδ'_sub (lt_of_lt_of_le hw (min_le_right _ _))
      have hwδ : dist (⟨w, hwB⟩ : Metric.ball (0 : ℂ) r) ⟨z, hz⟩ < δ :=
        lt_of_lt_of_le hw (min_le_left _ _)
      have hspec := hδ_spec hwδ
      simpa [f, hball_U w hwB, hball_U z hz] using hspec
    exact hcont_at.continuousWithinAt
  have hf_cont : ContinuousOn f (Metric.closedBall (0 : ℂ) (r / 2)) :=
    hf_cont_ball.mono (Metric.closedBall_subset_ball (by linarith))
  have hf_inj : Set.InjOn f (Metric.closedBall (0 : ℂ) (r / 2)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := hball_U z₁ (Metric.closedBall_subset_ball (by linarith) hz₁)
    have h2 := hball_U z₂ (Metric.closedBall_subset_ball (by linarith) hz₂)
    simp only [f, h1, h2, ↓reduceDIte] at heq
    have hsub := hg_inj heq
    exact stereoInv_injective x.1 (congrArg Subtype.val hsub)
  have hint := invariance_of_domain_2d hr2 hf_cont hf_inj
  have hf0 : f 0 = g x := by
    have h0U : stereoInv x.1 0 ∈ U := by simpa [stereoInv_zero] using x.2
    simp only [f, h0U, ↓reduceDIte]
    congr 1; apply Subtype.ext; exact stereoInv_zero x.1
  rw [hf0, mem_interior_iff_mem_nhds] at hint
  refine Filter.mem_of_superset hint ?_
  rintro y ⟨z, hz, rfl⟩
  obtain ⟨u, huV, huz⟩ := hcb_sub z hz
  have hzU : stereoInv x.1 z ∈ U := by rw [← huz]; exact u.2
  refine ⟨u, huV, ?_⟩
  simp only [f, hzU, ↓reduceDIte]
  congr 1; apply Subtype.ext; exact huz

/-- A punctured open ball in `ℂ` is path-connected, hence connected. -/
private lemma isConnected_punctured_ball {z₀ z₁ : ℂ} {ε : ℝ}
    (hz₁ : z₁ ∈ Metric.ball z₀ ε) : IsConnected (Metric.ball z₀ ε \ {z₁}) := by
  have hopen : IsOpen (Metric.ball z₀ ε) := Metric.isOpen_ball
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hopen z₁ hz₁
  have hne : (Metric.ball z₀ ε \ {z₁}).Nonempty := by
    refine ⟨z₁ + ((δ / 2 : ℝ) : ℂ), hδ_sub ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · intro h
      rw [Set.mem_singleton_iff] at h
      have h0 : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination h
      have : δ / 2 = 0 := Complex.ofReal_eq_zero.1 h0
      linarith
  refine IsPathConnected.isConnected ⟨hne.some, hne.some_mem, fun b hb => ?_⟩
  set a := hne.some
  have ha : a ∈ Metric.ball z₀ ε \ {z₁} := hne.some_mem
  let dirs : Fin 3 → ℂ := ![1, Complex.I, 1 + Complex.I]
  have hnot_col : ∃ k : Fin 3,
      (∀ t : ℝ, (t : ℂ) * (a - z₁) ≠ dirs k) ∧ (∀ t : ℝ, (t : ℂ) * (b - z₁) ≠ dirs k) := by
    have huniq : ∀ v : ℂ, ∀ j k : Fin 3, j ≠ k →
        (∃ t : ℝ, (t : ℂ) * v = dirs j) → ¬ ∃ s : ℝ, (s : ℂ) * v = dirs k := by
      intro v j k hjk ⟨t, ht⟩ ⟨s, hs⟩
      have hv0 : v ≠ 0 := by
        intro hv; rw [hv, mul_zero] at ht
        fin_cases j
        · simp [dirs] at ht
        · exact Complex.I_ne_zero ht.symm
        · have := congrArg Complex.re ht; simp [dirs] at this
      have ht0 : t ≠ 0 := by
        intro h; rw [h, Complex.ofReal_zero, zero_mul] at ht
        fin_cases j
        · simp [dirs] at ht
        · exact Complex.I_ne_zero ht.symm
        · have := congrArg Complex.re ht; simp [dirs] at this
      have hrel : dirs k = ((s / t : ℝ) : ℂ) * dirs j := by
        rw [← ht, ← hs, ← mul_assoc]
        congr 1; push_cast; field_simp [ht0]
      fin_cases j <;> fin_cases k
      · exact hjk rfl
      · have := congrArg Complex.im hrel; simp [dirs] at this
      · have hre := congrArg Complex.re hrel; have him := congrArg Complex.im hrel
        simp [dirs] at hre him
      · have := congrArg Complex.re hrel; simp [dirs] at this
      · exact hjk rfl
      · have hre := congrArg Complex.re hrel; have him := congrArg Complex.im hrel
        simp [dirs] at hre him
      · have hre := congrArg Complex.re hrel; have him := congrArg Complex.im hrel
        simp [dirs] at hre him; linarith
      · have hre := congrArg Complex.re hrel; have him := congrArg Complex.im hrel
        simp [dirs] at hre him; linarith
      · exact hjk rfl
    by_contra hall
    push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    rcases (em (∃ t : ℝ, (t : ℂ) * (a - z₁) = dirs 0)) with ha0 | nha0
    · rcases (em (∃ t : ℝ, (t : ℂ) * (a - z₁) = dirs 1)) with ha1 | nha1
      · exact huniq (a - z₁) 0 1 (by decide) ha0 ha1
      · rcases (em (∃ t : ℝ, (t : ℂ) * (a - z₁) = dirs 2)) with ha2 | nha2
        · exact huniq (a - z₁) 0 2 (by decide) ha0 ha2
        · exact huniq (b - z₁) 1 2 (by decide) (h1 (by simpa using nha1)) (h2 (by simpa using nha2))
    · rcases (em (∃ t : ℝ, (t : ℂ) * (a - z₁) = dirs 1)) with ha1 | nha1
      · rcases (em (∃ t : ℝ, (t : ℂ) * (a - z₁) = dirs 2)) with ha2 | nha2
        · exact huniq (a - z₁) 1 2 (by decide) ha1 ha2
        · exact huniq (b - z₁) 0 2 (by decide) (h0 (by simpa using nha0)) (h2 (by simpa using nha2))
      · exact huniq (b - z₁) 0 1 (by decide) (h0 (by simpa using nha0)) (h1 (by simpa using nha1))
  obtain ⟨k, hka, hkb⟩ := hnot_col
  set m : ℂ := z₁ + ((δ / 4 : ℝ) : ℂ) * dirs k
  have hm_ball : m ∈ Metric.ball z₀ ε := by
    apply hδ_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hdk : ‖dirs k‖ ≤ 2 := by
      fin_cases k
      · simp [dirs]
      · simp [dirs]
      · calc ‖(1 : ℂ) + Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
          _ = 2 := by norm_num
    nlinarith
  have hseg : ∀ (u : ℂ), u ∈ Metric.ball z₀ ε \ {z₁} →
      (∀ t : ℝ, (t : ℂ) * (u - z₁) ≠ dirs k) →
      JoinedIn (Metric.ball z₀ ε \ {z₁}) u m := by
    intro u hu hku
    refine ⟨{
      toFun := fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * m
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => ?_⟩
    refine ⟨?_, ?_⟩
    · have hcvx := convex_ball z₀ ε
      have h1 : (1 - (t : ℝ)) • u + (t : ℝ) • m ∈ Metric.ball z₀ ε :=
        hcvx hu.1 hm_ball (sub_nonneg.2 t.2.2) t.2.1 (by ring)
      simpa [Complex.real_smul] using h1
    · intro heq
      rw [Set.mem_singleton_iff] at heq
      change ((1 - (t : ℝ) : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * m = z₁ at heq
      have hne_u : u ≠ z₁ := hu.2
      by_cases ht0 : (t : ℝ) = 0
      · simp [ht0] at heq; exact hne_u heq
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        have hlin : (1 - ((t : ℝ) : ℂ)) * (u - z₁) +
            ((t : ℝ) : ℂ) * ((δ : ℂ) / 4) * dirs k = 0 := by
          simp only [m, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
            Complex.ofReal_ofNat] at heq
          linear_combination heq
        have hdenC : ((t : ℝ) : ℂ) * ((δ : ℂ) / 4) ≠ 0 := by
          have htC : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 htpos.ne'
          have hδC : (δ : ℂ) / 4 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.2 hδ.ne') (by norm_num)
          exact mul_ne_zero htC hδC
        have hsc : ((-(1 - (t : ℝ)) / ((t : ℝ) * (δ / 4)) : ℝ) : ℂ) * (u - z₁) = dirs k := by
          apply mul_left_cancel₀ hdenC
          have h1 : ((t : ℝ) : ℂ) * ((δ : ℂ) / 4) *
              (((-(1 - (t : ℝ)) / ((t : ℝ) * (δ / 4)) : ℝ) : ℂ)) = -(1 - ((t : ℝ) : ℂ)) := by
            push_cast
            have htC : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 htpos.ne'
            have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
            field_simp [htC, hδC]
          calc
            ((t : ℝ) : ℂ) * ((δ : ℂ) / 4) * (((-(1 - (t : ℝ)) / ((t : ℝ) * (δ / 4)) : ℝ) : ℂ) * (u - z₁))
                = (((t : ℝ) : ℂ) * ((δ : ℂ) / 4) * (((-(1 - (t : ℝ)) / ((t : ℝ) * (δ / 4)) : ℝ) : ℂ))) * (u - z₁) := by ring
            _ = -(1 - ((t : ℝ) : ℂ)) * (u - z₁) := by rw [h1]
            _ = ((t : ℝ) : ℂ) * ((δ : ℂ) / 4) * dirs k := by linear_combination -hlin
        exact hku _ hsc
  exact (hseg a ha hka).trans (hseg b hb hkb).symm

/-- A continuous, injective, open affine chart from an open set `U ⊆ S2` to `ℂ`. -/
private structure PlanarChart (U : Set S2) (c : ConvexOperations (↥U)) where
  toFun : ↥U → ℂ
  continuous_toFun : Continuous toFun
  injective : Function.Injective toFun
  isOpenMap : IsOpenMap toFun
  map_mix : ∀ (t : Set.Icc (0 : ℝ) 1) (x y : ↥U),
    toFun (mix c t x y) = ((1 - t.1 : ℝ) : ℂ) * toFun x + ((t.1 : ℝ) : ℂ) * toFun y

/-- Helper: every point in `Metric.closedBall ((1 + I)/3) (1/6)` lies strictly in the unit triangle. -/
private lemma ball_in_triangle {z : ℂ}
    (hz : z ∈ Metric.closedBall (((1 : ℂ) + Complex.I) / 3) (1 / 6)) :
    0 ≤ z.re ∧ 0 ≤ z.im ∧ 0 ≤ 1 - z.re - z.im := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hre : |z.re - 1 / 3| ≤ 1 / 6 := by
    have h1 := Complex.abs_re_le_norm (z - ((1 : ℂ) + Complex.I) / 3)
    have h2 : (z - ((1 : ℂ) + Complex.I) / 3).re = z.re - 1 / 3 := by
      simp [div_eq_mul_inv]
    rw [h2] at h1; linarith
  have him : |z.im - 1 / 3| ≤ 1 / 6 := by
    have h1 := Complex.abs_im_le_norm (z - ((1 : ℂ) + Complex.I) / 3)
    have h2 : (z - ((1 : ℂ) + Complex.I) / 3).im = z.im - 1 / 3 := by
      simp [div_eq_mul_inv]
    rw [h2] at h1; linarith
  have hre' := abs_le.1 hre
  have him' := abs_le.1 him
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Every nonempty open chart `U ⊆ S2` admits 3 affinely independent points in `ConeVec c`. -/
private lemma exists_three_affIndep {U : Set S2} (hU : IsOpen U) (hUne : U.Nonempty)
    (c : ConvexOperations (↥U)) :
    ∃ p₀ p₁ p₂ : ↥U, ∀ a b : ℝ,
      a • (coneEmbed c p₁ - coneEmbed c p₀) + b • (coneEmbed c p₂ - coneEmbed c p₀) = 0 →
        a = 0 ∧ b = 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hUne
  let p₀ : ↥U := ⟨x₀, hx₀⟩
  have hpre_open : IsOpen ((stereoInv x₀) ⁻¹' U) := hU.preimage (continuous_stereoInv x₀)
  have h0_mem : (0 : ℂ) ∈ (stereoInv x₀) ⁻¹' U := by simpa [stereoInv_zero] using hx₀
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hpre_open 0 h0_mem
  have hp₁_mem : stereoInv x₀ ((r / 2 : ℝ) : ℂ) ∈ U := by
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  let p₁ : ↥U := ⟨stereoInv x₀ ((r / 2 : ℝ) : ℂ), hp₁_mem⟩
  have hp₁_ne : p₁ ≠ p₀ := by
    intro h
    have hval : stereoInv x₀ ((r / 2 : ℝ) : ℂ) = stereoInv x₀ 0 := by
      rw [stereoInv_zero]
      exact congrArg Subtype.val h
    have h0 := stereoInv_injective x₀ hval
    have : r / 2 = 0 := Complex.ofReal_eq_zero.1 h0
    linarith
  let v₁ : ConeVec c := coneEmbed c p₁ - coneEmbed c p₀
  have hv₁ : v₁ ≠ 0 := by
    intro h
    exact hp₁_ne (coneEmbed_injective c (sub_eq_zero.1 h))
  by_contra hno
  have hdep : ∀ x : ↥U, ∃ t : ℝ, coneEmbed c x - coneEmbed c p₀ = t • v₁ := by
    intro x
    have h1 : ¬ ∀ a b : ℝ, a • v₁ + b • (coneEmbed c x - coneEmbed c p₀) = 0 → a = 0 ∧ b = 0 := by
      intro hall
      exact hno ⟨p₀, p₁, x, hall⟩
    push Not at h1
    obtain ⟨a, b, hab, hne⟩ := h1
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, zero_smul, add_zero] at hab
      have ha0 : a = 0 := (smul_eq_zero.1 hab).resolve_right hv₁
      exact hne ha0 hb
    refine ⟨-a / b, ?_⟩
    have h2 : b • (coneEmbed c x - coneEmbed c p₀) = (-a) • v₁ := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
    calc
      coneEmbed c x - coneEmbed c p₀ = b⁻¹ • (b • (coneEmbed c x - coneEmbed c p₀)) := by
        rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
      _ = b⁻¹ • ((-a) • v₁) := by rw [h2]
      _ = (-a / b) • v₁ := by rw [smul_smul, div_eq_inv_mul]
  let lam : ↥U → ℝ := fun x => (hdep x).choose
  have hlam_eq : ∀ x : ↥U, coneEmbed c x - coneEmbed c p₀ = lam x • v₁ :=
    fun x => (hdep x).choose_spec
  have hlam_inj : Function.Injective lam := by
    intro x y hxy
    have h1 : coneEmbed c x - coneEmbed c p₀ = coneEmbed c y - coneEmbed c p₀ := by
      rw [hlam_eq x, hlam_eq y, hxy]
    exact coneEmbed_injective c (sub_left_inj.1 h1)
  have hlam_mix : ∀ (t : Set.Icc (0 : ℝ) 1) (x y : ↥U),
      lam (mix c t x y) = (1 - t.1) * lam x + t.1 * lam y := by
    intro t x y
    have h1 : lam (mix c t x y) • v₁ = ((1 - t.1) * lam x + t.1 * lam y) • v₁ := by
      rw [← hlam_eq (mix c t x y), coneEmbed_mix, add_smul, mul_smul, mul_smul,
        ← hlam_eq x, ← hlam_eq y]
      have hsplit : coneEmbed c p₀ = (1 - t.1) • coneEmbed c p₀ + t.1 • coneEmbed c p₀ := by
        rw [← add_smul]; simp
      conv_lhs => rw [hsplit]
      rw [smul_sub, smul_sub]
      abel
    exact smul_left_injective ℝ hv₁ h1
  let I : Set ℝ := Set.range lam
  have hI_ne : I.Nonempty := ⟨lam p₀, p₀, rfl⟩
  -- Cover I by countably many closed intervals [lo n₁, hi n₂] with lo n₁, hi n₂ ∈ I
  have hlo : ∀ n : ℕ, ∃ y ∈ I, (∃ m ∈ I, ∀ z ∈ I, m ≤ z) ∧ (∀ z ∈ I, y ≤ z) ∨
      (¬ ∃ m ∈ I, ∀ z ∈ I, m ≤ z) ∧ BddBelow I ∧ y < sInf I + 1 / ((n : ℝ) + 1) ∨
      ¬ BddBelow I ∧ y < -(n : ℝ) := by
    intro n
    by_cases hmin : ∃ m ∈ I, ∀ z ∈ I, m ≤ z
    · obtain ⟨m, hmI, hm⟩ := hmin
      exact ⟨m, hmI, Or.inl ⟨⟨m, hmI, hm⟩, hm⟩⟩
    · by_cases hbb : BddBelow I
      · have hlt : sInf I < sInf I + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        obtain ⟨y, hyI, hylt⟩ := exists_lt_of_csInf_lt hI_ne hlt
        exact ⟨y, hyI, Or.inr (Or.inl ⟨hmin, hbb, hylt⟩)⟩
      · have hnot : ¬ (-(n : ℝ) ∈ lowerBounds I) := fun h => hbb ⟨-(n : ℝ), h⟩
        simp only [mem_lowerBounds] at hnot
        push Not at hnot
        obtain ⟨y, hyI, hylt⟩ := hnot
        exact ⟨y, hyI, Or.inr (Or.inr ⟨hbb, hylt⟩)⟩
  have hhi : ∀ n : ℕ, ∃ y ∈ I, (∃ M ∈ I, ∀ z ∈ I, z ≤ M) ∧ (∀ z ∈ I, z ≤ y) ∨
      (¬ ∃ M ∈ I, ∀ z ∈ I, z ≤ M) ∧ BddAbove I ∧ sSup I - 1 / ((n : ℝ) + 1) < y ∨
      ¬ BddAbove I ∧ (n : ℝ) < y := by
    intro n
    by_cases hmax : ∃ M ∈ I, ∀ z ∈ I, z ≤ M
    · obtain ⟨M, hMI, hM⟩ := hmax
      exact ⟨M, hMI, Or.inl ⟨⟨M, hMI, hM⟩, hM⟩⟩
    · by_cases hba : BddAbove I
      · have hlt : sSup I - 1 / ((n : ℝ) + 1) < sSup I := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        obtain ⟨y, hyI, hylt⟩ := exists_lt_of_lt_csSup hI_ne hlt
        exact ⟨y, hyI, Or.inr (Or.inl ⟨hmax, hba, hylt⟩)⟩
      · have hnot : ¬ ((n : ℝ) ∈ upperBounds I) := fun h => hba ⟨(n : ℝ), h⟩
        simp only [mem_upperBounds] at hnot
        push Not at hnot
        obtain ⟨y, hyI, hylt⟩ := hnot
        exact ⟨y, hyI, Or.inr (Or.inr ⟨hba, hylt⟩)⟩
  let loPt : ℕ → ↥U := fun n => ((hlo n).choose_spec.1).choose
  let hiPt : ℕ → ↥U := fun n => ((hhi n).choose_spec.1).choose
  have hlo_val : ∀ n, lam (loPt n) = (hlo n).choose := fun n => ((hlo n).choose_spec.1).choose_spec
  have hhi_val : ∀ n, lam (hiPt n) = (hhi n).choose := fun n => ((hhi n).choose_spec.1).choose_spec
  have hcover_I : ∀ x : ↥U, ∃ q : ℕ × ℕ, lam x ∈ Set.Icc (lam (loPt q.1)) (lam (hiPt q.2)) := by
    intro x
    have hxI : lam x ∈ I := ⟨x, rfl⟩
    have h1 : ∃ n₁ : ℕ, lam (loPt n₁) ≤ lam x := by
      by_cases hmin : ∃ m ∈ I, ∀ z ∈ I, m ≤ z
      · refine ⟨0, ?_⟩
        rw [hlo_val 0]
        rcases (hlo 0).choose_spec.2 with ⟨_, h⟩ | ⟨hn, _⟩ | ⟨hnb, _⟩
        · exact h _ hxI
        · exact absurd hmin hn
        · obtain ⟨m, _, hm⟩ := hmin; exact absurd ⟨m, hm⟩ hnb
      · by_cases hbb : BddBelow I
        · have hle : sInf I ≤ lam x := csInf_le hbb hxI
          have hlt : sInf I < lam x := lt_of_le_of_ne hle (by
            intro heq
            exact hmin ⟨lam x, hxI, fun z hz => heq ▸ csInf_le hbb hz⟩)
          obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
          refine ⟨n₁, ?_⟩
          rw [hlo_val n₁]
          rcases (hlo n₁).choose_spec.2 with ⟨hm, _⟩ | ⟨_, _, hylt⟩ | ⟨hnb, _⟩
          · exact absurd hm hmin
          · linarith
          · exact absurd hbb hnb
        · obtain ⟨n₁, hn₁⟩ := exists_nat_gt (-lam x)
          refine ⟨n₁, ?_⟩
          rw [hlo_val n₁]
          rcases (hlo n₁).choose_spec.2 with ⟨hm, _⟩ | ⟨_, hbb', _⟩ | ⟨_, hylt⟩
          · obtain ⟨m, _, hm'⟩ := hm; exact absurd ⟨m, hm'⟩ hbb
          · exact absurd hbb' hbb
          · linarith
    have h2 : ∃ n₂ : ℕ, lam x ≤ lam (hiPt n₂) := by
      by_cases hmax : ∃ M ∈ I, ∀ z ∈ I, z ≤ M
      · refine ⟨0, ?_⟩
        rw [hhi_val 0]
        rcases (hhi 0).choose_spec.2 with ⟨_, h⟩ | ⟨hn, _⟩ | ⟨hnb, _⟩
        · exact h _ hxI
        · exact absurd hmax hn
        · obtain ⟨M, _, hM⟩ := hmax; exact absurd ⟨M, hM⟩ hnb
      · by_cases hba : BddAbove I
        · have hle : lam x ≤ sSup I := le_csSup hba hxI
          have hlt : lam x < sSup I := lt_of_le_of_ne hle (by
            intro heq
            exact hmax ⟨lam x, hxI, fun z hz => heq ▸ le_csSup hba hz⟩)
          obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
          refine ⟨n₂, ?_⟩
          rw [hhi_val n₂]
          rcases (hhi n₂).choose_spec.2 with ⟨hm, _⟩ | ⟨_, _, hylt⟩ | ⟨hnb, _⟩
          · exact absurd hm hmax
          · linarith
          · exact absurd hba hnb
        · obtain ⟨n₂, hn₂⟩ := exists_nat_gt (lam x)
          refine ⟨n₂, ?_⟩
          rw [hhi_val n₂]
          rcases (hhi n₂).choose_spec.2 with ⟨hm, _⟩ | ⟨_, hba', _⟩ | ⟨_, hylt⟩
          · obtain ⟨M, _, hM'⟩ := hm; exact absurd ⟨M, hM'⟩ hba
          · exact absurd hba' hba
          · linarith
    obtain ⟨n₁, hn₁⟩ := h1
    obtain ⟨n₂, hn₂⟩ := h2
    exact ⟨(n₁, n₂), hn₁, hn₂⟩
  -- For each q = (n₁, n₂), define closed set F q in ℂ
  let seg (q : ℕ × ℕ) : Set.Icc (0 : ℝ) 1 → S2 := fun t => (mix c t (loPt q.1) (hiPt q.2)).1
  have hseg_cont : ∀ q, Continuous (seg q) := fun q =>
    continuous_subtype_val.comp ((continuous_mix c).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : Set.Icc (0 : ℝ) 1 => (loPt q.1, hiPt q.2))))
  let F : ℕ × ℕ → Set ℂ := fun q => (stereoInv x₀) ⁻¹' (Set.range (seg q))
  have hF_closed : ∀ q, IsClosed (F q) := fun q =>
    (isCompact_range (hseg_cont q)).isClosed.preimage (continuous_stereoInv x₀)
  have hball_cover : Metric.ball (0 : ℂ) r ⊆ ⋃ q : ℕ × ℕ, F q := by
    intro z hz
    let x : ↥U := ⟨stereoInv x₀ z, hr_sub hz⟩
    obtain ⟨q, hq1, hq2⟩ := hcover_I x
    rw [Set.mem_iUnion]
    refine ⟨q, ?_⟩
    by_cases heq : lam (loPt q.1) = lam (hiPt q.2)
    · have hxlo : x = loPt q.1 := hlam_inj (by linarith)
      refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
      change (mix c ⟨0, le_rfl, zero_le_one⟩ (loPt q.1) (hiPt q.2)).1 = stereoInv x₀ z
      rw [mix_zero c ⟨0, le_rfl, zero_le_one⟩ rfl, ← hxlo]
    · have hlt : lam (loPt q.1) < lam (hiPt q.2) := lt_of_le_of_ne (hq1.trans hq2) heq
      let t : Set.Icc (0 : ℝ) 1 := ⟨(lam x - lam (loPt q.1)) / (lam (hiPt q.2) - lam (loPt q.1)),
        div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      refine ⟨t, ?_⟩
      have hlam_t : lam (mix c t (loPt q.1) (hiPt q.2)) = lam x := by
        rw [hlam_mix]; simp only [t]
        field_simp [(show lam (hiPt q.2) - lam (loPt q.1) ≠ 0 by linarith)]; ring
      exact congrArg Subtype.val (hlam_inj hlam_t)
  -- Baire category on ℂ: some F q has interior meeting Metric.ball 0 r
  have hex_int : ∃ q : ℕ × ℕ, (interior (F q) ∩ Metric.ball (0 : ℂ) r).Nonempty := by
    by_contra hempty
    push Not at hempty
    have hdense : ∀ q : ℕ × ℕ, Dense ((F q)ᶜ ∪ (Metric.closedBall (0 : ℂ) r)ᶜ) := by
      intro q
      rw [dense_iff_inter_open]
      intro W hW hWne
      by_cases hsub : W ⊆ Metric.closedBall (0 : ℂ) r
      · have hWball : W ⊆ Metric.ball (0 : ℂ) r := by
          have : W ⊆ interior (Metric.closedBall (0 : ℂ) r) := interior_maximal hsub hW
          exact this.trans (by
            intro z hz
            rw [Metric.mem_ball, dist_zero_right]
            rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
            obtain ⟨δ, hδ, hδs⟩ := hz
            by_cases hz0 : z = 0
            · simpa [hz0] using hr
            · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
              let w : ℂ := z + ((δ / (2 * ‖z‖) : ℝ) : ℂ) * z
              have hw_ball : w ∈ Metric.ball z δ := by
                rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                have : δ / (2 * ‖z‖) * ‖z‖ = δ / 2 := by field_simp [hzpos.ne']
                linarith
              have hw_cb := hδs hw_ball
              rw [Metric.mem_closedBall, dist_zero_right] at hw_cb
              have hwn : ‖w‖ = (1 + δ / (2 * ‖z‖)) * ‖z‖ := by
                have hw' : w = ((1 + δ / (2 * ‖z‖) : ℝ) : ℂ) * z := by
                  simp only [w]; push_cast; ring
                rw [hw', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              have : ‖z‖ + δ / 2 ≤ r := by
                have hmul : (1 + δ / (2 * ‖z‖)) * ‖z‖ = ‖z‖ + δ / 2 := by
                  rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hzpos.ne']
                linarith
              linarith)
        by_contra hdisj
        have hWF : W ⊆ F q := by
          intro z hz
          by_contra hnotF
          exact hdisj ⟨z, hz, Or.inl hnotF⟩
        obtain ⟨w, hw⟩ := hWne
        have hintF : w ∈ interior (F q) := interior_maximal hWF hW hw
        exact Set.eq_empty_iff_forall_notMem.1 (hempty q) w ⟨hintF, hWball hw⟩
      · obtain ⟨w, hwW, hwNot⟩ := Set.not_subset.1 hsub
        exact ⟨w, hwW, Or.inr hwNot⟩
    have hopen : ∀ q : ℕ × ℕ, IsOpen ((F q)ᶜ ∪ (Metric.closedBall (0 : ℂ) r)ᶜ) := fun q =>
      (hF_closed q).isOpen_compl.union Metric.isClosed_closedBall.isOpen_compl
    have hinter := dense_iInter_of_isOpen hopen hdense
    obtain ⟨z, hz_ball, hz_mem⟩ := (dense_iff_inter_open.1 hinter)
      (Metric.ball (0 : ℂ) r) Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr⟩
    obtain ⟨q, hzq⟩ := Set.mem_iUnion.1 (hball_cover hz_ball)
    have hzq' := Set.mem_iInter.1 hz_mem q
    rcases hzq' with hnotF | hnotCB
    · exact hnotF hzq
    · exact hnotCB (Metric.ball_subset_closedBall hz_ball)
  obtain ⟨q, z₀, hz₀_int, hz₀_ball⟩ := hex_int
  have hopen_inter : IsOpen (interior (F q) ∩ Metric.ball (0 : ℂ) r) :=
    isOpen_interior.inter Metric.isOpen_ball
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 hopen_inter z₀ ⟨hz₀_int, hz₀_ball⟩
  have hε_F : Metric.ball z₀ ε ⊆ F q := fun z hz => interior_subset (hε_sub hz).1
  have hε_r : Metric.ball z₀ ε ⊆ Metric.ball (0 : ℂ) r := fun z hz => (hε_sub hz).2
  -- On Metric.ball z₀ ε, lam ∘ stereoInv x₀ is injective and continuous!
  have hlo_ne_hi : loPt q.1 ≠ hiPt q.2 := by
    intro heq
    have hw1 : z₀ ∈ Metric.ball z₀ ε := Metric.mem_ball_self hε
    have hw2 : z₀ + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; linarith
    obtain ⟨t₁, ht₁⟩ := hε_F hw1
    obtain ⟨t₂, ht₂⟩ := hε_F hw2
    simp only [seg, heq, mix_self] at ht₁ ht₂
    have h12 : stereoInv x₀ z₀ = stereoInv x₀ (z₀ + ((ε / 2 : ℝ) : ℂ)) := ht₁.symm.trans ht₂
    have := stereoInv_injective x₀ h12
    have h0 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination -this
    have : ε / 2 = 0 := Complex.ofReal_eq_zero.1 h0
    linarith
  have hseg_inj : Function.Injective (seg q) := by
    intro t₁ t₂ h
    have h1 : lam (mix c t₁ (loPt q.1) (hiPt q.2)) = lam (mix c t₂ (loPt q.1) (hiPt q.2)) := by
      congr 1; exact Subtype.ext h
    rw [hlam_mix, hlam_mix] at h1
    have hne : lam (hiPt q.2) - lam (loPt q.1) ≠ 0 := by
      intro h0
      exact hlo_ne_hi (hlam_inj (by linarith))
    apply Subtype.ext
    have h2 : (t₁.1 - t₂.1) * (lam (hiPt q.2) - lam (loPt q.1)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hne)
  -- Homeomorphism between Icc 0 1 and Set.range (seg q)
  have hbij : Function.Bijective (Set.rangeFactorization (seg q)) :=
    ⟨fun t₁ t₂ h => hseg_inj (congrArg (Subtype.val : Set.range (seg q) → S2) h),
     Set.rangeFactorization_surjective⟩
  let e_seg : Set.Icc (0 : ℝ) 1 ≃ₜ Set.range (seg q) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      ((hseg_cont q).subtype_mk _)
  let g : Metric.ball z₀ ε → ℝ := fun z =>
    lam ⟨stereoInv x₀ z.1, hr_sub (hε_r z.2)⟩
  have hg_eq : ∀ z : Metric.ball z₀ ε,
      g z = (1 - (e_seg.symm ⟨stereoInv x₀ z.1, hε_F z.2⟩).1) * lam (loPt q.1) +
        (e_seg.symm ⟨stereoInv x₀ z.1, hε_F z.2⟩).1 * lam (hiPt q.2) := by
    intro z
    set t := e_seg.symm ⟨stereoInv x₀ z.1, hε_F z.2⟩
    have ht : seg q t = stereoInv x₀ z.1 := by
      have h1 := e_seg.apply_symm_apply ⟨stereoInv x₀ z.1, hε_F z.2⟩
      exact congrArg Subtype.val h1
    have hsub : (⟨stereoInv x₀ z.1, hr_sub (hε_r z.2)⟩ : ↥U) = mix c t (loPt q.1) (hiPt q.2) :=
      Subtype.ext ht.symm
    change lam ⟨stereoInv x₀ z.1, hr_sub (hε_r z.2)⟩ = _
    rw [hsub, hlam_mix]
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun z : Metric.ball z₀ ε =>
        (e_seg.symm ⟨stereoInv x₀ z.1, hε_F z.2⟩).1) :=
      continuous_subtype_val.comp (e_seg.symm.continuous.comp
        (Continuous.subtype_mk ((continuous_stereoInv x₀).comp continuous_subtype_val) _))
    have heq : g = fun z => (1 - (e_seg.symm ⟨stereoInv x₀ z.1, hε_F z.2⟩).1) * lam (loPt q.1) +
        (e_seg.symm ⟨stereoInv x₀ z.1, hε_F z.2⟩).1 * lam (hiPt q.2) := funext hg_eq
    rw [heq]
    exact ((continuous_const.sub hmap).mul continuous_const).add (hmap.mul continuous_const)
  have hg_inj : Function.Injective g := fun z₁ z₂ h =>
    Subtype.ext (stereoInv_injective x₀ (congrArg Subtype.val (hlam_inj h)))
  -- Pick 3 distinct points in Metric.ball z₀ ε; middle value contradicts punctured ball connectedness
  let w0 : Metric.ball z₀ ε := ⟨z₀, Metric.mem_ball_self hε⟩
  let w1 : Metric.ball z₀ ε := ⟨z₀ + ((ε / 2 : ℝ) : ℂ), by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]; linarith⟩
  let w2 : Metric.ball z₀ ε := ⟨z₀ - ((ε / 2 : ℝ) : ℂ), by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]; linarith⟩
  have h01 : w0 ≠ w1 := by
    intro h; have h1 := congrArg Subtype.val h; dsimp [w0, w1] at h1
    have : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination -h1
    have : ε / 2 = 0 := Complex.ofReal_eq_zero.1 this; linarith
  have h02 : w0 ≠ w2 := by
    intro h; have h1 := congrArg Subtype.val h; dsimp [w0, w2] at h1
    have : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination h1
    have : ε / 2 = 0 := Complex.ofReal_eq_zero.1 this; linarith
  have h12 : w1 ≠ w2 := by
    intro h; have h1 := congrArg Subtype.val h; dsimp [w1, w2] at h1
    have h2 : ((ε / 2 : ℝ) : ℂ) + ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination h1
    have h3 : (ε : ℂ) = 0 := by push_cast at h2; linear_combination h2
    have : ε = 0 := Complex.ofReal_eq_zero.1 h3; linarith
  have hmid : ∃ a m b : Metric.ball z₀ ε, g a < g m ∧ g m < g b := by
    have hg01 : g w0 ≠ g w1 := fun h => h01 (hg_inj h)
    have hg02 : g w0 ≠ g w2 := fun h => h02 (hg_inj h)
    have hg12 : g w1 ≠ g w2 := fun h => h12 (hg_inj h)
    rcases lt_or_gt_of_ne hg01 with h1 | h1
    · rcases lt_or_gt_of_ne hg12 with h2 | h2
      · exact ⟨w0, w1, w2, h1, h2⟩
      · rcases lt_or_gt_of_ne hg02 with h3 | h3
        · exact ⟨w0, w2, w1, h3, h2⟩
        · exact ⟨w2, w0, w1, h3, h1⟩
    · rcases lt_or_gt_of_ne hg02 with h2 | h2
      · exact ⟨w1, w0, w2, h1, h2⟩
      · rcases lt_or_gt_of_ne hg12 with h3 | h3
        · exact ⟨w1, w2, w0, h3, h2⟩
        · exact ⟨w2, w1, w0, h3, h1⟩
  obtain ⟨wa, wm, wb, ham, hmb⟩ := hmid
  have hconn : IsConnected (Metric.ball z₀ ε \ {wm.1}) := isConnected_punctured_ball wm.2
  let S : Set (Metric.ball z₀ ε) := {z | z ≠ wm}
  have hS_conn : IsConnected S := by
    let incl : ↥(Metric.ball z₀ ε \ {wm.1}) → Metric.ball z₀ ε := fun z => ⟨z.1, z.2.1⟩
    have hincl_cont : Continuous incl :=
      Continuous.subtype_mk continuous_subtype_val _
    have hconn' : ConnectedSpace ↥(Metric.ball z₀ ε \ {wm.1}) :=
      isConnected_iff_connectedSpace.1 hconn
    have himg : Set.range incl = S := by
      ext z; constructor
      · rintro ⟨w, rfl⟩ h; exact w.2.2 (congrArg Subtype.val h)
      · intro hz; exact ⟨⟨z.1, z.2, fun h => hz (Subtype.ext h)⟩, rfl⟩
    rw [← himg]
    exact isConnected_range hincl_cont
  have himg_conn : IsConnected (g '' S) := hS_conn.image g hg_cont.continuousOn
  have haS : wa ∈ S := fun h => (ne_of_lt ham) (congrArg g h)
  have hbS : wb ∈ S := fun h => (ne_of_gt hmb) (congrArg g h)
  have hmem : g wm ∈ g '' S :=
    himg_conn.isPreconnected.Icc_subset ⟨wa, haS, rfl⟩ ⟨wb, hbS, rfl⟩ ⟨ham.le, hmb.le⟩
  obtain ⟨w, hwS, hgw⟩ := hmem
  exact hwS (hg_inj hgw)

/-- Every nonempty open chart `U ⊆ S2` admits a continuous, injective, open affine chart to `ℂ`. -/
private lemma exists_planar_chart {U : Set S2} (hU : IsOpen U) (hUne : U.Nonempty)
    (c : ConvexOperations (↥U)) : Nonempty (PlanarChart U c) := by
  classical
  obtain ⟨p₀, p₁, p₂, hindep⟩ := exists_three_affIndep hU hUne c
  let v₁ : ConeVec c := coneEmbed c p₁ - coneEmbed c p₀
  let v₂ : ConeVec c := coneEmbed c p₂ - coneEmbed c p₀
  -- Step 1: Every x ∈ U has coneEmbed c x - coneEmbed c p₀ in span{v₁, v₂}
  have hspan : ∀ x : ↥U, ∃ u v : ℝ, coneEmbed c x - coneEmbed c p₀ = u • v₁ + v • v₂ := by
    intro p₃
    by_contra hnot
    let B : Set ℂ := Metric.closedBall (((1 : ℂ) + Complex.I) / 3) (1 / 6)
    let tri : ℂ → ↥U := fun z =>
      if hz : z ∈ B then
        c.combine 3 (mkW3 (1 - z.re - z.im) z.re z.im
          (ball_in_triangle hz).2.2 (ball_in_triangle hz).1 (ball_in_triangle hz).2.1 (by ring))
          ![p₀, p₁, p₂]
      else p₀
    have htri_embed : ∀ z ∈ B, coneEmbed c (tri z) - coneEmbed c p₀ = z.re • v₁ + z.im • v₂ := by
      intro z hz
      simp only [tri, hz, ↓reduceDIte]
      rw [coneEmbed_combine3]
      simp only [v₁, v₂, smul_sub, sub_smul, one_smul]
      abel
    have htri_cont : ContinuousOn (fun z => (tri z).1) B := by
      let mkW3_B : ↥B → Weights 3 := fun z =>
        mkW3 (1 - z.1.re - z.1.im) z.1.re z.1.im
          (ball_in_triangle z.2).2.2 (ball_in_triangle z.2).1 (ball_in_triangle z.2).2.1 (by ring)
      have hW3_B : Continuous mkW3_B := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · change Continuous (fun z : ↥B => 1 - z.1.re - z.1.im)
          exact (continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)).sub
            (Complex.continuous_im.comp continuous_subtype_val)
        · change Continuous (fun z : ↥B => z.1.re)
          exact Complex.continuous_re.comp continuous_subtype_val
        · change Continuous (fun z : ↥B => z.1.im)
          exact Complex.continuous_im.comp continuous_subtype_val
      have hcomb_B : Continuous (fun z : ↥B => (c.combine 3 (mkW3_B z) ![p₀, p₁, p₂]).1) :=
        continuous_subtype_val.comp ((c.continuous_combine 3 (by norm_num)).comp
          (hW3_B.prodMk continuous_const))
      rw [continuousOn_iff_continuous_domRestrict]
      exact hcomb_B.congr fun z => by simp [tri, z.2, mkW3_B]
    have htri_inj : Set.InjOn (fun z => (tri z).1) B := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hsub : tri z₁ = tri z₂ := Subtype.ext heq
      have h1 : z₁.re • v₁ + z₁.im • v₂ = z₂.re • v₁ + z₂.im • v₂ := by
        rw [← htri_embed z₁ hz₁, ← htri_embed z₂ hz₂, hsub]
      have h2 : (z₁.re - z₂.re) • v₁ + (z₁.im - z₂.im) • v₂ = 0 := by
        rw [sub_smul, sub_smul]
        calc
          z₁.re • v₁ - z₂.re • v₁ + (z₁.im • v₂ - z₂.im • v₂)
              = (z₁.re • v₁ + z₁.im • v₂) - (z₂.re • v₁ + z₂.im • v₂) := by abel
          _ = 0 := sub_eq_zero.2 h1
      have ⟨hre, him⟩ := hindep _ _ h2
      exact Complex.ext (sub_eq_zero.1 hre) (sub_eq_zero.1 him)
    have hcenter : (((1 : ℂ) + Complex.I) / 3) ∈ B :=
      Metric.mem_closedBall_self (by norm_num)
    have hint := invariance_of_domain_to_S2 (by norm_num : (0 : ℝ) < 1 / 6) htri_cont htri_inj
    set b : ↥U := tri (((1 : ℂ) + Complex.I) / 3)
    rw [mem_interior_iff_mem_nhds] at hint
    have hpath : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (mix c t b p₃).1) :=
      continuous_subtype_val.comp ((continuous_mix c).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : Set.Icc (0 : ℝ) 1 => (b, p₃))))
    have hnhds : (fun t : Set.Icc (0 : ℝ) 1 => (mix c t b p₃).1) ⁻¹'
        ((fun z => (tri z).1) '' B) ∈ nhds (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) := by
      apply hpath.continuousAt.preimage_mem_nhds
      have h0 : (mix c ⟨0, le_rfl, zero_le_one⟩ b p₃).1 = b.1 :=
        congrArg Subtype.val (mix_zero c ⟨0, le_rfl, zero_le_one⟩ rfl b p₃)
      rw [h0]
      exact hint
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hδ_sub⟩ := hnhds
    let t : Set.Icc (0 : ℝ) 1 := ⟨min (1 / 2) (δ / 2), le_min (by norm_num) (by positivity),
      (min_le_left _ _).trans (by norm_num)⟩
    have htpos : 0 < t.1 := lt_min (by norm_num) (by positivity)
    have ht_mem : t ∈ Metric.ball (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨z, hzB, hzeq⟩ := hδ_sub ht_mem
    have hmix_eq : mix c t b p₃ = tri z := Subtype.ext hzeq.symm
    have h3 : (1 - t.1) • (coneEmbed c b - coneEmbed c p₀) +
        t.1 • (coneEmbed c p₃ - coneEmbed c p₀) = z.re • v₁ + z.im • v₂ := by
      rw [← htri_embed z hzB, ← hmix_eq, coneEmbed_mix]
      have hsplit : coneEmbed c p₀ = (1 - t.1) • coneEmbed c p₀ + t.1 • coneEmbed c p₀ := by
        rw [← add_smul]; simp
      conv_rhs => rw [hsplit]
      rw [smul_sub, smul_sub]
      abel
    have hb_emb : coneEmbed c b - coneEmbed c p₀ = (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ := by
      have := htri_embed (((1 : ℂ) + Complex.I) / 3) hcenter
      simpa [b, div_eq_mul_inv] using this
    rw [hb_emb, smul_add, smul_smul, smul_smul] at h3
    have hp3_eq : coneEmbed c p₃ - coneEmbed c p₀ =
        ((z.re - (1 - t.1) * (1 / 3)) / t.1) • v₁ + ((z.im - (1 - t.1) * (1 / 3)) / t.1) • v₂ := by
      have h4 : t.1 • (coneEmbed c p₃ - coneEmbed c p₀) =
          (z.re - (1 - t.1) * (1 / 3)) • v₁ + (z.im - (1 - t.1) * (1 / 3)) • v₂ := by
        rw [sub_smul, sub_smul]
        calc
          t.1 • (coneEmbed c p₃ - coneEmbed c p₀)
              = ((1 - t.1) * (1 / 3)) • v₁ + ((1 - t.1) * (1 / 3)) • v₂ +
                t.1 • (coneEmbed c p₃ - coneEmbed c p₀) -
                (((1 - t.1) * (1 / 3)) • v₁ + ((1 - t.1) * (1 / 3)) • v₂) := by abel
          _ = z.re • v₁ + z.im • v₂ -
                (((1 - t.1) * (1 / 3)) • v₁ + ((1 - t.1) * (1 / 3)) • v₂) := by rw [h3]
          _ = _ := by abel
      calc
        coneEmbed c p₃ - coneEmbed c p₀ = t.1⁻¹ • (t.1 • (coneEmbed c p₃ - coneEmbed c p₀)) := by
          rw [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
        _ = _ := by
          rw [h4, smul_add, smul_smul, smul_smul]
          congr 2 <;> ring
    exact hnot ⟨_, _, hp3_eq⟩
  -- Step 2: Define ψ : ↥U → ℂ and prove injectivity & affinity
  let ψ : ↥U → ℂ := fun x =>
    ((hspan x).choose : ℂ) + (((hspan x).choose_spec.choose : ℝ) : ℂ) * Complex.I
  have hψ_emb : ∀ x : ↥U, coneEmbed c x - coneEmbed c p₀ = (ψ x).re • v₁ + (ψ x).im • v₂ := by
    intro x
    have hre : (ψ x).re = (hspan x).choose := by simp [ψ]
    have him : (ψ x).im = (hspan x).choose_spec.choose := by simp [ψ]
    rw [hre, him]
    exact (hspan x).choose_spec.choose_spec
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have h1 : coneEmbed c x - coneEmbed c p₀ = coneEmbed c y - coneEmbed c p₀ := by
      rw [hψ_emb x, hψ_emb y, hxy]
    exact coneEmbed_injective c (sub_left_inj.1 h1)
  have hψ_mix : ∀ (t : Set.Icc (0 : ℝ) 1) (x y : ↥U),
      ψ (mix c t x y) = ((1 - t.1 : ℝ) : ℂ) * ψ x + ((t.1 : ℝ) : ℂ) * ψ y := by
    intro t x y
    have h1 : (ψ (mix c t x y)).re • v₁ + (ψ (mix c t x y)).im • v₂ =
        ((1 - t.1) * (ψ x).re + t.1 * (ψ y).re) • v₁ +
        ((1 - t.1) * (ψ x).im + t.1 * (ψ y).im) • v₂ := by
      rw [← hψ_emb (mix c t x y), coneEmbed_mix]
      have hx := hψ_emb x; have hy := hψ_emb y
      have hsplit : coneEmbed c p₀ = (1 - t.1) • coneEmbed c p₀ + t.1 • coneEmbed c p₀ := by
        rw [← add_smul]; simp
      calc
        (1 - t.1) • coneEmbed c x + t.1 • coneEmbed c y - coneEmbed c p₀
            = (1 - t.1) • (coneEmbed c x - coneEmbed c p₀) +
              t.1 • (coneEmbed c y - coneEmbed c p₀) := by
                rw [smul_sub, smul_sub]
                conv_lhs => rw [hsplit]
                abel
        _ = (1 - t.1) • ((ψ x).re • v₁ + (ψ x).im • v₂) +
            t.1 • ((ψ y).re • v₁ + (ψ y).im • v₂) := by rw [hx, hy]
        _ = _ := by rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
            add_smul, add_smul]; abel
    have h2 : ((ψ (mix c t x y)).re - ((1 - t.1) * (ψ x).re + t.1 * (ψ y).re)) • v₁ +
        ((ψ (mix c t x y)).im - ((1 - t.1) * (ψ x).im + t.1 * (ψ y).im)) • v₂ = 0 := by
      rw [sub_smul, sub_smul]
      calc
        (ψ (mix c t x y)).re • v₁ - ((1 - t.1) * (ψ x).re + t.1 * (ψ y).re) • v₁ +
            ((ψ (mix c t x y)).im • v₂ - ((1 - t.1) * (ψ x).im + t.1 * (ψ y).im) • v₂)
            = ((ψ (mix c t x y)).re • v₁ + (ψ (mix c t x y)).im • v₂) -
              (((1 - t.1) * (ψ x).re + t.1 * (ψ y).re) • v₁ +
               ((1 - t.1) * (ψ x).im + t.1 * (ψ y).im) • v₂) := by abel
        _ = 0 := sub_eq_zero.2 h1
    have ⟨hre, him⟩ := hindep _ _ h2
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      linarith
  have hψ_p0 : ψ p₀ = 0 := by
    have h := hψ_emb p₀; rw [sub_self] at h
    have ⟨h1, h2⟩ := hindep _ _ h.symm
    exact Complex.ext h1 h2
  have hψ_p1 : ψ p₁ = 1 := by
    have h := hψ_emb p₁
    have h0 : ((ψ p₁).re - 1) • v₁ + (ψ p₁).im • v₂ = 0 := by
      rw [sub_smul, one_smul]
      calc
        (ψ p₁).re • v₁ - v₁ + (ψ p₁).im • v₂ = ((ψ p₁).re • v₁ + (ψ p₁).im • v₂) - v₁ := by abel
        _ = 0 := sub_eq_zero.2 h.symm
    have ⟨h1, h2⟩ := hindep _ _ h0
    apply Complex.ext <;> simp <;> linarith
  have hψ_p2 : ψ p₂ = Complex.I := by
    have h := hψ_emb p₂
    have h0 : (ψ p₂).re • v₁ + ((ψ p₂).im - 1) • v₂ = 0 := by
      rw [sub_smul, one_smul]
      calc
        (ψ p₂).re • v₁ + ((ψ p₂).im • v₂ - v₂) = ((ψ p₂).re • v₁ + (ψ p₂).im • v₂) - v₂ := by abel
        _ = 0 := sub_eq_zero.2 h.symm
    have ⟨h1, h2⟩ := hindep _ _ h0
    apply Complex.ext <;> simp <;> linarith
  -- Step 3: Continuity of ψ via the half-contraction trick onto an interior triangle!
  let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let b : ↥U := c.combine 3 (mkW3 (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) ![p₀, p₁, p₂]
  have hψ_b : ψ b = ((1 : ℂ) + Complex.I) / 3 := by
    have hb := coneEmbed_combine3 c (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) p₀ p₁ p₂
    have hsub : coneEmbed c b - coneEmbed c p₀ = (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ := by
      change coneEmbed c (c.combine 3 _ ![p₀, p₁, p₂]) - coneEmbed c p₀ = _
      rw [hb]
      simp only [v₁, v₂, smul_sub]
      have h3 : (1 / 3 : ℝ) • coneEmbed c p₀ + (1 / 3 : ℝ) • coneEmbed c p₀ +
          (1 / 3 : ℝ) • coneEmbed c p₀ = coneEmbed c p₀ := by
        rw [← add_smul, ← add_smul]; norm_num
      conv_lhs => arg 2; rw [← h3]
      abel
    have h0 : ((ψ b).re - 1 / 3) • v₁ + ((ψ b).im - 1 / 3) • v₂ = 0 := by
      rw [sub_smul, sub_smul]
      calc
        (ψ b).re • v₁ - (1 / 3 : ℝ) • v₁ + ((ψ b).im • v₂ - (1 / 3 : ℝ) • v₂)
            = ((ψ b).re • v₁ + (ψ b).im • v₂) - ((1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂) := by abel
        _ = 0 := sub_eq_zero.2 ((hψ_emb b).symm.trans hsub)
    have ⟨h1, h2⟩ := hindep _ _ h0
    apply Complex.ext <;> simp [div_eq_mul_inv] <;> linarith
  have hψ_cont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro w₀
    let q₀ : ↥U := mix c half p₀ w₀
    let q₁ : ↥U := mix c half p₁ w₀
    let q₂ : ↥U := mix c half p₂ w₀
    let B : Set ℂ := Metric.closedBall (((1 : ℂ) + Complex.I) / 3) (1 / 6)
    let tri : ℂ → ↥U := fun z =>
      if hz : z ∈ B then
        c.combine 3 (mkW3 (1 - z.re - z.im) z.re z.im
          (ball_in_triangle hz).2.2 (ball_in_triangle hz).1 (ball_in_triangle hz).2.1 (by ring))
          ![q₀, q₁, q₂]
      else q₀
    have hψ_tri : ∀ z ∈ B, ψ (tri z) = (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * ψ w₀ := by
      intro z hz
      simp only [tri, hz, ↓reduceDIte]
      have hcomb := coneEmbed_combine3 c (1 - z.re - z.im) z.re z.im
        (ball_in_triangle hz).2.2 (ball_in_triangle hz).1 (ball_in_triangle hz).2.1 (by ring)
        q₀ q₁ q₂
      have hq0 : ψ q₀ = (1 / 2 : ℂ) * ψ w₀ := by
        rw [hψ_mix, hψ_p0]; simp [half]
      have hq1 : ψ q₁ = (1 / 2 : ℂ) + (1 / 2 : ℂ) * ψ w₀ := by
        rw [hψ_mix, hψ_p1]; simp [half]; ring
      have hq2 : ψ q₂ = (1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * ψ w₀ := by
        rw [hψ_mix, hψ_p2]; simp [half]; ring
      set tpt := c.combine 3 (mkW3 (1 - z.re - z.im) z.re z.im
          (ball_in_triangle hz).2.2 (ball_in_triangle hz).1 (ball_in_triangle hz).2.1 (by ring))
          ![q₀, q₁, q₂]
      have hsub : coneEmbed c tpt - coneEmbed c p₀ =
          ((1 / 2 : ℝ) * z.re + (1 / 2 : ℝ) * (ψ w₀).re) • v₁ +
          ((1 / 2 : ℝ) * z.im + (1 / 2 : ℝ) * (ψ w₀).im) • v₂ := by
        dsimp only [tpt]
        rw [hcomb]
        have hsplit : coneEmbed c p₀ = (1 - z.re - z.im) • coneEmbed c p₀ +
            z.re • coneEmbed c p₀ + z.im • coneEmbed c p₀ := by
          rw [← add_smul, ← add_smul]; ring_nf; simp
        have h0 := hψ_emb q₀; have h1 := hψ_emb q₁; have h2 := hψ_emb q₂
        rw [hq0] at h0; rw [hq1] at h1; rw [hq2] at h2
        have hre0 : ((1 / 2 : ℂ) * ψ w₀).re = 1 / 2 * (ψ w₀).re := by simp
        have him0 : ((1 / 2 : ℂ) * ψ w₀).im = 1 / 2 * (ψ w₀).im := by simp
        have hre1 : ((1 / 2 : ℂ) + (1 / 2 : ℂ) * ψ w₀).re = 1 / 2 + 1 / 2 * (ψ w₀).re := by simp
        have him1 : ((1 / 2 : ℂ) + (1 / 2 : ℂ) * ψ w₀).im = 1 / 2 * (ψ w₀).im := by simp
        have hre2 : ((1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * ψ w₀).re = 1 / 2 * (ψ w₀).re := by simp
        have him2 : ((1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * ψ w₀).im = 1 / 2 + 1 / 2 * (ψ w₀).im := by simp
        rw [hre0, him0] at h0; rw [hre1, him1] at h1; rw [hre2, him2] at h2
        have hlin : (1 - z.re - z.im) • coneEmbed c q₀ + z.re • coneEmbed c q₁ + z.im • coneEmbed c q₂ -
            coneEmbed c p₀ =
            (1 - z.re - z.im) • (coneEmbed c q₀ - coneEmbed c p₀) +
            z.re • (coneEmbed c q₁ - coneEmbed c p₀) +
            z.im • (coneEmbed c q₂ - coneEmbed c p₀) := by
          conv_lhs => rw [hsplit]
          rw [smul_sub, smul_sub, smul_sub]; abel
        rw [hlin, h0, h1, h2]
        simp only [smul_add, smul_smul]
        have hA : (1 - z.re - z.im) * (1 / 2 * (ψ w₀).re) +
            z.re * (1 / 2 + 1 / 2 * (ψ w₀).re) + z.im * (1 / 2 * (ψ w₀).re) =
            1 / 2 * z.re + 1 / 2 * (ψ w₀).re := by ring
        have hB : (1 - z.re - z.im) * (1 / 2 * (ψ w₀).im) +
            z.re * (1 / 2 * (ψ w₀).im) + z.im * (1 / 2 + 1 / 2 * (ψ w₀).im) =
            1 / 2 * z.im + 1 / 2 * (ψ w₀).im := by ring
        rw [← hA, ← hB, add_smul, add_smul, add_smul, add_smul]; abel
      have h0 : ((ψ tpt).re - (1 / 2 * z.re + 1 / 2 * (ψ w₀).re)) • v₁ +
          ((ψ tpt).im - (1 / 2 * z.im + 1 / 2 * (ψ w₀).im)) • v₂ = 0 := by
        rw [sub_smul, sub_smul]
        calc
          (ψ tpt).re • v₁ - (1 / 2 * z.re + 1 / 2 * (ψ w₀).re) • v₁ +
              ((ψ tpt).im • v₂ - (1 / 2 * z.im + 1 / 2 * (ψ w₀).im) • v₂)
              = ((ψ tpt).re • v₁ + (ψ tpt).im • v₂) -
                ((1 / 2 * z.re + 1 / 2 * (ψ w₀).re) • v₁ +
                 (1 / 2 * z.im + 1 / 2 * (ψ w₀).im) • v₂) := by abel
          _ = 0 := sub_eq_zero.2 ((hψ_emb tpt).symm.trans hsub)
      have ⟨hre, him⟩ := hindep _ _ h0
      apply Complex.ext <;> simp <;> linarith
    have htri_cont : ContinuousOn tri B := by
      let mkW3_B : ↥B → Weights 3 := fun z =>
        mkW3 (1 - z.1.re - z.1.im) z.1.re z.1.im
          (ball_in_triangle z.2).2.2 (ball_in_triangle z.2).1 (ball_in_triangle z.2).2.1 (by ring)
      have hW3_B : Continuous mkW3_B := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · change Continuous (fun z : ↥B => 1 - z.1.re - z.1.im)
          exact (continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)).sub
            (Complex.continuous_im.comp continuous_subtype_val)
        · change Continuous (fun z : ↥B => z.1.re)
          exact Complex.continuous_re.comp continuous_subtype_val
        · change Continuous (fun z : ↥B => z.1.im)
          exact Complex.continuous_im.comp continuous_subtype_val
      have hcomb_B : Continuous (fun z : ↥B => c.combine 3 (mkW3_B z) ![q₀, q₁, q₂]) :=
        (c.continuous_combine 3 (by norm_num)).comp (hW3_B.prodMk continuous_const)
      rw [continuousOn_iff_continuous_domRestrict]
      exact hcomb_B.congr fun z => by simp [tri, z.2, mkW3_B]
    have htri_inj : Set.InjOn tri B := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h := congrArg ψ heq
      rw [hψ_tri z₁ hz₁, hψ_tri z₂ hz₂] at h
      linear_combination 2 * h
    have hcenter : (((1 : ℂ) + Complex.I) / 3) ∈ B := Metric.mem_closedBall_self (by norm_num)
    have htri_center : tri (((1 : ℂ) + Complex.I) / 3) = mix c half b w₀ := by
      apply hψ_inj
      rw [hψ_tri _ hcenter, hψ_mix, hψ_b]
      simp only [half, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    have hintS2 := invariance_of_domain_to_S2 (by norm_num : (0 : ℝ) < 1 / 6)
      (continuous_subtype_val.comp_continuousOn htri_cont)
      (fun z₁ hz₁ z₂ hz₂ h => htri_inj hz₁ hz₂ (Subtype.ext h))
    have hintS2' : (mix c half b w₀).1 ∈ interior ((fun z => (tri z).1) '' B) := by
      change (tri (((1 : ℂ) + Complex.I) / 3)).1 ∈ interior ((fun z => (tri z).1) '' B) at hintS2
      rwa [htri_center] at hintS2
    rw [mem_interior_iff_mem_nhds] at hintS2'
    have hK_nhds : tri '' B ∈ nhds (mix c half b w₀) := by
      have hpre := continuous_subtype_val.continuousAt.preimage_mem_nhds hintS2'
      refine Filter.mem_of_superset hpre ?_
      rintro y ⟨z, hzB, hzeq⟩
      exact ⟨z, hzB, Subtype.ext hzeq⟩
    -- Homeomorphism from compact B onto tri '' B gives ContinuousAt ψ (mix c half b w₀)
    have hB_comp : CompactSpace (↥B) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    let fB : ↥B → ↥(tri '' B) := fun z => ⟨tri z.1, z.1, z.2, rfl⟩
    have hfB_cont : Continuous fB :=
      Continuous.subtype_mk (htri_cont.comp_continuous continuous_subtype_val fun z => z.2) _
    have hfB_bij : Function.Bijective fB :=
      ⟨fun z₁ z₂ h => Subtype.ext (htri_inj z₁.2 z₂.2 (congrArg Subtype.val h)),
       fun y => ⟨⟨y.2.choose, y.2.choose_spec.1⟩, Subtype.ext y.2.choose_spec.2⟩⟩
    let eB : ↥B ≃ₜ ↥(tri '' B) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fB hfB_bij) hfB_cont
    have hψ_on_K : ContinuousOn ψ (tri '' B) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (tri '' B).domRestrict ψ =
          fun y : ↥(tri '' B) => (1 / 2 : ℂ) * (eB.symm y).1 + (1 / 2 : ℂ) * ψ w₀ := by
        funext y
        have h1 : tri (eB.symm y).1 = y.1 := congrArg Subtype.val (eB.apply_symm_apply y)
        change ψ y.1 = _
        rw [← h1]
        exact hψ_tri (eB.symm y).1 (eB.symm y).2
      rw [heq]
      exact (continuous_const.mul (continuous_subtype_val.comp eB.symm.continuous)).add continuous_const
    have hψ_at_mid : ContinuousAt ψ (mix c half b w₀) := hψ_on_K.continuousAt hK_nhds
    have hcontr : Continuous (fun w : ↥U => mix c half b w) :=
      (continuous_mix c).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hcomp_at : ContinuousAt (fun w : ↥U => ψ (mix c half b w)) w₀ :=
      hψ_at_mid.comp hcontr.continuousAt
    have hrecover : ψ = fun w : ↥U => 2 * ψ (mix c half b w) - ψ b := by
      funext w
      rw [hψ_mix]; simp [half]; ring
    rw [hrecover]
    exact (continuousAt_const.mul hcomp_at).sub continuousAt_const
  exact ⟨{
    toFun := ψ
    continuous_toFun := hψ_cont
    injective := hψ_inj
    isOpenMap := isOpenMap_from_S2_to_C hU hψ_cont hψ_inj
    map_mix := hψ_mix
  }⟩

end Part4_LocalPlanarCharts

section Part5_DevelopingMapAndContradiction

/-- Invertible real-affine transformations of `ℂ`. -/
private structure Aff2 where
  lin : ℂ ≃ₗ[ℝ] ℂ
  trans : ℂ

private def Aff2.apply (A : Aff2) (z : ℂ) : ℂ := A.lin z + A.trans

private def Aff2.id : Aff2 := ⟨LinearEquiv.refl ℝ ℂ, 0⟩

private def Aff2.comp (A B : Aff2) : Aff2 :=
  ⟨B.lin.trans A.lin, A.lin B.trans + A.trans⟩

private def Aff2.symm (A : Aff2) : Aff2 :=
  ⟨A.lin.symm, -A.lin.symm A.trans⟩

private lemma Aff2.apply_id (z : ℂ) : Aff2.id.apply z = z := by
  simp [Aff2.apply, Aff2.id]

private lemma Aff2.apply_comp (A B : Aff2) (z : ℂ) :
    (A.comp B).apply z = A.apply (B.apply z) := by
  simp [Aff2.apply, Aff2.comp, map_add, add_assoc]

private lemma Aff2.apply_symm_apply (A : Aff2) (z : ℂ) :
    A.symm.apply (A.apply z) = z := by
  simp [Aff2.apply, Aff2.symm, map_add]

private lemma Aff2.apply_apply_symm (A : Aff2) (z : ℂ) :
    A.apply (A.symm.apply z) = z := by
  simp [Aff2.apply, Aff2.symm, map_add, map_neg]

private lemma Aff2.continuous_apply (A : Aff2) : Continuous A.apply := by
  have hlin : Continuous A.lin := A.lin.toLinearMap.continuous_of_finiteDimensional
  exact hlin.add continuous_const

private lemma Aff2.isOpenMap_apply (A : Aff2) : IsOpenMap A.apply := by
  let h : ℂ ≃ₜ ℂ := {
    toFun := A.apply
    invFun := A.symm.apply
    left_inv := A.apply_symm_apply
    right_inv := A.apply_apply_symm
    continuous_toFun := A.continuous_apply
    continuous_invFun := A.symm.continuous_apply
  }
  exact h.isOpenMap

private lemma Aff2.ext_of_eqOn_ball {A B : Aff2} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (heq : ∀ z ∈ Metric.ball z₀ r, A.apply z = B.apply z) : A = B := by
  have h0 : A.apply z₀ = B.apply z₀ := heq z₀ (Metric.mem_ball_self hr)
  have h1 : A.apply (z₀ + ((r / 2 : ℝ) : ℂ)) = B.apply (z₀ + ((r / 2 : ℝ) : ℂ)) := by
    apply heq
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have h2 : A.apply (z₀ + ((r / 2 : ℝ) : ℂ) * Complex.I) =
      B.apply (z₀ + ((r / 2 : ℝ) : ℂ) * Complex.I) := by
    apply heq
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]
    linarith
  have hr2 : (r / 2 : ℝ) ≠ 0 := by positivity
  have hlin1 : A.lin 1 = B.lin 1 := by
    have hdiff : A.lin (((r / 2 : ℝ) : ℂ)) = B.lin (((r / 2 : ℝ) : ℂ)) := by
      simp only [Aff2.apply, map_add] at h0 h1
      linear_combination h1 - h0
    have hsmul : (r / 2 : ℝ) • A.lin 1 = (r / 2 : ℝ) • B.lin 1 := by
      simpa [← map_smul, Complex.real_smul] using hdiff
    exact smul_right_injective ℂ hr2 hsmul
  have hlinI : A.lin Complex.I = B.lin Complex.I := by
    have hdiff : A.lin (((r / 2 : ℝ) : ℂ) * Complex.I) = B.lin (((r / 2 : ℝ) : ℂ) * Complex.I) := by
      simp only [Aff2.apply, map_add] at h0 h2
      linear_combination h2 - h0
    have hsmul : (r / 2 : ℝ) • A.lin Complex.I = (r / 2 : ℝ) • B.lin Complex.I := by
      simpa [← map_smul, Complex.real_smul] using hdiff
    exact smul_right_injective ℂ hr2 hsmul
  have hlin : A.lin = B.lin := by
    ext z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    rw [hz, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hlin1, hlinI]
  have htrans : A.trans = B.trans := by
    simp only [Aff2.apply, hlin] at h0
    exact add_left_cancel h0
  cases A; cases B; simp only [Aff2.mk.injEq]; exact ⟨hlin, htrans⟩

private lemma Aff2.comp_id (A : Aff2) : A.comp Aff2.id = A := by
  apply Aff2.ext_of_eqOn_ball (z₀ := 0) (r := 1) zero_lt_one
  intro z _; simp [Aff2.apply_comp, Aff2.apply_id]

private lemma Aff2.id_comp (A : Aff2) : Aff2.id.comp A = A := by
  apply Aff2.ext_of_eqOn_ball (z₀ := 0) (r := 1) zero_lt_one
  intro z _; simp [Aff2.apply_comp, Aff2.apply_id]

private lemma Aff2.comp_assoc (A B C : Aff2) : (A.comp B).comp C = A.comp (B.comp C) := by
  apply Aff2.ext_of_eqOn_ball (z₀ := 0) (r := 1) zero_lt_one
  intro z _; simp [Aff2.apply_comp]

private lemma Aff2.comp_symm (A : Aff2) : A.comp A.symm = Aff2.id := by
  apply Aff2.ext_of_eqOn_ball (z₀ := 0) (r := 1) zero_lt_one
  intro z _; simp [Aff2.apply_comp, Aff2.apply_apply_symm, Aff2.apply_id]

private lemma Aff2.symm_comp (A : Aff2) : A.symm.comp A = Aff2.id := by
  apply Aff2.ext_of_eqOn_ball (z₀ := 0) (r := 1) zero_lt_one
  intro z _; simp [Aff2.apply_comp, Aff2.apply_symm_apply, Aff2.apply_id]

/-- An injective map on an open ball in `ℂ` preserving binary convex combinations is affine. -/
private lemma exists_aff2_of_mix_pres {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ}
    (hFinj : Set.InjOn F (Metric.ball z₀ r))
    (hFmix : ∀ a ∈ Metric.ball z₀ r, ∀ b ∈ Metric.ball z₀ r, ∀ t : Set.Icc (0 : ℝ) 1,
      F (((1 - t.1 : ℝ) : ℂ) * a + ((t.1 : ℝ) : ℂ) * b) =
        ((1 - t.1 : ℝ) : ℂ) * F a + ((t.1 : ℝ) : ℂ) * F b) :
    ∃ A : Aff2, ∀ z ∈ Metric.ball z₀ r, F z = A.apply z := by
  have hz₀ : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
  have hscale : ∀ v : ℂ, ‖v‖ < r → ∀ t : Set.Icc (0 : ℝ) 1,
      F (z₀ + ((t.1 : ℝ) : ℂ) * v) - F z₀ = ((t.1 : ℝ) : ℂ) * (F (z₀ + v) - F z₀) := by
    intro v hv t
    have hv_mem : z₀ + v ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv
    have hm := hFmix z₀ hz₀ (z₀ + v) hv_mem t
    have harg : ((1 - t.1 : ℝ) : ℂ) * z₀ + ((t.1 : ℝ) : ℂ) * (z₀ + v) =
        z₀ + ((t.1 : ℝ) : ℂ) * v := by push_cast; ring
    rw [harg] at hm
    push_cast at hm ⊢
    linear_combination hm
  have hneg : ∀ v : ℂ, ‖v‖ < r → F (z₀ - v) - F z₀ = -(F (z₀ + v) - F z₀) := by
    intro v hv
    have hp : z₀ + v ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv
    have hm_mem : z₀ - v ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv
    have hm := hFmix (z₀ + v) hp (z₀ - v) hm_mem ⟨1 / 2, by norm_num, by norm_num⟩
    have harg : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (z₀ + v) + ((1 / 2 : ℝ) : ℂ) * (z₀ - v) = z₀ := by
      push_cast; ring
    rw [harg] at hm
    push_cast at hm
    linear_combination -2 * hm
  have hadd : ∀ v w : ℂ, ‖v‖ < r / 2 → ‖w‖ < r / 2 →
      F (z₀ + (v + w)) - F z₀ = (F (z₀ + v) - F z₀) + (F (z₀ + w) - F z₀) := by
    intro v w hv hw
    have h2v : ‖(2 : ℂ) * v‖ < r := by rw [norm_mul]; norm_num; linarith
    have h2w : ‖(2 : ℂ) * w‖ < r := by rw [norm_mul]; norm_num; linarith
    have hp : z₀ + (2 : ℂ) * v ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact h2v
    have hq : z₀ + (2 : ℂ) * w ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact h2w
    have hm := hFmix (z₀ + (2 : ℂ) * v) hp (z₀ + (2 : ℂ) * w) hq ⟨1 / 2, by norm_num, by norm_num⟩
    have harg : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (z₀ + (2 : ℂ) * v) +
        ((1 / 2 : ℝ) : ℂ) * (z₀ + (2 : ℂ) * w) = z₀ + (v + w) := by push_cast; ring
    rw [harg] at hm
    have hv' := hscale ((2 : ℂ) * v) h2v ⟨1 / 2, by norm_num, by norm_num⟩
    have hw' := hscale ((2 : ℂ) * w) h2w ⟨1 / 2, by norm_num, by norm_num⟩
    have h2v1 : ((1 / 2 : ℝ) : ℂ) * ((2 : ℂ) * v) = v := by push_cast; ring
    have h2w1 : ((1 / 2 : ℝ) : ℂ) * ((2 : ℂ) * w) = w := by push_cast; ring
    rw [h2v1] at hv'; rw [h2w1] at hw'
    push_cast at hm hv' hw'
    linear_combination hm - hv' - hw'
  let e1 : ℂ := ((r / 2 : ℝ) : ℂ)
  let e2 : ℂ := ((r / 2 : ℝ) : ℂ) * Complex.I
  let u1 : ℂ := ((2 / r : ℝ) : ℂ) * (F (z₀ + e1) - F z₀)
  let u2 : ℂ := ((2 / r : ℝ) : ℂ) * (F (z₀ + e2) - F z₀)
  let L : ℂ →ₗ[ℝ] ℂ := {
    toFun := fun z => (z.re : ℂ) * u1 + (z.im : ℂ) * u2
    map_add' := fun x y => by simp only [Complex.add_re, Complex.add_im, Complex.ofReal_add]; ring
    map_smul' := fun c z => by
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, RingHom.id_apply]
      push_cast; ring
  }
  have hr2nn : (0 : ℝ) ≤ r / 2 := by positivity
  have he1_norm : ‖e1‖ < r := by
    simp only [e1, Complex.norm_real, Real.norm_of_nonneg hr2nn]; linarith
  have he2_norm : ‖e2‖ < r := by
    simp only [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr2nn,
      Complex.norm_I, mul_one]; linarith
  have hreal_axis : ∀ a : ℝ, |a| < r / 2 → F (z₀ + (a : ℂ)) - F z₀ = (a : ℂ) * u1 := by
    intro a ha
    have habs : |a| / (r / 2) ≤ 1 := (div_le_one (by positivity)).2 (le_of_lt ha)
    let t : Set.Icc (0 : ℝ) 1 := ⟨|a| / (r / 2), div_nonneg (abs_nonneg a) (by positivity), habs⟩
    have hsc := hscale e1 he1_norm t
    have hte1 : ((t.1 : ℝ) : ℂ) * e1 = ((|a| : ℝ) : ℂ) := by
      simp only [t, e1]; push_cast
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      field_simp [hrC]
    rw [hte1] at hsc
    have hte1' : ((t.1 : ℝ) : ℂ) * (F (z₀ + e1) - F z₀) = ((|a| : ℝ) : ℂ) * u1 := by
      simp only [t, u1]; push_cast
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      field_simp [hrC]
    rw [hte1'] at hsc
    rcases le_total 0 a with ha0 | ha0
    · rwa [abs_of_nonneg ha0] at hsc
    · rw [abs_of_nonpos ha0] at hsc
      have hna : ‖((-a : ℝ) : ℂ)‖ < r := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have := abs_lt.1 ha; linarith
      have hn := hneg ((-a : ℝ) : ℂ) hna
      have hsub : z₀ - ((-a : ℝ) : ℂ) = z₀ + (a : ℂ) := by push_cast; ring
      rw [hsub, hsc] at hn
      push_cast at hn ⊢
      linear_combination hn
  have himag_axis : ∀ b : ℝ, |b| < r / 2 →
      F (z₀ + (b : ℂ) * Complex.I) - F z₀ = (b : ℂ) * u2 := by
    intro b hb
    have habs : |b| / (r / 2) ≤ 1 := (div_le_one (by positivity)).2 (le_of_lt hb)
    let t : Set.Icc (0 : ℝ) 1 := ⟨|b| / (r / 2), div_nonneg (abs_nonneg b) (by positivity), habs⟩
    have hsc := hscale e2 he2_norm t
    have hte2 : ((t.1 : ℝ) : ℂ) * e2 = ((|b| : ℝ) : ℂ) * Complex.I := by
      simp only [t, e2]; push_cast
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      field_simp [hrC]
    rw [hte2] at hsc
    have hte2' : ((t.1 : ℝ) : ℂ) * (F (z₀ + e2) - F z₀) = ((|b| : ℝ) : ℂ) * u2 := by
      simp only [t, u2]; push_cast
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      field_simp [hrC]
    rw [hte2'] at hsc
    rcases le_total 0 b with hb0 | hb0
    · rwa [abs_of_nonneg hb0] at hsc
    · rw [abs_of_nonpos hb0] at hsc
      have hnb : ‖((-b : ℝ) : ℂ) * Complex.I‖ < r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_I, mul_one]
        have := abs_lt.1 hb; linarith
      have hn := hneg (((-b : ℝ) : ℂ) * Complex.I) hnb
      have hsub : z₀ - ((-b : ℝ) : ℂ) * Complex.I = z₀ + (b : ℂ) * Complex.I := by push_cast; ring
      rw [hsub, hsc] at hn
      push_cast at hn ⊢
      linear_combination hn
  have hF_eq : ∀ z ∈ Metric.ball z₀ r, F z = L z + (F z₀ - L z₀) := by
    intro z hz
    set v := z - z₀
    have hv : ‖v‖ < r := by simpa [Metric.mem_ball, dist_eq_norm, v] using hz
    set w := ((1 / 4 : ℝ) : ℂ) * v
    have hw_norm : ‖w‖ < r / 4 := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith
    have hw_re : |w.re| < r / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm w) (by linarith)
    have hw_im : |w.im| < r / 2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) (by linarith)
    have hre_n : ‖(w.re : ℂ)‖ < r / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hw_re
    have him_n : ‖(w.im : ℂ) * Complex.I‖ < r / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hw_im
    have hdecomp : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    have hFw : F (z₀ + w) - F z₀ = L w := by
      conv_lhs => rw [hdecomp]
      rw [hadd (w.re : ℂ) ((w.im : ℂ) * Complex.I) hre_n him_n,
        hreal_axis w.re hw_re, himag_axis w.im hw_im]
      rfl
    have hsc := hscale v hv ⟨1 / 4, by norm_num, by norm_num⟩
    have hLw : L w = ((1 / 4 : ℝ) : ℂ) * L v := by
      have hw_smul : w = (1 / 4 : ℝ) • v := by simp [w, Complex.real_smul]
      rw [hw_smul, map_smul, Complex.real_smul]
    have hFv : F (z₀ + v) - F z₀ = L v := by
      change F (z₀ + w) - F z₀ = ((1 / 4 : ℝ) : ℂ) * (F (z₀ + v) - F z₀) at hsc
      rw [hFw, hLw] at hsc
      push_cast at hsc
      linear_combination -4 * hsc
    have hz_eq : z₀ + v = z := by simp [v]
    rw [hz_eq] at hFv
    have hLv : L v = L z - L z₀ := by simp only [v, map_sub]
    rw [hLv] at hFv
    linear_combination hFv
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    let t : ℝ := r / (2 * ‖v‖)
    have htpos : 0 < t := by positivity
    have htv_mem : z₀ + ((t : ℝ) : ℂ) * v ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg htpos.le]
      have : t * ‖v‖ = r / 2 := by simp only [t]; field_simp [hvpos.ne']
      linarith
    have hFeq : F (z₀ + ((t : ℝ) : ℂ) * v) = F z₀ := by
      rw [hF_eq _ htv_mem, hF_eq z₀ hz₀]
      have hLtv : L (((t : ℝ) : ℂ) * v) = 0 := by
        rw [← Complex.real_smul, map_smul, hv, smul_zero]
      rw [map_add, hLtv, add_zero]
      ring
    have h1 := hFinj htv_mem hz₀ hFeq
    have h2 : ((t : ℝ) : ℂ) * v = 0 := by linear_combination h1
    exact hv0 ((mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 htpos.ne'))
  let eL : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofInjectiveEndo L hLinj
  refine ⟨⟨eL, F z₀ - L z₀⟩, fun z hz => ?_⟩
  simpa [Aff2.apply, eL] using hF_eq z hz

/-- Spherical surjection `sph : ℝ × ℝ → S2`. -/
private def sph (p : ℝ × ℝ) : S2 :=
  ⟨mkE3 (Real.sin (Real.pi * p.1) * Real.cos (2 * Real.pi * p.2))
        (Real.sin (Real.pi * p.1) * Real.sin (2 * Real.pi * p.2))
        (Real.cos (Real.pi * p.1)), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖mkE3 (Real.sin (Real.pi * p.1) * Real.cos (2 * Real.pi * p.2))
        (Real.sin (Real.pi * p.1) * Real.sin (2 * Real.pi * p.2))
        (Real.cos (Real.pi * p.1))‖ ^ 2 = 1 := by
      rw [norm_sq_e3, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * p.2)
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * p.1)
      nlinarith
    nlinarith [norm_nonneg (mkE3 (Real.sin (Real.pi * p.1) * Real.cos (2 * Real.pi * p.2))
      (Real.sin (Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)) (Real.cos (Real.pi * p.1)))]⟩

private def northPole : S2 := sph (0, 0)
private def southPole : S2 := sph (1, 0)

private lemma continuous_sph : Continuous sph := by
  refine Continuous.subtype_mk ?_ _
  unfold mkE3
  have hc1 : Continuous (fun p : ℝ × ℝ => Real.sin (Real.pi * p.1) * Real.cos (2 * Real.pi * p.2)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd))
  have hc2 : Continuous (fun p : ℝ × ℝ => Real.sin (Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
  have hc3 : Continuous (fun p : ℝ × ℝ => Real.cos (Real.pi * p.1)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_fst)
  exact ((hc1.smul continuous_const).add (hc2.smul continuous_const)).add (hc3.smul continuous_const)

private lemma sph_zero (v : ℝ) : sph (0, v) = northPole := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [sph, northPole, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]

private lemma sph_one (v : ℝ) : sph (1, v) = southPole := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [sph, southPole, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]

private lemma sph_periodic (u v : ℝ) : sph (u, v + 1) = sph (u, v) := by
  apply Subtype.ext; ext i
  have h1 : 2 * Real.pi * (v + 1) = 2 * Real.pi * v + 2 * Real.pi := by ring
  fin_cases i <;> simp [sph, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2, h1,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma sph_surj (x : S2) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, sph p = x := by
  have hx := sphere_norm_sq x
  have hz_le : |x.1 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
  let u : ℝ := Real.arccos (x.1 2) / Real.pi
  have hu0 : 0 ≤ u := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
  have hu1 : u ≤ 1 := (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)
  have hpiu : Real.pi * u = Real.arccos (x.1 2) := mul_div_cancel₀ _ Real.pi_pos.ne'
  have hcos : Real.cos (Real.pi * u) = x.1 2 := by
    rw [hpiu, Real.cos_arccos (abs_le.1 hz_le).1 (abs_le.1 hz_le).2]
  have hsin : Real.sin (Real.pi * u) = Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) := by
    rw [hpiu, Real.sin_arccos]
    congr 1; linarith
  by_cases hr0 : x.1 0 ^ 2 + x.1 1 ^ 2 = 0
  · have hx0 : x.1 0 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
    have hx1 : x.1 1 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
    refine ⟨(u, 0), ⟨⟨hu0, hu1⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    apply Subtype.ext; ext i
    fin_cases i
    · simp [sph, Fin.zero_eta, mkE3_apply_0, hsin, hx0, hx1]
    · simp [sph, Fin.mk_one, mkE3_apply_1, hsin, hx0, hx1]
    · simp [sph, Fin.reduceFinMk, mkE3_apply_2, hcos]
  · let z : ℂ := (x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I
    have hz_norm : ‖z‖ = Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1; simp [z]; ring
    let θ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    let v : ℝ := θ / (2 * Real.pi)
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z]
    have hθ1 : θ ≤ 2 * Real.pi := by
      dsimp only [θ]; split_ifs with h
      · linarith [Complex.arg_le_pi z, Real.pi_pos]
      · linarith [not_le.1 h]
    have hv0 : 0 ≤ v := div_nonneg hθ0 (by positivity)
    have hv1 : v ≤ 1 := (div_le_one (by positivity)).2 hθ1
    have h2piv : 2 * Real.pi * v = θ := mul_div_cancel₀ _ (by positivity)
    have hcos_v : Real.cos (2 * Real.pi * v) = Real.cos (Complex.arg z) := by
      rw [h2piv]; dsimp only [θ]; split_ifs
      · rfl
      · exact Real.cos_add_two_pi _
    have hsin_v : Real.sin (2 * Real.pi * v) = Real.sin (Complex.arg z) := by
      rw [h2piv]; dsimp only [θ]; split_ifs
      · rfl
      · exact Real.sin_add_two_pi _
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    have hre_z : ‖z‖ * Real.cos (Complex.arg z) = x.1 0 := by
      have h1 := congrArg Complex.re hpolar
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, z, Complex.add_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, sub_self, add_zero] at h1
      exact h1
    have him_z : ‖z‖ * Real.sin (Complex.arg z) = x.1 1 := by
      have h1 := congrArg Complex.im hpolar
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, z, Complex.add_im, Complex.I_im, mul_one,
        Complex.I_re, mul_zero, zero_add] at h1
      exact h1
    refine ⟨(u, v), ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, ?_⟩
    apply Subtype.ext; ext i
    fin_cases i
    · simp only [sph, Fin.zero_eta, mkE3_apply_0, hsin, hcos_v, ← hz_norm, hre_z]
    · simp only [sph, Fin.mk_one, mkE3_apply_1, hsin, hsin_v, ← hz_norm, him_z]
    · simp only [sph, Fin.reduceFinMk, mkE3_apply_2, hcos]

private lemma sph_eq_cases {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (heq : sph p₁ = sph p₂) :
    p₁.1 = p₂.1 ∧
      (p₁.1 = 0 ∨ p₁.1 = 1 ∨ p₁.2 = p₂.2 ∨ (p₁.2 = 0 ∧ p₂.2 = 1) ∨ (p₁.2 = 1 ∧ p₂.2 = 0)) := by
  have hval := congrArg Subtype.val heq
  have h2 := congrArg (fun v : E3 => v 2) hval
  simp only [sph, mkE3_apply_2] at h2
  have hu1 : Real.pi * p₁.1 ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le hp₁.1.1, by nlinarith [Real.pi_pos, hp₁.1.2]⟩
  have hu2 : Real.pi * p₂.1 ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le hp₂.1.1, by nlinarith [Real.pi_pos, hp₂.1.2]⟩
  have hpiu : Real.pi * p₁.1 = Real.pi * p₂.1 := Real.injOn_cos hu1 hu2 h2
  have hu : p₁.1 = p₂.1 := mul_left_cancel₀ Real.pi_pos.ne' hpiu
  refine ⟨hu, ?_⟩
  by_cases h0 : p₁.1 = 0
  · exact Or.inl h0
  by_cases h1 : p₁.1 = 1
  · exact Or.inr (Or.inl h1)
  have hsin_pos : 0 < Real.sin (Real.pi * p₁.1) :=
    Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (lt_of_le_of_ne hp₁.1.1 (Ne.symm h0)))
      (by nlinarith [Real.pi_pos, lt_of_le_of_ne hp₁.1.2 h1])
  have hc0 := congrArg (fun v : E3 => v 0) hval
  have hc1 := congrArg (fun v : E3 => v 1) hval
  simp only [sph, mkE3_apply_0, mkE3_apply_1, hu] at hc0 hc1
  have hcos_eq : Real.cos (2 * Real.pi * p₁.2) = Real.cos (2 * Real.pi * p₂.2) :=
    mul_left_cancel₀ (by rw [← hu]; exact hsin_pos.ne') hc0
  have hsin_eq : Real.sin (2 * Real.pi * p₁.2) = Real.sin (2 * Real.pi * p₂.2) :=
    mul_left_cancel₀ (by rw [← hu]; exact hsin_pos.ne') hc1
  have hexp_eq : exp2pi p₁.2 = exp2pi p₂.2 := by
    apply Complex.ext
    · have h1 : (exp2pi p₁.2).re = Real.cos (2 * Real.pi * p₁.2) := by
        rw [exp2pi]
        convert Complex.exp_ofReal_mul_I_re (2 * Real.pi * p₁.2) using 2
      have h2 : (exp2pi p₂.2).re = Real.cos (2 * Real.pi * p₂.2) := by
        rw [exp2pi]
        convert Complex.exp_ofReal_mul_I_re (2 * Real.pi * p₂.2) using 2
      rw [h1, h2]; exact hcos_eq
    · have h1 : (exp2pi p₁.2).im = Real.sin (2 * Real.pi * p₁.2) := by
        rw [exp2pi]
        convert Complex.exp_ofReal_mul_I_im (2 * Real.pi * p₁.2) using 2
      have h2 : (exp2pi p₂.2).im = Real.sin (2 * Real.pi * p₂.2) := by
        rw [exp2pi]
        convert Complex.exp_ofReal_mul_I_im (2 * Real.pi * p₂.2) using 2
      rw [h1, h2]; exact hsin_eq
  have hdiv : exp2pi (p₁.2 - p₂.2) = 1 := by
    rw [exp2pi_sub, hexp_eq, div_self]
    intro hz; have := norm_exp2pi p₂.2; rw [hz, norm_zero] at this; norm_num at this
  obtain ⟨k, hk⟩ := (exp2pi_eq_one_iff _).1 hdiv
  have hk_lo : (-1 : ℝ) ≤ (k : ℝ) := by linarith [hp₁.2.1, hp₂.2.2]
  have hk_hi : (k : ℝ) ≤ 1 := by linarith [hp₁.2.2, hp₂.2.1]
  have hk_lo' : (-1 : ℤ) ≤ k := by exact_mod_cast hk_lo
  have hk_hi' : k ≤ (1 : ℤ) := by exact_mod_cast hk_hi
  have hcases : k = 0 ∨ k = -1 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (by simp at hk; linarith)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp at hk; linarith [hp₁.2.1, hp₂.2.2],
      by simp at hk; linarith [hp₁.2.1, hp₂.2.2]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp at hk; linarith [hp₁.2.2, hp₂.2.1],
      by simp at hk; linarith [hp₁.2.2, hp₂.2.1]⟩)))

private theorem main_proof : ¬ LocallyConvexable S2 := by
  classical
  rintro ⟨cover, ops, hopen, hcov, hcompat⟩
  have hchart_ex : ∀ U : cover, U.1.Nonempty → Nonempty (PlanarChart U.1 (ops U)) :=
    fun U hne => exists_planar_chart (hopen U) hne (ops U)
  let chart : ∀ (U : cover), U.1.Nonempty → PlanarChart U.1 (ops U) :=
    fun U hne => (hchart_ex U hne).some
  -- Local affine transition between overlapping charts at x ∈ U ∩ V
  have htrans_ex : ∀ (U V : cover) (x : S2) (hxU : x ∈ U.1) (hxV : x ∈ V.1),
      ∃ A : Aff2, ∃ O : Set S2, IsOpen O ∧ x ∈ O ∧ O ⊆ U.1 ∩ V.1 ∧
        ∀ y (hyU : y ∈ U.1) (hyV : y ∈ V.1), y ∈ O →
          (chart V ⟨x, hxV⟩).toFun ⟨y, hyV⟩ = A.apply ((chart U ⟨x, hxU⟩).toFun ⟨y, hyU⟩) := by
    intro U V x hxU hxV
    set ψU := chart U ⟨x, hxU⟩
    set ψV := chart V ⟨x, hxV⟩
    let W_U : Set (↥U.1) := {p | p.1 ∈ V.1}
    have hW_U_open : IsOpen W_U := (hopen V).preimage continuous_subtype_val
    have himg_open : IsOpen (ψU.toFun '' W_U) := ψU.isOpenMap W_U hW_U_open
    have hx_img : ψU.toFun ⟨x, hxU⟩ ∈ ψU.toFun '' W_U := ⟨⟨x, hxU⟩, hxV, rfl⟩
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 himg_open _ hx_img
    set z₀ := ψU.toFun ⟨x, hxU⟩
    let prePt : ∀ z ∈ Metric.ball z₀ r, ↥U.1 := fun z hz => (hr_sub hz).choose
    have hpre_V : ∀ z (hz : z ∈ Metric.ball z₀ r), (prePt z hz).1 ∈ V.1 :=
      fun z hz => (hr_sub hz).choose_spec.1
    have hpre_eq : ∀ z (hz : z ∈ Metric.ball z₀ r), ψU.toFun (prePt z hz) = z :=
      fun z hz => (hr_sub hz).choose_spec.2
    let F : ℂ → ℂ := fun z =>
      if hz : z ∈ Metric.ball z₀ r then ψV.toFun ⟨(prePt z hz).1, hpre_V z hz⟩ else 0
    have hFinj : Set.InjOn F (Metric.ball z₀ r) := by
      intro z₁ hz₁ z₂ hz₂ h
      simp only [F, hz₁, hz₂, ↓reduceDIte] at h
      have hsub := ψV.injective h
      have hp : prePt z₁ hz₁ = prePt z₂ hz₂ := Subtype.ext (congrArg (Subtype.val : ↥V.1 → S2) hsub)
      rw [← hpre_eq z₁ hz₁, ← hpre_eq z₂ hz₂, hp]
    have hFmix : ∀ a ∈ Metric.ball z₀ r, ∀ b ∈ Metric.ball z₀ r, ∀ t : Set.Icc (0 : ℝ) 1,
        F (((1 - t.1 : ℝ) : ℂ) * a + ((t.1 : ℝ) : ℂ) * b) =
          ((1 - t.1 : ℝ) : ℂ) * F a + ((t.1 : ℝ) : ℂ) * F b := by
      intro a ha b hb t
      have hcvx : ((1 - t.1 : ℝ) : ℂ) * a + ((t.1 : ℝ) : ℂ) * b ∈ Metric.ball z₀ r := by
        have h1 := (convex_ball z₀ r) ha hb (sub_nonneg.2 t.2.2) t.2.1 (by ring)
        simpa [Complex.real_smul] using h1
      simp only [F, ha, hb, hcvx, ↓reduceDIte]
      set pa := prePt a ha; set pb := prePt b hb
      set mU := mix (ops U) t pa pb
      have hmU_psi : ψU.toFun mU = ((1 - t.1 : ℝ) : ℂ) * a + ((t.1 : ℝ) : ℂ) * b := by
        rw [ψU.map_mix, hpre_eq a ha, hpre_eq b hb]
      have hmU_eq : prePt (((1 - t.1 : ℝ) : ℂ) * a + ((t.1 : ℝ) : ℂ) * b) hcvx = mU :=
        ψU.injective (by rw [hpre_eq _ hcvx, hmU_psi])
      have hcompat2 : mU.1 = (mix (ops V) t ⟨pa.1, hpre_V a ha⟩ ⟨pb.1, hpre_V b hb⟩).1 := by
        have hc := hcompat U V 2 (mkW2 t.1 t.2.1 t.2.2) ![pa.1, pb.1]
          (fun i => by fin_cases i; exact pa.2; exact pb.2)
          (fun i => by fin_cases i; exact hpre_V a ha; exact hpre_V b hb)
        have h1 : (fun i : Fin 2 => (⟨(![pa.1, pb.1] : Fin 2 → S2) i,
            (by fin_cases i; exact pa.2; exact pb.2)⟩ : ↥U.1)) = ![pa, pb] := by
          funext i; fin_cases i <;> rfl
        have h2 : (fun i : Fin 2 => (⟨(![pa.1, pb.1] : Fin 2 → S2) i,
            (by fin_cases i; exact hpre_V a ha; exact hpre_V b hb)⟩ : ↥V.1)) =
            ![⟨pa.1, hpre_V a ha⟩, ⟨pb.1, hpre_V b hb⟩] := by
          funext i; fin_cases i <;> rfl
        simpa [mU, mix, h1, h2] using hc
      have hsubV : (⟨(prePt _ hcvx).1, hpre_V _ hcvx⟩ : ↥V.1) =
          mix (ops V) t ⟨pa.1, hpre_V a ha⟩ ⟨pb.1, hpre_V b hb⟩ := by
        apply Subtype.ext
        change (prePt _ hcvx).1 = (mix (ops V) t ⟨pa.1, hpre_V a ha⟩ ⟨pb.1, hpre_V b hb⟩).1
        rw [hmU_eq]
        exact hcompat2
      rw [hsubV, ψV.map_mix]
    obtain ⟨A, hA⟩ := exists_aff2_of_mix_pres hr hFinj hFmix
    let O_U : Set (↥U.1) := ψU.toFun ⁻¹' Metric.ball z₀ r
    have hO_U_open : IsOpen O_U := Metric.isOpen_ball.preimage ψU.continuous_toFun
    let O : Set S2 := Subtype.val '' O_U
    have hO_open : IsOpen O := (hopen U).isOpenMap_subtype_val O_U hO_U_open
    have hxO : x ∈ O := ⟨⟨x, hxU⟩, Metric.mem_ball_self hr, rfl⟩
    have hO_sub : O ⊆ U.1 ∩ V.1 := by
      rintro y ⟨p, hp, rfl⟩
      refine ⟨p.2, ?_⟩
      have hp_eq : prePt (ψU.toFun p) hp = p := ψU.injective (hpre_eq _ hp)
      rw [← hp_eq]; exact hpre_V _ hp
    refine ⟨A, O, hO_open, hxO, hO_sub, fun y hyU hyV hyO => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hyO
    have hp' : ψU.toFun p ∈ Metric.ball z₀ r := hp
    have hp_eq : prePt (ψU.toFun p) hp' = p := ψU.injective (hpre_eq _ hp')
    have hFy := hA (ψU.toFun p) hp'
    simp only [F, hp', ↓reduceDIte] at hFy
    have hp_sub : (⟨(prePt (ψU.toFun p) hp').1, hpre_V _ hp'⟩ : ↥V.1) = ⟨p.1, hyV⟩ := by
      apply Subtype.ext; exact congrArg (Subtype.val : ↥U.1 → S2) hp_eq
    rw [hp_sub] at hFy
    exact hFy
  -- Uniqueness of local transition A at x ∈ U ∩ V
  have htrans_uniq : ∀ (U V : cover) (x : S2) (hxU : x ∈ U.1) (hxV : x ∈ V.1) (A B : Aff2)
      (O : Set S2), IsOpen O → x ∈ O → O ⊆ U.1 ∩ V.1 →
      (∀ y (hyU : y ∈ U.1) (hyV : y ∈ V.1), y ∈ O →
        (chart V ⟨x, hxV⟩).toFun ⟨y, hyV⟩ = A.apply ((chart U ⟨x, hxU⟩).toFun ⟨y, hyU⟩)) →
      (∀ y (hyU : y ∈ U.1) (hyV : y ∈ V.1), y ∈ O →
        (chart V ⟨x, hxV⟩).toFun ⟨y, hyV⟩ = B.apply ((chart U ⟨x, hxU⟩).toFun ⟨y, hyU⟩)) →
      A = B := by
    intro U V x hxU hxV A B O hO hxO hOsub hA hB
    set ψU := chart U ⟨x, hxU⟩
    let O_U : Set (↥U.1) := {p | p.1 ∈ O}
    have hopen_img : IsOpen (ψU.toFun '' O_U) := ψU.isOpenMap O_U (hO.preimage continuous_subtype_val)
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hopen_img (ψU.toFun ⟨x, hxU⟩) ⟨⟨x, hxU⟩, hxO, rfl⟩
    apply Aff2.ext_of_eqOn_ball hr
    intro z hz
    obtain ⟨p, hpO, rfl⟩ := hr_sub hz
    exact (hA p.1 p.2 (hOsub hpO).2 hpO).symm.trans (hB p.1 p.2 (hOsub hpO).2 hpO)
  let transAff (U V : cover) (x : S2) (hxU : x ∈ U.1) (hxV : x ∈ V.1) : Aff2 :=
    (htrans_ex U V x hxU hxV).choose
  have htrans_spec : ∀ (U V : cover) (x : S2) (hxU : x ∈ U.1) (hxV : x ∈ V.1),
      ∃ O : Set S2, IsOpen O ∧ x ∈ O ∧ O ⊆ U.1 ∩ V.1 ∧
        ∀ y (hyU : y ∈ U.1) (hyV : y ∈ V.1), y ∈ O →
          (chart V ⟨x, hxV⟩).toFun ⟨y, hyV⟩ =
            (transAff U V x hxU hxV).apply ((chart U ⟨x, hxU⟩).toFun ⟨y, hyU⟩) :=
    fun U V x hxU hxV => (htrans_ex U V x hxU hxV).choose_spec
  have htrans_eval : ∀ (U V : cover) (x : S2) (hxU : x ∈ U.1) (hxV : x ∈ V.1),
      (chart V ⟨x, hxV⟩).toFun ⟨x, hxV⟩ =
        (transAff U V x hxU hxV).apply ((chart U ⟨x, hxU⟩).toFun ⟨x, hxU⟩) := by
    intro U V x hxU hxV
    obtain ⟨O, _, hxO, _, hT⟩ := htrans_spec U V x hxU hxV
    exact hT x hxU hxV hxO
  have htrans_eq_of_local : ∀ (U V : cover) (x : S2) (hxU : x ∈ U.1) (hxV : x ∈ V.1) (A : Aff2)
      (O : Set S2), IsOpen O → x ∈ O → O ⊆ U.1 ∩ V.1 →
      (∀ y (hyU : y ∈ U.1) (hyV : y ∈ V.1), y ∈ O →
        (chart V ⟨x, hxV⟩).toFun ⟨y, hyV⟩ = A.apply ((chart U ⟨x, hxU⟩).toFun ⟨y, hyU⟩)) →
      transAff U V x hxU hxV = A := by
    intro U V x hxU hxV A O hO hxO hOsub hA
    obtain ⟨O', hO', hxO', _, hT⟩ := htrans_spec U V x hxU hxV
    exact htrans_uniq U V x hxU hxV _ A (O ∩ O') (hO.inter hO') ⟨hxO, hxO'⟩
      (Set.inter_subset_left.trans hOsub)
      (fun y hyU hyV hy => hT y hyU hyV hy.2) (fun y hyU hyV hy => hA y hyU hyV hy.1)
  have htrans_self : ∀ (U : cover) (x : S2) (hx : x ∈ U.1), transAff U U x hx hx = Aff2.id := by
    intro U x hx
    exact htrans_eq_of_local U U x hx hx Aff2.id U.1 (hopen U) hx (Set.subset_inter le_rfl le_rfl)
      (fun y hy1 hy2 _ => by simp [Aff2.apply_id])
  have htrans_comp : ∀ (U V W : cover) (x : S2) (hxU : x ∈ U.1) (hxV : x ∈ V.1) (hxW : x ∈ W.1),
      (transAff V W x hxV hxW).comp (transAff U V x hxU hxV) = transAff U W x hxU hxW := by
    intro U V W x hxU hxV hxW
    obtain ⟨O1, hO1, hxO1, hO1s, hT1⟩ := htrans_spec U V x hxU hxV
    obtain ⟨O2, hO2, hxO2, hO2s, hT2⟩ := htrans_spec V W x hxV hxW
    refine (htrans_eq_of_local U W x hxU hxW _ (O1 ∩ O2) (hO1.inter hO2) ⟨hxO1, hxO2⟩
      (fun y hy => ⟨(hO1s hy.1).1, (hO2s hy.2).2⟩) fun y hyU hyW hy => ?_).symm
    have hyV : y ∈ V.1 := (hO1s hy.1).2
    rw [Aff2.apply_comp, ← hT1 y hyU hyV hy.1, ← hT2 y hyV hyW hy.2]
  have htrans_symm : ∀ (U V : cover) (x : S2) (hxU : x ∈ U.1) (hxV : x ∈ V.1),
      (transAff U V x hxU hxV).symm = transAff V U x hxV hxU := by
    intro U V x hxU hxV
    have h1 := htrans_comp U V U x hxU hxV hxU
    rw [htrans_self U x hxU] at h1
    calc
      (transAff U V x hxU hxV).symm
          = Aff2.id.comp (transAff U V x hxU hxV).symm := (Aff2.id_comp _).symm
      _ = ((transAff V U x hxV hxU).comp (transAff U V x hxU hxV)).comp (transAff U V x hxU hxV).symm := by rw [h1]
      _ = (transAff V U x hxV hxU).comp ((transAff U V x hxU hxV).comp (transAff U V x hxU hxV).symm) := Aff2.comp_assoc _ _ _
      _ = transAff V U x hxV hxU := by rw [Aff2.comp_symm, Aff2.comp_id]
  -- Local constancy of transAff along any connected set in ℝ × ℝ mapping into U ∩ V
  have htrans_const_on : ∀ (U V : cover) (W : Set (ℝ × ℝ)), IsPreconnected W →
      (hW : ∀ p ∈ W, sph p ∈ U.1 ∩ V.1) →
      ∀ p (hp : p ∈ W) q (hq : q ∈ W),
        transAff U V (sph p) (hW p hp).1 (hW p hp).2 =
          transAff U V (sph q) (hW q hq).1 (hW q hq).2 := by
    intro U V W hWconn hW p hp q hq
    set A₀ := transAff U V (sph p) (hW p hp).1 (hW p hp).2
    let S_eq : Set (ℝ × ℝ) := {r | ∃ hr : r ∈ W, transAff U V (sph r) (hW r hr).1 (hW r hr).2 = A₀}
    let S_ne : Set (ℝ × ℝ) := {r | ∃ hr : r ∈ W, transAff U V (sph r) (hW r hr).1 (hW r hr).2 ≠ A₀}
    have hloc : ∀ r (hr : r ∈ W), ∃ E : Set (ℝ × ℝ), IsOpen E ∧ r ∈ E ∧
        ∀ s (hs : s ∈ E ∩ W),
          transAff U V (sph s) (hW s hs.2).1 (hW s hs.2).2 =
            transAff U V (sph r) (hW r hr).1 (hW r hr).2 := by
      intro r hr
      obtain ⟨O, hO, hrO, hOsub, hT⟩ := htrans_spec U V (sph r) (hW r hr).1 (hW r hr).2
      refine ⟨sph ⁻¹' O, hO.preimage continuous_sph, hrO, fun s hs => ?_⟩
      exact htrans_eq_of_local U V (sph s) (hW s hs.2).1 (hW s hs.2).2 _ O hO hs.1 hOsub hT
    let U_eq : Set (ℝ × ℝ) := ⋃ (r : S_eq), (hloc r.1 r.2.1).choose
    let U_ne : Set (ℝ × ℝ) := ⋃ (r : S_ne), (hloc r.1 r.2.1).choose
    have hUeq_open : IsOpen U_eq := isOpen_iUnion fun r => (hloc r.1 r.2.1).choose_spec.1
    have hUne_open : IsOpen U_ne := isOpen_iUnion fun r => (hloc r.1 r.2.1).choose_spec.1
    have hW_sub : W ⊆ U_eq ∪ U_ne := by
      intro r hr
      by_cases hA : transAff U V (sph r) (hW r hr).1 (hW r hr).2 = A₀
      · exact Or.inl (Set.mem_iUnion.2 ⟨⟨r, hr, hA⟩, (hloc r hr).choose_spec.2.1⟩)
      · exact Or.inr (Set.mem_iUnion.2 ⟨⟨r, hr, hA⟩, (hloc r hr).choose_spec.2.1⟩)
    have hdisj : ¬ (W ∩ (U_eq ∩ U_ne)).Nonempty := by
      rintro ⟨s, hsW, hs1, hs2⟩
      obtain ⟨r₁, hr₁⟩ := Set.mem_iUnion.1 hs1
      obtain ⟨r₂, hr₂⟩ := Set.mem_iUnion.1 hs2
      have h1 := (hloc r₁.1 r₁.2.1).choose_spec.2.2 s ⟨hr₁, hsW⟩
      have h2 := (hloc r₂.1 r₂.2.1).choose_spec.2.2 s ⟨hr₂, hsW⟩
      exact r₂.2.2 (h2.symm.trans (h1.trans r₁.2.2))
    have hp_eq : p ∈ W ∩ U_eq :=
      ⟨hp, Set.mem_iUnion.2 ⟨⟨p, hp, rfl⟩, (hloc p hp).choose_spec.2.1⟩⟩
    by_contra hne
    have hq_ne : q ∈ W ∩ U_ne :=
      ⟨hq, Set.mem_iUnion.2 ⟨⟨q, hq, fun h => hne h.symm⟩, (hloc q hq).choose_spec.2.1⟩⟩
    exact hdisj (hWconn U_eq U_ne hUeq_open hUne_open hW_sub ⟨p, hp_eq⟩ ⟨q, hq_ne⟩)
  -- Pick charts UN (North Pole) and US (South Pole) and uniform polar bands
  obtain ⟨UN, hUN⟩ := hcov northPole
  obtain ⟨US, hUS⟩ := hcov southPole
  have hN_band : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ p : ℝ × ℝ, |p.1| < η₁ → sph p ∈ UN.1 := by
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 (hopen UN) northPole hUN
    have hcont0 : Continuous (fun u : ℝ => sph (u, 0)) :=
      continuous_sph.comp (continuous_id.prodMk continuous_const)
    have hnhds : IsOpen ((fun u : ℝ => sph (u, 0)) ⁻¹' Metric.ball northPole ε) :=
      Metric.isOpen_ball.preimage hcont0
    obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.isOpen_iff.1 hnhds 0 (Metric.mem_ball_self hε)
    refine ⟨η₁, hη₁, fun p hp => hε_sub ?_⟩
    have h0 : dist (sph (p.1, 0)) northPole < ε := hη₁_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hp)
    have hsq1 : ‖(sph p).1 - northPole.1‖ ^ 2 = 2 - 2 * Real.cos (Real.pi * p.1) := by
      rw [norm_sq_e3]
      simp only [PiLp.sub_apply, sph, northPole, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2,
        mul_zero, Real.sin_zero, Real.cos_zero, zero_mul, sub_zero]
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * p.2)
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * p.1)
      nlinarith
    have hsq2 : ‖(sph (p.1, 0)).1 - northPole.1‖ ^ 2 = 2 - 2 * Real.cos (Real.pi * p.1) := by
      rw [norm_sq_e3]
      simp only [PiLp.sub_apply, sph, northPole, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2,
        mul_zero, Real.sin_zero, Real.cos_zero, zero_mul, sub_zero, mul_one]
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * p.1)
      nlinarith
    have hdist_eq : dist (sph p) northPole = dist (sph (p.1, 0)) northPole := by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      nlinarith [norm_nonneg ((sph p).1 - northPole.1), norm_nonneg ((sph (p.1, 0)).1 - northPole.1)]
    rw [Metric.mem_ball, hdist_eq]; exact h0
  have hS_band : ∃ η₂ : ℝ, 0 < η₂ ∧ ∀ p : ℝ × ℝ, |p.1 - 1| < η₂ → sph p ∈ US.1 := by
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 (hopen US) southPole hUS
    have hcont1 : Continuous (fun u : ℝ => sph (u, 0)) :=
      continuous_sph.comp (continuous_id.prodMk continuous_const)
    have hnhds : IsOpen ((fun u : ℝ => sph (u, 0)) ⁻¹' Metric.ball southPole ε) :=
      Metric.isOpen_ball.preimage hcont1
    obtain ⟨η₂, hη₂, hη₂_sub⟩ := Metric.isOpen_iff.1 hnhds 1 (Metric.mem_ball_self hε)
    refine ⟨η₂, hη₂, fun p hp => hε_sub ?_⟩
    have h1 : dist (sph (p.1, 0)) southPole < ε := hη₂_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hp)
    have hsq1 : ‖(sph p).1 - southPole.1‖ ^ 2 = 2 + 2 * Real.cos (Real.pi * p.1) := by
      rw [norm_sq_e3]
      simp only [PiLp.sub_apply, sph, southPole, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2,
        mul_one, mul_zero, Real.sin_pi, Real.cos_pi, zero_mul, sub_zero]
      have h1' := Real.sin_sq_add_cos_sq (2 * Real.pi * p.2)
      have h2' := Real.sin_sq_add_cos_sq (Real.pi * p.1)
      nlinarith
    have hsq2 : ‖(sph (p.1, 0)).1 - southPole.1‖ ^ 2 = 2 + 2 * Real.cos (Real.pi * p.1) := by
      rw [norm_sq_e3]
      simp only [PiLp.sub_apply, sph, southPole, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2,
        mul_one, mul_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, zero_mul, sub_zero]
      have h2' := Real.sin_sq_add_cos_sq (Real.pi * p.1)
      nlinarith
    have hdist_eq : dist (sph p) southPole = dist (sph (p.1, 0)) southPole := by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      nlinarith [norm_nonneg ((sph p).1 - southPole.1), norm_nonneg ((sph (p.1, 0)).1 - southPole.1)]
    rw [Metric.mem_ball, hdist_eq]; exact h1
  obtain ⟨η₁, hη₁, hN_mem⟩ := hN_band
  obtain ⟨η₂, hη₂, hS_mem⟩ := hS_band
  -- Lebesgue number for the compact square K = [0, 1] × [0, 1]
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hleb := lebesgue_number_lemma_of_metric hK_comp
    (c := fun U : cover => sph ⁻¹' U.1)
    (fun U => (hopen U).preimage continuous_sph)
    (fun p _ => by obtain ⟨U, hU⟩ := hcov (sph p); exact Set.mem_iUnion.2 ⟨U, hU⟩)
  obtain ⟨δ, hδ, hδ_spec⟩ := hleb
  let step_min : ℝ := min (min η₁ η₂) δ
  have hstep_min : 0 < step_min := lt_min (lt_min hη₁ hη₂) hδ
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / step_min)
  let M : ℕ := max 2 M₀
  have hM2 : 2 ≤ M := le_max_left 2 M₀
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_small : 1 / (M : ℝ) < step_min := by
    have hMgt : 1 / step_min < (M : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_right 2 M₀)
    rw [div_lt_iff₀ hMpos]
    have := (div_lt_iff₀ hstep_min).1 hMgt
    linarith
  have h23_η₁ : 2 / (3 * (M : ℝ)) < η₁ := by
    have : 2 / (3 * (M : ℝ)) < 1 / (M : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hMpos]; linarith
    exact lt_trans this (lt_of_lt_of_le hM_small ((min_le_left _ _).trans (min_le_left _ _)))
  have h23_η₂ : 2 / (3 * (M : ℝ)) < η₂ := by
    have : 2 / (3 * (M : ℝ)) < 1 / (M : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hMpos]; linarith
    exact lt_trans this (lt_of_lt_of_le hM_small ((min_le_left _ _).trans (min_le_right _ _)))
  have h23_δ : 2 / (3 * (M : ℝ)) < δ := by
    have : 2 / (3 * (M : ℝ)) < 1 / (M : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hMpos]; linarith
    exact lt_trans this (lt_of_lt_of_le hM_small (min_le_right _ _))
  -- Open grid boxes B i j of radius 2/(3M) around (i/M, j/M)
  let B (i j : ℕ) : Set (ℝ × ℝ) :=
    Set.Ioo (((i : ℝ) - 2 / 3) / (M : ℝ)) (((i : ℝ) + 2 / 3) / (M : ℝ)) ×ˢ
    Set.Ioo (((j : ℝ) - 2 / 3) / (M : ℝ)) (((j : ℝ) + 2 / 3) / (M : ℝ))
  have hB_open : ∀ i j, IsOpen (B i j) := fun _ _ => isOpen_Ioo.prod isOpen_Ioo
  have hB_ball : ∀ i j, B i j ⊆ Metric.ball (((i : ℝ) / (M : ℝ)), ((j : ℝ) / (M : ℝ))) δ := by
    intro i j p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]
      have h1 : (((i : ℝ) - 2 / 3) / (M : ℝ)) = (i : ℝ) / (M : ℝ) - 2 / (3 * (M : ℝ)) := by ring
      have h2 : (((i : ℝ) + 2 / 3) / (M : ℝ)) = (i : ℝ) / (M : ℝ) + 2 / (3 * (M : ℝ)) := by ring
      constructor <;> linarith [hp.1.1, hp.1.2, h23_δ]
    · rw [Real.dist_eq, abs_lt]
      have h1 : (((j : ℝ) - 2 / 3) / (M : ℝ)) = (j : ℝ) / (M : ℝ) - 2 / (3 * (M : ℝ)) := by ring
      have h2 : (((j : ℝ) + 2 / 3) / (M : ℝ)) = (j : ℝ) / (M : ℝ) + 2 / (3 * (M : ℝ)) := by ring
      constructor <;> linarith [hp.2.1, hp.2.2, h23_δ]
  -- Assign a cover element Ugrid i j to each grid point (i, j) with i ≤ M, j ≤ M
  have hgrid_K : ∀ i j, i ≤ M → j ≤ M → (((i : ℝ) / (M : ℝ)), ((j : ℝ) / (M : ℝ))) ∈ K := by
    intro i j hi hj
    refine ⟨⟨div_nonneg (Nat.cast_nonneg i) hMpos.le, (div_le_one hMpos).2 (by exact_mod_cast hi)⟩,
            ⟨div_nonneg (Nat.cast_nonneg j) hMpos.le, (div_le_one hMpos).2 (by exact_mod_cast hj)⟩⟩
  let rawU (i j : ℕ) : cover :=
    if h : i ≤ M ∧ j ≤ M then (hδ_spec _ (hgrid_K i j h.1 h.2)).choose else UN
  let Ugrid (i j : ℕ) : cover :=
    if i = 0 then UN
    else if i = M then US
    else if j = M then rawU i 0
    else rawU i j
  have hUgrid_mem : ∀ i j, i ≤ M → j ≤ M → ∀ p ∈ B i j, sph p ∈ (Ugrid i j).1 := by
    intro i j hi hj p hp
    dsimp only [Ugrid]
    split_ifs with hi0 hiM hjM
    · subst hi0
      apply hN_mem
      rw [abs_lt]
      have h1 : ((0 : ℝ) - 2 / 3) / (M : ℝ) = -(2 / (3 * (M : ℝ))) := by ring
      have h2 : ((0 : ℝ) + 2 / 3) / (M : ℝ) = 2 / (3 * (M : ℝ)) := by ring
      simp only [B, Nat.cast_zero, h1, h2, Set.mem_prod, Set.mem_Ioo] at hp
      constructor <;> linarith [hp.1.1, hp.1.2, h23_η₁]
    · subst hiM
      apply hS_mem
      rw [abs_lt]
      have h1 : (((M : ℝ) - 2 / 3) / (M : ℝ)) = 1 - 2 / (3 * (M : ℝ)) := by
        rw [sub_div, div_self hMpos.ne']; ring
      have h2 : (((M : ℝ) + 2 / 3) / (M : ℝ)) = 1 + 2 / (3 * (M : ℝ)) := by
        rw [add_div, div_self hMpos.ne']; ring
      simp only [B, h1, h2, Set.mem_prod, Set.mem_Ioo] at hp
      constructor <;> linarith [hp.1.1, hp.1.2, h23_η₂]
    · subst hjM
      have hp' : (p.1, p.2 - 1) ∈ B i 0 := by
        refine ⟨hp.1, ?_⟩
        have h1 : (((M : ℝ) - 2 / 3) / (M : ℝ)) - 1 = ((0 : ℝ) - 2 / 3) / (M : ℝ) := by
          rw [sub_div, div_self hMpos.ne']; ring
        have h2 : (((M : ℝ) + 2 / 3) / (M : ℝ)) - 1 = ((0 : ℝ) + 2 / 3) / (M : ℝ) := by
          rw [add_div, div_self hMpos.ne']; ring
        simp only [B, Nat.cast_zero, Set.mem_prod, Set.mem_Ioo] at hp ⊢
        constructor <;> linarith [hp.2.1, hp.2.2, h1, h2]
      have hper : sph p = sph (p.1, p.2 - 1) := by
        have : p = (p.1, (p.2 - 1) + 1) := by ext <;> simp
        conv_lhs => rw [this]
        exact sph_periodic p.1 (p.2 - 1)
      rw [hper]
      have hraw : rawU i 0 = (hδ_spec _ (hgrid_K i 0 hi (Nat.zero_le M))).choose := by
        simp [rawU, hi]
      rw [hraw]
      exact (hδ_spec _ (hgrid_K i 0 hi (Nat.zero_le M))).choose_spec (hB_ball i 0 hp')
    · have hraw : rawU i j = (hδ_spec _ (hgrid_K i j hi hj)).choose := by
        simp [rawU, hi, hj]
      rw [hraw]
      exact (hδ_spec _ (hgrid_K i j hi hj)).choose_spec (hB_ball i j hp)
  have hUgrid_seam : ∀ i, i ≤ M → Ugrid i M = Ugrid i 0 := by
    intro i _
    have hM0 : (0 : ℕ) ≠ M := by omega
    by_cases hi0 : i = 0
    · simp [Ugrid, hi0]
    · by_cases hiM : i = M
      · simp [Ugrid, hi0, hiM]
      · simp [Ugrid, hi0, hiM, hM0]
  have hB_inter_conn : ∀ i₁ j₁ i₂ j₂, IsPreconnected (B i₁ j₁ ∩ B i₂ j₂) := by
    intro i₁ j₁ i₂ j₂
    have heq : B i₁ j₁ ∩ B i₂ j₂ =
        (Set.Ioo (((i₁ : ℝ) - 2 / 3) / (M : ℝ)) (((i₁ : ℝ) + 2 / 3) / (M : ℝ)) ∩
         Set.Ioo (((i₂ : ℝ) - 2 / 3) / (M : ℝ)) (((i₂ : ℝ) + 2 / 3) / (M : ℝ))) ×ˢ
        (Set.Ioo (((j₁ : ℝ) - 2 / 3) / (M : ℝ)) (((j₁ : ℝ) + 2 / 3) / (M : ℝ)) ∩
         Set.Ioo (((j₂ : ℝ) - 2 / 3) / (M : ℝ)) (((j₂ : ℝ) + 2 / 3) / (M : ℝ))) := Set.prod_inter_prod
    rw [heq]
    exact ((convex_Ioo _ _).inter (convex_Ioo _ _)).isPreconnected.prod
      ((convex_Ioo _ _).inter (convex_Ioo _ _)).isPreconnected
  -- Midpoint helpers
  have hmid_vert : ∀ i j, (((i : ℝ) + 1 / 2) / (M : ℝ), (j : ℝ) / (M : ℝ)) ∈ B i j ∩ B (i + 1) j := by
    intro i j
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · push_cast; exact div_lt_div_of_pos_right (by linarith) hMpos
    · push_cast; exact div_lt_div_of_pos_right (by linarith) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
  have hmid_horiz : ∀ i j, ((i : ℝ) / (M : ℝ), ((j : ℝ) + 1 / 2) / (M : ℝ)) ∈ B i j ∩ B i (j + 1) := by
    intro i j
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · exact div_lt_div_of_pos_right (by linarith) hMpos
    · push_cast; exact div_lt_div_of_pos_right (by linarith) hMpos
    · push_cast; exact div_lt_div_of_pos_right (by linarith) hMpos
  have hmid_quad : ∀ i j, (((i : ℝ) + 1 / 2) / (M : ℝ), ((j : ℝ) + 1 / 2) / (M : ℝ)) ∈
      (B i j ∩ B (i + 1) j) ∩ (B i (j + 1) ∩ B (i + 1) (j + 1)) := by
    intro i j
    have h1 : ∀ a : ℕ, ((a : ℝ) - 2 / 3) / (M : ℝ) < ((a : ℝ) + 1 / 2) / (M : ℝ) := fun a =>
      div_lt_div_of_pos_right (by linarith) hMpos
    have h2 : ∀ a : ℕ, ((a : ℝ) + 1 / 2) / (M : ℝ) < ((a : ℝ) + 2 / 3) / (M : ℝ) := fun a =>
      div_lt_div_of_pos_right (by linarith) hMpos
    have h3 : ∀ a : ℕ, (((a + 1 : ℕ) : ℝ) - 2 / 3) / (M : ℝ) < ((a : ℝ) + 1 / 2) / (M : ℝ) := fun a => by
      push_cast; exact div_lt_div_of_pos_right (by linarith) hMpos
    have h4 : ∀ a : ℕ, ((a : ℝ) + 1 / 2) / (M : ℝ) < (((a + 1 : ℕ) : ℝ) + 2 / 3) / (M : ℝ) := fun a => by
      push_cast; exact div_lt_div_of_pos_right (by linarith) hMpos
    exact ⟨⟨⟨⟨h1 i, h2 i⟩, ⟨h1 j, h2 j⟩⟩, ⟨⟨h3 i, h4 i⟩, ⟨h1 j, h2 j⟩⟩⟩,
           ⟨⟨⟨h1 i, h2 i⟩, ⟨h3 j, h4 j⟩⟩, ⟨⟨h3 i, h4 i⟩, ⟨h3 j, h4 j⟩⟩⟩⟩
  have h0_mem_Ioo : (0 : ℝ) ∈ Set.Ioo ((((0 : ℕ) : ℝ) - 2 / 3) / (M : ℝ)) ((((0 : ℕ) : ℝ) + 2 / 3) / (M : ℝ)) := by
    constructor
    · rw [div_lt_iff₀ hMpos]; simp
    · rw [lt_div_iff₀ hMpos]; simp
  have h1_mem_Ioo : (1 : ℝ) ∈ Set.Ioo ((((M : ℕ) : ℝ) - 2 / 3) / (M : ℝ)) ((((M : ℕ) : ℝ) + 2 / 3) / (M : ℝ)) := by
    constructor
    · rw [div_lt_iff₀ hMpos]; linarith
    · rw [lt_div_iff₀ hMpos]; linarith
  -- Define developing affine frames F i j recursively in i via Nat.rec
  let F : ℕ → ℕ → Aff2 := fun i =>
    Nat.rec (fun _ => Aff2.id)
      (fun k prev j =>
        if h : k < M ∧ j ≤ M then
          let mv := (((k : ℝ) + 1 / 2) / (M : ℝ), (j : ℝ) / (M : ℝ))
          (prev j).comp (transAff (Ugrid (k + 1) j) (Ugrid k j) (sph mv)
            (hUgrid_mem (k + 1) j h.1 h.2 mv (hmid_vert k j).2)
            (hUgrid_mem k j (Nat.le_of_lt h.1) h.2 mv (hmid_vert k j).1))
        else Aff2.id) i
  have hF_zero : ∀ j, F 0 j = Aff2.id := fun _ => rfl
  have hF_succ : ∀ i j (hi : i < M) (hj : j ≤ M),
      F (i + 1) j = (F i j).comp (transAff (Ugrid (i + 1) j) (Ugrid i j)
        (sph (((i : ℝ) + 1 / 2) / (M : ℝ), (j : ℝ) / (M : ℝ)))
        (hUgrid_mem (i + 1) j hi hj _ (hmid_vert i j).2)
        (hUgrid_mem i j (Nat.le_of_lt hi) hj _ (hmid_vert i j).1)) := by
    intro i j hi hj
    change (if h : i < M ∧ j ≤ M then _ else _) = _
    simp only [hi, hj, and_self, ↓reduceDIte]
    rfl
  -- Vertical compatibility on B i j ∩ B (i + 1) j
  have hF_vert : ∀ i j (hi : i < M) (hj : j ≤ M) (p : ℝ × ℝ) (hp : p ∈ B i j ∩ B (i + 1) j),
      F (i + 1) j = (F i j).comp (transAff (Ugrid (i + 1) j) (Ugrid i j) (sph p)
        (hUgrid_mem (i + 1) j hi hj p hp.2)
        (hUgrid_mem i j (Nat.le_of_lt hi) hj p hp.1)) := by
    intro i j hi hj p hp
    rw [hF_succ i j hi hj]
    congr 1
    exact htrans_const_on (Ugrid (i + 1) j) (Ugrid i j) (B i j ∩ B (i + 1) j)
      (hB_inter_conn i j (i + 1) j)
      (fun q hq => ⟨hUgrid_mem (i + 1) j hi hj q hq.2, hUgrid_mem i j (Nat.le_of_lt hi) hj q hq.1⟩)
      _ (hmid_vert i j) p hp
  -- Horizontal compatibility by induction on i
  have hF_horiz : ∀ i (hi : i ≤ M) (j : ℕ) (hj : j < M) (p : ℝ × ℝ) (hp : p ∈ B i j ∩ B i (j + 1)),
      F i (j + 1) = (F i j).comp (transAff (Ugrid i (j + 1)) (Ugrid i j) (sph p)
        (hUgrid_mem i (j + 1) hi hj p hp.2)
        (hUgrid_mem i j hi (Nat.le_of_lt hj) p hp.1)) := by
    intro i hi
    induction i with
    | zero =>
      intro j hj p hp
      rw [hF_zero, hF_zero, Aff2.id_comp]
      have heq : transAff (Ugrid 0 (j + 1)) (Ugrid 0 j) (sph p)
          (hUgrid_mem 0 (j + 1) hi hj p hp.2) (hUgrid_mem 0 j hi (Nat.le_of_lt hj) p hp.1) = Aff2.id := by
        have hself := htrans_self UN (sph p) (by simpa [Ugrid] using hUgrid_mem 0 j hi (Nat.le_of_lt hj) p hp.1)
        simpa [Ugrid] using hself
      exact heq.symm
    | succ i ih =>
      intro j hj p hp
      have hi_lt : i < M := hi
      have hi_le : i ≤ M := Nat.le_of_lt hi_lt
      set q := (((i : ℝ) + 1 / 2) / (M : ℝ), ((j : ℝ) + 1 / 2) / (M : ℝ))
      have hq := hmid_quad i j
      have hq_ij : sph q ∈ (Ugrid i j).1 := hUgrid_mem i j hi_le (Nat.le_of_lt hj) q hq.1.1
      have hq_i1j : sph q ∈ (Ugrid (i + 1) j).1 := hUgrid_mem (i + 1) j hi_lt (Nat.le_of_lt hj) q hq.1.2
      have hq_ij1 : sph q ∈ (Ugrid i (j + 1)).1 := hUgrid_mem i (j + 1) hi_le hj q hq.2.1
      have hq_i1j1 : sph q ∈ (Ugrid (i + 1) (j + 1)).1 := hUgrid_mem (i + 1) (j + 1) hi_lt hj q hq.2.2
      have hv1 := hF_vert i (j + 1) hi_lt hj q ⟨hq.2.1, hq.2.2⟩
      have hv0 := hF_vert i j hi_lt (Nat.le_of_lt hj) q ⟨hq.1.1, hq.1.2⟩
      have hh0 := ih hi_le j hj q ⟨hq.1.1, hq.2.1⟩
      have hAt_q : F (i + 1) (j + 1) = (F (i + 1) j).comp
          (transAff (Ugrid (i + 1) (j + 1)) (Ugrid (i + 1) j) (sph q) hq_i1j1 hq_i1j) := by
        calc
          F (i + 1) (j + 1)
              = (F i (j + 1)).comp (transAff (Ugrid (i + 1) (j + 1)) (Ugrid i (j + 1)) (sph q) hq_i1j1 hq_ij1) := hv1
          _ = ((F i j).comp (transAff (Ugrid i (j + 1)) (Ugrid i j) (sph q) hq_ij1 hq_ij)).comp
                (transAff (Ugrid (i + 1) (j + 1)) (Ugrid i (j + 1)) (sph q) hq_i1j1 hq_ij1) := by rw [hh0]
          _ = (F i j).comp ((transAff (Ugrid i (j + 1)) (Ugrid i j) (sph q) hq_ij1 hq_ij).comp
                (transAff (Ugrid (i + 1) (j + 1)) (Ugrid i (j + 1)) (sph q) hq_i1j1 hq_ij1)) := Aff2.comp_assoc _ _ _
          _ = (F i j).comp (transAff (Ugrid (i + 1) (j + 1)) (Ugrid i j) (sph q) hq_i1j1 hq_ij) := by
                rw [htrans_comp _ _ _ _ hq_i1j1 hq_ij1 hq_ij]
          _ = (F i j).comp ((transAff (Ugrid (i + 1) j) (Ugrid i j) (sph q) hq_i1j hq_ij).comp
                (transAff (Ugrid (i + 1) (j + 1)) (Ugrid (i + 1) j) (sph q) hq_i1j1 hq_i1j)) := by
                rw [htrans_comp _ _ _ _ hq_i1j1 hq_i1j hq_ij]
          _ = ((F i j).comp (transAff (Ugrid (i + 1) j) (Ugrid i j) (sph q) hq_i1j hq_ij)).comp
                (transAff (Ugrid (i + 1) (j + 1)) (Ugrid (i + 1) j) (sph q) hq_i1j1 hq_i1j) := (Aff2.comp_assoc _ _ _).symm
          _ = _ := by rw [← hv0]
      rw [hAt_q]
      congr 1
      exact htrans_const_on (Ugrid (i + 1) (j + 1)) (Ugrid (i + 1) j)
        (B (i + 1) j ∩ B (i + 1) (j + 1)) (hB_inter_conn (i + 1) j (i + 1) (j + 1))
        (fun s hs => ⟨hUgrid_mem (i + 1) (j + 1) hi_lt hj s hs.2,
                      hUgrid_mem (i + 1) j hi_lt (Nat.le_of_lt hj) s hs.1⟩)
        q ⟨hq.1.2, hq.2.2⟩ p hp
  -- Seam agreement F i M = F i 0
  have hF_seam : ∀ i, i ≤ M → F i M = F i 0 := by
    intro i hi
    induction i with
    | zero => rw [hF_zero, hF_zero]
    | succ i ih =>
      have hi_lt : i < M := hi
      have hU1 : Ugrid i M = Ugrid i 0 := hUgrid_seam i (Nat.le_of_lt hi_lt)
      have hU2 : Ugrid (i + 1) M = Ugrid (i + 1) 0 := hUgrid_seam (i + 1) hi
      have hsph_eq : sph (((i : ℝ) + 1 / 2) / (M : ℝ), (M : ℝ) / (M : ℝ)) =
          sph (((i : ℝ) + 1 / 2) / (M : ℝ), ((0 : ℕ) : ℝ) / (M : ℝ)) := by
        rw [div_self hMpos.ne', Nat.cast_zero, zero_div]
        simpa using sph_periodic (((i : ℝ) + 1 / 2) / (M : ℝ)) 0
      rw [hF_succ i M hi_lt le_rfl, hF_succ i 0 hi_lt (Nat.zero_le M), ih (Nat.le_of_lt hi_lt)]
      congr 1
      have hTU : ∀ {U1 U1' U2 U2' : cover} (h1 : U1 = U1') (h2 : U2 = U2')
          {x1 x2 : S2} {hx1 : x1 ∈ U1.1} {hx2 : x1 ∈ U2.1} {hy1 : x2 ∈ U1'.1} {hy2 : x2 ∈ U2'.1},
          x1 = x2 → transAff U1 U2 x1 hx1 hx2 = transAff U1' U2' x2 hy1 hy2 := by
        intro _ _ _ _ h1 h2 _ _ _ _ _ _ hx; subst h1; subst h2; subst hx; rfl
      exact hTU hU2 hU1
        (hx1 := hUgrid_mem (i + 1) M hi_lt le_rfl _ (hmid_vert i M).2)
        (hx2 := hUgrid_mem i M (Nat.le_of_lt hi_lt) le_rfl _ (hmid_vert i M).1)
        (hy1 := hUgrid_mem (i + 1) 0 hi_lt (Nat.zero_le M) _ (hmid_vert i 0).2)
        (hy2 := hUgrid_mem i 0 (Nat.le_of_lt hi_lt) (Nat.zero_le M) _ (hmid_vert i 0).1)
        hsph_eq
  -- South pole constancy F M j = F M 0
  have hF_south : ∀ j, j ≤ M → F M j = F M 0 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj_lt : j < M := hj
      set mh := ((M : ℝ) / (M : ℝ), ((j : ℝ) + 1 / 2) / (M : ℝ))
      have hh := hF_horiz M le_rfl j hj_lt mh (hmid_horiz M j)
      have hM0 : M ≠ 0 := by omega
      have hUM1 : Ugrid M (j + 1) = US := by simp [Ugrid, hM0]
      have hUM0 : Ugrid M j = US := by simp [Ugrid, hM0]
      have htid : transAff (Ugrid M (j + 1)) (Ugrid M j) (sph mh)
          (hUgrid_mem M (j + 1) le_rfl hj_lt mh (hmid_horiz M j).2)
          (hUgrid_mem M j le_rfl (Nat.le_of_lt hj_lt) mh (hmid_horiz M j).1) = Aff2.id := by
        have hxS : sph mh ∈ US.1 := by
          simpa [Ugrid, hM0] using hUgrid_mem M j le_rfl (Nat.le_of_lt hj_lt) mh (hmid_horiz M j).1
        have hself := htrans_self US (sph mh) hxS
        have hTU : ∀ {U1 U2 : cover} (h1 : U1 = US) (h2 : U2 = US) (x : S2)
            (hx1 : x ∈ U1.1) (hx2 : x ∈ U2.1) (hxS' : x ∈ US.1),
            transAff U1 U2 x hx1 hx2 = transAff US US x hxS' hxS' := by
          intro _ _ h1 h2 _ _ _ _; subst h1; subst h2; rfl
        rw [hTU hUM1 hUM0 (sph mh)
          (hUgrid_mem M (j + 1) le_rfl hj_lt mh (hmid_horiz M j).2)
          (hUgrid_mem M j le_rfl (Nat.le_of_lt hj_lt) mh (hmid_horiz M j).1)
          hxS, hself]
      rw [hh, htid, Aff2.comp_id, ih (Nat.le_of_lt hj_lt)]
  -- General box-overlap agreement
  have hF_overlap : ∀ (i₁ j₁ i₂ j₂ : ℕ) (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ M) (hi₂ : i₂ ≤ M) (hj₂ : j₂ ≤ M)
      (p : ℝ × ℝ) (hp1 : p ∈ B i₁ j₁) (hp2 : p ∈ B i₂ j₂),
      F i₁ j₁ = (F i₂ j₂).comp (transAff (Ugrid i₁ j₁) (Ugrid i₂ j₂) (sph p)
        (hUgrid_mem i₁ j₁ hi₁ hj₁ p hp1) (hUgrid_mem i₂ j₂ hi₂ hj₂ p hp2)) := by
    intro i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ p hp1 hp2
    have hstep_h : ∀ i (hi : i ≤ M) (ja jb : ℕ) (hja : ja ≤ M) (hjb : jb ≤ M)
        (h1 : p ∈ B i ja) (h2 : p ∈ B i jb),
        F i ja = (F i jb).comp (transAff (Ugrid i ja) (Ugrid i jb) (sph p)
          (hUgrid_mem i ja hi hja p h1) (hUgrid_mem i jb hi hjb p h2)) := by
      intro i hi ja jb hja hjb h1 h2
      have hdiff : |(ja : ℝ) - (jb : ℝ)| < 4 / 3 := by
        have hlt1 : ((ja : ℝ) - 2 / 3) / (M : ℝ) < ((jb : ℝ) + 2 / 3) / (M : ℝ) := lt_trans h1.2.1 h2.2.2
        have hlt2 : ((jb : ℝ) - 2 / 3) / (M : ℝ) < ((ja : ℝ) + 2 / 3) / (M : ℝ) := lt_trans h2.2.1 h1.2.2
        have hlt1' : (ja : ℝ) - 2 / 3 < (jb : ℝ) + 2 / 3 := (div_lt_div_iff_of_pos_right hMpos).1 hlt1
        have hlt2' : (jb : ℝ) - 2 / 3 < (ja : ℝ) + 2 / 3 := (div_lt_div_iff_of_pos_right hMpos).1 hlt2
        rw [abs_lt]; constructor <;> linarith
      have hcases : ja = jb ∨ ja = jb + 1 ∨ jb = ja + 1 := by
        have hlo : -2 < (ja : ℤ) - (jb : ℤ) := by
          have : (-2 : ℝ) < (ja : ℝ) - (jb : ℝ) := by linarith [(abs_lt.1 hdiff).1]
          exact_mod_cast this
        have hhi : (ja : ℤ) - (jb : ℤ) < 2 := by
          have : (ja : ℝ) - (jb : ℝ) < 2 := by linarith [(abs_lt.1 hdiff).2]
          exact_mod_cast this
        omega
      rcases hcases with rfl | rfl | rfl
      · rw [htrans_self (Ugrid i ja) (sph p) (hUgrid_mem i ja hi hja p h1), Aff2.comp_id]
      · exact hF_horiz i hi jb hja p ⟨h2, h1⟩
      · have hh := hF_horiz i hi ja hjb p ⟨h1, h2⟩
        calc
          F i ja = (F i ja).comp Aff2.id := (Aff2.comp_id _).symm
          _ = (F i ja).comp ((transAff (Ugrid i (ja + 1)) (Ugrid i ja) (sph p)
                (hUgrid_mem i (ja + 1) hi hjb p h2) (hUgrid_mem i ja hi hja p h1)).comp
                (transAff (Ugrid i (ja + 1)) (Ugrid i ja) (sph p)
                (hUgrid_mem i (ja + 1) hi hjb p h2) (hUgrid_mem i ja hi hja p h1)).symm) := by
                rw [Aff2.comp_symm]
          _ = ((F i ja).comp (transAff (Ugrid i (ja + 1)) (Ugrid i ja) (sph p)
                (hUgrid_mem i (ja + 1) hi hjb p h2) (hUgrid_mem i ja hi hja p h1))).comp
                (transAff (Ugrid i ja) (Ugrid i (ja + 1)) (sph p)
                (hUgrid_mem i ja hi hja p h1) (hUgrid_mem i (ja + 1) hi hjb p h2)) := by
                rw [← Aff2.comp_assoc, htrans_symm (Ugrid i (ja + 1)) (Ugrid i ja) (sph p)
                  (hUgrid_mem i (ja + 1) hi hjb p h2) (hUgrid_mem i ja hi hja p h1)]
          _ = _ := by rw [← hh]
    have hstep_v : ∀ (ia ib j : ℕ) (hia : ia ≤ M) (hib : ib ≤ M) (hj : j ≤ M)
        (h1 : p ∈ B ia j) (h2 : p ∈ B ib j),
        F ia j = (F ib j).comp (transAff (Ugrid ia j) (Ugrid ib j) (sph p)
          (hUgrid_mem ia j hia hj p h1) (hUgrid_mem ib j hib hj p h2)) := by
      intro ia ib j hia hib hj h1 h2
      have hdiff : |(ia : ℝ) - (ib : ℝ)| < 4 / 3 := by
        have hlt1 : ((ia : ℝ) - 2 / 3) / (M : ℝ) < ((ib : ℝ) + 2 / 3) / (M : ℝ) := lt_trans h1.1.1 h2.1.2
        have hlt2 : ((ib : ℝ) - 2 / 3) / (M : ℝ) < ((ia : ℝ) + 2 / 3) / (M : ℝ) := lt_trans h2.1.1 h1.1.2
        have hlt1' : (ia : ℝ) - 2 / 3 < (ib : ℝ) + 2 / 3 := (div_lt_div_iff_of_pos_right hMpos).1 hlt1
        have hlt2' : (ib : ℝ) - 2 / 3 < (ia : ℝ) + 2 / 3 := (div_lt_div_iff_of_pos_right hMpos).1 hlt2
        rw [abs_lt]; constructor <;> linarith
      have hcases : ia = ib ∨ ia = ib + 1 ∨ ib = ia + 1 := by
        have hlo : -2 < (ia : ℤ) - (ib : ℤ) := by
          have : (-2 : ℝ) < (ia : ℝ) - (ib : ℝ) := by linarith [(abs_lt.1 hdiff).1]
          exact_mod_cast this
        have hhi : (ia : ℤ) - (ib : ℤ) < 2 := by
          have : (ia : ℝ) - (ib : ℝ) < 2 := by linarith [(abs_lt.1 hdiff).2]
          exact_mod_cast this
        omega
      rcases hcases with rfl | rfl | rfl
      · rw [htrans_self (Ugrid ia j) (sph p) (hUgrid_mem ia j hia hj p h1), Aff2.comp_id]
      · exact hF_vert ib j hia hj p ⟨h2, h1⟩
      · have hv := hF_vert ia j hib hj p ⟨h1, h2⟩
        calc
          F ia j = (F ia j).comp Aff2.id := (Aff2.comp_id _).symm
          _ = (F ia j).comp ((transAff (Ugrid (ia + 1) j) (Ugrid ia j) (sph p)
                (hUgrid_mem (ia + 1) j hib hj p h2) (hUgrid_mem ia j hia hj p h1)).comp
                (transAff (Ugrid (ia + 1) j) (Ugrid ia j) (sph p)
                (hUgrid_mem (ia + 1) j hib hj p h2) (hUgrid_mem ia j hia hj p h1)).symm) := by
                rw [Aff2.comp_symm]
          _ = ((F ia j).comp (transAff (Ugrid (ia + 1) j) (Ugrid ia j) (sph p)
                (hUgrid_mem (ia + 1) j hib hj p h2) (hUgrid_mem ia j hia hj p h1))).comp
                (transAff (Ugrid ia j) (Ugrid (ia + 1) j) (sph p)
                (hUgrid_mem ia j hia hj p h1) (hUgrid_mem (ia + 1) j hib hj p h2)) := by
                rw [← Aff2.comp_assoc, htrans_symm (Ugrid (ia + 1) j) (Ugrid ia j) (sph p)
                  (hUgrid_mem (ia + 1) j hib hj p h2) (hUgrid_mem ia j hia hj p h1)]
          _ = _ := by rw [← hv]
    have hbridge : p ∈ B i₁ j₂ := ⟨hp1.1, hp2.2⟩
    have h1 := hstep_h i₁ hi₁ j₁ j₂ hj₁ hj₂ hp1 hbridge
    have h2 := hstep_v i₁ i₂ j₂ hi₁ hi₂ hj₂ hbridge hp2
    rw [h1, h2, Aff2.comp_assoc,
      htrans_comp (Ugrid i₁ j₁) (Ugrid i₁ j₂) (Ugrid i₂ j₂) (sph p)
        (hUgrid_mem i₁ j₁ hi₁ hj₁ p hp1) (hUgrid_mem i₁ j₂ hi₁ hj₂ p hbridge)
        (hUgrid_mem i₂ j₂ hi₂ hj₂ p hp2)]
  -- Value agreement on overlapping boxes
  have hval_overlap : ∀ (i₁ j₁ i₂ j₂ : ℕ) (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ M) (hi₂ : i₂ ≤ M) (hj₂ : j₂ ≤ M)
      (p : ℝ × ℝ) (hp1 : p ∈ B i₁ j₁) (hp2 : p ∈ B i₂ j₂),
      (F i₁ j₁).apply ((chart (Ugrid i₁ j₁) ⟨sph p, hUgrid_mem i₁ j₁ hi₁ hj₁ p hp1⟩).toFun
        ⟨sph p, hUgrid_mem i₁ j₁ hi₁ hj₁ p hp1⟩) =
      (F i₂ j₂).apply ((chart (Ugrid i₂ j₂) ⟨sph p, hUgrid_mem i₂ j₂ hi₂ hj₂ p hp2⟩).toFun
        ⟨sph p, hUgrid_mem i₂ j₂ hi₂ hj₂ p hp2⟩) := by
    intro i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ p hp1 hp2
    rw [hF_overlap i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ p hp1 hp2, Aff2.apply_comp, ← htrans_eval]
  -- Every point p ∈ K lies in some box B i j (i ≤ M, j ≤ M)
  have hK_box : ∀ p ∈ K, ∃ i j : ℕ, i ≤ M ∧ j ≤ M ∧ p ∈ B i j := by
    intro p hp
    have h1d : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ i : ℕ, i ≤ M ∧
        ((i : ℝ) - 2 / 3) / (M : ℝ) < x ∧ x < ((i : ℝ) + 2 / 3) / (M : ℝ) := by
      intro x hx
      let i : ℕ := Nat.floor (x * (M : ℝ) + 1 / 2)
      have hnn : 0 ≤ x * (M : ℝ) + 1 / 2 := by nlinarith [hx.1, hMpos]
      have hlo : (i : ℝ) ≤ x * (M : ℝ) + 1 / 2 := Nat.floor_le hnn
      have hhi : x * (M : ℝ) + 1 / 2 < (i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hiM : i ≤ M := by
        have : (i : ℝ) < (M : ℝ) + 1 := by nlinarith [hx.2, hMpos]
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      refine ⟨i, hiM, ?_, ?_⟩
      · rw [div_lt_iff₀ hMpos]; linarith
      · rw [lt_div_iff₀ hMpos]; linarith
    obtain ⟨i, hi, hix1, hix2⟩ := h1d p.1 hp.1
    obtain ⟨j, hj, hjy1, hjy2⟩ := h1d p.2 hp.2
    exact ⟨i, j, hi, hj, ⟨hix1, hix2⟩, ⟨hjy1, hjy2⟩⟩
  -- Define D_grid on K and verify independence of box choice and sph-preimage
  let D_grid (p : ℝ × ℝ) (hp : p ∈ K) : ℂ :=
    let i := (hK_box p hp).choose
    let j := (hK_box p hp).choose_spec.choose
    let h := (hK_box p hp).choose_spec.choose_spec
    (F i j).apply ((chart (Ugrid i j) ⟨sph p, hUgrid_mem i j h.1 h.2.1 p h.2.2⟩).toFun
      ⟨sph p, hUgrid_mem i j h.1 h.2.1 p h.2.2⟩)
  have hD_grid_eq : ∀ (p : ℝ × ℝ) (hp : p ∈ K) (i j : ℕ) (hi : i ≤ M) (hj : j ≤ M) (hpB : p ∈ B i j),
      D_grid p hp = (F i j).apply ((chart (Ugrid i j) ⟨sph p, hUgrid_mem i j hi hj p hpB⟩).toFun
        ⟨sph p, hUgrid_mem i j hi hj p hpB⟩) := by
    intro p hp i j hi hj hpB
    exact hval_overlap (hK_box p hp).choose (hK_box p hp).choose_spec.choose i j
      (hK_box p hp).choose_spec.choose_spec.1 (hK_box p hp).choose_spec.choose_spec.2.1
      hi hj p (hK_box p hp).choose_spec.choose_spec.2.2 hpB
  have hD_grid_well : ∀ p₁ (hp₁ : p₁ ∈ K) p₂ (hp₂ : p₂ ∈ K),
      sph p₁ = sph p₂ → D_grid p₁ hp₁ = D_grid p₂ hp₂ := by
    intro p₁ hp₁ p₂ hp₂ hsph
    obtain ⟨hu, hcases⟩ := sph_eq_cases hp₁ hp₂ hsph
    have hchart_val : ∀ (U : cover) (x₁ x₂ : S2) (hx₁ : x₁ ∈ U.1) (hx₂ : x₂ ∈ U.1),
        x₁ = x₂ → (chart U ⟨x₁, hx₁⟩).toFun ⟨x₁, hx₁⟩ = (chart U ⟨x₂, hx₂⟩).toFun ⟨x₂, hx₂⟩ := by
      intro _ _ _ _ _ h; subst h; rfl
    rcases hcases with h0 | h1 | hv | ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
    · have hp1_0 : ∃ j, j ≤ M ∧ p₁ ∈ B 0 j := by
        obtain ⟨_, j, _, hj, hpB⟩ := hK_box p₁ hp₁
        exact ⟨j, hj, by rw [h0]; exact h0_mem_Ioo, hpB.2⟩
      have hp2_0 : ∃ j, j ≤ M ∧ p₂ ∈ B 0 j := by
        obtain ⟨_, j, _, hj, hpB⟩ := hK_box p₂ hp₂
        exact ⟨j, hj, by rw [← hu, h0]; exact h0_mem_Ioo, hpB.2⟩
      obtain ⟨j₁, hj₁, hB1⟩ := hp1_0
      obtain ⟨j₂, hj₂, hB2⟩ := hp2_0
      rw [hD_grid_eq p₁ hp₁ 0 j₁ (Nat.zero_le M) hj₁ hB1,
          hD_grid_eq p₂ hp₂ 0 j₂ (Nat.zero_le M) hj₂ hB2,
          hF_zero, hF_zero, Aff2.apply_id, Aff2.apply_id]
      have hU1 : Ugrid 0 j₁ = UN := by simp [Ugrid]
      have hU2 : Ugrid 0 j₂ = UN := by simp [Ugrid]
      have haux : ∀ (U1 U2 : cover) (h1 : U1 = UN) (h2 : U2 = UN) (x₁ x₂ : S2)
          (hx1 : x₁ ∈ U1.1) (hx2 : x₂ ∈ U2.1), x₁ = x₂ →
          (chart U1 ⟨x₁, hx1⟩).toFun ⟨x₁, hx1⟩ = (chart U2 ⟨x₂, hx2⟩).toFun ⟨x₂, hx2⟩ := by
        intro _ _ h1 h2 _ _ _ _ hx; subst h1; subst h2; subst hx; rfl
      exact haux _ _ hU1 hU2 (sph p₁) (sph p₂)
        (hUgrid_mem 0 j₁ (Nat.zero_le M) hj₁ p₁ hB1)
        (hUgrid_mem 0 j₂ (Nat.zero_le M) hj₂ p₂ hB2) hsph
    · have hp1_M : ∃ j, j ≤ M ∧ p₁ ∈ B M j := by
        obtain ⟨_, j, _, hj, hpB⟩ := hK_box p₁ hp₁
        exact ⟨j, hj, by rw [h1]; exact h1_mem_Ioo, hpB.2⟩
      have hp2_M : ∃ j, j ≤ M ∧ p₂ ∈ B M j := by
        obtain ⟨_, j, _, hj, hpB⟩ := hK_box p₂ hp₂
        exact ⟨j, hj, by rw [← hu, h1]; exact h1_mem_Ioo, hpB.2⟩
      obtain ⟨j₁, hj₁, hB1⟩ := hp1_M
      obtain ⟨j₂, hj₂, hB2⟩ := hp2_M
      rw [hD_grid_eq p₁ hp₁ M j₁ le_rfl hj₁ hB1,
          hD_grid_eq p₂ hp₂ M j₂ le_rfl hj₂ hB2,
          hF_south j₁ hj₁, hF_south j₂ hj₂]
      congr 1
      have hM0 : M ≠ 0 := by omega
      have hU1 : Ugrid M j₁ = US := by simp [Ugrid, hM0]
      have hU2 : Ugrid M j₂ = US := by simp [Ugrid, hM0]
      have haux : ∀ (U1 U2 : cover) (h1 : U1 = US) (h2 : U2 = US) (x₁ x₂ : S2)
          (hx1 : x₁ ∈ U1.1) (hx2 : x₂ ∈ U2.1), x₁ = x₂ →
          (chart U1 ⟨x₁, hx1⟩).toFun ⟨x₁, hx1⟩ = (chart U2 ⟨x₂, hx2⟩).toFun ⟨x₂, hx2⟩ := by
        intro _ _ h1 h2 _ _ _ _ hx; subst h1; subst h2; subst hx; rfl
      exact haux _ _ hU1 hU2 (sph p₁) (sph p₂)
        (hUgrid_mem M j₁ le_rfl hj₁ p₁ hB1)
        (hUgrid_mem M j₂ le_rfl hj₂ p₂ hB2) hsph
    · have hp12 : p₁ = p₂ := Prod.ext hu hv
      subst hp12; rfl
    · obtain ⟨i, _, hi, _, hp1B⟩ := hK_box p₁ hp₁
      have hB1 : p₁ ∈ B i 0 := ⟨hp1B.1, by rw [hv1]; exact h0_mem_Ioo⟩
      have hB2 : p₂ ∈ B i M := ⟨by rw [← hu]; exact hp1B.1, by rw [hv2]; exact h1_mem_Ioo⟩
      rw [hD_grid_eq p₁ hp₁ i 0 hi (Nat.zero_le M) hB1,
          hD_grid_eq p₂ hp₂ i M hi le_rfl hB2, hF_seam i hi]
      congr 1
      have haux : ∀ (U1 U2 : cover) (h1 : U1 = U2) (x₁ x₂ : S2)
          (hx1 : x₁ ∈ U1.1) (hx2 : x₂ ∈ U2.1), x₁ = x₂ →
          (chart U1 ⟨x₁, hx1⟩).toFun ⟨x₁, hx1⟩ = (chart U2 ⟨x₂, hx2⟩).toFun ⟨x₂, hx2⟩ := by
        intro _ _ h1 _ _ _ _ hx; subst h1; subst hx; rfl
      exact haux _ _ (hUgrid_seam i hi).symm (sph p₁) (sph p₂)
        (hUgrid_mem i 0 hi (Nat.zero_le M) p₁ hB1)
        (hUgrid_mem i M hi le_rfl p₂ hB2) hsph
    · obtain ⟨i, _, hi, _, hp1B⟩ := hK_box p₁ hp₁
      have hB1 : p₁ ∈ B i M := ⟨hp1B.1, by rw [hv1]; exact h1_mem_Ioo⟩
      have hB2 : p₂ ∈ B i 0 := ⟨by rw [← hu]; exact hp1B.1, by rw [hv2]; exact h0_mem_Ioo⟩
      rw [hD_grid_eq p₁ hp₁ i M hi le_rfl hB1,
          hD_grid_eq p₂ hp₂ i 0 hi (Nat.zero_le M) hB2, hF_seam i hi]
      congr 1
      have haux : ∀ (U1 U2 : cover) (h1 : U1 = U2) (x₁ x₂ : S2)
          (hx1 : x₁ ∈ U1.1) (hx2 : x₂ ∈ U2.1), x₁ = x₂ →
          (chart U1 ⟨x₁, hx1⟩).toFun ⟨x₁, hx1⟩ = (chart U2 ⟨x₂, hx2⟩).toFun ⟨x₂, hx2⟩ := by
        intro _ _ h1 _ _ _ _ hx; subst h1; subst hx; rfl
      exact haux _ _ (hUgrid_seam i hi) (sph p₁) (sph p₂)
        (hUgrid_mem i M hi le_rfl p₁ hB1)
        (hUgrid_mem i 0 hi (Nat.zero_le M) p₂ hB2) hsph
  -- Global developing map D : S2 → ℂ
  let D : S2 → ℂ := fun x => D_grid (sph_surj x).choose (sph_surj x).choose_spec.1
  have hD_sph : ∀ p (hp : p ∈ K), D (sph p) = D_grid p hp := by
    intro p hp
    exact hD_grid_well (sph_surj (sph p)).choose (sph_surj (sph p)).choose_spec.1
      p hp (sph_surj (sph p)).choose_spec.2
  -- Local chart representation of D at every point x ∈ S2 via compact quotient map sph : K → S2!
  have hD_local : ∀ x : S2, ∃ (U₀ : cover) (hU₀ : U₀.1.Nonempty) (F₀ : Aff2) (O : Set S2),
      IsOpen O ∧ x ∈ O ∧ O ⊆ U₀.1 ∧
      ∀ y (hyU : y ∈ U₀.1), y ∈ O → D y = F₀.apply ((chart U₀ hU₀).toFun ⟨y, hyU⟩) := by
    intro x
    obtain ⟨p₀, hp₀K, hp₀_eq⟩ := sph_surj x
    by_cases hp0 : p₀.1 = 0
    · -- x = northPole: every preimage in K has u = 0, covered by ⋃_{j ≤ M} B 0 j
      let G : Set (ℝ × ℝ) := ⋃ (j : Fin (M + 1)), B 0 j.1
      have hG_open : IsOpen G := isOpen_iUnion fun j => hB_open 0 j.1
      have hC_closed : IsClosed (sph '' (K \ G)) :=
        (hK_comp.diff hG_open).image continuous_sph |>.isClosed
      let O : Set S2 := (sph '' (K \ G))ᶜ
      have hxO : x ∈ O := by
        rintro ⟨q, ⟨hqK, hqNotG⟩, hqx⟩
        have ⟨hu, _⟩ := sph_eq_cases hp₀K hqK (hp₀_eq.trans hqx.symm)
        obtain ⟨_, j, _, hj, hqB⟩ := hK_box q hqK
        have hqB0 : q ∈ B 0 j := ⟨by rw [← hu, hp0]; exact h0_mem_Ioo, hqB.2⟩
        exact hqNotG (Set.mem_iUnion.2 ⟨⟨j, Nat.lt_succ_of_le hj⟩, hqB0⟩)
      have hO_sub : O ⊆ UN.1 := by
        intro y hyO
        obtain ⟨q, hqK, rfl⟩ := sph_surj y
        have hqG : q ∈ G := by by_contra hnot; exact hyO ⟨q, ⟨hqK, hnot⟩, rfl⟩
        obtain ⟨j, hqj⟩ := Set.mem_iUnion.1 hqG
        simpa [Ugrid] using hUgrid_mem 0 j.1 (Nat.zero_le M) (Nat.le_of_lt_succ j.2) q hqj
      refine ⟨UN, ⟨northPole, hUN⟩, Aff2.id, O, hC_closed.isOpen_compl, hxO, hO_sub, fun y hyU hyO => ?_⟩
      obtain ⟨q, hqK, rfl⟩ := sph_surj y
      have hqG : q ∈ G := by by_contra hnot; exact hyO ⟨q, ⟨hqK, hnot⟩, rfl⟩
      obtain ⟨j, hqj⟩ := Set.mem_iUnion.1 hqG
      rw [hD_sph q hqK, hD_grid_eq q hqK 0 j.1 (Nat.zero_le M) (Nat.le_of_lt_succ j.2) hqj,
          hF_zero, Aff2.apply_id]
    · by_cases hp1 : p₀.1 = 1
      · -- x = southPole
        let G : Set (ℝ × ℝ) := ⋃ (j : Fin (M + 1)), B M j.1
        have hG_open : IsOpen G := isOpen_iUnion fun j => hB_open M j.1
        have hC_closed : IsClosed (sph '' (K \ G)) :=
          (hK_comp.diff hG_open).image continuous_sph |>.isClosed
        let O : Set S2 := (sph '' (K \ G))ᶜ
        have hxO : x ∈ O := by
          rintro ⟨q, ⟨hqK, hqNotG⟩, hqx⟩
          have ⟨hu, _⟩ := sph_eq_cases hp₀K hqK (hp₀_eq.trans hqx.symm)
          obtain ⟨_, j, _, hj, hqB⟩ := hK_box q hqK
          have hqBM : q ∈ B M j := ⟨by rw [← hu, hp1]; exact h1_mem_Ioo, hqB.2⟩
          exact hqNotG (Set.mem_iUnion.2 ⟨⟨j, Nat.lt_succ_of_le hj⟩, hqBM⟩)
        have hM0 : M ≠ 0 := by omega
        have hO_sub : O ⊆ US.1 := by
          intro y hyO
          obtain ⟨q, hqK, rfl⟩ := sph_surj y
          have hqG : q ∈ G := by by_contra hnot; exact hyO ⟨q, ⟨hqK, hnot⟩, rfl⟩
          obtain ⟨j, hqj⟩ := Set.mem_iUnion.1 hqG
          simpa [Ugrid, hM0] using hUgrid_mem M j.1 le_rfl (Nat.le_of_lt_succ j.2) q hqj
        refine ⟨US, ⟨southPole, hUS⟩, F M 0, O, hC_closed.isOpen_compl, hxO, hO_sub, fun y hyU hyO => ?_⟩
        obtain ⟨q, hqK, rfl⟩ := sph_surj y
        have hqG : q ∈ G := by by_contra hnot; exact hyO ⟨q, ⟨hqK, hnot⟩, rfl⟩
        obtain ⟨j, hqj⟩ := Set.mem_iUnion.1 hqG
        rw [hD_sph q hqK, hD_grid_eq q hqK M j.1 le_rfl (Nat.le_of_lt_succ j.2) hqj,
            hF_south j.1 (Nat.le_of_lt_succ j.2)]
        congr 1
        have hUM : Ugrid M j.1 = US := by simp [Ugrid, hM0]
        have haux : ∀ (U1 : cover) (h1 : U1 = US) (z : S2) (hz1 : z ∈ U1.1) (hz2 : z ∈ US.1),
            (chart U1 ⟨z, hz1⟩).toFun ⟨z, hz1⟩ = (chart US ⟨southPole, hUS⟩).toFun ⟨z, hz2⟩ := by
          intro _ h1 _ _ _; subst h1; rfl
        exact haux _ hUM (sph q) (hUgrid_mem M j.1 le_rfl (Nat.le_of_lt_succ j.2) q hqj) hyU
      · -- 0 < p₀.1 < 1: either interior v ∈ (0, 1) (unique preimage) or seam v ∈ {0, 1} (two preimages)
        by_cases hseam : p₀.2 = 0 ∨ p₀.2 = 1
        · obtain ⟨i₀, _, hi₀, _, hp₀B⟩ := hK_box p₀ hp₀K
          let G : Set (ℝ × ℝ) := B i₀ 0 ∪ B i₀ M
          have hG_open : IsOpen G := (hB_open i₀ 0).union (hB_open i₀ M)
          have hC_closed : IsClosed (sph '' (K \ G)) :=
            (hK_comp.diff hG_open).image continuous_sph |>.isClosed
          let O : Set S2 := (sph '' (K \ G))ᶜ
          have hxO : x ∈ O := by
            rintro ⟨q, ⟨hqK, hqNotG⟩, hqx⟩
            have ⟨hu, hcases⟩ := sph_eq_cases hp₀K hqK (hp₀_eq.trans hqx.symm)
            have hq_seam : q.2 = 0 ∨ q.2 = 1 := by
              rcases hcases with h | h | h | ⟨_, h⟩ | ⟨_, h⟩
              · exact absurd h hp0
              · exact absurd h hp1
              · rw [← h]; exact hseam
              · exact Or.inr h
              · exact Or.inl h
            rcases hq_seam with hq0 | hq1
            · exact hqNotG (Or.inl ⟨by rw [← hu]; exact hp₀B.1, by rw [hq0]; exact h0_mem_Ioo⟩)
            · exact hqNotG (Or.inr ⟨by rw [← hu]; exact hp₀B.1, by rw [hq1]; exact h1_mem_Ioo⟩)
          have hO_sub : O ⊆ (Ugrid i₀ 0).1 := by
            intro y hyO
            obtain ⟨q, hqK, rfl⟩ := sph_surj y
            have hqG : q ∈ G := by by_contra hnot; exact hyO ⟨q, ⟨hqK, hnot⟩, rfl⟩
            rcases hqG with hq0 | hqM
            · exact hUgrid_mem i₀ 0 hi₀ (Nat.zero_le M) q hq0
            · rw [← hUgrid_seam i₀ hi₀]; exact hUgrid_mem i₀ M hi₀ le_rfl q hqM
          refine ⟨Ugrid i₀ 0, ⟨x, hO_sub hxO⟩, F i₀ 0, O, hC_closed.isOpen_compl, hxO, hO_sub, fun y hyU hyO => ?_⟩
          obtain ⟨q, hqK, rfl⟩ := sph_surj y
          have hqG : q ∈ G := by by_contra hnot; exact hyO ⟨q, ⟨hqK, hnot⟩, rfl⟩
          rcases hqG with hq0 | hqM
          · rw [hD_sph q hqK, hD_grid_eq q hqK i₀ 0 hi₀ (Nat.zero_le M) hq0]
          · rw [hD_sph q hqK, hD_grid_eq q hqK i₀ M hi₀ le_rfl hqM, hF_seam i₀ hi₀]
            congr 1
            have haux : ∀ (U1 : cover) (h1 : U1 = Ugrid i₀ 0) (z : S2) (hz1 : z ∈ U1.1) (hz2 : z ∈ (Ugrid i₀ 0).1),
                (chart U1 ⟨z, hz1⟩).toFun ⟨z, hz1⟩ = (chart (Ugrid i₀ 0) ⟨x, hO_sub hxO⟩).toFun ⟨z, hz2⟩ := by
              intro _ h1 _ _ _; subst h1; rfl
            exact haux _ (hUgrid_seam i₀ hi₀) (sph q) (hUgrid_mem i₀ M hi₀ le_rfl q hqM) hyU
        · -- Unique preimage p₀ ∈ K
          obtain ⟨i₀, j₀, hi₀, hj₀, hp₀B⟩ := hK_box p₀ hp₀K
          let G : Set (ℝ × ℝ) := B i₀ j₀
          have hG_open : IsOpen G := hB_open i₀ j₀
          have hC_closed : IsClosed (sph '' (K \ G)) :=
            (hK_comp.diff hG_open).image continuous_sph |>.isClosed
          let O : Set S2 := (sph '' (K \ G))ᶜ
          have hxO : x ∈ O := by
            rintro ⟨q, ⟨hqK, hqNotG⟩, hqx⟩
            have ⟨hu, hcases⟩ := sph_eq_cases hp₀K hqK (hp₀_eq.trans hqx.symm)
            have hv : p₀.2 = q.2 := by
              rcases hcases with h | h | h | ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hp0
              · exact absurd h hp1
              · exact h
              · exact absurd (Or.inl h) hseam
              · exact absurd (Or.inr h) hseam
            have hqp : q = p₀ := Prod.ext hu.symm hv.symm
            rw [hqp] at hqNotG
            exact hqNotG hp₀B
          have hO_sub : O ⊆ (Ugrid i₀ j₀).1 := by
            intro y hyO
            obtain ⟨q, hqK, rfl⟩ := sph_surj y
            have hqG : q ∈ G := by by_contra hnot; exact hyO ⟨q, ⟨hqK, hnot⟩, rfl⟩
            exact hUgrid_mem i₀ j₀ hi₀ hj₀ q hqG
          refine ⟨Ugrid i₀ j₀, ⟨x, hO_sub hxO⟩, F i₀ j₀, O, hC_closed.isOpen_compl, hxO, hO_sub, fun y hyU hyO => ?_⟩
          obtain ⟨q, hqK, rfl⟩ := sph_surj y
          have hqG : q ∈ G := by by_contra hnot; exact hyO ⟨q, ⟨hqK, hnot⟩, rfl⟩
          rw [hD_sph q hqK, hD_grid_eq q hqK i₀ j₀ hi₀ hj₀ hqG]
  -- D is continuous on S2
  have hD_cont : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨U₀, hU₀, F₀, O, hO_open, hxO, hO_sub, hO_eq⟩ := hD_local x
    have hlocal_cont : ContinuousOn D O := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : O.domRestrict D = fun y : ↥O => F₀.apply ((chart U₀ hU₀).toFun ⟨y.1, hO_sub y.2⟩) := by
        funext y; exact hO_eq y.1 (hO_sub y.2) y.2
      rw [heq]
      exact F₀.continuous_apply.comp ((chart U₀ hU₀).continuous_toFun.comp
        (Continuous.subtype_mk continuous_subtype_val _))
    exact hlocal_cont.continuousAt (hO_open.mem_nhds hxO)
  -- D is an open map S2 → ℂ
  have hD_open : IsOpenMap D := by
    intro V hV
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨x, hxV, rfl⟩
    obtain ⟨U₀, hU₀, F₀, O, hO_open, hxO, hO_sub, hO_eq⟩ := hD_local x
    let W_U : Set (↥U₀.1) := {p | p.1 ∈ O ∩ V}
    have hW_U_open : IsOpen W_U := (hO_open.inter hV).preimage continuous_subtype_val
    have hopen_img : IsOpen (F₀.apply '' ((chart U₀ hU₀).toFun '' W_U)) :=
      F₀.isOpenMap_apply _ ((chart U₀ hU₀).isOpenMap W_U hW_U_open)
    have hDx_mem : D x ∈ F₀.apply '' ((chart U₀ hU₀).toFun '' W_U) := by
      refine ⟨(chart U₀ hU₀).toFun ⟨x, hO_sub hxO⟩, ⟨⟨x, hO_sub hxO⟩, ⟨hxO, hxV⟩, rfl⟩, ?_⟩
      exact (hO_eq x (hO_sub hxO) hxO).symm
    refine Filter.mem_of_superset (hopen_img.mem_nhds hDx_mem) ?_
    rintro z ⟨_, ⟨p, ⟨hpO, hpV⟩, rfl⟩, rfl⟩
    exact ⟨p.1, hpV, hO_eq p.1 p.2 hpO⟩
  -- Final contradiction: D(S2) is nonempty, open, and compact (hence closed) in connected noncompact ℂ!
  have hS2_comp : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E3) 1)
  have hrange_comp : IsCompact (Set.range D) := isCompact_range hD_cont
  have hrange_clopen : IsClopen (Set.range D) := ⟨hrange_comp.isClosed, hD_open.isOpen_range⟩
  have hrange_ne : (Set.range D).Nonempty := ⟨D northPole, northPole, rfl⟩
  have hrange_univ : Set.range D = Set.univ :=
    IsClopen.eq_univ hrange_clopen hrange_ne
  have huniv_comp : IsCompact (Set.univ : Set ℂ) := hrange_univ ▸ hrange_comp
  obtain ⟨R, hR⟩ := huniv_comp.isBounded.subset_closedBall (0 : ℂ)
  have hbig := hR (Set.mem_univ (((max R 0 + 1 : ℝ) : ℂ)))
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [le_max_right R 0])] at hbig
  linarith [le_max_left R 0]

end Part5_DevelopingMapAndContradiction

end

end OMA.Proof_mo_472744

theorem OMA.solution : type_of% @OMA.S_mo_472744.main := OMA.Proof_mo_472744.main_proof
