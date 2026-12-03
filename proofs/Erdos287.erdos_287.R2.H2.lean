import OMAReductions.R_Erdos287_erdos_287_R2

/-!
# Proof of Erdos287.erdos_287.R2.H2

Suppose `max_gap k s ≤ 2` for an Egyptian fraction `1 < s 0 < s 1 < ... < s (k - 1)` summing to `1`.
Comparing four dyadic index blocks `[0, a)`, `[a, 3a)`, `[3a, 7a)`, `[7a, 15a)` against `s i ≤ a + 2i`
gives `k < 15 a` since `1/3 + 2/7 + 4/15 + 8/31 > 1`. Meanwhile `50 ≤ a` forces `2 a + 1 ≤ b`.
Applying the prime hypothesis at `N = (b - 1) / 2 ≥ a` gives primes `p ∈ [N, 2N]` and `q = (p + 1) / 2`
with `25 < q ≤ p` and `b < 5 q ≤ 5 p`. No term of `s` can be divisible by `p` or `q` (else clearing
denominators by `12 r D` forces `r ∣ ∑ 12 / (s_i / r) ≤ 25`), contradicting `s m ≤ p < s (m + 1) ≤ s m + 2`.
-/

-- Step Erdos287.erdos_287.R2.H2: hypothesis H2 of reduction Erdos287.erdos_287.R2
-- Credit: @nnkostov
-- H2 := (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →     ∃ p : ℕ, Nat.Prime p ∧ N ≤ p ∧ p ≤ 2 * N ∧ Nat.Prime ((p + 1) / 2)) →   ∃ k₀ : ℕ, ∀ (k : ℕ) (hk₀ : k₀ ≤ k) (hk : 2 ≤ k) (s : Fin k → ℕ),     StrictMono s → 1 < s ⟨0, by omega⟩ →     ∑ i : Fin k, 1 / (s i : ℝ) = 1 →     3 ≤ max_gap k s

namespace Erdos287R2H2Proof

private lemma step_le_two {k : ℕ} {s : Fin k → ℕ}
    (hgap : Erdos287.max_gap k s ≤ 2) (i : ℕ) (hi : i + 1 < k) :
    s ⟨i + 1, hi⟩ - s ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ 2 := by
  have hk1 : i < k - 1 := by omega
  have hsup : s ⟨i + 1, hi⟩ - s ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ Erdos287.max_gap k s := by
    unfold Erdos287.max_gap
    exact Finset.le_sup (f := fun j : Fin (k - 1) =>
      s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) (Finset.mem_univ ⟨i, hk1⟩)
  exact le_trans hsup hgap

private lemma s_le_add_two_mul_nat {k : ℕ} (hk0 : 0 < k) {s : Fin k → ℕ}
    (hgap : Erdos287.max_gap k s ≤ 2) :
    ∀ j (hj : j < k), s ⟨j, hj⟩ ≤ s ⟨0, hk0⟩ + 2 * j := by
  intro j
  induction j with
  | zero =>
    intro hj
    simp
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.lt_of_succ_lt hj)
    have hstep := step_le_two hgap j hj
    omega

private lemma s_le_add_two_mul {k : ℕ} (hk0 : 0 < k) {s : Fin k → ℕ}
    (hgap : Erdos287.max_gap k s ≤ 2) (i : Fin k) :
    s i ≤ s ⟨0, hk0⟩ + 2 * i.val := by
  have h := s_le_add_two_mul_nat hk0 hgap i.val i.isLt
  simpa using h

private lemma sum_block_ge {k : ℕ} {s : Fin k → ℕ} (lo hi B : ℕ)
    (_hlohi : lo ≤ hi) (hhik : hi ≤ k) (_hB : 0 < B)
    (hpos : ∀ i : Fin k, 0 < s i)
    (hbnd : ∀ i : Fin k, lo ≤ i.val → i.val < hi → s i ≤ B) :
    ((hi - lo : ℕ) : ℝ) / (B : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => lo ≤ i.val ∧ i.val < hi),
        (1 : ℝ) / (s i : ℝ) := by
  let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => lo ≤ i.val ∧ i.val < hi)
  have hcard : S.card = hi - lo := by
    rw [← Nat.card_Ico lo hi]
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi_mem
      have hi_prop := (Finset.mem_filter.mp hi_mem).2
      exact Finset.mem_Ico.mpr hi_prop
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      refine ⟨⟨j, Nat.lt_of_lt_of_le hj2 hhik⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩
  have hterm : ∀ i ∈ S, (1 : ℝ) / (B : ℝ) ≤ (1 : ℝ) / (s i : ℝ) := by
    intro i hi_mem
    have hi_prop := (Finset.mem_filter.mp hi_mem).2
    have hsi_pos : (0 : ℝ) < (s i : ℝ) := by exact_mod_cast hpos i
    have hle : (s i : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbnd i hi_prop.1 hi_prop.2
    exact one_div_le_one_div_of_le hsi_pos hle
  have hsum : ∑ _i ∈ S, (1 : ℝ) / (B : ℝ) ≤ ∑ i ∈ S, (1 : ℝ) / (s i : ℝ) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul, hcard, ← div_eq_mul_one_div] at hsum
  exact hsum

private lemma k_lt_fifteen_mul_a {k : ℕ} (hk : 2 ≤ k) {s : Fin k → ℕ}
    (hs : StrictMono s) (ha1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hgap : Erdos287.max_gap k s ≤ 2) :
    k < 15 * s ⟨0, by omega⟩ := by
  by_contra hle
  push Not at hle
  set a : ℕ := s ⟨0, by omega⟩
  have ha_pos : 0 < a := by omega
  have hpos : ∀ i : Fin k, 0 < s i := fun i =>
    lt_of_lt_of_le ha_pos (hs.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val)))
  have hbnd : ∀ i : Fin k, s i ≤ a + 2 * i.val := fun i =>
    s_le_add_two_mul (by omega) hgap i
  let S1 : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => 0 ≤ i.val ∧ i.val < a)
  let S2 : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => a ≤ i.val ∧ i.val < 3 * a)
  let S3 : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => 3 * a ≤ i.val ∧ i.val < 7 * a)
  let S4 : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => 7 * a ≤ i.val ∧ i.val < 15 * a)
  have h1 : ((a - 0 : ℕ) : ℝ) / ((3 * a : ℕ) : ℝ) ≤ ∑ i ∈ S1, (1 : ℝ) / (s i : ℝ) := by
    apply sum_block_ge 0 a (3 * a) (by omega) (by omega) (by omega) hpos
    intro i _ hi2
    exact le_trans (hbnd i) (by omega)
  have h2 : ((3 * a - a : ℕ) : ℝ) / ((7 * a : ℕ) : ℝ) ≤ ∑ i ∈ S2, (1 : ℝ) / (s i : ℝ) := by
    apply sum_block_ge a (3 * a) (7 * a) (by omega) (by omega) (by omega) hpos
    intro i _ hi2
    exact le_trans (hbnd i) (by omega)
  have h3 : ((7 * a - 3 * a : ℕ) : ℝ) / ((15 * a : ℕ) : ℝ) ≤ ∑ i ∈ S3, (1 : ℝ) / (s i : ℝ) := by
    apply sum_block_ge (3 * a) (7 * a) (15 * a) (by omega) (by omega) (by omega) hpos
    intro i _ hi2
    exact le_trans (hbnd i) (by omega)
  have h4 : ((15 * a - 7 * a : ℕ) : ℝ) / ((31 * a : ℕ) : ℝ) ≤ ∑ i ∈ S4, (1 : ℝ) / (s i : ℝ) := by
    apply sum_block_ge (7 * a) (15 * a) (31 * a) (by omega) (by omega) (by omega) hpos
    intro i _ hi2
    exact le_trans (hbnd i) (by omega)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S1, S2, Finset.mem_filter] at hi1 hi2
    omega
  have hd34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_left]
    intro i hi3 hi4
    simp only [S3, S4, Finset.mem_filter] at hi3 hi4
    omega
  have hd12_34 : Disjoint (S1 ∪ S2) (S3 ∪ S4) := by
    rw [Finset.disjoint_left]
    intro i hi12 hi34
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter] at hi12 hi34
    omega
  have hunion_sum :
      (∑ i ∈ S1, (1 : ℝ) / (s i : ℝ)) + (∑ i ∈ S2, (1 : ℝ) / (s i : ℝ)) +
      ((∑ i ∈ S3, (1 : ℝ) / (s i : ℝ)) + (∑ i ∈ S4, (1 : ℝ) / (s i : ℝ))) =
        ∑ i ∈ (S1 ∪ S2) ∪ (S3 ∪ S4), (1 : ℝ) / (s i : ℝ) := by
    rw [← Finset.sum_union hd12, ← Finset.sum_union hd34, ← Finset.sum_union hd12_34]
  have hle_univ : ∑ i ∈ (S1 ∪ S2) ∪ (S3 ∪ S4), (1 : ℝ) / (s i : ℝ) ≤
      ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    positivity
  have hle_total : ∑ i ∈ (S1 ∪ S2) ∪ (S3 ∪ S4), (1 : ℝ) / (s i : ℝ) ≤ 1 := by
    rwa [hsum] at hle_univ
  have ha_r : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
  have h1' : (1 : ℝ) / 3 ≤ ∑ i ∈ S1, (1 : ℝ) / (s i : ℝ) := by
    refine le_trans ?_ h1
    rw [show a - 0 = a by omega]
    push_cast
    field_simp [ha_r]
    norm_num
  have h2' : (2 : ℝ) / 7 ≤ ∑ i ∈ S2, (1 : ℝ) / (s i : ℝ) := by
    refine le_trans ?_ h2
    rw [show 3 * a - a = 2 * a by omega]
    push_cast
    field_simp [ha_r]
    norm_num
  have h3' : (4 : ℝ) / 15 ≤ ∑ i ∈ S3, (1 : ℝ) / (s i : ℝ) := by
    refine le_trans ?_ h3
    rw [show 7 * a - 3 * a = 4 * a by omega]
    push_cast
    field_simp [ha_r]
    norm_num
  have h4' : (8 : ℝ) / 31 ≤ ∑ i ∈ S4, (1 : ℝ) / (s i : ℝ) := by
    refine le_trans ?_ h4
    rw [show 15 * a - 7 * a = 8 * a by omega]
    push_cast
    field_simp [ha_r]
    norm_num
  linarith

private lemma two_mul_a_add_one_le_b {k : ℕ} (hk : 2 ≤ k) {s : Fin k → ℕ}
    (hs : StrictMono s) (ha50 : 50 ≤ s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1) :
    2 * s ⟨0, by omega⟩ + 1 ≤ s ⟨k - 1, by omega⟩ := by
  by_contra hlt
  push Not at hlt
  set a : ℕ := s ⟨0, by omega⟩
  set b : ℕ := s ⟨k - 1, by omega⟩
  have hb2a : b ≤ 2 * a := by omega
  have himg_sub : Finset.univ.image s ⊆ Finset.Icc a (2 * a) := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_Icc.mpr ⟨hs.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val)), ?_⟩
    have hi_le : i ≤ ⟨k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    exact le_trans (hs.monotone hi_le) hb2a
  have hsum_img : ∑ m ∈ Finset.univ.image s, (1 : ℝ) / (m : ℝ) = 1 := by
    rw [Finset.sum_image (fun x _ y _ hxy => hs.injective hxy)]
    exact hsum
  have hle_icc' : ∑ m ∈ Finset.univ.image s, (1 : ℝ) / (m : ℝ) ≤
      ∑ m ∈ Finset.Icc a (2 * a), (1 : ℝ) / (m : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg himg_sub
    intro m _ _
    positivity
  have hle_icc : 1 ≤ ∑ m ∈ Finset.Icc a (2 * a), (1 : ℝ) / (m : ℝ) := by
    rwa [hsum_img] at hle_icc'
  let mid : ℕ := a + a / 2
  have hsplit : Finset.Icc a (2 * a) = Finset.Icc a mid ∪ Finset.Ioc mid (2 * a) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, mid]
    omega
  have hdisj : Disjoint (Finset.Icc a mid) (Finset.Ioc mid (2 * a)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hm1 hm2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hle_icc
  have ha_pos_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hpart1 : ∑ m ∈ Finset.Icc a mid, (1 : ℝ) / (m : ℝ) ≤ ((a / 2 + 1 : ℕ) : ℝ) / (a : ℝ) := by
    have hterm : ∀ m ∈ Finset.Icc a mid, (1 : ℝ) / (m : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by
      intro m hm
      have hma : a ≤ m := (Finset.mem_Icc.mp hm).1
      exact one_div_le_one_div_of_le ha_pos_r (by exact_mod_cast hma)
    have hs1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at hs1
    have hcard : mid + 1 - a = a / 2 + 1 := by simp only [mid]; omega
    rwa [hcard, ← div_eq_mul_one_div] at hs1
  have hpart2 :
      ∑ m ∈ Finset.Ioc mid (2 * a), (1 : ℝ) / (m : ℝ) ≤
        ((a / 2 + 1 : ℕ) : ℝ) * (2 / (3 * (a : ℝ))) := by
    have hterm : ∀ m ∈ Finset.Ioc mid (2 * a), (1 : ℝ) / (m : ℝ) ≤ 2 / (3 * (a : ℝ)) := by
      intro m hm
      have hmm : mid < m := (Finset.mem_Ioc.mp hm).1
      have h3a : 3 * a ≤ 2 * m := by simp only [mid] at hmm; omega
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by simp only [mid] at hmm; omega : 0 < m)
      have h3a_pos_r : (0 : ℝ) < 3 * (a : ℝ) := by linarith
      rw [div_le_div_iff₀ hm_pos_r h3a_pos_r]
      have h3a_r : (3 : ℝ) * (a : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h3a
      linarith
    have hs2 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc] at hs2
    have hcard : 2 * a - mid ≤ a / 2 + 1 := by simp only [mid]; omega
    have hcard_r : ((2 * a - mid : ℕ) : ℝ) ≤ ((a / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    have hnonneg : (0 : ℝ) ≤ 2 / (3 * (a : ℝ)) := by positivity
    exact le_trans hs2 (mul_le_mul_of_nonneg_right hcard_r hnonneg)
  have h_half_nat : 2 * (a / 2) ≤ a := by omega
  have h_half_r : ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) / 2 := by
    have h : (2 : ℝ) * ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h_half_nat
    linarith
  have hp1_num : (a : ℝ) * (∑ m ∈ Finset.Icc a mid, (1 : ℝ) / (m : ℝ)) ≤ (a : ℝ) / 2 + 1 := by
    have ha_ne : (a : ℝ) ≠ 0 := ha_pos_r.ne'
    have h1 : (a : ℝ) * (((a / 2 + 1 : ℕ) : ℝ) / (a : ℝ)) = ((a / 2 : ℕ) : ℝ) + 1 := by
      push_cast
      field_simp [ha_ne]
    nlinarith [mul_le_mul_of_nonneg_left hpart1 ha_pos_r.le]
  have hp2_num : 3 * (a : ℝ) * (∑ m ∈ Finset.Ioc mid (2 * a), (1 : ℝ) / (m : ℝ)) ≤ (a : ℝ) + 2 := by
    have ha_ne : (a : ℝ) ≠ 0 := ha_pos_r.ne'
    have h2 : 3 * (a : ℝ) * (((a / 2 + 1 : ℕ) : ℝ) * (2 / (3 * (a : ℝ)))) =
        2 * ((a / 2 : ℕ) : ℝ) + 2 := by
      push_cast
      field_simp [ha_ne]
    nlinarith [mul_le_mul_of_nonneg_left hpart2 (by linarith : 0 ≤ 3 * (a : ℝ))]
  have ha50_r : (50 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha50
  nlinarith

private lemma no_prime_dvd_of_five_mul_gt {k r : ℕ} {s : Fin k → ℕ}
    (hr : Nat.Prime r) (hr25 : 25 < r) (hs : StrictMono s)
    (hpos : ∀ i : Fin k, 0 < s i) (hsbnd : ∀ i : Fin k, s i < 5 * r)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1) :
    ∀ i : Fin k, ¬ r ∣ s i := by
  intro i₀ hr_dvd
  let A : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => r ∣ s i)
  let B : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => ¬ r ∣ s i)
  let D : ℕ := ∏ i ∈ B, s i
  have hr_ndvd_D : ¬ r ∣ D := by
    intro hdvd
    obtain ⟨i, hiB, hri⟩ := (hr.prime.dvd_finsetProd_iff s).mp hdvd
    exact (Finset.mem_filter.mp hiB).2 hri
  have hsum_split' :
      (∑ i ∈ A, (1 : ℝ) / (s i : ℝ)) + (∑ i ∈ B, (1 : ℝ) / (s i : ℝ)) =
        ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => r ∣ s i)
      (fun i : Fin k => (1 : ℝ) / (s i : ℝ))
  have hsum_split :
      (∑ i ∈ A, (1 : ℝ) / (s i : ℝ)) + (∑ i ∈ B, (1 : ℝ) / (s i : ℝ)) = 1 := by
    rwa [hsum] at hsum_split'
  have hmul :
      ((12 * r * D : ℕ) : ℝ) * (∑ i ∈ A, (1 : ℝ) / (s i : ℝ)) +
        ((12 * r * D : ℕ) : ℝ) * (∑ i ∈ B, (1 : ℝ) / (s i : ℝ)) =
        ((12 * r * D : ℕ) : ℝ) := by
    calc
      ((12 * r * D : ℕ) : ℝ) * (∑ i ∈ A, (1 : ℝ) / (s i : ℝ)) +
          ((12 * r * D : ℕ) : ℝ) * (∑ i ∈ B, (1 : ℝ) / (s i : ℝ))
        = ((12 * r * D : ℕ) : ℝ) *
            ((∑ i ∈ A, (1 : ℝ) / (s i : ℝ)) + (∑ i ∈ B, (1 : ℝ) / (s i : ℝ))) := by ring
      _ = ((12 * r * D : ℕ) : ℝ) * 1 := by rw [hsum_split]
      _ = ((12 * r * D : ℕ) : ℝ) := by ring
  have hA_term : ∀ i ∈ A,
      ((12 * r * D : ℕ) : ℝ) * ((1 : ℝ) / (s i : ℝ)) =
        ((D * (12 / (s i / r)) : ℕ) : ℝ) := by
    intro i hiA
    have hr_dvd_i : r ∣ s i := (Finset.mem_filter.mp hiA).2
    have hsi_eq : r * (s i / r) = s i := Nat.mul_div_cancel' hr_dvd_i
    have hq_pos : 0 < s i / r := by
      have hpi := hpos i
      nlinarith
    have hq_le4 : s i / r ≤ 4 := by
      have hbnd := hsbnd i
      nlinarith
    have hq_dvd12 : s i / r ∣ 12 := by
      interval_cases hq : s i / r <;> decide
    have h12_eq : (s i / r) * (12 / (s i / r)) = 12 := Nat.mul_div_cancel' hq_dvd12
    have hsi_ne : (s i : ℝ) ≠ 0 := by exact_mod_cast (hpos i).ne'
    rw [mul_one_div, div_eq_iff hsi_ne]
    norm_cast
    calc
      12 * r * D = ((s i / r) * (12 / (s i / r))) * r * D := by rw [h12_eq]
      _ = D * (12 / (s i / r)) * (r * (s i / r)) := by ring
      _ = D * (12 / (s i / r)) * s i := by rw [hsi_eq]
  have hB_term : ∀ i ∈ B,
      ((12 * r * D : ℕ) : ℝ) * ((1 : ℝ) / (s i : ℝ)) =
        ((r * (12 * (D / s i)) : ℕ) : ℝ) := by
    intro i hiB
    have hsi_dvd_D : s i ∣ D := Finset.dvd_prod_of_mem s hiB
    have hD_eq : s i * (D / s i) = D := Nat.mul_div_cancel' hsi_dvd_D
    have hsi_ne : (s i : ℝ) ≠ 0 := by exact_mod_cast (hpos i).ne'
    rw [mul_one_div, div_eq_iff hsi_ne]
    norm_cast
    calc
      12 * r * D = 12 * r * (s i * (D / s i)) := by rw [hD_eq]
      _ = r * (12 * (D / s i)) * s i := by ring
  have hsumA : ((12 * r * D : ℕ) : ℝ) * (∑ i ∈ A, (1 : ℝ) / (s i : ℝ)) =
      ((D * ∑ i ∈ A, (12 / (s i / r)) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hA_term]
    push_cast
    rw [← Finset.mul_sum]
  have hsumB : ((12 * r * D : ℕ) : ℝ) * (∑ i ∈ B, (1 : ℝ) / (s i : ℝ)) =
      ((r * ∑ i ∈ B, (12 * (D / s i)) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hB_term]
    push_cast
    rw [← Finset.mul_sum]
  rw [hsumA, hsumB] at hmul
  have hnat :
      D * (∑ i ∈ A, 12 / (s i / r)) + r * (∑ i ∈ B, 12 * (D / s i)) = r * (12 * D) := by
    have hnat0 : D * (∑ i ∈ A, 12 / (s i / r)) + r * (∑ i ∈ B, 12 * (D / s i)) = 12 * r * D := by
      exact_mod_cast hmul
    linarith
  set SA : ℕ := ∑ i ∈ A, 12 / (s i / r)
  set SB : ℕ := ∑ i ∈ B, 12 * (D / s i)
  have hr_dvd_DSA : r ∣ D * SA :=
    (Nat.dvd_add_left (dvd_mul_right r SB)).mp ⟨12 * D, hnat⟩
  have hr_dvd_SA : r ∣ SA := (hr.dvd_mul.mp hr_dvd_DSA).resolve_left hr_ndvd_D
  have hi0A : i₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_dvd⟩
  have hSA_pos : 0 < SA := by
    have hsi_eq := Nat.mul_div_cancel' hr_dvd
    have hi0_le4 : s i₀ / r ≤ 4 := by
      have hbnd := hsbnd i₀
      nlinarith
    have hi0_pos : 0 < s i₀ / r := by
      have hpi := hpos i₀
      nlinarith
    have hterm_pos : 0 < 12 / (s i₀ / r) := Nat.div_pos (by omega) hi0_pos
    have hle := Finset.single_le_sum (f := fun i => 12 / (s i / r))
      (fun _ _ => Nat.zero_le _) hi0A
    exact lt_of_lt_of_le hterm_pos hle
  have hinj : Set.InjOn (fun i : Fin k => s i / r) (A : Set (Fin k)) := by
    intro i hi j hj hij
    dsimp only at hij
    have hsi : r * (s i / r) = s i := Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
    have hsj : r * (s j / r) = s j := Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
    apply hs.injective
    rw [← hsi, ← hsj, hij]
  have himg_sub : A.image (fun i : Fin k => s i / r) ⊆ ({1, 2, 3, 4} : Finset ℕ) := by
    intro q hq
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hq
    have hsi : r * (s i / r) = s i := Nat.mul_div_cancel' (Finset.mem_filter.mp hiA).2
    have hpi := hpos i
    have hbnd := hsbnd i
    have h1 : 1 ≤ s i / r := by nlinarith
    have h4 : s i / r ≤ 4 := by nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hSA_le : SA ≤ 25 := by
    calc
      SA = ∑ q ∈ A.image (fun i : Fin k => s i / r), 12 / q := by
            symm
            exact Finset.sum_image (fun i hi j hj hij => hinj hi hj hij)
      _ ≤ ∑ q ∈ ({1, 2, 3, 4} : Finset ℕ), 12 / q :=
            Finset.sum_le_sum_of_subset himg_sub
      _ = 25 := by decide
  have hr_le : r ≤ SA := Nat.le_of_dvd hSA_pos hr_dvd_SA
  omega

end Erdos287R2H2Proof

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R2.H2 := by
  intro ⟨N₀, hN₀⟩
  refine ⟨15 * max N₀ 50 + 100, ?_⟩
  intro k hk₀ hk s hs ha1 hsum
  by_contra hgap_lt
  have hgap : Erdos287.max_gap k s ≤ 2 := by omega
  set a : ℕ := s ⟨0, by omega⟩
  set b : ℕ := s ⟨k - 1, by omega⟩
  have hk_lt := Erdos287R2H2Proof.k_lt_fifteen_mul_a hk hs ha1 hsum hgap
  have ha_ge : max N₀ 50 + 7 ≤ a := by omega
  have ha50 : 50 ≤ a := by omega
  have ha_ge_N0 : N₀ ≤ a := by omega
  have h2a1_le_b := Erdos287R2H2Proof.two_mul_a_add_one_le_b hk hs ha50 hsum
  set N : ℕ := (b - 1) / 2
  have hNa : a ≤ N := by omega
  have hN0_le_N : N₀ ≤ N := le_trans ha_ge_N0 hNa
  obtain ⟨p, hp, hNp, hp2N, hq⟩ := hN₀ N hN0_le_N
  set q : ℕ := (p + 1) / 2
  have ha_le_p : a ≤ p := le_trans hNa hNp
  have hp_lt_b : p + 1 ≤ b := by omega
  have hp25 : 25 < p := by omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h2q : 2 * q = p + 1 := by omega
  have hq25 : 25 < q := by omega
  have hb_lt_5p : b < 5 * p := by omega
  have hb_lt_5q : b < 5 * q := by omega
  have hpos : ∀ i : Fin k, 0 < s i := fun i =>
    lt_of_lt_of_le (by omega : 0 < a) (hs.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val)))
  have hs_le_b : ∀ i : Fin k, s i ≤ b := fun i =>
    hs.monotone (Fin.mk_le_mk.mpr (by omega))
  have hsbnd_p : ∀ i : Fin k, s i < 5 * p := fun i => lt_of_le_of_lt (hs_le_b i) hb_lt_5p
  have hsbnd_q : ∀ i : Fin k, s i < 5 * q := fun i => lt_of_le_of_lt (hs_le_b i) hb_lt_5q
  have hp_ndvd := Erdos287R2H2Proof.no_prime_dvd_of_five_mul_gt hp hp25 hs hpos hsbnd_p hsum
  have hq_ndvd := Erdos287R2H2Proof.no_prime_dvd_of_five_mul_gt hq hq25 hs hpos hsbnd_q hsum
  let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => s i ≤ p)
  have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_le_p⟩⟩
  let m : Fin k := S.max' hS_ne
  have hm_lt_k : m.val < k := m.isLt
  have hm_le_p : s m ≤ p := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hm_lt_p : s m < p := by
    rcases Nat.lt_or_eq_of_le hm_le_p with hlt | heq
    · exact hlt
    · exfalso
      exact hp_ndvd m ⟨1, by omega⟩
  have hm1_lt_k : m.val + 1 < k := by
    by_contra hm_ge
    have hm_val : m.val = k - 1 := by omega
    have hm_eq : m = ⟨k - 1, by omega⟩ := Fin.ext hm_val
    have hsm_eq : s m = b := congrArg s hm_eq
    omega
  let m' : Fin k := ⟨m.val + 1, hm1_lt_k⟩
  have hm'_gt_p : p < s m' := by
    by_contra hle
    push Not at hle
    have hm'_mem : m' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have hm'_le_m : m' ≤ m := S.le_max' m' hm'_mem
    have : m.val + 1 ≤ m.val := Fin.mk_le_mk.mp hm'_le_m
    omega
  have hstep := Erdos287R2H2Proof.step_le_two hgap m.val hm1_lt_k
  have hm_eq : s m' - s m ≤ 2 := by simpa [m'] using hstep
  have hm'_eq : s m' = p + 1 := by omega
  exact hq_ndvd m' ⟨2, by omega⟩
