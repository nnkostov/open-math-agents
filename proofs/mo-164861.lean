import OMAStatements.S_mo_164861

-- Problem: What is the space of pairwise distances associated with n-tuples of points on a circle?
-- Upstream: statements/mo-164861.lean (declaration OMA.S_mo_164861.main)
-- Credit: @nnkostov

namespace Mo164861Proof

open scoped BigOperators
open OMA.S_mo_164861

/-! ### Common helpers for arc distances and multiset invariance -/

private lemma arc_comm (x y : ℝ) : arc x y = arc y x := by
  simp only [arc, abs_sub_comm]

private abbrev pairFinset (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)

private lemma card_pairFinset (n : ℕ) : (pairFinset n).card = n.choose 2 := by
  induction n with
  | zero => simp [pairFinset]
  | succ n ih =>
    have hcard : (pairFinset (n + 1)).card = (pairFinset n).card + n := by
      have hsplit : pairFinset (n + 1) =
          (pairFinset n).image (fun p => (p.1.castSucc, p.2.castSucc)) ∪
          (Finset.univ : Finset (Fin n)).image (fun i => (i.castSucc, Fin.last n)) := by
        ext ⟨a, b⟩
        simp only [pairFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro hab
          by_cases hb : b = Fin.last n
          · right
            subst hb
            exact ⟨⟨a.val, hab⟩, rfl, rfl⟩
          · left
            have hb' : b.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt)
              (fun h => hb (Fin.ext h))
            have ha' : a.val < n := lt_trans hab hb'
            exact ⟨(⟨a.val, ha'⟩, ⟨b.val, hb'⟩), hab, rfl, rfl⟩
        · rintro (⟨⟨i, j⟩, hij, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
          · exact hij
          · exact i.isLt
      have hdisj : Disjoint
          ((pairFinset n).image (fun p => (p.1.castSucc, p.2.castSucc)))
          ((Finset.univ : Finset (Fin n)).image (fun i => (i.castSucc, Fin.last n))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨⟨i, j⟩, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨k, _, h⟩
        have h2 : j.castSucc = Fin.last n := (Prod.mk.inj h).2.symm
        exact absurd (congrArg Fin.val h2) (ne_of_lt j.isLt)
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      rw [Finset.card_image_of_injective, Finset.card_image_of_injective]
      · simp
      · intro i j h; exact Fin.castSucc_injective n (Prod.mk.inj h).1
      · intro p q h
        exact Prod.ext (Fin.castSucc_injective n (Prod.mk.inj h).1)
          (Fin.castSucc_injective n (Prod.mk.inj h).2)
    rw [hcard, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma distances_comp_equiv {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    distances (x ∘ σ) = distances x := by
  let f : Fin n × Fin n → Fin n × Fin n :=
    fun p => if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hf_mem : ∀ p ∈ pairFinset n, f p ∈ pairFinset n := by
    intro p hp
    simp only [pairFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : σ p.1 ≠ σ p.2 := fun h => ne_of_lt hp (σ.injective h)
    dsimp only [f]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) hne.symm
  have hf_inj : Set.InjOn f (pairFinset n) := by
    intro p hp q hq hpq
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    dsimp only [f] at hpq
    split_ifs at hpq with h1 h2 h2
    · exact Prod.ext (σ.injective (Prod.mk.inj hpq).1) (σ.injective (Prod.mk.inj hpq).2)
    · have h1' : p.1 = q.2 := σ.injective (Prod.mk.inj hpq).1
      have h2' : p.2 = q.1 := σ.injective (Prod.mk.inj hpq).2
      exact absurd (lt_trans hp' (h2' ▸ h1' ▸ hq')) (lt_irrefl _)
    · have h1' : p.2 = q.1 := σ.injective (Prod.mk.inj hpq).1
      have h2' : p.1 = q.2 := σ.injective (Prod.mk.inj hpq).2
      exact absurd (lt_trans hp' (h1' ▸ h2' ▸ hq')) (lt_irrefl _)
    · exact Prod.ext (σ.injective (Prod.mk.inj hpq).2) (σ.injective (Prod.mk.inj hpq).1)
  have himg : (pairFinset n).image f = pairFinset n := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      exact hf_mem p hp
    · rw [Finset.card_image_of_injOn hf_inj]
  unfold distances
  change ((pairFinset n).val.map (fun ij => arc (x (σ ij.1)) (x (σ ij.2)))) =
    ((pairFinset n).val.map (fun ij => arc (x ij.1) (x ij.2)))
  conv_rhs => rw [← himg]
  rw [Finset.image_val_of_injOn hf_inj, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro p _
  dsimp only [Function.comp, f]
  split_ifs
  · rfl
  · exact arc_comm _ _

private lemma multiset_map_perm_univ {m : ℕ} (g : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    (Finset.univ : Finset (Fin m)).val.map (g ∘ σ) =
      (Finset.univ : Finset (Fin m)).val.map g := by
  have hinj : Set.InjOn σ (Finset.univ : Finset (Fin m)) := fun a _ b _ h => σ.injective h
  have hperm : (Finset.univ : Finset (Fin m)).image σ = Finset.univ := by
    ext k; simp
  rw [← Multiset.map_map]
  congr 1
  rw [← Finset.image_val_of_injOn hinj, hperm]

private lemma monotone_eq_of_multiset_eq {m : ℕ} {f g : Fin m → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (heq : (Finset.univ : Finset (Fin m)).val.map f =
      (Finset.univ : Finset (Fin m)).val.map g) : f = g := by
  have hof : ∀ h : Fin m → ℝ,
      ((List.ofFn h : List ℝ) : Multiset ℝ) = (Finset.univ : Finset (Fin m)).val.map h := by
    intro h
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    congr 1
  have hperm : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe, hof f, hof g, heq]
  have hsf : (List.ofFn f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hf (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hsg : (List.ofFn g).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hg (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hlist : List.ofFn f = List.ofFn g :=
    hperm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hab hba) hsf hsg
  funext i
  have hget := congrArg (fun l : List ℝ => l[i.val]?) hlist
  simpa using hget

/-! ### Part 1: Finite union of rational polytopes -/

private lemma ratPolytope_eq_convexHull {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (A : J → Fin n → ℚ) (b : J → ℚ)
    (K : Set (Fin n → ℝ))
    (hK : K = {x : Fin n → ℝ | ∀ j : J, (∑ k : Fin n, (A j k : ℝ) * x k) ≤ (b j : ℝ)})
    (hK_bdd : K ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) :
    ∃ V : Finset (Fin n → ℚ),
      K = convexHull ℝ ((fun v : Fin n → ℚ => fun i => (v i : ℝ)) '' (V : Set _)) := by
  classical
  have hK_closed : IsClosed K := by
    rw [hK]
    have : {x : Fin n → ℝ | ∀ j : J, (∑ k : Fin n, (A j k : ℝ) * x k) ≤ (b j : ℝ)} =
        ⋂ j : J, {x : Fin n → ℝ | (∑ k : Fin n, (A j k : ℝ) * x k) ≤ (b j : ℝ)} := by
      ext x; simp
    rw [this]
    refine isClosed_iInter fun j => isClosed_le ?_ continuous_const
    exact continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_apply k)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_bdd
  have hK_convex : Convex ℝ K := by
    rw [hK]
    intro x hx y hy u v hu hv huv j
    change ∑ k : Fin n, (A j k : ℝ) * (u * x k + v * y k) ≤ (b j : ℝ)
    have hsum : ∑ k : Fin n, (A j k : ℝ) * (u * x k + v * y k) =
        u * (∑ k : Fin n, (A j k : ℝ) * x k) + v * (∑ k : Fin n, (A j k : ℝ) * y k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum]
    calc u * (∑ k, (A j k : ℝ) * x k) + v * (∑ k, (A j k : ℝ) * y k)
        ≤ u * (b j : ℝ) + v * (b j : ℝ) := by
          gcongr
          · exact hx j
          · exact hy j
      _ = (u + v) * (b j : ℝ) := by ring
      _ = (b j : ℝ) := by rw [huv, one_mul]
  let T (S : Finset J) : (Fin n → ℚ) →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun v j => ∑ k : Fin n, A j.1 k * v k
      map_add' := fun v w => by
        ext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_; ring }
  let hasRatSol (S : Finset J) : Prop := LinearMap.ker (T S) = ⊥
  let ratPt (S : Finset J) : Fin n → ℚ :=
    if h : hasRatSol S then
      let L : (S → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
        Classical.choose (LinearMap.exists_leftInverse_of_injective (T S) h)
      L (fun j => b j.1)
    else 0
  let castR : (Fin n → ℚ) → (Fin n → ℝ) := fun v i => (v i : ℝ)
  let V : Finset (Fin n → ℚ) :=
    (Finset.univ.image ratPt).filter (fun q => castR q ∈ K)
  refine ⟨V, ?_⟩
  have hsub1 : castR '' (V : Set _) ⊆ K := by
    rintro _ ⟨q, hq, rfl⟩
    exact (Finset.mem_filter.mp hq).2
  have hsub2 : K.extremePoints ℝ ⊆ castR '' (V : Set _) := by
    intro x hx
    have hxK : x ∈ K := hx.1
    let S : Finset J := Finset.univ.filter (fun j => ∑ k : Fin n, (A j k : ℝ) * x k = (b j : ℝ))
    have hker : hasRatSol S := by
      by_contra hne
      have hex : ∃ v : Fin n → ℚ, v ∈ LinearMap.ker (T S) ∧ v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        dsimp only [hasRatSol]
        rw [Submodule.eq_bot_iff]
        intro v hv
        exact hall v hv
      rcases hex with ⟨v, hv_ker, hv_ne⟩
      let vR : Fin n → ℝ := castR v
      have hvR_ne : vR ≠ 0 := by
        intro h0
        apply hv_ne
        funext i
        have hi : (v i : ℝ) = 0 := by simpa [vR, castR] using congrFun h0 i
        exact Rat.cast_eq_zero.mp hi
      have hvR_zero : ∀ j ∈ S, ∑ k : Fin n, (A j k : ℝ) * vR k = 0 := by
        intro j hj
        have hq : ∑ k : Fin n, A j k * v k = 0 := congrFun hv_ker ⟨j, hj⟩
        have := congrArg (fun q : ℚ => (q : ℝ)) hq
        simpa [vR, castR] using this
      have hpos : ∀ j : J, j ∉ S →
          0 < (b j : ℝ) - ∑ k : Fin n, (A j k : ℝ) * x k := by
        intro j hj
        have hle : ∑ k : Fin n, (A j k : ℝ) * x k ≤ (b j : ℝ) := by
          rw [hK] at hxK; exact hxK j
        have hne' : ∑ k : Fin n, (A j k : ℝ) * x k ≠ (b j : ℝ) := by
          intro heq
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        linarith [lt_of_le_of_ne hle hne']
      let gap (j : J) : ℝ :=
        if hj : j ∈ S then 1
        else ((b j : ℝ) - ∑ k : Fin n, (A j k : ℝ) * x k) /
             (|∑ k : Fin n, (A j k : ℝ) * vR k| + 1)
      have hgap_pos : ∀ j : J, 0 < gap j := by
        intro j
        dsimp only [gap]
        split_ifs with hj
        · norm_num
        · apply div_pos (hpos j hj)
          linarith [abs_nonneg (∑ k : Fin n, (A j k : ℝ) * vR k)]
      let ε : ℝ := (insert (1 : ℝ) (Finset.univ.image gap)).min'
        (Finset.insert_nonempty _ _)
      have hε_pos : 0 < ε := by
        rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · norm_num
        · rcases Finset.mem_image.mp hy' with ⟨j, _, rfl⟩
          exact hgap_pos j
      have hε_le : ∀ j : J, ε ≤ gap j := fun j =>
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      have hmem_pm : ∀ s : ℝ, |s| ≤ ε → x + s • vR ∈ K := by
        intro s hs
        rw [hK]
        intro j
        have hexp : ∑ k : Fin n, (A j k : ℝ) * (x k + s * vR k) =
            (∑ k : Fin n, (A j k : ℝ) * x k) + s * (∑ k : Fin n, (A j k : ℝ) * vR k) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_; ring
        change ∑ k : Fin n, (A j k : ℝ) * (x k + s * vR k) ≤ (b j : ℝ)
        rw [hexp]
        by_cases hj : j ∈ S
        · rw [hvR_zero j hj, mul_zero, add_zero]
          rw [hK] at hxK; exact hxK j
        · have hle := hε_le j
          dsimp only [gap] at hle
          rw [dif_neg hj] at hle
          have hden : 0 < |∑ k : Fin n, (A j k : ℝ) * vR k| + 1 := by
            linarith [abs_nonneg (∑ k : Fin n, (A j k : ℝ) * vR k)]
          have h1 : ε * (|∑ k : Fin n, (A j k : ℝ) * vR k| + 1) ≤
              (b j : ℝ) - ∑ k : Fin n, (A j k : ℝ) * x k :=
            (le_div_iff₀ hden).mp hle
          have h2 : s * (∑ k : Fin n, (A j k : ℝ) * vR k) ≤
              |s| * |∑ k : Fin n, (A j k : ℝ) * vR k| := by
            rw [← abs_mul]; exact le_abs_self _
          have h3 : |s| * |∑ k : Fin n, (A j k : ℝ) * vR k| ≤
              ε * (|∑ k : Fin n, (A j k : ℝ) * vR k| + 1) := by
            nlinarith [abs_nonneg (∑ k : Fin n, (A j k : ℝ) * vR k), abs_nonneg s]
          linarith
      have hplus : x + ε • vR ∈ K := hmem_pm ε (by rw [abs_of_pos hε_pos])
      have hminus : x + (-ε) • vR ∈ K := hmem_pm (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
      have hseg : x ∈ openSegment ℝ (x + ε • vR) (x + (-ε) • vR) := by
        refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
        ext k
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      have hsame : x + ε • vR = x := hx.2 hplus hminus hseg
      have hzero : ε • vR = 0 := by
        simpa using congrArg (fun z => z - x) hsame
      rcases smul_eq_zero.mp hzero with hε0 | hv0
      · linarith
      · exact hvR_ne hv0
    let L : (S → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
      Classical.choose (LinearMap.exists_leftInverse_of_injective (T S) hker)
    have hL : L.comp (T S) = LinearMap.id :=
      Classical.choose_spec (LinearMap.exists_leftInverse_of_injective (T S) hker)
    have hrat_eq : castR (ratPt S) = x := by
      have hdef : ratPt S = L (fun j => b j.1) := dif_pos hker
      rw [hdef]
      funext i
      have hbasis : ∀ w : S → ℚ, L w i = ∑ j : S, L (Pi.single j 1) i * w j := by
        intro w
        have hw : w = ∑ j : S, w j • Pi.single j (1 : ℚ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hid : ∀ k : Fin n,
          ∑ j : S, L (Pi.single j 1) i * A j.1 k = if i = k then (1 : ℚ) else 0 := by
        intro k
        have h1 : L (T S (Pi.single k (1 : ℚ))) i = (Pi.single k (1 : ℚ) : Fin n → ℚ) i := by
          have := LinearMap.congr_fun hL (Pi.single k (1 : ℚ))
          exact congrFun this i
        rw [hbasis] at h1
        have hT : ∀ j : S, T S (Pi.single k (1 : ℚ)) j = A j.1 k := by
          intro j
          change ∑ m : Fin n, A j.1 m * (Pi.single k (1 : ℚ) : Fin n → ℚ) m = A j.1 k
          simp [Pi.single_apply]
        simp_rw [hT] at h1
        rw [h1, Pi.single_apply]
      have hidR : ∀ k : Fin n,
          ∑ j : S, (L (Pi.single j 1) i : ℝ) * (A j.1 k : ℝ) = if i = k then (1 : ℝ) else 0 := by
        intro k
        have := congrArg (fun q : ℚ => (q : ℝ)) (hid k)
        simpa [apply_ite] using this
      change (L (fun j => b j.1) i : ℝ) = x i
      rw [hbasis]
      push_cast
      have hactive : ∀ j : S, (b j.1 : ℝ) = ∑ k : Fin n, (A j.1 k : ℝ) * x k := by
        intro j
        exact (Finset.mem_filter.mp j.2).2.symm
      calc ∑ j : S, (L (Pi.single j 1) i : ℝ) * (b j.1 : ℝ)
          = ∑ j : S, (L (Pi.single j 1) i : ℝ) * (∑ k : Fin n, (A j.1 k : ℝ) * x k) := by
              refine Finset.sum_congr rfl fun j _ => by rw [hactive j]
        _ = ∑ j : S, ∑ k : Fin n, ((L (Pi.single j 1) i : ℝ) * (A j.1 k : ℝ)) * x k := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin n, (∑ j : S, (L (Pi.single j 1) i : ℝ) * (A j.1 k : ℝ)) * x k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
        _ = ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * x k := by
              refine Finset.sum_congr rfl fun k _ => by rw [hidR k]
        _ = x i := by simp
    refine ⟨ratPt S, ?_, hrat_eq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ S), hrat_eq.symm ▸ hxK⟩
  have hcomp : IsCompact (convexHull ℝ (castR '' (V : Set _))) :=
    (V.finite_toSet.image castR).isCompact_convexHull ℝ
  apply Set.Subset.antisymm
  · rw [← closure_convexHull_extremePoints hK_compact hK_convex]
    calc closure (convexHull ℝ (K.extremePoints ℝ))
        ⊆ closure (convexHull ℝ (castR '' (V : Set _))) :=
          closure_mono (convexHull_mono hsub2)
      _ = convexHull ℝ (castR '' (V : Set _)) := hcomp.isClosed.closure_eq
  · exact convexHull_min hsub1 hK_convex

private def branchValQ (c : Fin 4) (a b : ℚ) : ℚ :=
  match c with
  | 0 => b - a
  | 1 => 1 - (b - a)
  | 2 => a - b
  | 3 => 1 - (a - b)

private def branchVal (c : Fin 4) (a b : ℝ) : ℝ :=
  match c with
  | 0 => b - a
  | 1 => 1 - (b - a)
  | 2 => a - b
  | 3 => 1 - (a - b)

private lemma branchVal_cast (c : Fin 4) (a b : ℚ) :
    (branchValQ c a b : ℝ) = branchVal c (a : ℝ) (b : ℝ) := by
  fin_cases c <;> simp [branchValQ, branchVal]

private def branchCond (c : Fin 4) (a b : ℝ) : Prop :=
  match c with
  | 0 => 0 ≤ b - a ∧ b - a ≤ 1 / 2
  | 1 => 1 / 2 ≤ b - a ∧ b - a ≤ 1
  | 2 => 0 ≤ a - b ∧ a - b ≤ 1 / 2
  | 3 => 1 / 2 ≤ a - b ∧ a - b ≤ 1

private lemma arc_eq_of_branchCond {c : Fin 4} {a b : ℝ} (h : branchCond c a b) :
    arc a b = branchVal c a b := by
  fin_cases c <;> simp only [branchCond, branchVal, arc] at h ⊢
  · rw [abs_sub_comm, abs_of_nonneg h.1, min_eq_left (by linarith)]
  · rw [abs_sub_comm, abs_of_nonneg (by linarith), min_eq_right (by linarith)]
  · rw [abs_of_nonneg h.1, min_eq_left (by linarith)]
  · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]

private lemma exists_branchCond {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : ∃ c : Fin 4, branchCond c a b := by
  by_cases hle : a ≤ b
  · by_cases hhalf : b - a ≤ 1 / 2
    · exact ⟨0, by simp [branchCond]; constructor <;> linarith⟩
    · exact ⟨1, by simp [branchCond]; constructor <;> linarith [ha.1, hb.2]⟩
  · by_cases hhalf : a - b ≤ 1 / 2
    · exact ⟨2, by simp [branchCond]; constructor <;> linarith⟩
    · exact ⟨3, by simp [branchCond]; constructor <;> linarith [ha.2, hb.1]⟩

private lemma sum_sub_indicator_rat {n : ℕ} (a b : Fin n) (x : Fin n → ℝ) :
    ∑ k : Fin n, (((if k = a then (1 : ℚ) else 0) - (if k = b then (1 : ℚ) else 0) : ℚ) : ℝ) * x k =
      x a - x b := by
  have h1 : ∀ k : Fin n,
      (((if k = a then (1 : ℚ) else 0) - (if k = b then (1 : ℚ) else 0) : ℚ) : ℝ) * x k =
        (if k = a then x k else 0) - (if k = b then x k else 0) := by
    intro k
    split_ifs <;> simp
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma part1 : ∀ n : ℕ, ∃ cells : Finset (Finset (Fin (n.choose 2) → ℚ)),
    spectra n = ⋃ s ∈ cells, convexHull ℝ
      ((fun v : Fin (n.choose 2) → ℚ => fun i => (v i : ℝ)) '' (s : Set _)) := by
  classical
  intro n
  let P := pairFinset n
  let m := n.choose 2
  let Idx := (P → Fin 4) × (Fin m ≃ P)
  have hcell : ∀ idx : Idx, ∃ V : Finset (Fin m → ℚ),
      let c := idx.1
      let π := idx.2
      let L : (Fin n → ℝ) → (Fin m → ℝ) := fun x k => branchVal (c (π k)) (x (π k).1.1) (x (π k).1.2)
      let K : Set (Fin n → ℝ) := {x | (∀ i, x i ∈ Set.Icc 0 1) ∧
        (∀ p : P, branchCond (c p) (x p.1.1) (x p.1.2)) ∧
        Monotone (L x)}
      L '' K = convexHull ℝ ((fun v : Fin m → ℚ => fun i => (v i : ℝ)) '' (V : Set _)) := by
    intro ⟨c, π⟩
    let linCoef (ch : Fin 4) (i j k : Fin n) : ℚ :=
      match ch with
      | 0 => (if k = j then 1 else 0) - (if k = i then 1 else 0)
      | 1 => (if k = i then 1 else 0) - (if k = j then 1 else 0)
      | 2 => (if k = i then 1 else 0) - (if k = j then 1 else 0)
      | 3 => (if k = j then 1 else 0) - (if k = i then 1 else 0)
    let constTerm (ch : Fin 4) : ℚ :=
      match ch with
      | 0 => 0
      | 1 => 1
      | 2 => 0
      | 3 => 1
    have hbranch_lin : ∀ ch (i j : Fin n) (x : Fin n → ℝ),
        branchVal ch (x i) (x j) =
          (∑ k : Fin n, (linCoef ch i j k : ℝ) * x k) + (constTerm ch : ℝ) := by
      intro ch i j x
      fin_cases ch <;> dsimp only [branchVal, linCoef, constTerm] <;>
        rw [sum_sub_indicator_rat] <;> push_cast <;> ring
    let L_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun x r => ∑ k : Fin n, (linCoef (c (π r)) (π r).1.1 (π r).1.2 k : ℝ) * x k
        map_add' := fun x y => by
          ext r; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun a x => by
          ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring }
    let L_aff : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ) :=
      { toFun := fun x r => branchVal (c (π r)) (x (π r).1.1) (x (π r).1.2)
        linear := L_lin
        map_vadd' := fun x y => by
          ext r
          change branchVal (c (π r)) ((y + x) (π r).1.1) ((y + x) (π r).1.2) =
            (∑ k : Fin n, (linCoef (c (π r)) (π r).1.1 (π r).1.2 k : ℝ) * y k) +
              branchVal (c (π r)) (x (π r).1.1) (x (π r).1.2)
          rw [hbranch_lin (c (π r)) _ _ (y + x), hbranch_lin (c (π r)) _ _ x]
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring }
    let LQ : (Fin n → ℚ) → (Fin m → ℚ) :=
      fun x r => branchValQ (c (π r)) (x (π r).1.1) (x (π r).1.2)
    let J := (Fin n × Bool) ⊕ (P × Bool) ⊕ (Fin m × Fin m)
    let A : J → Fin n → ℚ := fun j k =>
      match j with
      | Sum.inl (i, false) => if k = i then -1 else 0
      | Sum.inl (i, true) => if k = i then 1 else 0
      | Sum.inr (Sum.inl (p, false)) =>
          match c p with
          | 0 => (if k = p.1.1 then 1 else 0) - (if k = p.1.2 then 1 else 0)
          | 1 => (if k = p.1.1 then 1 else 0) - (if k = p.1.2 then 1 else 0)
          | 2 => (if k = p.1.2 then 1 else 0) - (if k = p.1.1 then 1 else 0)
          | 3 => (if k = p.1.2 then 1 else 0) - (if k = p.1.1 then 1 else 0)
      | Sum.inr (Sum.inl (p, true)) =>
          match c p with
          | 0 => (if k = p.1.2 then 1 else 0) - (if k = p.1.1 then 1 else 0)
          | 1 => (if k = p.1.2 then 1 else 0) - (if k = p.1.1 then 1 else 0)
          | 2 => (if k = p.1.1 then 1 else 0) - (if k = p.1.2 then 1 else 0)
          | 3 => (if k = p.1.1 then 1 else 0) - (if k = p.1.2 then 1 else 0)
      | Sum.inr (Sum.inr (r₁, r₂)) =>
          if r₁ ≤ r₂ then
            linCoef (c (π r₁)) (π r₁).1.1 (π r₁).1.2 k -
            linCoef (c (π r₂)) (π r₂).1.1 (π r₂).1.2 k
          else 0
    let b : J → ℚ := fun j =>
      match j with
      | Sum.inl (_, false) => 0
      | Sum.inl (_, true) => 1
      | Sum.inr (Sum.inl (p, false)) =>
          match c p with
          | 0 => 0
          | 1 => -(1 / 2 : ℚ)
          | 2 => 0
          | 3 => -(1 / 2 : ℚ)
      | Sum.inr (Sum.inl (p, true)) =>
          match c p with
          | 0 => (1 / 2 : ℚ)
          | 1 => 1
          | 2 => (1 / 2 : ℚ)
          | 3 => 1
      | Sum.inr (Sum.inr (r₁, r₂)) =>
          if r₁ ≤ r₂ then
            constTerm (c (π r₂)) - constTerm (c (π r₁))
          else 0
    let K : Set (Fin n → ℝ) := {x | (∀ i, x i ∈ Set.Icc 0 1) ∧
      (∀ p : P, branchCond (c p) (x p.1.1) (x p.1.2)) ∧
      Monotone (fun r => branchVal (c (π r)) (x (π r).1.1) (x (π r).1.2))}
    have hK_eq : K = {x : Fin n → ℝ | ∀ j : J, (∑ k : Fin n, (A j k : ℝ) * x k) ≤ (b j : ℝ)} := by
      ext x
      simp only [K, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hbox, hbr, hmono⟩ j
        rcases j with ⟨i, flg⟩ | ⟨p, flg⟩ | ⟨r₁, r₂⟩
        · cases flg
          · simp only [A, b, apply_ite, Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul,
              neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            linarith [(hbox i).1]
          · simp only [A, b, apply_ite, Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            exact (hbox i).2
        · have hp := hbr p
          cases flg <;> (generalize hcp : c p = ch; rw [hcp] at hp; fin_cases ch) <;>
            dsimp only [A, b, branchCond] at hp ⊢ <;>
            rw [hcp] <;> dsimp only <;>
            rw [sum_sub_indicator_rat] <;> push_cast <;> linarith
        · dsimp only [A, b]
          split_ifs with hle
          · have hm : branchVal (c (π r₁)) (x (π r₁).1.1) (x (π r₁).1.2) ≤
                branchVal (c (π r₂)) (x (π r₂).1.1) (x (π r₂).1.2) := hmono hle
            rw [hbranch_lin, hbranch_lin] at hm
            simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
            linarith
          · simp
      · intro hJ
        refine ⟨?_, ?_, ?_⟩
        · intro i
          have h0 := hJ (Sum.inl (i, false))
          have h1 := hJ (Sum.inl (i, true))
          simp only [A, b, apply_ite, Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul,
            neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0 h1
          exact ⟨by linarith, h1⟩
        · intro p
          have h0 := hJ (Sum.inr (Sum.inl (p, false)))
          have h1 := hJ (Sum.inr (Sum.inl (p, true)))
          generalize hcp : c p = ch
          fin_cases ch <;>
            dsimp only [A, b, branchCond] at h0 h1 ⊢ <;>
            rw [hcp] at h0 h1 <;> dsimp only at h0 h1 <;>
            rw [sum_sub_indicator_rat] at h0 h1 <;> push_cast at h0 h1 <;>
            constructor <;> linarith
        · intro r₁ r₂ hle
          have hm := hJ (Sum.inr (Sum.inr (r₁, r₂)))
          dsimp only [A, b] at hm
          simp only [if_pos hle, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib] at hm
          dsimp only
          rw [hbranch_lin, hbranch_lin]
          linarith
    have hK_bdd : K ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := fun x hx i _ => hx.1 i
    obtain ⟨V0, hV0⟩ := ratPolytope_eq_convexHull A b K hK_eq hK_bdd
    refine ⟨V0.image LQ, ?_⟩
    change L_aff '' K = _
    rw [hV0, AffineMap.image_convexHull]
    congr 1
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨LQ q, ⟨q, hq, rfl⟩, ?_⟩
      ext r
      exact branchVal_cast (c (π r)) (q (π r).1.1) (q (π r).1.2)
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨fun i => (q i : ℝ), ⟨q, hq, rfl⟩, ?_⟩
      ext r
      exact (branchVal_cast (c (π r)) (q (π r).1.1) (q (π r).1.2)).symm
  let Vfam : Idx → Finset (Fin m → ℚ) := fun idx => Classical.choose (hcell idx)
  have hVfam : ∀ idx : Idx,
      (fun x r => branchVal (idx.1 (idx.2 r)) (x (idx.2 r).1.1) (x (idx.2 r).1.2)) ''
        {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧
          (∀ p : P, branchCond (idx.1 p) (x p.1.1) (x p.1.2)) ∧
          Monotone (fun r => branchVal (idx.1 (idx.2 r)) (x (idx.2 r).1.1) (x (idx.2 r).1.2))} =
      convexHull ℝ ((fun v : Fin m → ℚ => fun i => (v i : ℝ)) '' (Vfam idx : Set _)) :=
    fun idx => Classical.choose_spec (hcell idx)
  refine ⟨Finset.univ.image Vfam, ?_⟩
  ext d
  simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨hd_mono, x, hx_icc, hdist⟩
    have he0 : Fintype.card P = m := by
      rw [Fintype.card_coe]; exact card_pairFinset n
    let e0 : Fin m ≃ P := (Fintype.equivFinOfCardEq he0).symm
    let raw : Fin m → ℝ := fun k => arc (x (e0 k).1.1) (x (e0 k).1.2)
    let σ : Equiv.Perm (Fin m) := Tuple.sort raw
    let π : Fin m ≃ P := σ.trans e0
    have hsorted_mono : Monotone (raw ∘ σ) := Tuple.monotone_sort raw
    have hraw_ms : (Finset.univ : Finset (Fin m)).val.map (raw ∘ σ) =
        (Finset.univ : Finset (Fin m)).val.map d := by
      rw [multiset_map_perm_univ raw σ, ← hdist]
      unfold distances
      have hP : (Finset.univ : Finset (Fin m)).image (fun k => (e0 k).1) = P := by
        ext p
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, rfl⟩; exact (e0 k).2
        · intro hp; exact ⟨e0.symm ⟨p, hp⟩, by simp⟩
      have hinj : Set.InjOn (fun k : Fin m => (e0 k).1) (Finset.univ : Finset (Fin m)) :=
        fun a _ b _ hab => e0.injective (Subtype.ext hab)
      change (Finset.univ : Finset (Fin m)).val.map (fun k => arc (x (e0 k).1.1) (x (e0 k).1.2)) =
        P.val.map (fun ij => arc (x ij.1) (x ij.2))
      conv_rhs => rw [← hP]
      rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
      rfl
    have hd_eq : d = raw ∘ σ :=
      monotone_eq_of_multiset_eq hd_mono hsorted_mono hraw_ms.symm
    let c : P → Fin 4 := fun p => Classical.choose (exists_branchCond (hx_icc p.1.1) (hx_icc p.1.2))
    have hc : ∀ p : P, branchCond (c p) (x p.1.1) (x p.1.2) :=
      fun p => Classical.choose_spec (exists_branchCond (hx_icc p.1.1) (hx_icc p.1.2))
    refine ⟨Vfam (c, π), ⟨(c, π), rfl⟩, ?_⟩
    rw [← hVfam (c, π)]
    have hL_eq : (fun r => branchVal (c (π r)) (x (π r).1.1) (x (π r).1.2)) = d := by
      ext r
      rw [← arc_eq_of_branchCond (hc (π r)), hd_eq]
      rfl
    exact ⟨x, ⟨hx_icc, hc, hL_eq.symm ▸ hd_mono⟩, hL_eq⟩
  · rintro ⟨s, ⟨⟨c, π⟩, rfl⟩, hd⟩
    rw [← hVfam (c, π)] at hd
    rcases hd with ⟨x, ⟨hx_icc, hc, hmono⟩, rfl⟩
    refine ⟨hmono, x, hx_icc, ?_⟩
    unfold distances
    have hP : (Finset.univ : Finset (Fin m)).image (fun r => (π r).1) = P := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩; exact (π r).2
      · intro hp; exact ⟨π.symm ⟨p, hp⟩, by simp⟩
    have hinj : Set.InjOn (fun r : Fin m => (π r).1) (Finset.univ : Finset (Fin m)) :=
      fun a _ b _ hab => π.injective (Subtype.ext hab)
    change P.val.map (fun ij => arc (x ij.1) (x ij.2)) =
      (Finset.univ : Finset (Fin m)).val.map
        (fun r => branchVal (c (π r)) (x (π r).1.1) (x (π r).1.2))
    conv_lhs => rw [← hP]
    rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ => ?_
    exact arc_eq_of_branchCond (hc (π r))

/-! ### Part 2: Homeomorphism spectra 3 ≃ₜ gapTriangle -/

private abbrev f30 : Fin (Nat.choose 3 2) := ⟨0, by decide⟩
private abbrev f31 : Fin (Nat.choose 3 2) := ⟨1, by decide⟩
private abbrev f32 : Fin (Nat.choose 3 2) := ⟨2, by decide⟩

private lemma pairFinset_three :
    pairFinset 3 = {((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)} := by
  decide

private lemma distances_three (x : Fin 3 → ℝ) :
    distances x = {arc (x 0) (x 1), arc (x 0) (x 2), arc (x 1) (x 2)} := by
  unfold distances
  change (pairFinset 3).val.map (fun ij => arc (x ij.1) (x ij.2)) = _
  rw [pairFinset_three]
  rfl

private lemma univ_fin3_map (d : Fin (Nat.choose 3 2) → ℝ) :
    (Finset.univ : Finset (Fin (Nat.choose 3 2))).val.map d = {d f30, d f31, d f32} := by
  have : (Finset.univ : Finset (Fin (Nat.choose 3 2))) = {f30, f31, f32} := by decide
  rw [this]; rfl

private lemma univ_fin3_map' (d : Fin 3 → ℝ) :
    (Finset.univ : Finset (Fin 3)).val.map d = {d 0, d 1, d 2} := by
  have : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [this]; rfl

private lemma spectra3_char {d : Fin (Nat.choose 3 2) → ℝ} (hd : d ∈ spectra 3) :
    0 ≤ d f30 ∧ d f30 ≤ d f31 ∧ d f30 + 2 * d f31 ≤ 1 ∧
      d f32 = min (d f30 + d f31) (1 - d f30 - d f31) := by
  rcases hd with ⟨hmono, x, hx_icc, hdist⟩
  let σ := Tuple.sort x
  let y := x ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hy_icc : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i => hx_icc (σ i)
  have hdist_y : distances y = (Finset.univ : Finset (Fin (Nat.choose 3 2))).val.map d := by
    rw [distances_comp_equiv x σ, hdist]
  let g : Fin 3 → ℝ := ![y 1 - y 0, y 2 - y 1, 1 - (y 2 - y 0)]
  have hg_nn : ∀ i : Fin 3, 0 ≤ g i := by
    intro i; fin_cases i
    · have h01 : y 0 ≤ y 1 := hy_mono (show (0 : Fin 3) ≤ 1 by decide)
      simp [g]; linarith
    · have h12 : y 1 ≤ y 2 := hy_mono (show (1 : Fin 3) ≤ 2 by decide)
      simp [g]; linarith
    · simp [g]; linarith [(hy_icc 0).1, (hy_icc 2).2]
  have hg_sum : g 0 + g 1 + g 2 = 1 := by simp [g]
  let τ := Tuple.sort g
  let u := g (τ 0)
  let v := g (τ 1)
  let w := g (τ 2)
  have huv : u ≤ v := Tuple.monotone_sort g (show (0 : Fin 3) ≤ 1 by decide)
  have hvw : v ≤ w := Tuple.monotone_sort g (show (1 : Fin 3) ≤ 2 by decide)
  have hu0 : 0 ≤ u := hg_nn (τ 0)
  have huvw_sum : u + v + w = 1 := by
    have hperm := multiset_map_perm_univ g τ
    have hsum := congrArg Multiset.sum hperm
    simp only [univ_fin3_map', Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Function.comp] at hsum
    change u + (v + w) = g 0 + (g 1 + g 2) at hsum
    linarith [hsum, hg_sum]
  let e : Fin (Nat.choose 3 2) → ℝ := fun i =>
    match i.val with
    | 0 => u
    | 1 => v
    | _ => min (u + v) (1 - u - v)
  have he_mono : Monotone e := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact le_rfl | exact absurd hij (by decide) | (simp only [e, le_min_iff]; first | linarith | exact ⟨by linarith, by linarith⟩)
  have hdy : distances y = (Finset.univ : Finset (Fin (Nat.choose 3 2))).val.map e := by
    rw [distances_three, univ_fin3_map]
    have h01 : arc (y 0) (y 1) = min (g 0) (1 - g 0) := by
      have hle : y 0 ≤ y 1 := hy_mono (show (0 : Fin 3) ≤ 1 by decide)
      simp only [arc, g, Matrix.cons_val_zero]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have h12 : arc (y 1) (y 2) = min (g 1) (1 - g 1) := by
      have hle : y 1 ≤ y 2 := hy_mono (show (1 : Fin 3) ≤ 2 by decide)
      simp only [arc, g, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have h02 : arc (y 0) (y 2) = min (g 2) (1 - g 2) := by
      have hle : y 0 ≤ y 2 := hy_mono (show (0 : Fin 3) ≤ 2 by decide)
      simp only [arc, g, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), min_comm]
      congr 1; ring
    rw [h01, h02, h12]
    have hperm := multiset_map_perm_univ (fun i : Fin 3 => min (g i) (1 - g i)) τ
    have hms : ({min (g 0) (1 - g 0), min (g 2) (1 - g 2), min (g 1) (1 - g 1)} : Multiset ℝ) =
        {min (g 0) (1 - g 0), min (g 1) (1 - g 1), min (g 2) (1 - g 2)} := by
      simp only [Multiset.insert_eq_cons]
      congr 1
      exact Multiset.cons_swap (min (g 2) (1 - g 2)) (min (g 1) (1 - g 1)) 0
    rw [hms, ← univ_fin3_map' (fun i => min (g i) (1 - g i)), ← hperm, univ_fin3_map']
    have hu_min : min u (1 - u) = u := min_eq_left (by linarith)
    have hv_min : min v (1 - v) = v := min_eq_left (by linarith)
    have hw_min : min w (1 - w) = min (u + v) (1 - u - v) := by
      rw [min_comm]; congr 1 <;> linarith
    change ({min u (1 - u), min v (1 - v), min w (1 - w)} : Multiset ℝ) =
      {u, v, min (u + v) (1 - u - v)}
    rw [hu_min, hv_min, hw_min]
  have hde : d = e := monotone_eq_of_multiset_eq hmono he_mono (hdist_y.symm.trans hdy)
  rw [hde]
  change 0 ≤ u ∧ u ≤ v ∧ u + 2 * v ≤ 1 ∧ min (u + v) (1 - u - v) = min (u + v) (1 - u - v)
  exact ⟨hu0, huv, by linarith, rfl⟩

private lemma part2 : Nonempty (spectra 3 ≃ₜ gapTriangle) := by
  let toFun : spectra 3 → gapTriangle := fun d =>
    ⟨(d.1 f30, d.1 f31), let h := spectra3_char d.2; ⟨h.1, h.2.1, h.2.2.1⟩⟩
  let mkSpec (u v : ℝ) : Fin (Nat.choose 3 2) → ℝ := fun i =>
    match i.val with
    | 0 => u
    | 1 => v
    | _ => min (u + v) (1 - u - v)
  let invFun : gapTriangle → spectra 3 := fun p =>
    ⟨mkSpec p.1.1 p.1.2, by
      rcases p with ⟨⟨u, v⟩, hu, huv, hsum⟩
      refine ⟨?_, ![0, u, u + v], ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first | exact le_rfl | exact absurd hij (by decide) | (simp only [mkSpec, le_min_iff]; first | linarith | exact ⟨by linarith, by linarith⟩)
      · intro i; fin_cases i <;> simp <;> constructor <;> linarith
      · rw [distances_three, univ_fin3_map]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, arc, mkSpec, f30, f31, f32]
        have h1 : min |(0 : ℝ) - u| (1 - |(0 : ℝ) - u|) = u := by
          rw [zero_sub, abs_neg, abs_of_nonneg hu, min_eq_left (by linarith)]
        have h2 : min |u - (u + v)| (1 - |u - (u + v)|) = v := by
          have : u - (u + v) = -v := by ring
          rw [this, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith)]
        have h3 : min |(0 : ℝ) - (u + v)| (1 - |(0 : ℝ) - (u + v)|) =
            min (u + v) (1 - u - v) := by
          rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]
          congr 1; ring
        rw [h1, h2, h3]
        simp only [Multiset.insert_eq_cons]
        congr 1
        exact Multiset.cons_swap (min (u + v) (1 - u - v)) v 0⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun ⟨d, hd⟩ => by
      apply Subtype.ext
      funext i
      have h := spectra3_char hd
      fin_cases i
      · rfl
      · rfl
      · exact h.2.2.2.symm
    right_inv := fun ⟨⟨u, v⟩, _⟩ => by
      apply Subtype.ext
      rfl
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_apply f30).comp continuous_subtype_val).prodMk
        ((continuous_apply f31).comp continuous_subtype_val)
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i => ?_
      have h1 : Continuous (fun p : gapTriangle => p.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have h2 : Continuous (fun p : gapTriangle => p.1.2) :=
        continuous_snd.comp continuous_subtype_val
      fin_cases i
      · exact h1
      · exact h2
      · exact (h1.add h2).min ((continuous_const.sub h1).sub h2)
  }⟩

/-! ### Part 3A: Winding-number cocycle lemma for S¹ -/

private lemma re_div_pos_of_norm_sub_lt_one {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hzw : ‖z - w‖ < 1) : (1 / 2 : ℝ) < (w / z).re := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have h1 : ‖w / z - 1‖ < 1 := by
    have heq : w / z - 1 = (w - z) / z := by field_simp
    rw [heq, norm_div, hz, div_one, norm_sub_rev]
    exact hzw
  have hnorm_div : ‖w / z‖ = 1 := by rw [norm_div, hw, hz, div_one]
  have hsq1 : (w / z).re ^ 2 + (w / z).im ^ 2 = 1 := by
    have := Complex.normSq_apply (w / z)
    rw [Complex.normSq_eq_norm_sq, hnorm_div] at this
    linarith
  have hsq2 : ((w / z).re - 1) ^ 2 + (w / z).im ^ 2 < 1 := by
    have := Complex.normSq_apply (w / z - 1)
    rw [Complex.normSq_eq_norm_sq] at this
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
    have hlt : ‖w / z - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w / z - 1)]
    linarith
  nlinarith

private lemma abs_arg_lt_pi_div_three {u : ℂ} (hu : ‖u‖ = 1) (hre : (1 / 2 : ℝ) < u.re) :
    |u.arg| < Real.pi / 3 := by
  have hcos : Real.cos u.arg = u.re := by
    rw [Complex.cos_arg]
    · rw [hu, div_one]
    · intro h; rw [h, Complex.zero_re] at hre; norm_num at hre
  have habs_le : |u.arg| ≤ Real.pi := abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_arg u], Complex.arg_le_pi u⟩
  have hcos_abs : Real.cos |u.arg| = u.re := by rw [Real.cos_abs, hcos]
  have hcos_gt : Real.cos (Real.pi / 3) < Real.cos |u.arg| := by
    rw [Real.cos_pi_div_three, hcos_abs]; exact hre
  by_contra hge
  push Not at hge
  have hle : Real.cos |u.arg| ≤ Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, habs_le⟩ hge
  linarith

private lemma exp_arg_mul_I_eq {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
  have := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at this
  exact this

private lemma arg_cocycle {z₁ z₂ z₃ : ℂ} (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (h3 : ‖z₃‖ = 1)
    (h12 : ‖z₁ - z₂‖ < 1) (h23 : ‖z₂ - z₃‖ < 1) (h13 : ‖z₁ - z₃‖ < 1) :
    (z₂ / z₁).arg + (z₃ / z₂).arg = (z₃ / z₁).arg := by
  have hz1 : z₁ ≠ 0 := by intro h; rw [h, norm_zero] at h1; norm_num at h1
  have hz2 : z₂ ≠ 0 := by intro h; rw [h, norm_zero] at h2; norm_num at h2
  have hb12 : |(z₂ / z₁).arg| < Real.pi / 3 :=
    abs_arg_lt_pi_div_three (by rw [norm_div, h2, h1, div_one])
      (re_div_pos_of_norm_sub_lt_one h1 h2 h12)
  have hb23 : |(z₃ / z₂).arg| < Real.pi / 3 :=
    abs_arg_lt_pi_div_three (by rw [norm_div, h3, h2, div_one])
      (re_div_pos_of_norm_sub_lt_one h2 h3 h23)
  have hb13 : |(z₃ / z₁).arg| < Real.pi / 3 :=
    abs_arg_lt_pi_div_three (by rw [norm_div, h3, h1, div_one])
      (re_div_pos_of_norm_sub_lt_one h1 h3 h13)
  set θ : ℝ := (z₂ / z₁).arg + (z₃ / z₂).arg - (z₃ / z₁).arg
  have hθ_small : |θ| < Real.pi := by
    have h1' := abs_lt.mp hb12
    have h2' := abs_lt.mp hb23
    have h3' := abs_lt.mp hb13
    rw [abs_lt]; constructor <;> linarith
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    have hmul : (z₂ / z₁) * (z₃ / z₂) * (z₃ / z₁)⁻¹ = 1 := by
      have hz3 : z₃ ≠ 0 := by intro h; rw [h, norm_zero] at h3; norm_num at h3
      field_simp
    have hrew : ((θ : ℂ) * Complex.I) =
        ((z₂ / z₁).arg : ℂ) * Complex.I + ((z₃ / z₂).arg : ℂ) * Complex.I +
          -(((z₃ / z₁).arg : ℂ) * Complex.I) := by
      simp only [θ, Complex.ofReal_add, Complex.ofReal_sub]; ring
    rw [hrew, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
      exp_arg_mul_I_eq (by rw [norm_div, h2, h1, div_one]),
      exp_arg_mul_I_eq (by rw [norm_div, h3, h2, div_one]),
      exp_arg_mul_I_eq (by rw [norm_div, h3, h1, div_one])]
    simpa [div_eq_mul_inv] using hmul
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨n, hn⟩
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hn' : (θ : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) := by
    apply mul_right_cancel₀ hI
    calc (θ : ℂ) * Complex.I = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = ((n : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by ring
  have hθR : θ = (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.re hn'
    simpa using this
  have hn0 : n = 0 := by
    rw [hθR, abs_lt] at hθ_small
    have hlt1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hgt1 : (-1 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    have h1' : n < 1 := by exact_mod_cast hlt1
    have h2' : -1 < n := by exact_mod_cast hgt1
    omega
  rw [hn0, Int.cast_zero, zero_mul] at hθR
  linarith

private lemma no_nullhomotopy_winding
    (H : ℝ × ℝ → ℂ) (α : ℝ → ℝ) (c₀ : ℂ)
    (hH_cont : ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hH_norm : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ‖H p‖ = 1)
    (hH_top : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (0, s) = Complex.exp ((α s : ℂ) * Complex.I))
    (hH_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (1, s) = c₀)
    (hH_per : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (t, 0) = H (t, 1))
    (hα_cont : ContinuousOn α (Set.Icc 0 1))
    (hα0 : α 0 = 0) (hα1 : α 1 = 2 * Real.pi) : False := by
  have hcompH : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hucH := hcompH.uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at hucH
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hucH 1 (by norm_num)
  have hucα := isCompact_Icc.uniformContinuousOn_of_continuous hα_cont
  rw [Metric.uniformContinuousOn_iff] at hucα
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hucα (Real.pi / 2) (by linarith [Real.pi_pos])
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (1 / δ₁) (1 / δ₂))
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (lt_max_of_lt_left (one_div_pos.mpr hδ₁_pos)) hM_gt
  have hinv_lt1 : (1 : ℝ) / (M : ℝ) < δ₁ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : 1 / δ₁ < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    rw [div_lt_iff₀ hδ₁_pos] at h1
    linarith
  have hinv_lt2 : (1 : ℝ) / (M : ℝ) < δ₂ := by
    rw [div_lt_iff₀ hM_pos]
    have h2 : 1 / δ₂ < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
    rw [div_lt_iff₀ hδ₂_pos] at h2
    linarith
  let grid (j k : ℕ) : ℝ × ℝ := ((j : ℝ) / (M : ℝ), (k : ℝ) / (M : ℝ))
  have hgrid_mem : ∀ j k, j ≤ M → k ≤ M →
      grid j k ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro j k hj hk
    refine ⟨⟨div_nonneg (Nat.cast_nonneg j) (le_of_lt hM_pos),
             (div_le_one hM_pos).mpr (Nat.cast_le.mpr hj)⟩,
            ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hM_pos),
             (div_le_one hM_pos).mpr (Nat.cast_le.mpr hk)⟩⟩
  have hclose : ∀ j₁ k₁ j₂ k₂, j₁ ≤ M → k₁ ≤ M → j₂ ≤ M → k₂ ≤ M →
      (j₁ ≤ j₂ + 1 ∧ j₂ ≤ j₁ + 1) → (k₁ ≤ k₂ + 1 ∧ k₂ ≤ k₁ + 1) →
      ‖H (grid j₁ k₁) - H (grid j₂ k₂)‖ < 1 := by
    intro j₁ k₁ j₂ k₂ hj1 hk1 hj2 hk2 hjj hkk
    have hdist : dist (grid j₁ k₁) (grid j₂ k₂) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq]
        have h1 : |(j₁ : ℝ) / (M : ℝ) - (j₂ : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hM_pos]
          apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
          rw [abs_le]
          have ha : (j₁ : ℝ) ≤ (j₂ : ℝ) + 1 := by exact_mod_cast hjj.1
          have hb : (j₂ : ℝ) ≤ (j₁ : ℝ) + 1 := by exact_mod_cast hjj.2
          constructor <;> linarith
        linarith
      · rw [Real.dist_eq]
        have h2 : |(k₁ : ℝ) / (M : ℝ) - (k₂ : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hM_pos]
          apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
          rw [abs_le]
          have ha : (k₁ : ℝ) ≤ (k₂ : ℝ) + 1 := by exact_mod_cast hkk.1
          have hb : (k₂ : ℝ) ≤ (k₁ : ℝ) + 1 := by exact_mod_cast hkk.2
          constructor <;> linarith
        linarith
    simpa [dist_eq_norm] using hδ₁ (grid j₁ k₁) (hgrid_mem j₁ k₁ hj1 hk1)
      (grid j₂ k₂) (hgrid_mem j₂ k₂ hj2 hk2) hdist
  let W (j : ℕ) : ℝ :=
    ∑ k ∈ Finset.range M, (H (grid j (k + 1)) / H (grid j k)).arg
  have hstep : ∀ j, j < M → W j = W (j + 1) := by
    intro j hj
    have hcell : ∀ k ∈ Finset.range M,
        (H (grid j (k + 1)) / H (grid j k)).arg -
        (H (grid (j + 1) (k + 1)) / H (grid (j + 1) k)).arg =
        (H (grid (j + 1) k) / H (grid j k)).arg -
        (H (grid (j + 1) (k + 1)) / H (grid j (k + 1))).arg := by
      intro k hk
      have hkM : k < M := Finset.mem_range.mp hk
      have hA := hH_norm _ (hgrid_mem j k (by omega) (by omega))
      have hB := hH_norm _ (hgrid_mem j (k + 1) (by omega) (by omega))
      have hC := hH_norm _ (hgrid_mem (j + 1) (k + 1) (by omega) (by omega))
      have hD := hH_norm _ (hgrid_mem (j + 1) k (by omega) (by omega))
      have h1 := arg_cocycle hA hB hC
        (hclose j k j (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (hclose j (k + 1) (j + 1) (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (hclose j k (j + 1) (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      have h2 := arg_cocycle hA hD hC
        (hclose j k (j + 1) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (hclose (j + 1) k (j + 1) (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (hclose j k (j + 1) (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      linarith
    have hdiff : W j - W (j + 1) =
        ∑ k ∈ Finset.range M,
          ((H (grid (j + 1) k) / H (grid j k)).arg -
           (H (grid (j + 1) (k + 1)) / H (grid j (k + 1))).arg) := by
      dsimp only [W]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hcell
    have htel := Finset.sum_range_sub'
      (fun k => (H (grid (j + 1) k) / H (grid j k)).arg) M
    have hper1 : H (grid j 0) = H (grid j M) := by
      have h0 : grid j 0 = ((j : ℝ) / (M : ℝ), 0) := by simp [grid]
      have h1 : grid j M = ((j : ℝ) / (M : ℝ), 1) := by
        simp [grid, div_self (ne_of_gt hM_pos)]
      rw [h0, h1]
      exact hH_per _ ⟨div_nonneg (Nat.cast_nonneg j) (le_of_lt hM_pos),
        (div_le_one hM_pos).mpr (Nat.cast_le.mpr (by omega))⟩
    have hper2 : H (grid (j + 1) 0) = H (grid (j + 1) M) := by
      have h0 : grid (j + 1) 0 = (((j + 1 : ℕ) : ℝ) / (M : ℝ), 0) := by simp [grid]
      have h1 : grid (j + 1) M = (((j + 1 : ℕ) : ℝ) / (M : ℝ), 1) := by
        simp [grid, div_self (ne_of_gt hM_pos)]
      rw [h0, h1]
      exact hH_per _ ⟨div_nonneg (Nat.cast_nonneg (j + 1)) (le_of_lt hM_pos),
        (div_le_one hM_pos).mpr (Nat.cast_le.mpr (by omega))⟩
    rw [htel, hper1, hper2, sub_self] at hdiff
    linarith
  have hW_eq : W 0 = W M := by
    have hind : ∀ j, j ≤ M → W 0 = W j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih => exact (ih (by omega)).trans (hstep j (by omega))
    exact hind M le_rfl
  have hWM : W M = 0 := by
    dsimp only [W]
    apply Finset.sum_eq_zero
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    have h1 : grid M k = (1, (k : ℝ) / (M : ℝ)) := by
      simp [grid, div_self (ne_of_gt hM_pos)]
    have h2 : grid M (k + 1) = (1, ((k + 1 : ℕ) : ℝ) / (M : ℝ)) := by
      simp [grid, div_self (ne_of_gt hM_pos)]
    rw [h1, h2,
      hH_bot _ ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hM_pos),
        (div_le_one hM_pos).mpr (Nat.cast_le.mpr (by omega))⟩,
      hH_bot _ ⟨div_nonneg (Nat.cast_nonneg (k + 1)) (le_of_lt hM_pos),
        (div_le_one hM_pos).mpr (Nat.cast_le.mpr (by omega))⟩]
    have hc0 : c₀ ≠ 0 := by
      have hn := hH_norm (1, 0) ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
      rw [hH_bot 0 ⟨le_rfl, by norm_num⟩] at hn
      intro h; rw [h, norm_zero] at hn; norm_num at hn
    rw [div_self hc0, Complex.arg_one]
  have hW0 : W 0 = 2 * Real.pi := by
    dsimp only [W]
    have hterm : ∀ k ∈ Finset.range M,
        (H (grid 0 (k + 1)) / H (grid 0 k)).arg =
        α (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - α ((k : ℝ) / (M : ℝ)) := by
      intro k hk
      have hkM : k < M := Finset.mem_range.mp hk
      have hs1 : ((k : ℝ) / (M : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hM_pos),
         (div_le_one hM_pos).mpr (Nat.cast_le.mpr (by omega))⟩
      have hs2 : (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg (k + 1)) (le_of_lt hM_pos),
         (div_le_one hM_pos).mpr (Nat.cast_le.mpr (by omega))⟩
      have h1 : grid 0 k = (0, (k : ℝ) / (M : ℝ)) := by simp [grid]
      have h2 : grid 0 (k + 1) = (0, ((k + 1 : ℕ) : ℝ) / (M : ℝ)) := by simp [grid]
      rw [h1, h2, hH_top _ hs1, hH_top _ hs2, ← Complex.exp_sub]
      have hsub : (α (((k + 1 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * Complex.I -
          (α ((k : ℝ) / (M : ℝ)) : ℂ) * Complex.I =
          (((α (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - α ((k : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hsub, Complex.arg_exp_mul_I]
      have hdiff_small : |α (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - α ((k : ℝ) / (M : ℝ))| < Real.pi / 2 := by
        have hd : dist (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ((k : ℝ) / (M : ℝ)) < δ₂ := by
          rw [Real.dist_eq, ← sub_div]
          have : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) = 1 := by push_cast; ring
          rw [this, abs_of_pos (one_div_pos.mpr hM_pos)]
          exact hinv_lt2
        simpa [Real.dist_eq] using hδ₂ _ hs2 _ hs1 hd
      rw [abs_lt] at hdiff_small
      exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k => α ((k : ℝ) / (M : ℝ))) M]
    simp [div_self (ne_of_gt hM_pos), hα0, hα1]
  linarith [Real.pi_pos]

/-! ### Part 3B: Punctured ball / half-ball in R^3 is loop-contractible -/

private lemma exists_avoiding_vector {N : ℕ} (v : Fin N → Fin 3 → ℝ) (w : Fin N → Fin 3 → ℝ) :
    ∃ u : Fin 3 → ℝ, u ≠ 0 ∧
      ∀ k : Fin N, ∀ a b : ℝ, a • v k + b • w k ≠ u := by
  have hnorm : ∀ k : Fin N, ∃ c : Fin 3 → ℝ, c ≠ 0 ∧
      (∑ i : Fin 3, c i * v k i = 0) ∧ (∑ i : Fin 3, c i * w k i = 0) := by
    intro k
    let vk := v k
    let wk := w k
    let cr : Fin 3 → ℝ :=
      ![vk 1 * wk 2 - vk 2 * wk 1, vk 2 * wk 0 - vk 0 * wk 2, vk 0 * wk 1 - vk 1 * wk 0]
    by_cases hcr : cr ≠ 0
    · refine ⟨cr, hcr, ?_, ?_⟩
      · simp [Fin.sum_univ_three, cr, vk, wk]; ring
      · simp [Fin.sum_univ_three, cr, vk, wk]; ring
    · push Not at hcr
      have h0 : vk 1 * wk 2 = vk 2 * wk 1 := by
        have := congrFun hcr 0; simp [cr] at this; linarith
      have h1 : vk 2 * wk 0 = vk 0 * wk 2 := by
        have := congrFun hcr 1; simp [cr] at this; linarith
      have h2 : vk 0 * wk 1 = vk 1 * wk 0 := by
        have := congrFun hcr 2; simp [cr] at this; linarith
      by_cases hv0 : vk 0 ≠ 0
      · refine ⟨![-vk 1, vk 0, 0], ?_, ?_, ?_⟩
        · intro h; exact hv0 (by simpa using congrFun h 1)
        · simp [Fin.sum_univ_three, vk]; ring
        · simp [Fin.sum_univ_three, wk]; linarith
      · push Not at hv0
        by_cases hv1 : vk 1 ≠ 0
        · refine ⟨![0, -vk 2, vk 1], ?_, ?_, ?_⟩
          · intro h; exact hv1 (by simpa using congrFun h 2)
          · simp [Fin.sum_univ_three, vk]; ring
          · simp [Fin.sum_univ_three, wk]; linarith
        · push Not at hv1
          by_cases hv2 : vk 2 ≠ 0
          · refine ⟨![(1 : ℝ), 0, 0], ?_, ?_, ?_⟩
            · intro h; exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h 0)
            · simp [Fin.sum_univ_three, vk, hv0]
            · simp [Fin.sum_univ_three, wk]
              have : vk 2 * wk 0 = 0 := by rw [h1, hv0, zero_mul]
              exact (mul_eq_zero.mp this).resolve_left hv2
          · push Not at hv2
            by_cases hw0 : wk 0 ≠ 0
            · refine ⟨![-wk 1, wk 0, 0], ?_, ?_, ?_⟩
              · intro h; exact hw0 (by simpa using congrFun h 1)
              · simp [Fin.sum_univ_three, vk, hv0, hv1, hv2]
              · simp [Fin.sum_univ_three, wk]; ring
            · push Not at hw0
              refine ⟨![(1 : ℝ), 0, 0], ?_, ?_, ?_⟩
              · intro h; exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h 0)
              · simp [Fin.sum_univ_three, vk, hv0]
              · simp [Fin.sum_univ_three, wk, hw0]
  choose c hc_ne hc_v hc_w using hnorm
  let bad (k : Fin N) : Finset (Fin (2 * N + 1)) :=
    Finset.univ.filter (fun t => c k 0 + c k 1 * (t.val : ℝ) + c k 2 * (t.val : ℝ) ^ 2 = 0)
  have hbad_card : ∀ k : Fin N, (bad k).card ≤ 2 := by
    intro k
    by_contra hgt
    push Not at hgt
    obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    have heq1 := (Finset.mem_filter.mp ht₁).2
    have heq2 := (Finset.mem_filter.mp ht₂).2
    have heq3 := (Finset.mem_filter.mp ht₃).2
    set x₁ : ℝ := (t₁.val : ℝ)
    set x₂ : ℝ := (t₂.val : ℝ)
    set x₃ : ℝ := (t₃.val : ℝ)
    have hx12 : x₁ ≠ x₂ := fun h => h12 (Fin.ext (Nat.cast_injective h))
    have hx13 : x₁ ≠ x₃ := fun h => h13 (Fin.ext (Nat.cast_injective h))
    have hx23 : x₂ ≠ x₃ := fun h => h23 (Fin.ext (Nat.cast_injective h))
    have hsub12 : (x₁ - x₂) * (c k 1 + c k 2 * (x₁ + x₂)) = 0 := by nlinarith
    have hsub13 : (x₁ - x₃) * (c k 1 + c k 2 * (x₁ + x₃)) = 0 := by nlinarith
    have hl12 : c k 1 + c k 2 * (x₁ + x₂) = 0 :=
      (mul_eq_zero.mp hsub12).resolve_left (sub_ne_zero.mpr hx12)
    have hl13 : c k 1 + c k 2 * (x₁ + x₃) = 0 :=
      (mul_eq_zero.mp hsub13).resolve_left (sub_ne_zero.mpr hx13)
    have hc2_mul : c k 2 * (x₂ - x₃) = 0 := by nlinarith
    have hc2 : c k 2 = 0 := (mul_eq_zero.mp hc2_mul).resolve_right (sub_ne_zero.mpr hx23)
    have hc1 : c k 1 = 0 := by rw [hc2, zero_mul, add_zero] at hl12; exact hl12
    have hc0 : c k 0 = 0 := by rw [hc1, hc2] at heq1; linarith
    apply hc_ne k
    funext i; fin_cases i <;> assumption
  have hunion_card : (Finset.univ.biUnion bad).card ≤ 2 * N := by
    calc (Finset.univ.biUnion bad).card
        ≤ ∑ k : Fin N, (bad k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin N, 2 := Finset.sum_le_sum fun k _ => hbad_card k
      _ = 2 * N := by simp [mul_comm]
  have hlt_univ : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Fin (2 * N + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  refine ⟨![(1 : ℝ), (t₀.val : ℝ), (t₀.val : ℝ) ^ 2], ?_, ?_⟩
  · intro h; exact (one_ne_zero (α := ℝ)) (by simpa using congrFun h 0)
  · intro k a b heq
    have hdot : ∑ i : Fin 3, c k i * (a • v k + b • w k) i = 0 := by
      have h1 : ∑ i : Fin 3, c k i * (a * v k i + b * w k i) =
          a * (∑ i : Fin 3, c k i * v k i) + b * (∑ i : Fin 3, c k i * w k i) := by
        simp only [Fin.sum_univ_three]; ring
      change ∑ i : Fin 3, c k i * (a * v k i + b * w k i) = 0
      rw [h1, hc_v k, hc_w k]; ring
    rw [heq] at hdot
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one] at hdot
    have hmem : t₀ ∈ Finset.univ.biUnion bad := by
      rw [Finset.mem_biUnion]
      exact ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, hdot⟩⟩
    exact ht₀ hmem

private lemma loop_contractible_in_punctured_halfball
    (w₀ : Fin 3 → ℝ) (hw₀ : 0 ≤ w₀ 0) (r : ℝ) (hr : 0 < r)
    (β : ℝ → Fin 3 → ℝ)
    (hβ_cont : ContinuousOn β (Set.Icc 0 1))
    (hβ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, β s ∈ Metric.ball w₀ r ∧ 0 ≤ β s 0 ∧ β s ≠ w₀)
    (hβ_loop : β 0 = β 1) :
    ∃ (H : ℝ × ℝ → Fin 3 → ℝ) (c₀ : Fin 3 → ℝ),
      ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        H p ∈ Metric.ball w₀ r ∧ 0 ≤ H p 0 ∧ H p ≠ w₀) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H (0, s) = β s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H (1, s) = c₀) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H (t, 0) = H (t, 1)) := by
  by_cases hbdry : w₀ 0 = 0
  · let pstar : Fin 3 → ℝ := fun i => w₀ i + if i = 0 then r / 2 else 0
    have hpstar_ball : pstar ∈ Metric.ball w₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
      intro i; fin_cases i <;> simp [pstar, abs_of_pos hr] <;> linarith
    refine ⟨fun p => (1 - p.1) • β p.2 + p.1 • pstar, pstar, ?_, ?_, ?_, ?_, ?_⟩
    · refine ((continuousOn_const.sub continuousOn_fst).smul
        (hβ_cont.comp continuousOn_snd fun p hp => hp.2)).add
        (continuousOn_fst.smul continuousOn_const)
    · rintro ⟨t, s⟩ ⟨ht, hs⟩
      have hβs := hβ_mem s hs
      refine ⟨convex_ball w₀ r hβs.1 hpstar_ball (by linarith [ht.2]) ht.1 (by ring), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pstar, ite_true, hbdry, zero_add]
        nlinarith [ht.1, ht.2, hβs.2.1]
      · by_cases ht0 : t = 0
        · simp [ht0, hβs.2.2]
        · intro heq
          have h0 := congrFun heq 0
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pstar, ite_true, hbdry, zero_add] at h0
          have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          nlinarith [ht.2, hβs.2.1]
    · intro s _; simp
    · intro s _; simp
    · intro t _; simp [hβ_loop]
  · have hw₀_pos : 0 < w₀ 0 := lt_of_le_of_ne hw₀ (Ne.symm hbdry)
    have hnorm_cont : ContinuousOn (fun s => ‖β s - w₀‖) (Set.Icc 0 1) :=
      (hβ_cont.sub continuousOn_const).norm
    have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, by norm_num⟩
    obtain ⟨smin, hsmin_mem, hsmin⟩ := isCompact_Icc.exists_isMinOn hne hnorm_cont
    set m : ℝ := ‖β smin - w₀‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (sub_ne_zero.mpr (hβ_mem smin hsmin_mem).2.2)
    have hβ_far : ∀ s ∈ Set.Icc (0 : ℝ) 1, m ≤ ‖β s - w₀‖ := fun s hs => hsmin hs
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hβ_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (m / 2) (by linarith)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (one_div_pos.mpr hδ_pos) hN_gt
    have hN_nat : 0 < N := Nat.cast_pos.mp hN_pos
    have hinvN : (1 : ℝ) / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hδ_pos] at hN_gt
      linarith
    let pt (k : ℕ) : Fin 3 → ℝ := β ((k : ℝ) / (N : ℝ))
    have hpt_mem : ∀ k ≤ N, ((k : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
      ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_pos),
       (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)⟩
    let seg (k : ℕ) (s : ℝ) : Fin 3 → ℝ :=
      let α := (N : ℝ) * s - (k : ℝ)
      (1 - α) • pt k + α • pt (k + 1)
    let βPL (s : ℝ) : Fin 3 → ℝ :=
      if hs : s = 1 then pt N
      else seg ⌊(N : ℝ) * s⌋₊ s
    have hβPL_seg : ∀ k < N, ∀ s ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)),
        βPL s = seg k s := by
      intro k hk s ⟨hs1, hs2⟩
      by_cases h1 : s = 1
      · subst h1
        have hkN : k + 1 = N := by
          have : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
            have := (le_div_iff₀ hN_pos).mp hs2; linarith
          have : N ≤ k + 1 := by exact_mod_cast this
          omega
        have hα : (N : ℝ) * 1 - (k : ℝ) = 1 := by
          have : ((k + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hkN
          push_cast at this; linarith
        simp only [βPL, dite_true, seg, hα, hkN, sub_self, zero_smul, one_smul, zero_add]
      · dsimp only [βPL]
        rw [dif_neg h1]
        by_cases hright : s = ((k + 1 : ℕ) : ℝ) / (N : ℝ)
        · subst hright
          have hfl : ⌊(N : ℝ) * (((k + 1 : ℕ) : ℝ) / (N : ℝ))⌋₊ = k + 1 := by
            rw [mul_div_cancel₀ _ (ne_of_gt hN_pos), Nat.floor_natCast]
          rw [hfl]
          simp only [seg]
          rw [mul_div_cancel₀ _ (ne_of_gt hN_pos)]
          have h1' : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
          have h2' : ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 0 := sub_self _
          simp [h1', h2']
        · have hlt : s < ((k + 1 : ℕ) : ℝ) / (N : ℝ) := lt_of_le_of_ne hs2 hright
          have hfl : ⌊(N : ℝ) * s⌋₊ = k := by
            rw [Nat.floor_eq_iff (mul_nonneg (le_of_lt hN_pos)
              (le_trans (div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_pos)) hs1))]
            constructor
            · exact (div_le_iff₀ hN_pos).mp hs1 |>.trans_eq (mul_comm _ _)
            · have := (lt_div_iff₀ hN_pos).mp hlt
              push_cast at this; linarith
          rw [hfl]
    have hβPL_cont : ContinuousOn βPL (Set.Icc 0 1) := by
      have hcov : Set.Icc (0 : ℝ) 1 ⊆
          ⋃ k ∈ Finset.range N, Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        intro s ⟨hs0, hs1⟩
        rw [Set.mem_iUnion₂]
        by_cases h1 : s = 1
        · refine ⟨N - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
          · rw [h1]; exact (div_le_one hN_pos).mpr (by exact_mod_cast Nat.sub_le N 1)
          · rw [h1, Nat.sub_add_cancel hN_nat, div_self (ne_of_gt hN_pos)]
        · have hlt : s < 1 := lt_of_le_of_ne hs1 h1
          let k := ⌊(N : ℝ) * s⌋₊
          have hkN : k < N := by
            rw [Nat.floor_lt (mul_nonneg (le_of_lt hN_pos) hs0)]
            nlinarith
          refine ⟨k, Finset.mem_range.mpr hkN, ?_, ?_⟩
          · rw [div_le_iff₀ hN_pos, mul_comm]
            exact Nat.floor_le (mul_nonneg (le_of_lt hN_pos) hs0)
          · rw [le_div_iff₀ hN_pos, mul_comm]
            have := Nat.lt_floor_add_one ((N : ℝ) * s)
            push_cast; linarith
      have hpiece : ∀ k ∈ Finset.range N,
          ContinuousOn βPL (Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        have hseg_cont : ContinuousOn (seg k)
            (Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
          refine ((continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).sub
            continuousOn_const)).smul continuousOn_const).add
            (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).smul
              continuousOn_const)
        exact hseg_cont.congr (fun s hs => hβPL_seg k hkN s hs)
      have hgen : ∀ S : Finset ℕ, (∀ k ∈ S, k < N) →
          ContinuousOn βPL (⋃ k ∈ S, Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp [continuousOn_empty]
        | insert a S ha ih =>
          intro hS
          have h1 : (⋃ k ∈ insert a S, Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) =
              Set.Icc ((a : ℝ) / (N : ℝ)) (((a + 1 : ℕ) : ℝ) / (N : ℝ)) ∪
              (⋃ k ∈ S, Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
            ext x; simp
          rw [h1]
          apply ContinuousOn.union_of_isClosed
          · exact hpiece a (Finset.mem_range.mpr (hS a (Finset.mem_insert_self a S)))
          · exact ih (fun k hk => hS k (Finset.mem_insert_of_mem hk))
          · exact isClosed_Icc
          · exact S.finite_toSet.isClosed_biUnion fun k _ => isClosed_Icc
      exact (hgen (Finset.range N) (fun k hk => Finset.mem_range.mp hk)).mono hcov
    have hclose_PL : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖βPL s - β s‖ < m / 2 ∧ βPL s ∈ Metric.ball w₀ r ∧ 0 ≤ βPL s 0 := by
      intro s ⟨hs0, hs1⟩
      have hex_k : ∃ k < N, s ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        by_cases h1 : s = 1
        · refine ⟨N - 1, by omega, ?_, ?_⟩
          · rw [h1]; exact (div_le_one hN_pos).mpr (by exact_mod_cast Nat.sub_le N 1)
          · rw [h1, Nat.sub_add_cancel hN_nat, div_self (ne_of_gt hN_pos)]
        · have hlt : s < 1 := lt_of_le_of_ne hs1 h1
          let k := ⌊(N : ℝ) * s⌋₊
          have hkN : k < N := by
            rw [Nat.floor_lt (mul_nonneg (le_of_lt hN_pos) hs0)]; nlinarith
          refine ⟨k, hkN, ?_, ?_⟩
          · rw [div_le_iff₀ hN_pos, mul_comm]
            exact Nat.floor_le (mul_nonneg (le_of_lt hN_pos) hs0)
          · rw [le_div_iff₀ hN_pos, mul_comm]
            have := Nat.lt_floor_add_one ((N : ℝ) * s)
            push_cast; linarith
      rcases hex_k with ⟨k, hkN, hs_sub⟩
      rw [hβPL_seg k hkN s hs_sub]
      set α : ℝ := (N : ℝ) * s - (k : ℝ)
      have hα0 : 0 ≤ α := by
        have := (div_le_iff₀ hN_pos).mp hs_sub.1; linarith
      have hα1 : α ≤ 1 := by
        have := (le_div_iff₀ hN_pos).mp hs_sub.2; push_cast at this; linarith
      have hpt1 := hβ_mem ((k : ℝ) / (N : ℝ)) (hpt_mem k (by omega))
      have hpt2 := hβ_mem (((k + 1 : ℕ) : ℝ) / (N : ℝ)) (hpt_mem (k + 1) (by omega))
      have hd1 : ‖pt k - β s‖ < m / 2 := by
        have hd : dist ((k : ℝ) / (N : ℝ)) s < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_sub.1)]
          have hsub : s - (k : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
            have := hs_sub.2
            have : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
              rw [← sub_div]; push_cast; ring
            linarith
          linarith
        simpa [dist_eq_norm, pt] using hδ _ (hpt_mem k (by omega)) s ⟨hs0, hs1⟩ hd
      have hd2 : ‖pt (k + 1) - β s‖ < m / 2 := by
        have hd : dist (((k + 1 : ℕ) : ℝ) / (N : ℝ)) s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_sub.2)]
          have hsub : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - s ≤ 1 / (N : ℝ) := by
            have : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
              rw [← sub_div]; push_cast; ring
            linarith [hs_sub.1]
          linarith
        simpa [dist_eq_norm, pt] using hδ _ (hpt_mem (k + 1) (by omega)) s ⟨hs0, hs1⟩ hd
      refine ⟨?_, ?_, ?_⟩
      · have hrew : seg k s - β s = (1 - α) • (pt k - β s) + α • (pt (k + 1) - β s) := by
          ext i; simp only [seg, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrew]
        calc ‖(1 - α) • (pt k - β s) + α • (pt (k + 1) - β s)‖
            ≤ ‖(1 - α) • (pt k - β s)‖ + ‖α • (pt (k + 1) - β s)‖ := norm_add_le _ _
          _ = (1 - α) * ‖pt k - β s‖ + α * ‖pt (k + 1) - β s‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hα0]
          _ < (1 - α) * (m / 2) + α * (m / 2) := by
                by_cases hαz : α = 0
                · simp [hαz, hd1]
                · by_cases hαo : α = 1
                  · simp [hαo, hd2]
                  · have h1' : (1 - α) * ‖pt k - β s‖ < (1 - α) * (m / 2) :=
                      mul_lt_mul_of_pos_left hd1 (by linarith [lt_of_le_of_ne hα1 hαo])
                    have h2' : α * ‖pt (k + 1) - β s‖ < α * (m / 2) :=
                      mul_lt_mul_of_pos_left hd2 (lt_of_le_of_ne hα0 (Ne.symm hαz))
                    linarith
          _ = m / 2 := by ring
      · exact convex_ball w₀ r hpt1.1 hpt2.1 (by linarith) hα0 (by ring)
      · change (1 - α) * pt k 0 + α * pt (k + 1) 0 ≥ 0
        nlinarith [hpt1.2.1, hpt2.2.1]
    have hβPL_loop : βPL 0 = βPL 1 := by
      have h0 : βPL 0 = pt 0 := by
        rw [hβPL_seg 0 hN_nat 0 ⟨by simp, div_nonneg (by norm_num) (le_of_lt hN_pos)⟩]
        simp [seg]
      have h1 : βPL 1 = pt N := by simp [βPL]
      rw [h0, h1]
      simp [pt, div_self (ne_of_gt hN_pos), hβ_loop]
    obtain ⟨u, hu_ne, hu_avoid⟩ := exists_avoiding_vector
      (fun k : Fin N => pt k.val - w₀) (fun k : Fin N => pt (k.val + 1) - w₀)
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    set r' : ℝ := min r (w₀ 0)
    have hr'_pos : 0 < r' := lt_min hr hw₀_pos
    let pstar : Fin 3 → ℝ := w₀ - (r' / (2 * ‖u‖)) • u
    have hpstar_sub : pstar - w₀ = -(r' / (2 * ‖u‖)) • u := by
      ext i; simp [pstar]
    have hpstar_ball : pstar ∈ Metric.ball w₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, hpstar_sub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos hr'_pos (by positivity))]
      have : r' / (2 * ‖u‖) * ‖u‖ = r' / 2 := by field_simp
      rw [this]
      linarith [min_le_left r (w₀ 0)]
    have hpstar_half : 0 ≤ pstar 0 := by
      have hle : |pstar 0 - w₀ 0| ≤ ‖pstar - w₀‖ := norm_le_pi_norm (pstar - w₀) 0
      have hnorm : ‖pstar - w₀‖ = r' / 2 := by
        rw [hpstar_sub, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (div_pos hr'_pos (by positivity))]
        field_simp
      rw [hnorm, abs_le] at hle
      linarith [min_le_right r (w₀ 0)]
    have hpstar_ne : pstar ≠ w₀ := by
      intro heq
      have h0 : -(r' / (2 * ‖u‖)) • u = 0 := by
        rw [← hpstar_sub, heq, sub_self]
      rcases smul_eq_zero.mp h0 with hc | hu0
      · have : 0 < r' / (2 * ‖u‖) := div_pos hr'_pos (by positivity)
        linarith
      · exact hu_ne hu0
    let H (p : ℝ × ℝ) : Fin 3 → ℝ :=
      if p.1 ≤ 1 / 2 then
        (1 - 2 * p.1) • β p.2 + (2 * p.1) • βPL p.2
      else
        (2 - 2 * p.1) • βPL p.2 + (2 * p.1 - 1) • pstar
    refine ⟨H, pstar, ?_, ?_, ?_, ?_, ?_⟩
    · have hsplit : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 =
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) ∪
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        ext ⟨t, s⟩
        simp only [Set.mem_prod, Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨⟨ht0, ht1⟩, hs⟩
          by_cases h : t ≤ 1 / 2
          · left; exact ⟨⟨ht0, h⟩, hs⟩
          · right; exact ⟨⟨le_of_not_ge h, ht1⟩, hs⟩
        · rintro (⟨⟨ht0, ht1⟩, hs⟩ | ⟨⟨ht0, ht1⟩, hs⟩) <;>
            exact ⟨⟨by linarith, by linarith⟩, hs⟩
      rw [hsplit]
      apply ContinuousOn.union_of_isClosed
      · have h1 : ContinuousOn (fun p : ℝ × ℝ => (1 - 2 * p.1) • β p.2 + (2 * p.1) • βPL p.2)
            (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
          refine ((continuousOn_const.sub (continuousOn_const.mul continuousOn_fst)).smul
            (hβ_cont.comp continuousOn_snd fun p hp => hp.2)).add
            ((continuousOn_const.mul continuousOn_fst).smul
            (hβPL_cont.comp continuousOn_snd fun p hp => hp.2))
        exact h1.congr fun p hp => by simp only [H, if_pos hp.1.2]
      · have h2 : ContinuousOn (fun p : ℝ × ℝ => (2 - 2 * p.1) • βPL p.2 + (2 * p.1 - 1) • pstar)
            (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
          refine ((continuousOn_const.sub (continuousOn_const.mul continuousOn_fst)).smul
            (hβPL_cont.comp continuousOn_snd fun p hp => hp.2)).add
            (((continuousOn_const.mul continuousOn_fst).sub continuousOn_const).smul continuousOn_const)
        exact h2.congr fun p hp => by
          dsimp only [H]
          split_ifs with hle
          · have ht : p.1 = 1 / 2 := le_antisymm hle hp.1.1
            rw [ht]; norm_num
          · rfl
      · exact isClosed_Icc.prod isClosed_Icc
      · exact isClosed_Icc.prod isClosed_Icc
    · rintro ⟨t, s⟩ ⟨ht, hs⟩
      have hβs := hβ_mem s hs
      have hPLs := hclose_PL s hs
      dsimp only [H]
      split_ifs with hle
      · refine ⟨convex_ball w₀ r hβs.1 hPLs.2.1 (by linarith) (by linarith [ht.1]) (by ring), ?_, ?_⟩
        · change (1 - 2 * t) * β s 0 + (2 * t) * βPL s 0 ≥ 0
          nlinarith [ht.1, hle, hβs.2.1, hPLs.2.2]
        · intro heq
          have hsub : (1 - 2 * t) • β s + (2 * t) • βPL s - β s = (2 * t) • (βPL s - β s) := by
            ext i; simp; ring
          have hnorm_lt : ‖(1 - 2 * t) • β s + (2 * t) • βPL s - β s‖ < m / 2 := by
            rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
            have h2t : 2 * t ≤ 1 := by linarith
            nlinarith [norm_nonneg (βPL s - β s), hPLs.1]
          rw [heq, norm_sub_rev] at hnorm_lt
          linarith [hβ_far s hs]
      · push Not at hle
        refine ⟨convex_ball w₀ r hPLs.2.1 hpstar_ball (by linarith [ht.2]) (by linarith) (by ring), ?_, ?_⟩
        · change (2 - 2 * t) * βPL s 0 + (2 * t - 1) * pstar 0 ≥ 0
          nlinarith [ht.2, hle, hPLs.2.2, hpstar_half]
        · by_cases ht1 : t = 1
          · rw [ht1]; norm_num; exact hpstar_ne
          · intro heq
            have h2t_pos : 0 < 2 - 2 * t := by linarith [lt_of_le_of_ne ht.2 ht1]
            have h2t1_pos : 0 < 2 * t - 1 := by linarith
            have hray : βPL s - w₀ = ((2 * t - 1) * r' / ((2 - 2 * t) * (2 * ‖u‖))) • u := by
              have h0 : (2 - 2 * t) • (βPL s - w₀) + (2 * t - 1) • (pstar - w₀) = 0 := by
                have : (2 - 2 * t) • (βPL s - w₀) + (2 * t - 1) • (pstar - w₀) =
                    ((2 - 2 * t) • βPL s + (2 * t - 1) • pstar) - w₀ := by
                  ext i; simp; ring
                rw [this, heq, sub_self]
              rw [hpstar_sub] at h0
              ext i
              have hi := congrFun h0 i
              simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
              have hne1 : 2 - 2 * t ≠ 0 := ne_of_gt h2t_pos
              have hne2 : ‖u‖ ≠ 0 := ne_of_gt hu_norm_pos
              field_simp at hi ⊢
              linarith
            set lam : ℝ := (2 * t - 1) * r' / ((2 - 2 * t) * (2 * ‖u‖))
            have hlam_pos : 0 < lam := div_pos (mul_pos h2t1_pos hr'_pos) (mul_pos h2t_pos (by positivity))
            have hex_k : ∃ k < N, s ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
              by_cases h1 : s = 1
              · refine ⟨N - 1, by omega, ?_, ?_⟩
                · rw [h1]; exact (div_le_one hN_pos).mpr (by exact_mod_cast Nat.sub_le N 1)
                · rw [h1, Nat.sub_add_cancel hN_nat, div_self (ne_of_gt hN_pos)]
              · have hlt : s < 1 := lt_of_le_of_ne hs.2 h1
                let k := ⌊(N : ℝ) * s⌋₊
                have hkN : k < N := by
                  rw [Nat.floor_lt (mul_nonneg (le_of_lt hN_pos) hs.1)]; nlinarith
                refine ⟨k, hkN, ?_, ?_⟩
                · rw [div_le_iff₀ hN_pos, mul_comm]
                  exact Nat.floor_le (mul_nonneg (le_of_lt hN_pos) hs.1)
                · rw [le_div_iff₀ hN_pos, mul_comm]
                  have := Nat.lt_floor_add_one ((N : ℝ) * s)
                  push_cast; linarith
            rcases hex_k with ⟨k, hkN, hs_sub⟩
            rw [hβPL_seg k hkN s hs_sub] at hray
            set α : ℝ := (N : ℝ) * s - (k : ℝ)
            have hlin : ((1 - α) / lam) • (pt k - w₀) + (α / lam) • (pt (k + 1) - w₀) = u := by
              ext i
              have hi := congrFun hray i
              simp only [seg, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
              have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
              field_simp
              linarith
            exact hu_avoid ⟨k, hkN⟩ ((1 - α) / lam) (α / lam) hlin
    · intro s _; simp [H]
    · intro s _; dsimp only [H]; rw [if_neg (by norm_num)]; norm_num
    · intro t _
      dsimp only [H]
      split_ifs <;> simp [hβ_loop, hβPL_loop]

/-! ### Part 3C: Local sheet classification of spectra 4 around exceptional -/

private abbrev f60 : Fin (Nat.choose 4 2) := ⟨0, by decide⟩
private abbrev f61 : Fin (Nat.choose 4 2) := ⟨1, by decide⟩
private abbrev f62 : Fin (Nat.choose 4 2) := ⟨2, by decide⟩
private abbrev f63 : Fin (Nat.choose 4 2) := ⟨3, by decide⟩
private abbrev f64 : Fin (Nat.choose 4 2) := ⟨4, by decide⟩
private abbrev f65 : Fin (Nat.choose 4 2) := ⟨5, by decide⟩

private lemma pairFinset_four :
    pairFinset 4 =
      {((0 : Fin 4), (1 : Fin 4)), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
  decide

private lemma distances_four (x : Fin 4 → ℝ) :
    distances x =
      {arc (x 0) (x 1), arc (x 0) (x 2), arc (x 0) (x 3),
       arc (x 1) (x 2), arc (x 1) (x 3), arc (x 2) (x 3)} := by
  unfold distances
  change (pairFinset 4).val.map (fun ij => arc (x ij.1) (x ij.2)) = _
  rw [pairFinset_four]
  rfl

private lemma univ_fin6_map (d : Fin (Nat.choose 4 2) → ℝ) :
    (Finset.univ : Finset (Fin (Nat.choose 4 2))).val.map d =
      {d f60, d f61, d f62, d f63, d f64, d f65} := by
  have : (Finset.univ : Finset (Fin (Nat.choose 4 2))) = {f60, f61, f62, f63, f64, f65} := by decide
  rw [this]; rfl

private lemma multiset_perm6 (a b c d e f : ℝ) (h : [a, b, c, d, e, f].Perm [a, d, b, f, c, e]) :
    ({a, b, c, d, e, f} : Multiset ℝ) = {a, d, b, f, c, e} :=
  Multiset.coe_eq_coe.mpr h

private lemma exceptional_mem : exceptional ∈ spectra 4 := by
  refine ⟨?_, ![0, 1 / 12, 3 / 12, 7 / 12], ?_, ?_⟩
  · intro i j hij
    simp only [exceptional]
    have : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
    linarith
  · intro i; fin_cases i <;> simp <;> norm_num
  · rw [distances_four, univ_fin6_map]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, arc, exceptional,
      f60, f61, f62, f63, f64, f65]
    norm_num
    change ({(1 / 4 : ℝ), 5 / 12, 1 / 6, 1 / 2, 1 / 3} : Multiset ℝ) =
      {1 / 6, 1 / 4, 1 / 3, 5 / 12, 1 / 2}
    have hperm : [(1 / 4 : ℝ), 5 / 12, 1 / 6, 1 / 2, 1 / 3].Perm
        [1 / 6, 1 / 4, 1 / 3, 5 / 12, 1 / 2] := by
      trans [1 / 6, 1 / 4, 5 / 12, 1 / 2, 1 / 3]
      · exact List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)
      · apply List.Perm.cons
        apply List.Perm.cons
        exact List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)
    exact Multiset.coe_eq_coe.mpr hperm

private def Sheet1 (d : Fin (Nat.choose 4 2) → ℝ) : Prop :=
  d f62 = d f60 + d f61 ∧ d f60 + d f61 + d f63 + d f64 = 1 ∧
    d f65 = min (d f61 + d f63) (1 - (d f61 + d f63))

private def Sheet2 (d : Fin (Nat.choose 4 2) → ℝ) : Prop :=
  d f63 = d f60 + d f62 ∧ d f64 = d f61 + d f62 ∧
    d f65 = min (d f60 + d f61 + d f62) (1 - (d f60 + d f61 + d f62))

private lemma isClosed_Sheet1 : IsClosed {d : Fin (Nat.choose 4 2) → ℝ | Sheet1 d} := by
  have h1 : IsClosed {d : Fin (Nat.choose 4 2) → ℝ | d f62 = d f60 + d f61} :=
    isClosed_eq (continuous_apply f62) ((continuous_apply f60).add (continuous_apply f61))
  have h2 : IsClosed {d : Fin (Nat.choose 4 2) → ℝ | d f60 + d f61 + d f63 + d f64 = 1} :=
    isClosed_eq ((((continuous_apply f60).add (continuous_apply f61)).add
      (continuous_apply f63)).add (continuous_apply f64)) continuous_const
  have h3 : IsClosed {d : Fin (Nat.choose 4 2) → ℝ | d f65 = min (d f61 + d f63) (1 - (d f61 + d f63))} :=
    isClosed_eq (continuous_apply f65)
      (((continuous_apply f61).add (continuous_apply f63)).min
        (continuous_const.sub ((continuous_apply f61).add (continuous_apply f63))))
  exact h1.inter (h2.inter h3)

private lemma isClosed_Sheet2 : IsClosed {d : Fin (Nat.choose 4 2) → ℝ | Sheet2 d} := by
  have h1 : IsClosed {d : Fin (Nat.choose 4 2) → ℝ | d f63 = d f60 + d f62} :=
    isClosed_eq (continuous_apply f63) ((continuous_apply f60).add (continuous_apply f62))
  have h2 : IsClosed {d : Fin (Nat.choose 4 2) → ℝ | d f64 = d f61 + d f62} :=
    isClosed_eq (continuous_apply f64) ((continuous_apply f61).add (continuous_apply f62))
  have h3 : IsClosed {d : Fin (Nat.choose 4 2) → ℝ |
      d f65 = min (d f60 + d f61 + d f62) (1 - (d f60 + d f61 + d f62))} :=
    isClosed_eq (continuous_apply f65)
      ((((continuous_apply f60).add (continuous_apply f61)).add (continuous_apply f62)).min
        (continuous_const.sub (((continuous_apply f60).add (continuous_apply f61)).add
          (continuous_apply f62))))
  exact h1.inter (h2.inter h3)

private lemma multiset_rot4 (a b c e : ℝ) :
    ({min a (1 - a), min b (1 - b), min c (1 - c), min e (1 - e),
      min (a + b) (c + e), min (b + c) (e + a)} : Multiset ℝ) =
    {min b (1 - b), min c (1 - c), min e (1 - e), min a (1 - a),
      min (b + c) (e + a), min (c + e) (a + b)} := by
  have h1 : min (c + e) (a + b) = min (a + b) (c + e) := min_comm _ _
  rw [h1]
  have hp : [min a (1 - a), min b (1 - b), min c (1 - c), min e (1 - e),
      min (a + b) (c + e), min (b + c) (e + a)].Perm
      [min b (1 - b), min c (1 - c), min e (1 - e), min a (1 - a),
      min (b + c) (e + a), min (a + b) (c + e)] := by
    refine List.Perm.trans ?_ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.cons _ (List.Perm.swap _ _ _)))))
    exact List.Perm.trans (List.Perm.swap _ _ _)
      (List.Perm.cons _ (List.Perm.trans (List.Perm.swap _ _ _)
        (List.Perm.cons _ (List.Perm.swap _ _ _))))
  exact Multiset.coe_eq_coe.mpr hp

private lemma exceptional_f60 : exceptional f60 = 1 / 12 := by simp [exceptional, f60]
private lemma exceptional_f61 : exceptional f61 = 2 / 12 := by simp [exceptional, f61]; norm_num
private lemma exceptional_f62 : exceptional f62 = 3 / 12 := by simp [exceptional, f62]; norm_num
private lemma exceptional_f63 : exceptional f63 = 4 / 12 := by simp [exceptional, f63]; norm_num
private lemma exceptional_f64 : exceptional f64 = 5 / 12 := by simp [exceptional, f64]; norm_num
private lemma exceptional_f65 : exceptional f65 = 6 / 12 := by simp [exceptional, f65]; norm_num

private lemma near_exceptional_gt_half {d0 d1 d2 d3 d4 d5 a b c e : ℝ}
    (h0 : |d0 - 1 / 12| < 1 / 1000) (h1 : |d1 - 2 / 12| < 1 / 1000)
    (h2 : |d2 - 3 / 12| < 1 / 1000) (h3 : |d3 - 4 / 12| < 1 / 1000)
    (h4 : |d4 - 5 / 12| < 1 / 1000) (h5 : |d5 - 6 / 12| < 1 / 1000)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c + e = 1)
    (he_big : 1 / 2 < e)
    (hms : ({a, b, c, min e (1 - e), min (a + b) (c + e), min (b + c) (e + a)} : Multiset ℝ) =
      {d0, d1, d2, d3, d4, d5}) :
    d3 = d0 + d2 ∧ d4 = d1 + d2 ∧ d5 = min (d0 + d1 + d2) (1 - (d0 + d1 + d2)) := by
  rw [abs_lt] at h0 h1 h2 h3 h4 h5
  have hmin_e : min e (1 - e) = a + b + c := by
    rw [min_eq_right (by linarith)]; linarith
  have hmin_ab : min (a + b) (c + e) = a + b := min_eq_left (by linarith)
  have hmin_bc : min (b + c) (e + a) = b + c := min_eq_left (by linarith)
  rw [hmin_e, hmin_ab, hmin_bc] at hms
  have hms_sum : 3 * a + 4 * b + 3 * c = d0 + d1 + d2 + d3 + d4 + d5 := by
    have := congrArg Multiset.sum hms
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
    linarith
  have hd5_eq : a + b + c = d5 := by
    have hle1 : a + b + c ≤ d5 := by
      have hmem : a + b + c ∈ ({a, b, c, a + b + c, a + b, b + c} : Multiset ℝ) := by simp
      rw [hms] at hmem
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;> linarith only [h, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
    have hle2 : d5 ≤ a + b + c := by
      have hmem : d5 ∈ ({d0, d1, d2, d3, d4, d5} : Multiset ℝ) := by simp
      rw [← hms] at hmem
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;> linarith only [h, ha, hb, hc]
    linarith only [hle1, hle2]
  have hb_mem : b ∈ ({d0, d1, d2, d3, d4, d5} : Multiset ℝ) := by rw [← hms]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb_mem
  have hb_eq : b = d2 := by
    rcases hb_mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | linarith only [hms_sum, hd5_eq, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have ha_mem : a ∈ ({d0, d1, d2, d3, d4, d5} : Multiset ℝ) := by rw [← hms]; simp
  have hc_mem : c ∈ ({d0, d1, d2, d3, d4, d5} : Multiset ℝ) := by rw [← hms]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha_mem hc_mem
  have ha_ge : d0 ≤ a := by
    rcases ha_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hc_ge : d0 ≤ c := by
    rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have ha_small : a = d0 ∨ a = d1 := by
    rcases ha_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    all_goals linarith only [hd5_eq, hb_eq, hc_ge, h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hc_small : c = d0 ∨ c = d1 := by
    rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    all_goals linarith only [hd5_eq, hb_eq, ha_ge, h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hac : (a = d0 ∧ c = d1) ∨ (a = d1 ∧ c = d0) := by
    rcases ha_small with rfl | rfl <;> rcases hc_small with rfl | rfl
    · linarith only [hd5_eq, hb_eq, h0.1, h0.2, h2.1, h2.2, h5.1, h5.2]
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · linarith only [hd5_eq, hb_eq, h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]
  have hd3_eq : d3 = d0 + d2 := by
    have hmem : d0 + d2 ∈ ({d0, d1, d2, d3, d4, d5} : Multiset ℝ) := by
      rw [← hms]
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [hb_eq, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, true_or, or_true]
      · simp only [hb_eq, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (add_comm _ _)))))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h <;> linarith only [h, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hd4_eq : d4 = d1 + d2 := by
    have hmem : d1 + d2 ∈ ({d0, d1, d2, d3, d4, d5} : Multiset ℝ) := by
      rw [← hms]
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [hb_eq, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (add_comm _ _)))))
      · simp only [hb_eq, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, true_or, or_true]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h <;> linarith only [h, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hd5_sum : d5 = d0 + d1 + d2 := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith only [hd5_eq, hb_eq]
  refine ⟨hd3_eq, hd4_eq, ?_⟩
  rw [← hd5_sum, min_eq_left (by linarith only [hsum, hd5_eq, he_big])]

private lemma near_exceptional_le_half_pq {d0 d1 d2 d3 d4 d5 a b c e : ℝ}
    (h0 : |d0 - 1 / 12| < 1 / 1000) (h1 : |d1 - 2 / 12| < 1 / 1000)
    (h2 : |d2 - 3 / 12| < 1 / 1000) (h3 : |d3 - 4 / 12| < 1 / 1000)
    (h4 : |d4 - 5 / 12| < 1 / 1000) (h5 : |d5 - 6 / 12| < 1 / 1000)
    (hsum : a + b + c + e = 1)
    (hms : ({a, b, c, e, min (a + b) (c + e), min (b + c) (e + a)} : Multiset ℝ) =
      {d0, d1, d2, d3, d4, d5}) :
    ((min (a + b) (c + e) = d3 ∧ min (b + c) (e + a) = d4) ∨
      (min (a + b) (c + e) = d4 ∧ min (b + c) (e + a) = d3)) ∨
    ((min (a + b) (c + e) = d2 ∧ min (b + c) (e + a) = d5) ∨
      (min (a + b) (c + e) = d5 ∧ min (b + c) (e + a) = d2)) := by
  rw [abs_lt] at h0 h1 h2 h3 h4 h5
  set p := min (a + b) (c + e)
  set q := min (b + c) (e + a)
  have hms_sum : a + b + c + e + p + q = d0 + d1 + d2 + d3 + d4 + d5 := by
    have := congrArg Multiset.sum hms
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
    linarith
  have hpq_sum : p + q = d0 + d1 + d2 + d3 + d4 + d5 - 1 := by linarith
  have hp_mem : p ∈ ({d0, d1, d2, d3, d4, d5} : Multiset ℝ) := by rw [← hms]; simp
  have hq_mem : q ∈ ({d0, d1, d2, d3, d4, d5} : Multiset ℝ) := by rw [← hms]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp_mem hq_mem
  rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq_mem with hq | hq | hq | hq | hq | hq <;>
    first
      | exact Or.inl (Or.inl ⟨rfl, hq⟩)
      | exact Or.inl (Or.inr ⟨rfl, hq⟩)
      | exact Or.inr (Or.inl ⟨rfl, hq⟩)
      | exact Or.inr (Or.inr ⟨rfl, hq⟩)
      | linarith

private lemma near_exceptional_le_half_2a {d0 d1 d2 d3 d4 d5 a b c e : ℝ}
    (h0 : |d0 - 1 / 12| < 1 / 1000) (h1 : |d1 - 2 / 12| < 1 / 1000)
    (h2 : |d2 - 3 / 12| < 1 / 1000) (h3 : |d3 - 4 / 12| < 1 / 1000)
    (h4 : |d4 - 5 / 12| < 1 / 1000) (h5 : |d5 - 6 / 12| < 1 / 1000)
    (hsum : a + b + c + e = 1) (hae : a ≤ e) (hbe : b ≤ e) (hce : c ≤ e)
    (he_le : e ≤ 1 / 2)
    (hms : ({a, b, c, e, min (a + b) (c + e), min (b + c) (e + a)} : Multiset ℝ) =
      {d0, d1, d2, d3, d4, d5})
    (h2a : (min (a + b) (c + e) = d3 ∧ min (b + c) (e + a) = d4) ∨
      (min (a + b) (c + e) = d4 ∧ min (b + c) (e + a) = d3)) :
    d3 = d0 + d2 ∧ d4 = d1 + d2 ∧ d5 = min (d0 + d1 + d2) (1 - (d0 + d1 + d2)) := by
  rw [abs_lt] at h0 h1 h2 h3 h4 h5
  set p := min (a + b) (c + e)
  set q := min (b + c) (e + a)
  have hrem : ({a, b, c, e} : Multiset ℝ) = {d0, d1, d2, d5} := by
    have h1' : ({a, b, c, e} : Multiset ℝ) + {p, q} = {d0, d1, d2, d5} + {d3, d4} := by
      have hL : ({a, b, c, e} : Multiset ℝ) + {p, q} = {a, b, c, e, p, q} := by
        show (↑[a, b, c, e] : Multiset ℝ) + ↑[p, q] = ↑[a, b, c, e, p, q]
        rw [Multiset.coe_add]; rfl
      have hR : ({d0, d1, d2, d5} : Multiset ℝ) + {d3, d4} = {d0, d1, d2, d3, d4, d5} := by
        show (↑[d0, d1, d2, d5] : Multiset ℝ) + ↑[d3, d4] = ↑[d0, d1, d2, d3, d4, d5]
        rw [Multiset.coe_add]; apply Multiset.coe_eq_coe.mpr
        exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
          ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))))
      rw [hL, hR, hms]
    have hpq_ms : ({p, q} : Multiset ℝ) = {d3, d4} := by
      rcases h2a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap p q 0
    rw [hpq_ms] at h1'
    exact add_right_cancel h1'
  have he_eq : e = d5 := by
    have h1' : e ∈ ({d0, d1, d2, d5} : Multiset ℝ) := by rw [← hrem]; simp
    have h2' : d5 ∈ ({a, b, c, e} : Multiset ℝ) := by rw [hrem]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1' h2'
    rcases h1' with h1' | h1' | h1' | h1' <;> rcases h2' with h2' | h2' | h2' | h2' <;> linarith
  have hrem3 : ({a, b, c} : Multiset ℝ) = {d0, d1, d2} := by
    have h1' : ({a, b, c} : Multiset ℝ) + {e} = {d0, d1, d2} + {d5} := by
      have hL : ({a, b, c} : Multiset ℝ) + {e} = {a, b, c, e} := by
        show (↑[a, b, c] : Multiset ℝ) + ↑[e] = ↑[a, b, c, e]; rw [Multiset.coe_add]; rfl
      have hR : ({d0, d1, d2} : Multiset ℝ) + {d5} = {d0, d1, d2, d5} := by
        show (↑[d0, d1, d2] : Multiset ℝ) + ↑[d5] = ↑[d0, d1, d2, d5]; rw [Multiset.coe_add]; rfl
      rw [hL, hR, hrem]
    rw [he_eq] at h1'
    exact add_right_cancel h1'
  have hlb_abc : ∀ r ∈ ({a, b, c} : Multiset ℝ), d0 ≤ r := by
    intro r hr; rw [hrem3] at hr
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> linarith
  have ha_lb : d0 ≤ a := hlb_abc a (by simp)
  have hc_lb : d0 ≤ c := hlb_abc c (by simp)
  have hp_eq : p = a + b := min_eq_left (by linarith)
  have hq_eq : q = b + c := min_eq_left (by linarith)
  have hb_eq : b = d2 := by
    have hsum_pq : p + q = d3 + d4 := by rcases h2a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have hb_mem : b ∈ ({d0, d1, d2} : Multiset ℝ) := by rw [← hrem3]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb_mem
    rcases hb_mem with rfl | rfl | rfl <;> first | rfl | linarith
  have hrem2 : ({a, c} : Multiset ℝ) = {d0, d1} := by
    have h1' : ({a, c} : Multiset ℝ) + {b} = {d0, d1} + {d2} := by
      have hL : ({a, c} : Multiset ℝ) + {b} = {a, b, c} := by
        show (↑[a, c] : Multiset ℝ) + ↑[b] = ↑[a, b, c]
        rw [Multiset.coe_add]; exact Multiset.coe_eq_coe.mpr (List.Perm.cons _ (List.Perm.swap _ _ _))
      have hR : ({d0, d1} : Multiset ℝ) + {d2} = {d0, d1, d2} := by
        show (↑[d0, d1] : Multiset ℝ) + ↑[d2] = ↑[d0, d1, d2]; rw [Multiset.coe_add]; rfl
      rw [hL, hR, hrem3]
    rw [hb_eq] at h1'
    exact add_right_cancel h1'
  have hac : (a = d0 ∧ c = d1) ∨ (a = d1 ∧ c = d0) := by
    have ha' : a ∈ ({d0, d1} : Multiset ℝ) := by rw [← hrem2]; simp
    have hc' : c ∈ ({d0, d1} : Multiset ℝ) := by rw [← hrem2]; simp
    have hsum2 := congrArg Multiset.sum hrem2
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum2
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha' hc'
    rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
      first | left; exact ⟨rfl, rfl⟩ | right; exact ⟨rfl, rfl⟩ | linarith
  have hd3_eq : d3 = d0 + d2 := by
    rcases h2a with ⟨hp3, hq4⟩ | ⟨hp4, hq3⟩ <;>
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hd4_eq : d4 = d1 + d2 := by
    rcases h2a with ⟨hp3, hq4⟩ | ⟨hp4, hq3⟩ <;>
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hd5_eq : d5 = min (d0 + d1 + d2) (1 - (d0 + d1 + d2)) := by
    have hsum3 : d0 + d1 + d2 = 1 - d5 := by
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    rw [hsum3]
    have : 1 - (1 - d5) = d5 := by ring
    rw [this, min_eq_right (by linarith)]
  exact ⟨hd3_eq, hd4_eq, hd5_eq⟩

private lemma near_exceptional_le_half_2b {d0 d1 d2 d3 d4 d5 a b c e : ℝ}
    (h0 : |d0 - 1 / 12| < 1 / 1000) (h1 : |d1 - 2 / 12| < 1 / 1000)
    (h2 : |d2 - 3 / 12| < 1 / 1000) (h3 : |d3 - 4 / 12| < 1 / 1000)
    (h4 : |d4 - 5 / 12| < 1 / 1000) (h5 : |d5 - 6 / 12| < 1 / 1000)
    (hsum : a + b + c + e = 1) (hae : a ≤ e) (hbe : b ≤ e) (hce : c ≤ e)
    (hms : ({a, b, c, e, min (a + b) (c + e), min (b + c) (e + a)} : Multiset ℝ) =
      {d0, d1, d2, d3, d4, d5})
    (h2b : (min (a + b) (c + e) = d2 ∧ min (b + c) (e + a) = d5) ∨
      (min (a + b) (c + e) = d5 ∧ min (b + c) (e + a) = d2)) :
    d2 = d0 + d1 ∧ d0 + d1 + d3 + d4 = 1 ∧ d5 = min (d1 + d3) (1 - (d1 + d3)) := by
  rw [abs_lt] at h0 h1 h2 h3 h4 h5
  set p := min (a + b) (c + e)
  set q := min (b + c) (e + a)
  have hrem : ({a, b, c, e} : Multiset ℝ) = {d0, d1, d3, d4} := by
    have h1' : ({a, b, c, e} : Multiset ℝ) + {p, q} = {d0, d1, d3, d4} + {d2, d5} := by
      have hL : ({a, b, c, e} : Multiset ℝ) + {p, q} = {a, b, c, e, p, q} := by
        show (↑[a, b, c, e] : Multiset ℝ) + ↑[p, q] = ↑[a, b, c, e, p, q]
        rw [Multiset.coe_add]; rfl
      have hR : ({d0, d1, d3, d4} : Multiset ℝ) + {d2, d5} = {d0, d1, d2, d3, d4, d5} := by
        show (↑[d0, d1, d3, d4] : Multiset ℝ) + ↑[d2, d5] = ↑[d0, d1, d2, d3, d4, d5]
        rw [Multiset.coe_add]; apply Multiset.coe_eq_coe.mpr
        exact List.Perm.cons _ (List.Perm.cons _
          ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)))
      rw [hL, hR, hms]
    have hpq_ms : ({p, q} : Multiset ℝ) = {d2, d5} := by
      rcases h2b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap p q 0
    rw [hpq_ms] at h1'
    exact add_right_cancel h1'
  have hsum4 : d0 + d1 + d3 + d4 = 1 := by
    have := congrArg Multiset.sum hrem
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
    linarith
  have he_eq : e = d4 := by
    have h1' : e ∈ ({d0, d1, d3, d4} : Multiset ℝ) := by rw [← hrem]; simp
    have h2' : d4 ∈ ({a, b, c, e} : Multiset ℝ) := by rw [hrem]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1' h2'
    rcases h1' with h1' | h1' | h1' | h1' <;> rcases h2' with h2' | h2' | h2' | h2' <;> linarith
  have hrem3 : ({a, b, c} : Multiset ℝ) = {d0, d1, d3} := by
    have h1' : ({a, b, c} : Multiset ℝ) + {e} = {d0, d1, d3} + {d4} := by
      have hL : ({a, b, c} : Multiset ℝ) + {e} = {a, b, c, e} := by
        show (↑[a, b, c] : Multiset ℝ) + ↑[e] = ↑[a, b, c, e]; rw [Multiset.coe_add]; rfl
      have hR : ({d0, d1, d3} : Multiset ℝ) + {d4} = {d0, d1, d3, d4} := by
        show (↑[d0, d1, d3] : Multiset ℝ) + ↑[d4] = ↑[d0, d1, d3, d4]; rw [Multiset.coe_add]; rfl
      rw [hL, hR, hrem]
    rw [he_eq] at h1'
    exact add_right_cancel h1'
  have ha' : a ∈ ({d0, d1, d3} : Multiset ℝ) := by rw [← hrem3]; simp
  have hb' : b ∈ ({d0, d1, d3} : Multiset ℝ) := by rw [← hrem3]; simp
  have hc' : c ∈ ({d0, d1, d3} : Multiset ℝ) := by rw [← hrem3]; simp
  have hsum3 : a + b + c = d0 + d1 + d3 := by
    have := congrArg Multiset.sum hrem3
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this; linarith
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha' hb' hc'
  have hb_eq : b = d1 := by
    have hp_le : p ≤ a + b := min_le_left _ _
    have hq_le : q ≤ b + c := min_le_left _ _
    have hpq_sum : p + q = d2 + d5 := by rcases h2b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    rcases hb' with hb' | hb' | hb'
    · linarith only [hb', hsum3, hp_le, hq_le, hpq_sum, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]
    · exact hb'
    · have ha_ge : d0 ≤ a := by rcases ha' with h | h | h <;> linarith only [h, h0.1, h0.2, h1.1, h1.2, h3.1, h3.2]
      have hc_ge : d0 ≤ c := by rcases hc' with h | h | h <;> linarith only [h, h0.1, h0.2, h1.1, h1.2, h3.1, h3.2]
      have hp_big : 4 / 12 < p := lt_min (by linarith only [hb', ha_ge, h0.1, h3.1]) (by linarith only [he_eq, hc_ge, h0.1, h4.1])
      have hq_big : 4 / 12 < q := lt_min (by linarith only [hb', hc_ge, h0.1, h3.1]) (by linarith only [he_eq, ha_ge, h0.1, h4.1])
      rcases h2b with ⟨hp2, _⟩ | ⟨_, hq2⟩
      · linarith only [hp_big, hp2, h2.2]
      · linarith only [hq_big, hq2, h2.2]
  have habc : b = d1 ∧ ((a = d0 ∧ c = d3) ∨ (a = d3 ∧ c = d0)) := by
    refine ⟨hb_eq, ?_⟩
    rcases ha' with ha0 | ha1 | ha3 <;> rcases hc' with hc0 | hc1 | hc3
    · linarith only [ha0, hc0, hb_eq, hsum3, h0.1, h0.2, h3.1, h3.2]
    · linarith only [ha0, hc1, hb_eq, hsum3, h0.1, h0.2, h1.1, h1.2, h3.1, h3.2]
    · exact Or.inl ⟨ha0, hc3⟩
    · linarith only [ha1, hc0, hb_eq, hsum3, h0.1, h0.2, h1.1, h1.2, h3.1, h3.2]
    · linarith only [ha1, hc1, hb_eq, hsum3, h0.1, h0.2, h1.1, h1.2, h3.1, h3.2]
    · linarith only [ha1, hc3, hb_eq, hsum3, h0.1, h0.2, h1.1, h1.2, h3.1, h3.2]
    · exact Or.inr ⟨ha3, hc0⟩
    · linarith only [ha3, hc1, hb_eq, hsum3, h0.1, h0.2, h1.1, h1.2, h3.1, h3.2]
    · linarith only [ha3, hc3, hb_eq, hsum3, h0.1, h0.2, h3.1, h3.2]
  rcases habc with ⟨hb1, ⟨ha0, hc3⟩ | ⟨ha3, hc0⟩⟩
  · have hp_val : p = d0 + d1 := by
      dsimp only [p]; rw [ha0, hb1, hc3, he_eq]; exact min_eq_left (by linarith only [h0.2, h1.2, h3.1, h4.1])
    have hq_val : q = min (d1 + d3) (1 - (d1 + d3)) := by
      dsimp only [q]; rw [hb1, hc3, he_eq, ha0]; congr 1; linarith only [hsum4]
    rcases h2b with ⟨hp2, hq5⟩ | ⟨hp5, hq2⟩
    · exact ⟨by linarith only [hp_val, hp2], hsum4, by linarith only [hq_val, hq5]⟩
    · linarith only [hp_val, hp5, h0.2, h1.2, h5.1]
  · have hq_val : q = d0 + d1 := by
      dsimp only [q]; rw [hb1, hc0, ha3, he_eq, min_eq_left (by linarith only [h0.2, h1.2, h3.1, h4.1])]; ring
    have hp_val : p = min (d1 + d3) (1 - (d1 + d3)) := by
      dsimp only [p]; rw [ha3, hb1, hc0, he_eq]; congr 1 <;> linarith only [hsum4]
    rcases h2b with ⟨hp2, hq5⟩ | ⟨hp5, hq2⟩
    · linarith only [hq_val, hq5, h0.2, h1.2, h5.1]
    · exact ⟨by linarith only [hq_val, hq2], hsum4, by linarith only [hp_val, hp5]⟩

private lemma near_exceptional_mem_sheets {d : Fin (Nat.choose 4 2) → ℝ}
    (hd : d ∈ spectra 4)
    (hclose : ∀ i : Fin (Nat.choose 4 2), |d i - exceptional i| < 1 / 1000) :
    Sheet1 d ∨ Sheet2 d := by
  have h0 : |d f60 - 1 / 12| < 1 / 1000 := by rw [← exceptional_f60]; exact hclose f60
  have h1 : |d f61 - 2 / 12| < 1 / 1000 := by rw [← exceptional_f61]; exact hclose f61
  have h2 : |d f62 - 3 / 12| < 1 / 1000 := by rw [← exceptional_f62]; exact hclose f62
  have h3 : |d f63 - 4 / 12| < 1 / 1000 := by rw [← exceptional_f63]; exact hclose f63
  have h4 : |d f64 - 5 / 12| < 1 / 1000 := by rw [← exceptional_f64]; exact hclose f64
  have h5 : |d f65 - 6 / 12| < 1 / 1000 := by rw [← exceptional_f65]; exact hclose f65
  rcases hd with ⟨_, x, hx_icc, hdist⟩
  let σ := Tuple.sort x
  let y := x ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hy_icc : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i => hx_icc (σ i)
  have hdist_y : distances y = {d f60, d f61, d f62, d f63, d f64, d f65} := by
    rw [distances_comp_equiv x σ, hdist, univ_fin6_map]
  let g0 := y 1 - y 0
  let g1 := y 2 - y 1
  let g2 := y 3 - y 2
  let g3 := 1 - (y 3 - y 0)
  have hg0 : 0 ≤ g0 := sub_nonneg.mpr (hy_mono (show (0 : Fin 4) ≤ 1 by decide))
  have hg1 : 0 ≤ g1 := sub_nonneg.mpr (hy_mono (show (1 : Fin 4) ≤ 2 by decide))
  have hg2 : 0 ≤ g2 := sub_nonneg.mpr (hy_mono (show (2 : Fin 4) ≤ 3 by decide))
  have hg3 : 0 ≤ g3 := by linarith [(hy_icc 0).1, (hy_icc 3).2]
  have hg_sum : g0 + g1 + g2 + g3 = 1 := by simp only [g0, g1, g2, g3]; ring
  have hdist_gaps : ({min g0 (1 - g0), min g1 (1 - g1), min g2 (1 - g2), min g3 (1 - g3),
      min (g0 + g1) (g2 + g3), min (g1 + g2) (g3 + g0)} : Multiset ℝ) =
      {d f60, d f61, d f62, d f63, d f64, d f65} := by
    rw [← hdist_y, distances_four]
    have ha01 : arc (y 0) (y 1) = min g0 (1 - g0) := by
      simp only [arc, g0]; rw [abs_sub_comm, abs_of_nonneg hg0]
    have ha12 : arc (y 1) (y 2) = min g1 (1 - g1) := by
      simp only [arc, g1]; rw [abs_sub_comm, abs_of_nonneg hg1]
    have ha23 : arc (y 2) (y 3) = min g2 (1 - g2) := by
      simp only [arc, g2]; rw [abs_sub_comm, abs_of_nonneg hg2]
    have ha03 : arc (y 0) (y 3) = min g3 (1 - g3) := by
      have hle : y 0 ≤ y 3 := hy_mono (show (0 : Fin 4) ≤ 3 by decide)
      simp only [arc, g3]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), min_comm]
      congr 1; ring
    have ha02 : arc (y 0) (y 2) = min (g0 + g1) (g2 + g3) := by
      have hle : y 0 ≤ y 2 := hy_mono (show (0 : Fin 4) ≤ 2 by decide)
      simp only [arc, g0, g1, g2, g3]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      congr 1 <;> ring
    have ha13 : arc (y 1) (y 3) = min (g1 + g2) (g3 + g0) := by
      have hle : y 1 ≤ y 3 := hy_mono (show (1 : Fin 4) ≤ 3 by decide)
      simp only [arc, g0, g1, g2, g3]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      congr 1 <;> ring
    rw [ha01, ha02, ha03, ha12, ha13, ha23]
    have hp : [min g0 (1 - g0), min g1 (1 - g1), min g2 (1 - g2), min g3 (1 - g3),
        min (g0 + g1) (g2 + g3), min (g1 + g2) (g3 + g0)].Perm
        [min g0 (1 - g0), min (g0 + g1) (g2 + g3), min g3 (1 - g3), min g1 (1 - g1),
        min (g1 + g2) (g3 + g0), min g2 (1 - g2)] := by
      apply List.Perm.cons
      trans [min (g0 + g1) (g2 + g3), min g1 (1 - g1), min g2 (1 - g2), min g3 (1 - g3), min (g1 + g2) (g3 + g0)]
      · exact List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
          (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _))
      · apply List.Perm.cons
        trans [min g3 (1 - g3), min g1 (1 - g1), min g2 (1 - g2), min (g1 + g2) (g3 + g0)]
        · exact List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)
        · apply List.Perm.cons
          apply List.Perm.cons
          exact List.Perm.swap _ _ _
    exact Multiset.coe_eq_coe.mpr hp
  have hrot : ∃ a b c e : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧
      a + b + c + e = 1 ∧ a ≤ e ∧ b ≤ e ∧ c ≤ e ∧
      ({min a (1 - a), min b (1 - b), min c (1 - c), min e (1 - e),
        min (a + b) (c + e), min (b + c) (e + a)} : Multiset ℝ) =
        {d f60, d f61, d f62, d f63, d f64, d f65} := by
    by_cases h3max : g0 ≤ g3 ∧ g1 ≤ g3 ∧ g2 ≤ g3
    · exact ⟨g0, g1, g2, g3, hg0, hg1, hg2, hg3, hg_sum, h3max.1, h3max.2.1, h3max.2.2, hdist_gaps⟩
    · by_cases h0max : g1 ≤ g0 ∧ g2 ≤ g0 ∧ g3 ≤ g0
      · exact ⟨g1, g2, g3, g0, hg1, hg2, hg3, hg0, by linarith, h0max.1, h0max.2.1, h0max.2.2,
          (multiset_rot4 g0 g1 g2 g3).symm.trans hdist_gaps⟩
      · by_cases h1max : g2 ≤ g1 ∧ g3 ≤ g1 ∧ g0 ≤ g1
        · refine ⟨g2, g3, g0, g1, hg2, hg3, hg0, hg1, by linarith, h1max.1, h1max.2.1, h1max.2.2, ?_⟩
          exact ((multiset_rot4 g1 g2 g3 g0).symm.trans (multiset_rot4 g0 g1 g2 g3).symm).trans hdist_gaps
        · have h2max : g3 ≤ g2 ∧ g0 ≤ g2 ∧ g1 ≤ g2 := by
            push Not at h3max h0max h1max
            constructor
            · by_contra hlt; push Not at hlt
              have := le_total g0 g1
              rcases this with h01 | h10
              · by_cases h13 : g1 ≤ g3
                · have h03 : g0 ≤ g3 := le_trans h01 h13
                  exact absurd (le_of_lt hlt) (not_le.mpr (h3max h03 h13))
                · have h31 : g3 ≤ g1 := le_of_not_ge h13
                  have h21 : g2 ≤ g1 := le_trans (le_of_lt hlt) h31
                  exact absurd h01 (not_le.mpr (h1max h21 h31))
              · by_cases h03 : g0 ≤ g3
                · have h13 : g1 ≤ g3 := le_trans h10 h03
                  exact absurd (le_of_lt hlt) (not_le.mpr (h3max h03 h13))
                · have h30 : g3 ≤ g0 := le_of_not_ge h03
                  have h20 : g2 ≤ g0 := le_trans (le_of_lt hlt) h30
                  exact absurd h30 (not_le.mpr (h0max h10 h20))
            · constructor
              · by_contra hlt; push Not at hlt
                by_cases h10 : g1 ≤ g0
                · by_cases h30 : g3 ≤ g0
                  · exact absurd h30 (not_le.mpr (h0max h10 (le_of_lt hlt)))
                  · have h03 : g0 ≤ g3 := le_of_not_ge h30
                    exact absurd (le_trans (le_of_lt hlt) h03) (not_le.mpr (h3max h03 (le_trans h10 h03)))
                · have h01 : g0 ≤ g1 := le_of_not_ge h10
                  by_cases h31 : g3 ≤ g1
                  · exact absurd h01 (not_le.mpr (h1max (le_trans (le_of_lt hlt) h01) h31))
                  · have h13 : g1 ≤ g3 := le_of_not_ge h31
                    exact absurd (le_trans (le_of_lt hlt) (le_trans h01 h13))
                      (not_le.mpr (h3max (le_trans h01 h13) h13))
              · by_contra hlt; push Not at hlt
                by_cases h01 : g0 ≤ g1
                · by_cases h31 : g3 ≤ g1
                  · exact absurd h01 (not_le.mpr (h1max (le_of_lt hlt) h31))
                  · have h13 : g1 ≤ g3 := le_of_not_ge h31
                    exact absurd (le_trans (le_of_lt hlt) h13)
                      (not_le.mpr (h3max (le_trans h01 h13) h13))
                · have h10 : g1 ≤ g0 := le_of_not_ge h01
                  by_cases h30 : g3 ≤ g0
                  · exact absurd h30 (not_le.mpr (h0max h10 (le_trans (le_of_lt hlt) h10)))
                  · have h03 : g0 ≤ g3 := le_of_not_ge h30
                    exact absurd (le_trans (le_of_lt hlt) (le_trans h10 h03))
                      (not_le.mpr (h3max h03 (le_trans h10 h03)))
          refine ⟨g3, g0, g1, g2, hg3, hg0, hg1, hg2, by linarith, h2max.1, h2max.2.1, h2max.2.2, ?_⟩
          exact (((multiset_rot4 g2 g3 g0 g1).symm.trans (multiset_rot4 g1 g2 g3 g0).symm).trans
            (multiset_rot4 g0 g1 g2 g3).symm).trans hdist_gaps
  rcases hrot with ⟨a, b, c, e, ha, hb, hc, he, hsum, hae, hbe, hce, hms⟩
  have hmin_a : min a (1 - a) = a := min_eq_left (by linarith)
  have hmin_b : min b (1 - b) = b := min_eq_left (by linarith)
  have hmin_c : min c (1 - c) = c := min_eq_left (by linarith)
  rw [hmin_a, hmin_b, hmin_c] at hms
  by_cases he_big : 1 / 2 < e
  · exact Or.inr (near_exceptional_gt_half h0 h1 h2 h3 h4 h5 ha hb hc hsum he_big hms)
  · push Not at he_big
    have hmin_e : min e (1 - e) = e := min_eq_left (by linarith)
    rw [hmin_e] at hms
    rcases near_exceptional_le_half_pq h0 h1 h2 h3 h4 h5 hsum hms with h2a | h2b
    · exact Or.inr (near_exceptional_le_half_2a h0 h1 h2 h3 h4 h5 hsum hae hbe hce he_big hms h2a)
    · exact Or.inl (near_exceptional_le_half_2b h0 h1 h2 h3 h4 h5 hsum hae hbe hce hms h2b)

/-! ### Part 3D: Continuous S¹ map on punctured neighborhood, explicit loop, and contradiction -/

private lemma continuousOn_of_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s A B : Set X} {f : X → Y} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : s ⊆ A ∪ B)
    (hfA : ContinuousOn f (s ∩ A)) (hfB : ContinuousOn f (s ∩ B)) :
    ContinuousOn f s := by
  intro x hx
  have hsub : s = (s ∩ A) ∪ (s ∩ B) := by
    ext y; simp only [Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun hy => (hcov hy).imp (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩),
      fun h => h.elim And.left And.left⟩
  rw [hsub]
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · exact (hfA x ⟨hx, hxA⟩).union (hfB x ⟨hx, hxB⟩)
    · have hnhds : s ∩ A ∈ nhdsWithin x ((s ∩ A) ∪ (s ∩ B)) := by
        rw [mem_nhdsWithin]
        refine ⟨Bᶜ, hB.isOpen_compl, hxB, ?_⟩
        rintro y ⟨hy1, hy2 | hy2⟩
        · exact hy2
        · exact absurd hy2.2 hy1
      exact (hfA x ⟨hx, hxA⟩).mono_of_mem_nhdsWithin hnhds
  · have hxB : x ∈ B := (hcov hx).resolve_left hxA
    have hnhds : s ∩ B ∈ nhdsWithin x ((s ∩ A) ∪ (s ∩ B)) := by
      rw [mem_nhdsWithin]
      refine ⟨Aᶜ, hA.isOpen_compl, hxA, ?_⟩
      rintro y ⟨hy1, hy2 | hy2⟩
      · exact absurd hy2.2 hy1
      · exact hy2
    exact (hfB x ⟨hx, hxB⟩).mono_of_mem_nhdsWithin hnhds

private noncomputable def g1 (d : Fin (Nat.choose 4 2) → ℝ) : ℂ :=
  let δ0 := d f60 - 1 / 12
  let δ1 := d f61 - 2 / 12
  let δ3 := d f63 - 4 / 12
  Complex.exp (((Real.pi / 2 * (1 - (δ0 - δ1 + δ3) /
    Real.sqrt (3 * (δ0 ^ 2 + δ1 ^ 2 + δ3 ^ 2)))) : ℝ) * Complex.I)

private noncomputable def g2 (d : Fin (Nat.choose 4 2) → ℝ) : ℂ :=
  let δ0 := d f60 - 1 / 12
  let δ1 := d f61 - 2 / 12
  let δ2 := d f62 - 3 / 12
  Complex.exp ((-(Real.pi / 2 * (1 - (δ0 - δ1) /
    Real.sqrt (2 * (δ0 ^ 2 + δ1 ^ 2 + δ2 ^ 2)))) : ℝ) * Complex.I)

private noncomputable def gMap (d : Fin (Nat.choose 4 2) → ℝ) : ℂ :=
  by classical exact if Sheet1 d then g1 d else g2 d

private lemma norm_gMap (d : Fin (Nat.choose 4 2) → ℝ) : ‖gMap d‖ = 1 := by
  classical
  dsimp only [gMap, g1, g2]
  split_ifs <;> exact Complex.norm_exp_ofReal_mul_I _

private lemma sheet1_denom_pos {d : Fin (Nat.choose 4 2) → ℝ}
    (hs1 : Sheet1 d) (hne : d ≠ exceptional) :
    0 < Real.sqrt (3 * ((d f60 - 1 / 12) ^ 2 + (d f61 - 2 / 12) ^ 2 + (d f63 - 4 / 12) ^ 2)) := by
  apply Real.sqrt_pos.mpr
  by_contra hle
  push Not at hle
  have h0 : d f60 - 1 / 12 = 0 := by nlinarith [sq_nonneg (d f60 - 1 / 12), sq_nonneg (d f61 - 2 / 12), sq_nonneg (d f63 - 4 / 12)]
  have h1 : d f61 - 2 / 12 = 0 := by nlinarith [sq_nonneg (d f60 - 1 / 12), sq_nonneg (d f61 - 2 / 12), sq_nonneg (d f63 - 4 / 12)]
  have h3 : d f63 - 4 / 12 = 0 := by nlinarith [sq_nonneg (d f60 - 1 / 12), sq_nonneg (d f61 - 2 / 12), sq_nonneg (d f63 - 4 / 12)]
  rcases hs1 with ⟨hs2, hs4, hs5⟩
  apply hne
  funext i
  fin_cases i
  · rw [show (⟨0, _⟩ : Fin (Nat.choose 4 2)) = f60 from rfl, exceptional_f60]; linarith
  · rw [show (⟨1, _⟩ : Fin (Nat.choose 4 2)) = f61 from rfl, exceptional_f61]; linarith
  · rw [show (⟨2, _⟩ : Fin (Nat.choose 4 2)) = f62 from rfl, exceptional_f62]; linarith
  · rw [show (⟨3, _⟩ : Fin (Nat.choose 4 2)) = f63 from rfl, exceptional_f63]; linarith
  · rw [show (⟨4, _⟩ : Fin (Nat.choose 4 2)) = f64 from rfl, exceptional_f64]; linarith
  · rw [show (⟨5, _⟩ : Fin (Nat.choose 4 2)) = f65 from rfl, exceptional_f65, hs5]
    have hsum : d f61 + d f63 = 1 / 2 := by linarith
    rw [hsum]; norm_num

private lemma sheet2_denom_pos {d : Fin (Nat.choose 4 2) → ℝ}
    (hs2 : Sheet2 d) (hne : d ≠ exceptional) :
    0 < Real.sqrt (2 * ((d f60 - 1 / 12) ^ 2 + (d f61 - 2 / 12) ^ 2 + (d f62 - 3 / 12) ^ 2)) := by
  apply Real.sqrt_pos.mpr
  by_contra hle
  push Not at hle
  have h0 : d f60 - 1 / 12 = 0 := by nlinarith [sq_nonneg (d f60 - 1 / 12), sq_nonneg (d f61 - 2 / 12), sq_nonneg (d f62 - 3 / 12)]
  have h1 : d f61 - 2 / 12 = 0 := by nlinarith [sq_nonneg (d f60 - 1 / 12), sq_nonneg (d f61 - 2 / 12), sq_nonneg (d f62 - 3 / 12)]
  have h2 : d f62 - 3 / 12 = 0 := by nlinarith [sq_nonneg (d f60 - 1 / 12), sq_nonneg (d f61 - 2 / 12), sq_nonneg (d f62 - 3 / 12)]
  rcases hs2 with ⟨hs3, hs4, hs5⟩
  apply hne
  funext i
  fin_cases i
  · rw [show (⟨0, _⟩ : Fin (Nat.choose 4 2)) = f60 from rfl, exceptional_f60]; linarith
  · rw [show (⟨1, _⟩ : Fin (Nat.choose 4 2)) = f61 from rfl, exceptional_f61]; linarith
  · rw [show (⟨2, _⟩ : Fin (Nat.choose 4 2)) = f62 from rfl, exceptional_f62]; linarith
  · rw [show (⟨3, _⟩ : Fin (Nat.choose 4 2)) = f63 from rfl, exceptional_f63]; linarith
  · rw [show (⟨4, _⟩ : Fin (Nat.choose 4 2)) = f64 from rfl, exceptional_f64]; linarith
  · rw [show (⟨5, _⟩ : Fin (Nat.choose 4 2)) = f65 from rfl, exceptional_f65, hs5]
    have hsum : d f60 + d f61 + d f62 = 1 / 2 := by linarith
    rw [hsum]; norm_num

private lemma g1_eq_g2_on_inter {d : Fin (Nat.choose 4 2) → ℝ}
    (hs1 : Sheet1 d) (hs2 : Sheet2 d) (hne : d ≠ exceptional) :
    g1 d = g2 d := by
  have h1a := hs1.1
  have h1b := hs1.2.1
  have h2a := hs2.1
  have h2b := hs2.2.1
  set t := d f60 - 1 / 12 with ht_def
  have hδ1 : d f61 - 2 / 12 = -t := by linarith
  have hδ2 : d f62 - 3 / 12 = 0 := by linarith
  have hδ3 : d f63 - 4 / 12 = t := by linarith
  have ht0 : t ≠ 0 := by
    intro ht
    have hpos := sheet2_denom_pos hs2 hne
    rw [show d f60 - 1 / 12 = 0 from ht, show d f61 - 2 / 12 = 0 by linarith, hδ2] at hpos
    norm_num at hpos
  dsimp only [g1, g2]
  rw [← ht_def, hδ1, hδ2, hδ3]
  have hsq1 : 3 * (t ^ 2 + (-t) ^ 2 + t ^ 2) = (3 * |t|) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  have hsq2 : 2 * (t ^ 2 + (-t) ^ 2 + 0 ^ 2) = (2 * |t|) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  rw [hsq1, hsq2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hnum1 : t - -t + t = 3 * t := by ring
  have hnum2 : t - -t = 2 * t := by ring
  rw [hnum1, hnum2]
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · rw [abs_of_neg hlt]
    have hr1 : 3 * t / (3 * -t) = -1 := by
      have : 3 * -t ≠ 0 := by linarith
      field_simp
    have hr2 : 2 * t / (2 * -t) = -1 := by
      have : 2 * -t ≠ 0 := by linarith
      field_simp
    rw [hr1, hr2]
    have hL : (Real.pi / 2 * (1 - (-1 : ℝ)) : ℝ) = Real.pi := by ring
    change Complex.exp (((Real.pi / 2 * (1 - (-1 : ℝ)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(Real.pi / 2 * (1 - (-1 : ℝ))) : ℝ) : ℂ) * Complex.I)
    rw [hL]
    simp only [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  · rw [abs_of_pos hgt]
    have hr1 : 3 * t / (3 * t) = 1 := by field_simp
    have hr2 : 2 * t / (2 * t) = 1 := by field_simp
    rw [hr1, hr2]
    norm_num

private lemma continuousOn_gMap :
    ContinuousOn gMap {d : Fin (Nat.choose 4 2) → ℝ |
      d ∈ spectra 4 ∧ (∀ i, |d i - exceptional i| < 1 / 1000) ∧ d ≠ exceptional} := by
  classical
  let s := {d : Fin (Nat.choose 4 2) → ℝ |
    d ∈ spectra 4 ∧ (∀ i, |d i - exceptional i| < 1 / 1000) ∧ d ≠ exceptional}
  apply continuousOn_of_closed_cover isClosed_Sheet1 isClosed_Sheet2
    (fun d hd => near_exceptional_mem_sheets hd.1 hd.2.1)
  · have hg1 : ContinuousOn g1 (s ∩ {d | Sheet1 d}) := by
      refine ContinuousOn.cexp
        ((Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const)
      refine continuousOn_const.mul (continuousOn_const.sub ?_)
      refine ContinuousOn.div ?_ ?_ (fun d hd => ne_of_gt (sheet1_denom_pos hd.2 hd.1.2.2))
      · exact ((((continuous_apply f60).sub continuous_const).sub
          ((continuous_apply f61).sub continuous_const)).add
          ((continuous_apply f63).sub continuous_const)).continuousOn
      · refine Continuous.continuousOn ?_
        refine Real.continuous_sqrt.comp (continuous_const.mul ?_)
        exact ((((continuous_apply f60).sub continuous_const).pow 2).add
          (((continuous_apply f61).sub continuous_const).pow 2)).add
          (((continuous_apply f63).sub continuous_const).pow 2)
    exact hg1.congr fun d hd => by dsimp only [gMap]; rw [if_pos (show Sheet1 d from hd.2)]
  · have hg2 : ContinuousOn g2 (s ∩ {d | Sheet2 d}) := by
      refine ContinuousOn.cexp
        ((Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const)
      refine ContinuousOn.neg (continuousOn_const.mul (continuousOn_const.sub ?_))
      refine ContinuousOn.div ?_ ?_ (fun d hd => ne_of_gt (sheet2_denom_pos hd.2 hd.1.2.2))
      · exact (((continuous_apply f60).sub continuous_const).sub
          ((continuous_apply f61).sub continuous_const)).continuousOn
      · refine Continuous.continuousOn ?_
        refine Real.continuous_sqrt.comp (continuous_const.mul ?_)
        exact ((((continuous_apply f60).sub continuous_const).pow 2).add
          (((continuous_apply f61).sub continuous_const).pow 2)).add
          (((continuous_apply f62).sub continuous_const).pow 2)
    exact hg2.congr fun d hd => by
      dsimp only [gMap]
      split_ifs with h1
      · exact g1_eq_g2_on_inter h1 hd.2 hd.1.2.2
      · rfl

private lemma sheet1_mem_spectra4 {d : Fin (Nat.choose 4 2) → ℝ}
    (hs1 : Sheet1 d) (hclose : ∀ i, |d i - exceptional i| < 1 / 1000) :
    d ∈ spectra 4 := by
  have h0 : |d f60 - 1 / 12| < 1 / 1000 := by rw [← exceptional_f60]; exact hclose f60
  have h1 : |d f61 - 2 / 12| < 1 / 1000 := by rw [← exceptional_f61]; exact hclose f61
  have h2 : |d f62 - 3 / 12| < 1 / 1000 := by rw [← exceptional_f62]; exact hclose f62
  have h3 : |d f63 - 4 / 12| < 1 / 1000 := by rw [← exceptional_f63]; exact hclose f63
  have h4 : |d f64 - 5 / 12| < 1 / 1000 := by rw [← exceptional_f64]; exact hclose f64
  have h5 : |d f65 - 6 / 12| < 1 / 1000 := by rw [← exceptional_f65]; exact hclose f65
  rw [abs_lt] at h0 h1 h2 h3 h4 h5
  rcases hs1 with ⟨hd2, hsum4, hd5⟩
  refine ⟨?_, ![0, d f60, d f60 + d f61, d f60 + d f61 + d f63], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | linarith | exact absurd hij (by decide)
  · intro i; fin_cases i <;> simp <;> constructor <;> linarith
  · rw [distances_four, univ_fin6_map]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, arc]
    have ha01 : min |(0 : ℝ) - d f60| (1 - |(0 : ℝ) - d f60|) = d f60 := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    have ha02 : min |(0 : ℝ) - (d f60 + d f61)| (1 - |(0 : ℝ) - (d f60 + d f61)|) = d f62 := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith), hd2]
    have ha03 : min |(0 : ℝ) - (d f60 + d f61 + d f63)| (1 - |(0 : ℝ) - (d f60 + d f61 + d f63)|) = d f64 := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith), min_eq_right (by linarith)]; linarith
    have ha12 : min |d f60 - (d f60 + d f61)| (1 - |d f60 - (d f60 + d f61)|) = d f61 := by
      have : d f60 - (d f60 + d f61) = -d f61 := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    have ha13 : min |d f60 - (d f60 + d f61 + d f63)| (1 - |d f60 - (d f60 + d f61 + d f63)|) = d f65 := by
      have : d f60 - (d f60 + d f61 + d f63) = -(d f61 + d f63) := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith), hd5]
    have ha23 : min |(d f60 + d f61) - (d f60 + d f61 + d f63)|
        (1 - |(d f60 + d f61) - (d f60 + d f61 + d f63)|) = d f63 := by
      have : (d f60 + d f61) - (d f60 + d f61 + d f63) = -d f63 := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    rw [ha01, ha02, ha03, ha12, ha13, ha23]
    have hp : [d f60, d f62, d f64, d f61, d f65, d f63].Perm
        [d f60, d f61, d f62, d f63, d f64, d f65] := by
      apply List.Perm.cons
      trans [d f61, d f62, d f64, d f65, d f63]
      · exact List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)
      · apply List.Perm.cons
        apply List.Perm.cons
        exact List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)
    exact Multiset.coe_eq_coe.mpr hp

private lemma sheet2_mem_spectra4 {d : Fin (Nat.choose 4 2) → ℝ}
    (hs2 : Sheet2 d) (hclose : ∀ i, |d i - exceptional i| < 1 / 1000) :
    d ∈ spectra 4 := by
  have h0 : |d f60 - 1 / 12| < 1 / 1000 := by rw [← exceptional_f60]; exact hclose f60
  have h1 : |d f61 - 2 / 12| < 1 / 1000 := by rw [← exceptional_f61]; exact hclose f61
  have h2 : |d f62 - 3 / 12| < 1 / 1000 := by rw [← exceptional_f62]; exact hclose f62
  have h3 : |d f63 - 4 / 12| < 1 / 1000 := by rw [← exceptional_f63]; exact hclose f63
  have h4 : |d f64 - 5 / 12| < 1 / 1000 := by rw [← exceptional_f64]; exact hclose f64
  have h5 : |d f65 - 6 / 12| < 1 / 1000 := by rw [← exceptional_f65]; exact hclose f65
  rw [abs_lt] at h0 h1 h2 h3 h4 h5
  rcases hs2 with ⟨hd3, hd4, hd5⟩
  refine ⟨?_, ![0, d f60, d f60 + d f62, d f60 + d f62 + d f61], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | linarith | exact absurd hij (by decide)
  · intro i; fin_cases i <;> simp <;> constructor <;> linarith
  · rw [distances_four, univ_fin6_map]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, arc]
    have ha01 : min |(0 : ℝ) - d f60| (1 - |(0 : ℝ) - d f60|) = d f60 := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    have ha02 : min |(0 : ℝ) - (d f60 + d f62)| (1 - |(0 : ℝ) - (d f60 + d f62)|) = d f63 := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith), hd3]
    have ha03 : min |(0 : ℝ) - (d f60 + d f62 + d f61)|
        (1 - |(0 : ℝ) - (d f60 + d f62 + d f61)|) = d f65 := by
      have : d f60 + d f62 + d f61 = d f60 + d f61 + d f62 := by ring
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith), this, hd5]
    have ha12 : min |d f60 - (d f60 + d f62)| (1 - |d f60 - (d f60 + d f62)|) = d f62 := by
      have : d f60 - (d f60 + d f62) = -d f62 := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    have ha13 : min |d f60 - (d f60 + d f62 + d f61)|
        (1 - |d f60 - (d f60 + d f62 + d f61)|) = d f64 := by
      have : d f60 - (d f60 + d f62 + d f61) = -(d f61 + d f62) := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith), hd4]
    have ha23 : min |(d f60 + d f62) - (d f60 + d f62 + d f61)|
        (1 - |(d f60 + d f62) - (d f60 + d f62 + d f61)|) = d f61 := by
      have : (d f60 + d f62) - (d f60 + d f62 + d f61) = -d f61 := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    rw [ha01, ha02, ha03, ha12, ha13, ha23]
    have hp : [d f60, d f63, d f65, d f62, d f64, d f61].Perm
        [d f60, d f61, d f62, d f63, d f64, d f65] := by
      apply List.Perm.cons
      trans [d f61, d f63, d f65, d f62, d f64]
      · exact List.Perm.trans
          (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))
          (List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
            (List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)))
      · apply List.Perm.cons
        trans [d f62, d f63, d f65, d f64]
        · exact List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)
        · apply List.Perm.cons
          apply List.Perm.cons
          exact List.Perm.swap _ _ _
    exact Multiset.coe_eq_coe.mpr hp

private lemma part3 :
    ∃ h : exceptional ∈ spectra 4,
      ¬ ∃ (U : TopologicalSpace.Opens (spectra 4))
          (W : TopologicalSpace.Opens {v : Fin 3 → ℝ | 0 ≤ v 0}),
        (⟨exceptional, h⟩ : spectra 4) ∈ U ∧ Nonempty (U ≃ₜ W) := by
  refine ⟨exceptional_mem, ?_⟩
  rintro ⟨U, W, hU_mem, ⟨φ⟩⟩
  let p₀ : U := ⟨⟨exceptional, exceptional_mem⟩, hU_mem⟩
  let w₀_sub : W := φ p₀
  let w₀ : Fin 3 → ℝ := w₀_sub.1.1
  have hw₀ : 0 ≤ w₀ 0 := w₀_sub.1.2
  -- Shrink U to U' = {u : U | ‖u.1.1 - exceptional‖ < 1/1000}
  let U' : Set U := {u : U | ‖u.1.1 - exceptional‖ < 1 / 1000}
  have hU'_open : IsOpen U' := by
    have : U' = (fun u : U => u.1.1) ⁻¹' Metric.ball exceptional (1 / 1000) := by
      ext u; simp [U', Metric.mem_ball, dist_eq_norm]
    rw [this]
    exact Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hU'_mem : p₀ ∈ U' := by simp [U', p₀]
  let W' : Set {v : Fin 3 → ℝ | 0 ≤ v 0} := Subtype.val '' (φ '' U')
  have hW'_open : IsOpen W' :=
    W.isOpen.isOpenMap_subtype_val _ (φ.isOpenMap _ hU'_open)
  have hW'_mem : w₀_sub.1 ∈ W' := ⟨w₀_sub, ⟨p₀, hU'_mem, rfl⟩, rfl⟩
  rw [Metric.isOpen_iff] at hW'_open
  obtain ⟨r, hr_pos, hr_sub⟩ := hW'_open w₀_sub.1 hW'_mem
  -- Pull back the open r-ball around w₀ to get an open ε-ball around exceptional in spectra 4
  let V : Set (spectra 4) :=
    Subtype.val '' (φ.symm '' {w : W | ‖w.1.1 - w₀‖ < r})
  have hV_open : IsOpen V := by
    have h1 : IsOpen {w : W | ‖w.1.1 - w₀‖ < r} := by
      have : {w : W | ‖w.1.1 - w₀‖ < r} = (fun w : W => w.1.1) ⁻¹' Metric.ball w₀ r := by
        ext w; simp [Metric.mem_ball, dist_eq_norm]
      rw [this]
      exact Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_subtype_val)
    exact U.isOpen.isOpenMap_subtype_val _ (φ.symm.isOpenMap _ h1)
  have hV_mem : (⟨exceptional, exceptional_mem⟩ : spectra 4) ∈ V := by
    refine ⟨p₀, ⟨w₀_sub, ?_, φ.symm_apply_apply p₀⟩, rfl⟩
    simp [w₀, hr_pos]
  rw [Metric.isOpen_iff] at hV_open
  obtain ⟨ε', hε'_pos, hε'_sub⟩ := hV_open ⟨exceptional, exceptional_mem⟩ hV_mem
  set r₀ : ℝ := min (1 / 10000) (ε' / 10)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by linarith)
  have hr₀_small : 4 * r₀ < 1 / 1000 := by linarith [min_le_left (1 / 10000 : ℝ) (ε' / 10)]
  have hr₀_eps : 4 * r₀ < ε' := by linarith [min_le_right (1 / 10000 : ℝ) (ε' / 10)]
  -- Define the explicit loop γ : [0, 1] → (Fin 6 → ℝ) at radius r₀
  let γ1 (s : ℝ) : Fin (Nat.choose 4 2) → ℝ := fun i =>
    let θ := 2 * Real.pi * s
    match i.val with
    | 0 => 1 / 12 + r₀ * (Real.cos θ + Real.sin θ)
    | 1 => 2 / 12 + r₀ * (-Real.cos θ + Real.sin θ)
    | 2 => 3 / 12 + 2 * r₀ * Real.sin θ
    | 3 => 4 / 12 + r₀ * Real.cos θ
    | 4 => 5 / 12 - r₀ * (Real.cos θ + 2 * Real.sin θ)
    | _ => 6 / 12 - r₀ * Real.sin θ
  let γ2 (s : ℝ) : Fin (Nat.choose 4 2) → ℝ := fun i =>
    let θ := 2 * Real.pi * s
    match i.val with
    | 0 => 1 / 12 + r₀ * Real.cos θ
    | 1 => 2 / 12 - r₀ * Real.cos θ
    | 2 => 3 / 12 + r₀ * Real.sin θ
    | 3 => 4 / 12 + r₀ * (Real.cos θ + Real.sin θ)
    | 4 => 5 / 12 + r₀ * (-Real.cos θ + Real.sin θ)
    | _ => 6 / 12 + r₀ * Real.sin θ
  let γ (s : ℝ) : Fin (Nat.choose 4 2) → ℝ :=
    if s ≤ 1 / 2 then γ1 s else γ2 s
  have hγ_half : γ1 (1 / 2) = γ2 (1 / 2) := by
    funext i
    have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    fin_cases i <;> simp only [γ1, γ2, hpi, Real.cos_pi, Real.sin_pi] <;> ring
  have hγ_loop : γ 0 = γ 1 := by
    dsimp only [γ]
    rw [if_pos (by norm_num), if_neg (by norm_num)]
    funext i
    have h0 : 2 * Real.pi * (0 : ℝ) = 0 := by ring
    have h1 : 2 * Real.pi * (1 : ℝ) = 2 * Real.pi := by ring
    fin_cases i <;> simp only [γ1, γ2, h0, h1, Real.cos_zero, Real.sin_zero,
      Real.cos_two_pi, Real.sin_two_pi] <;> ring
  have hγ1_cont : Continuous γ1 := by
    refine continuous_pi fun i => ?_
    have hθ : Continuous (fun s : ℝ => 2 * Real.pi * s) := continuous_const.mul continuous_id
    have hc := Real.continuous_cos.comp hθ
    have hs := Real.continuous_sin.comp hθ
    fin_cases i <;> dsimp only [γ1]
    · exact continuous_const.add (continuous_const.mul (hc.add hs))
    · exact continuous_const.add (continuous_const.mul (hc.neg.add hs))
    · exact continuous_const.add (continuous_const.mul hs)
    · exact continuous_const.add (continuous_const.mul hc)
    · exact continuous_const.sub (continuous_const.mul (hc.add (continuous_const.mul hs)))
    · exact continuous_const.sub (continuous_const.mul hs)
  have hγ2_cont : Continuous γ2 := by
    refine continuous_pi fun i => ?_
    have hθ : Continuous (fun s : ℝ => 2 * Real.pi * s) := continuous_const.mul continuous_id
    have hc := Real.continuous_cos.comp hθ
    have hs := Real.continuous_sin.comp hθ
    fin_cases i <;> dsimp only [γ2]
    · exact continuous_const.add (continuous_const.mul hc)
    · exact continuous_const.sub (continuous_const.mul hc)
    · exact continuous_const.add (continuous_const.mul hs)
    · exact continuous_const.add (continuous_const.mul (hc.add hs))
    · exact continuous_const.add (continuous_const.mul (hc.neg.add hs))
    · exact continuous_const.add (continuous_const.mul hs)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
    have hsplit : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · intro ⟨h0, h1⟩; by_cases h : s ≤ 1 / 2; exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨le_of_not_ge h, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hsplit]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact hγ1_cont.continuousOn.congr fun s hs => by simp only [γ, if_pos hs.2]
    · exact hγ2_cont.continuousOn.congr fun s hs => by
        dsimp only [γ]
        split_ifs with hle
        · rw [le_antisymm hle hs.1]; exact hγ_half
        · rfl
  have hγ_close : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, |γ s i - exceptional i| < 4 * r₀ := by
    intro s _ i
    have hcos : |Real.cos (2 * Real.pi * s)| ≤ 1 := Real.abs_cos_le_one _
    have hsin : |Real.sin (2 * Real.pi * s)| ≤ 1 := Real.abs_sin_le_one _
    rw [abs_le] at hcos hsin
    dsimp only [γ]
    split_ifs
    · fin_cases i <;> simp only [γ1, exceptional] <;> rw [abs_lt] <;> constructor <;> nlinarith
    · fin_cases i <;> simp only [γ2, exceptional] <;> rw [abs_lt] <;> constructor <;> nlinarith
  have hγ_sheet1 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), Sheet1 (γ1 s) := by
    intro s ⟨hs0, hs1⟩
    have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    refine ⟨?_, ?_, ?_⟩
    · simp only [γ1, f60, f61, f62]; ring
    · simp only [γ1, f60, f61, f63, f64]; ring
    · simp only [γ1, f61, f63, f65]
      have h1 : 2 / 12 + r₀ * (-Real.cos (2 * Real.pi * s) + Real.sin (2 * Real.pi * s)) +
          (4 / 12 + r₀ * Real.cos (2 * Real.pi * s)) = 1 / 2 + r₀ * Real.sin (2 * Real.pi * s) := by ring
      rw [h1, min_eq_right (by nlinarith)]
      ring
  have hγ_sheet2 : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, Sheet2 (γ2 s) := by
    intro s ⟨hs0, hs1⟩
    have hsin_np : Real.sin (2 * Real.pi * s) ≤ 0 := by
      have h1 : Real.sin (2 * Real.pi * s) = -Real.sin (2 * Real.pi * s - Real.pi) := by
        rw [Real.sin_sub_pi]; ring
      rw [h1]
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos] : 0 ≤ 2 * Real.pi * s - Real.pi)
        (by nlinarith [Real.pi_pos] : 2 * Real.pi * s - Real.pi ≤ Real.pi)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [γ2, f60, f62, f63]; ring
    · simp only [γ2, f61, f62, f64]; ring
    · simp only [γ2, f60, f61, f62, f65]
      have h1 : 1 / 12 + r₀ * Real.cos (2 * Real.pi * s) +
          (2 / 12 - r₀ * Real.cos (2 * Real.pi * s)) +
          (3 / 12 + r₀ * Real.sin (2 * Real.pi * s)) = 1 / 2 + r₀ * Real.sin (2 * Real.pi * s) := by ring
      rw [h1, min_eq_left (by nlinarith)]
      ring
  have hγ_mem_spec : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ spectra 4 := by
    intro s ⟨hs0, hs1⟩
    have hc : ∀ i, |γ s i - exceptional i| < 1 / 1000 := fun i => lt_trans (hγ_close s ⟨hs0, hs1⟩ i) hr₀_small
    dsimp only [γ] at hc ⊢
    split_ifs with hle
    · simp only [if_pos hle] at hc
      exact sheet1_mem_spectra4 (hγ_sheet1 s ⟨hs0, hle⟩) hc
    · simp only [if_neg hle] at hc
      exact sheet2_mem_spectra4 (hγ_sheet2 s ⟨le_of_not_ge hle, hs1⟩) hc
  have hγ_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ≠ exceptional := by
    intro s _ heq
    have hc2 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    dsimp only [γ] at heq
    split_ifs at heq
    · have h3 := congrFun heq f63
      have h2 := congrFun heq f62
      rw [exceptional_f62] at h2
      rw [exceptional_f63] at h3
      simp only [γ1, f62, f63] at h2 h3
      have hc0 : Real.cos (2 * Real.pi * s) = 0 := by nlinarith
      have hs0 : Real.sin (2 * Real.pi * s) = 0 := by nlinarith
      rw [hc0, hs0] at hc2; norm_num at hc2
    · have h0 := congrFun heq f60
      have h2 := congrFun heq f62
      rw [exceptional_f60] at h0
      rw [exceptional_f62] at h2
      simp only [γ2, f60, f62] at h0 h2
      have hc0 : Real.cos (2 * Real.pi * s) = 0 := by nlinarith
      have hs0 : Real.sin (2 * Real.pi * s) = 0 := by nlinarith
      rw [hc0, hs0] at hc2; norm_num at hc2
  have hγ_mem_V : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1),
      (⟨γ s, hγ_mem_spec s hs⟩ : spectra 4) ∈ V := by
    intro s hs
    apply hε'_sub
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, pi_norm_lt_iff hε'_pos]
    intro i
    simpa [Real.norm_eq_abs] using lt_trans (hγ_close s hs i) hr₀_eps
  -- Define continuous angle lift α : [0, 1] → ℝ such that gMap (γ s) = exp (α s * I)
  let α1 (s : ℝ) : ℝ :=
    let θ := 2 * Real.pi * s
    Real.pi / 2 * (1 - 3 * Real.cos θ /
      Real.sqrt (3 * (3 * Real.cos θ ^ 2 + 2 * Real.sin θ ^ 2)))
  let α2 (s : ℝ) : ℝ :=
    let θ := 2 * Real.pi * s
    2 * Real.pi - Real.pi / 2 * (1 - 2 * Real.cos θ /
      Real.sqrt (2 * (2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)))
  let α (s : ℝ) : ℝ := if s ≤ 1 / 2 then α1 s else α2 s
  have hα_pos1 : ∀ s : ℝ, 0 < Real.sqrt (3 * (3 * Real.cos (2 * Real.pi * s) ^ 2 +
      2 * Real.sin (2 * Real.pi * s) ^ 2)) := by
    intro s
    apply Real.sqrt_pos.mpr
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    nlinarith [sq_nonneg (Real.cos (2 * Real.pi * s))]
  have hα_pos2 : ∀ s : ℝ, 0 < Real.sqrt (2 * (2 * Real.cos (2 * Real.pi * s) ^ 2 +
      Real.sin (2 * Real.pi * s) ^ 2)) := by
    intro s
    apply Real.sqrt_pos.mpr
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    nlinarith [sq_nonneg (Real.cos (2 * Real.pi * s))]
  have hα0 : α 0 = 0 := by
    simp only [α, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), α1, mul_zero, Real.cos_zero,
      Real.sin_zero]
    have h9 : (3 : ℝ) * (3 * 1 ^ 2 + 2 * 0 ^ 2) = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
    ring
  have hα_half1 : α1 (1 / 2) = Real.pi := by
    have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    simp only [α1, hpi, Real.cos_pi, Real.sin_pi]
    have h9 : (3 : ℝ) * (3 * (-1) ^ 2 + 2 * 0 ^ 2) = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
    ring
  have hα_half2 : α2 (1 / 2) = Real.pi := by
    have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    simp only [α2, hpi, Real.cos_pi, Real.sin_pi]
    have h4 : (2 : ℝ) * (2 * (-1) ^ 2 + 0 ^ 2) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    ring
  have hα1 : α 1 = 2 * Real.pi := by
    simp only [α, if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2)), α2, mul_one, Real.cos_two_pi,
      Real.sin_two_pi]
    have h4 : (2 : ℝ) * (2 * 1 ^ 2 + 0 ^ 2) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    ring
  have hα_cont : ContinuousOn α (Set.Icc 0 1) := by
    have hθ : Continuous (fun s : ℝ => 2 * Real.pi * s) := continuous_const.mul continuous_id
    have hc := Real.continuous_cos.comp hθ
    have hs := Real.continuous_sin.comp hθ
    have hα1_cont : Continuous α1 :=
      continuous_const.mul (continuous_const.sub
        ((continuous_const.mul hc).div
          (Real.continuous_sqrt.comp (continuous_const.mul
            ((continuous_const.mul (hc.pow 2)).add (continuous_const.mul (hs.pow 2)))))
          (fun s => ne_of_gt (hα_pos1 s))))
    have hα2_cont : Continuous α2 :=
      continuous_const.sub (continuous_const.mul (continuous_const.sub
        ((continuous_const.mul hc).div
          (Real.continuous_sqrt.comp (continuous_const.mul
            ((continuous_const.mul (hc.pow 2)).add (hs.pow 2))))
          (fun s => ne_of_gt (hα_pos2 s)))))
    have hsplit : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · intro ⟨h0, h1⟩; by_cases h : s ≤ 1 / 2; exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨le_of_not_ge h, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hsplit]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact hα1_cont.continuousOn.congr fun s hs => by simp only [α, if_pos hs.2]
    · exact hα2_cont.continuousOn.congr fun s hs => by
        dsimp only [α]
        split_ifs with hle
        · rw [le_antisymm hle hs.1, hα_half1, hα_half2]
        · rfl
  have hg_γ : ∀ s ∈ Set.Icc (0 : ℝ) 1, gMap (γ s) = Complex.exp ((α s : ℂ) * Complex.I) := by
    classical
    intro s ⟨hs0, hs1⟩
    by_cases hle : s ≤ 1 / 2
    · have hgs : gMap (γ s) = g1 (γ1 s) := by
        simp only [γ, if_pos hle, gMap, if_pos (hγ_sheet1 s ⟨hs0, hle⟩)]
      rw [hgs, show α s = α1 s by simp only [α, if_pos hle]]
      have hv0 : γ1 s f60 = 1 / 12 + r₀ * (Real.cos (2 * Real.pi * s) + Real.sin (2 * Real.pi * s)) := rfl
      have hv1 : γ1 s f61 = 2 / 12 + r₀ * (-Real.cos (2 * Real.pi * s) + Real.sin (2 * Real.pi * s)) := rfl
      have hv3 : γ1 s f63 = 4 / 12 + r₀ * Real.cos (2 * Real.pi * s) := rfl
      dsimp only [g1, α1]
      rw [hv0, hv1, hv3]
      congr 1; congr 1
      have hnum : (1 / 12 + r₀ * (Real.cos (2 * Real.pi * s) + Real.sin (2 * Real.pi * s)) - 1 / 12) -
          (2 / 12 + r₀ * (-Real.cos (2 * Real.pi * s) + Real.sin (2 * Real.pi * s)) - 2 / 12) +
          (4 / 12 + r₀ * Real.cos (2 * Real.pi * s) - 4 / 12) =
          r₀ * (3 * Real.cos (2 * Real.pi * s)) := by ring
      have hden : 3 * ((1 / 12 + r₀ * (Real.cos (2 * Real.pi * s) + Real.sin (2 * Real.pi * s)) - 1 / 12) ^ 2 +
          (2 / 12 + r₀ * (-Real.cos (2 * Real.pi * s) + Real.sin (2 * Real.pi * s)) - 2 / 12) ^ 2 +
          (4 / 12 + r₀ * Real.cos (2 * Real.pi * s) - 4 / 12) ^ 2) =
          r₀ ^ 2 * (3 * (3 * Real.cos (2 * Real.pi * s) ^ 2 + 2 * Real.sin (2 * Real.pi * s) ^ 2)) := by ring
      rw [hnum, hden, Real.sqrt_mul (sq_nonneg r₀), Real.sqrt_sq (le_of_lt hr₀_pos),
        mul_div_mul_left _ _ (ne_of_gt hr₀_pos)]
    · have hgt : 1 / 2 < s := lt_of_not_ge hle
      have hgs : gMap (γ s) = g2 (γ2 s) := by
        have h2 := hγ_sheet2 s ⟨le_of_lt hgt, hs1⟩
        have hne := hγ_ne s ⟨hs0, hs1⟩
        simp only [γ, if_neg hle] at hne ⊢
        dsimp only [gMap]
        split_ifs with h1
        · exact g1_eq_g2_on_inter h1 h2 hne
        · rfl
      rw [hgs, show α s = α2 s by simp only [α, if_neg hle]]
      have hv0 : γ2 s f60 = 1 / 12 + r₀ * Real.cos (2 * Real.pi * s) := rfl
      have hv1 : γ2 s f61 = 2 / 12 - r₀ * Real.cos (2 * Real.pi * s) := rfl
      have hv2 : γ2 s f62 = 3 / 12 + r₀ * Real.sin (2 * Real.pi * s) := rfl
      dsimp only [g2, α2]
      rw [hv0, hv1, hv2]
      have hnum : (1 / 12 + r₀ * Real.cos (2 * Real.pi * s) - 1 / 12) -
          (2 / 12 - r₀ * Real.cos (2 * Real.pi * s) - 2 / 12) =
          r₀ * (2 * Real.cos (2 * Real.pi * s)) := by ring
      have hden : 2 * ((1 / 12 + r₀ * Real.cos (2 * Real.pi * s) - 1 / 12) ^ 2 +
          (2 / 12 - r₀ * Real.cos (2 * Real.pi * s) - 2 / 12) ^ 2 +
          (3 / 12 + r₀ * Real.sin (2 * Real.pi * s) - 3 / 12) ^ 2) =
          r₀ ^ 2 * (2 * (2 * Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2)) := by ring
      rw [hnum, hden, Real.sqrt_mul (sq_nonneg r₀), Real.sqrt_sq (le_of_lt hr₀_pos),
        mul_div_mul_left _ _ (ne_of_gt hr₀_pos)]
      set θx : ℝ := Real.pi / 2 * (1 - 2 * Real.cos (2 * Real.pi * s) /
        Real.sqrt (2 * (2 * Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2)))
      have hexp : ((2 * Real.pi - θx : ℝ) : ℂ) * Complex.I =
          (2 * (Real.pi : ℂ) * Complex.I) + ((-(θx) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  -- Push γ forward via φ into the punctured half-ball B(w₀, r) ∩ H³ \ {w₀}
  have hγ_mem_U : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1),
      (⟨γ s, hγ_mem_spec s hs⟩ : spectra 4) ∈ U := by
    intro s hs
    rcases hγ_mem_V s hs with ⟨u, _, hu⟩
    exact hu ▸ u.2
  let β (s : ℝ) : Fin 3 → ℝ :=
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then
      (φ ⟨⟨γ s, hγ_mem_spec s hs⟩, hγ_mem_U s hs⟩).1.1
    else w₀
  have hβ_cont : ContinuousOn β (Set.Icc 0 1) := by
    let γU : Set.Icc (0 : ℝ) 1 → U := fun s =>
      ⟨⟨γ s.1, hγ_mem_spec s.1 s.2⟩, hγ_mem_U s.1 s.2⟩
    have hγU_cont : Continuous γU := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact continuousOn_iff_continuous_restrict.mp hγ_cont
    have hcomp : Continuous (fun s : Set.Icc (0 : ℝ) 1 => (φ (γU s)).1.1) :=
      (continuous_subtype_val.comp (continuous_subtype_val.comp φ.continuous)).comp hγU_cont
    rw [continuousOn_iff_continuous_restrict]
    exact hcomp.congr fun s => by simp only [Set.restrict_apply, β, dif_pos s.2, γU]
  have hβ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      β s ∈ Metric.ball w₀ r ∧ 0 ≤ β s 0 ∧ β s ≠ w₀ := by
    intro s hs
    simp only [β, dif_pos hs]
    refine ⟨?_, (φ ⟨⟨γ s, hγ_mem_spec s hs⟩, hγ_mem_U s hs⟩).1.2, ?_⟩
    · rcases hγ_mem_V s hs with ⟨u, ⟨w, hw, huw⟩, hu⟩
      have hu_eq : u = ⟨⟨γ s, hγ_mem_spec s hs⟩, hγ_mem_U s hs⟩ := Subtype.ext hu
      rw [← hu_eq, ← huw, φ.apply_symm_apply]
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    · intro heq
      have h1 : φ ⟨⟨γ s, hγ_mem_spec s hs⟩, hγ_mem_U s hs⟩ = φ p₀ :=
        Subtype.ext (Subtype.ext heq)
      have h2 := φ.injective h1
      exact hγ_ne s hs (congrArg (fun u : U => u.1.1) h2)
  have hβ_loop : β 0 = β 1 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    simp only [β, dif_pos h0, dif_pos h1]
    have hu_eq : (⟨⟨γ 0, hγ_mem_spec 0 h0⟩, hγ_mem_U 0 h0⟩ : U) =
        ⟨⟨γ 1, hγ_mem_spec 1 h1⟩, hγ_mem_U 1 h1⟩ :=
      Subtype.ext (Subtype.ext hγ_loop)
    exact congrArg (fun u : U => (φ u).1.1) hu_eq
  -- Contract β inside the punctured half-ball
  obtain ⟨H_R, c₀_R, hHR_cont, hHR_mem, hHR_top, hHR_bot, hHR_per⟩ :=
    loop_contractible_in_punctured_halfball w₀ hw₀ r hr_pos β hβ_cont hβ_mem hβ_loop
  -- Pull H_R back through φ⁻¹ into U' \ {p₀} and compose with gMap
  have hHR_in_W' : ∀ p (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
      (⟨H_R p, (hHR_mem p hp).2.1⟩ : {v : Fin 3 → ℝ | 0 ≤ v 0}) ∈ W' := by
    intro p hp
    apply hr_sub
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using (hHR_mem p hp).1
  have hHR_in_W : ∀ p (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
      (⟨H_R p, (hHR_mem p hp).2.1⟩ : {v : Fin 3 → ℝ | 0 ≤ v 0}) ∈ W := by
    intro p hp
    rcases hHR_in_W' p hp with ⟨w, _, hw⟩
    exact hw ▸ w.2
  let H_back (p : ℝ × ℝ) : Fin (Nat.choose 4 2) → ℝ :=
    if hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 then
      (φ.symm ⟨⟨H_R p, (hHR_mem p hp).2.1⟩, hHR_in_W p hp⟩).1.1
    else exceptional
  let H_C (p : ℝ × ℝ) : ℂ := gMap (H_back p)
  have hHback_cont : ContinuousOn H_back (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    let hw : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) → W := fun p =>
      ⟨⟨H_R p.1, (hHR_mem p.1 p.2).2.1⟩, hHR_in_W p.1 p.2⟩
    have hw_cont : Continuous hw := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact continuousOn_iff_continuous_restrict.mp hHR_cont
    have hcomp : Continuous (fun p : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =>
        (φ.symm (hw p)).1.1) :=
      (continuous_subtype_val.comp (continuous_subtype_val.comp φ.symm.continuous)).comp hw_cont
    rw [continuousOn_iff_continuous_restrict]
    exact hcomp.congr fun p => by simp only [Set.restrict_apply, H_back, dif_pos p.2, hw]
  have hHback_maps : Set.MapsTo H_back (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      {d : Fin (Nat.choose 4 2) → ℝ |
        d ∈ spectra 4 ∧ (∀ i, |d i - exceptional i| < 1 / 1000) ∧ d ≠ exceptional} := by
    intro p hp
    simp only [Set.mem_setOf_eq, H_back, dif_pos hp]
    refine ⟨(φ.symm ⟨⟨H_R p, (hHR_mem p hp).2.1⟩, hHR_in_W p hp⟩).1.2, ?_, ?_⟩
    · rcases hHR_in_W' p hp with ⟨w, ⟨u, hu, huw⟩, hw⟩
      have hw_eq : w = ⟨⟨H_R p, (hHR_mem p hp).2.1⟩, hHR_in_W p hp⟩ := Subtype.ext hw
      rw [← hw_eq, ← huw, φ.symm_apply_apply]
      intro i
      have := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 1000)).mp hu i
      simpa [Real.norm_eq_abs] using this
    · intro heq
      have hu : φ.symm ⟨⟨H_R p, (hHR_mem p hp).2.1⟩, hHR_in_W p hp⟩ = p₀ :=
        Subtype.ext (Subtype.ext heq)
      have hw := congrArg φ hu
      rw [φ.apply_symm_apply] at hw
      exact (hHR_mem p hp).2.2 (congrArg (fun w : W => w.1.1) hw)
  have hHC_cont : ContinuousOn H_C (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuousOn_gMap.comp hHback_cont hHback_maps
  have hHC_top : ∀ s ∈ Set.Icc (0 : ℝ) 1, H_C (0, s) = Complex.exp ((α s : ℂ) * Complex.I) := by
    intro s hs
    have hp : ((0 : ℝ), s) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.mk_mem_prod ⟨le_rfl, by norm_num⟩ hs
    have hback : H_back (0, s) = γ s := by
      simp only [H_back, dif_pos hp]
      have hw : (⟨⟨H_R (0, s), (hHR_mem (0, s) hp).2.1⟩, hHR_in_W (0, s) hp⟩ : W) =
          φ ⟨⟨γ s, hγ_mem_spec s hs⟩, hγ_mem_U s hs⟩ := by
        apply Subtype.ext; apply Subtype.ext
        change H_R (0, s) = (φ ⟨⟨γ s, hγ_mem_spec s hs⟩, hγ_mem_U s hs⟩).1.1
        rw [hHR_top s hs]
        simp only [β, dif_pos hs]
      rw [hw, φ.symm_apply_apply]
    simp only [H_C, hback, hg_γ s hs]
  let c₀_C : ℂ := H_C (1, 0)
  have hHC_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1, H_C (1, s) = c₀_C := by
    intro s hs
    have hp1 : ((1 : ℝ), s) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.mk_mem_prod ⟨by norm_num, le_rfl⟩ hs
    have hp0 : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.mk_mem_prod ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
    have hback_eq : H_back (1, s) = H_back (1, 0) := by
      simp only [H_back, dif_pos hp1, dif_pos hp0]
      have hw_eq : (⟨⟨H_R (1, s), (hHR_mem (1, s) hp1).2.1⟩, hHR_in_W (1, s) hp1⟩ : W) =
          ⟨⟨H_R (1, 0), (hHR_mem (1, 0) hp0).2.1⟩, hHR_in_W (1, 0) hp0⟩ :=
        Subtype.ext (Subtype.ext ((hHR_bot s hs).trans (hHR_bot 0 ⟨le_rfl, by norm_num⟩).symm))
      exact congrArg (fun w : W => (φ.symm w).1.1) hw_eq
    simp only [c₀_C, H_C, hback_eq]
  have hHC_per : ∀ t ∈ Set.Icc (0 : ℝ) 1, H_C (t, 0) = H_C (t, 1) := by
    intro t ht
    have hp0 : (t, (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.mk_mem_prod ht ⟨le_rfl, by norm_num⟩
    have hp1 : (t, (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.mk_mem_prod ht ⟨by norm_num, le_rfl⟩
    have hback_eq : H_back (t, 0) = H_back (t, 1) := by
      simp only [H_back, dif_pos hp0, dif_pos hp1]
      have hw_eq : (⟨⟨H_R (t, 0), (hHR_mem (t, 0) hp0).2.1⟩, hHR_in_W (t, 0) hp0⟩ : W) =
          ⟨⟨H_R (t, 1), (hHR_mem (t, 1) hp1).2.1⟩, hHR_in_W (t, 1) hp1⟩ :=
        Subtype.ext (Subtype.ext (hHR_per t ht))
      exact congrArg (fun w : W => (φ.symm w).1.1) hw_eq
    simp only [H_C, hback_eq]
  exact no_nullhomotopy_winding H_C α c₀_C hHC_cont (fun p _ => norm_gMap _)
    hHC_top hHC_bot hHC_per hα_cont hα0 hα1

private lemma main_proof : type_of% @OMA.S_mo_164861.main :=
  ⟨part1, part2, part3⟩

end Mo164861Proof

theorem OMA.solution : type_of% @OMA.S_mo_164861.main :=
  Mo164861Proof.main_proof
