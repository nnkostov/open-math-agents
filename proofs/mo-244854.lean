import OMAStatements.S_mo_244854

-- Problem: Matrix semigroups in which a weighted average of eigenvalues is multiplicative
-- Upstream: statements/mo-244854.lean (declaration OMA.S_mo_244854.main)
-- Credit: @dynamicwebpaige
-- Credit: @nnkostov

namespace Mo244854Proof

open scoped BigOperators Matrix
open OMA.S_mo_244854 Polynomial Filter Topology

/-! ### Module 1: Compound matrices, Cauchy-Binet, and complex upper triangularization -/

/-- Index type for the `r`-th compound matrix of a `d × d` matrix. -/
private abbrev SubIdx (d r : ℕ) := { s : Finset (Fin d) // s.card = r }

/-- The `r`-th compound matrix of a `d × d` matrix. -/
private def compound {R : Type*} [CommRing R] {d : ℕ} (r : ℕ)
    (M : Matrix (Fin d) (Fin d) R) : Matrix (SubIdx d r) (SubIdx d r) R :=
  fun I J => (M.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

private lemma compound_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {d : ℕ} (r : ℕ) (M : Matrix (Fin d) (Fin d) R) :
    (compound r M).map f = compound r (M.map f) := by
  ext I J
  simp only [Matrix.map_apply, compound, RingHom.map_det]
  rfl

private lemma compound_one {R : Type*} [CommRing R] {d : ℕ} (r : ℕ) :
    compound r (1 : Matrix (Fin d) (Fin d) R) = 1 := by
  ext I J
  simp only [compound, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    rw [if_pos rfl]
    have hsub : (1 : Matrix (Fin d) (Fin d) R).submatrix
        (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) = 1 := by
      ext a b
      simp [Matrix.one_apply]
    rw [hsub, Matrix.det_one]
  · rw [if_neg hIJ]
    have hne : I.1 ≠ J.1 := fun h => hIJ (Subtype.ext h)
    have hnot : ¬ I.1 ⊆ J.1 := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2]))
    obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.mp hnot
    have hxrange : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hxI
    obtain ⟨a, ha⟩ := hxrange
    apply Matrix.det_eq_zero_of_row_eq_zero a
    intro b
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    rw [if_neg]
    intro heq
    apply hxJ
    rw [← ha, heq]
    exact Finset.orderEmbOfFin_mem J.1 J.2 b

/-- Every injective `f : Fin r → Fin d` factors uniquely as `K.orderEmbOfFin hK ∘ σ`. -/
private lemma inj_factor_unique {d r : ℕ} (f : Fin r → Fin d) (hf : Function.Injective f) :
    ∃! p : SubIdx d r × Equiv.Perm (Fin r),
      f = (p.1.1.orderEmbOfFin p.1.2) ∘ p.2 := by
  let s : Finset (Fin d) := Finset.univ.image f
  have hs : s.card = r := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let K : SubIdx d r := ⟨s, hs⟩
  have hmem : ∀ i : Fin r, f i ∈ Set.range (K.1.orderEmbOfFin K.2) := by
    intro i
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  choose g hg using hmem
  have hginj : Function.Injective g := by
    intro i j hij
    apply hf
    rw [← hg i, ← hg j, hij]
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨(K, σ), ?_, ?_⟩
  · funext i
    exact (hg i).symm
  · rintro ⟨K', σ'⟩ hK'
    have hs' : K'.1 = s := by
      ext x
      simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have : x ∈ Set.range (K'.1.orderEmbOfFin K'.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨a, ha⟩ := this
        refine ⟨σ'.symm a, ?_⟩
        rw [hK']
        simp [ha]
      · rintro ⟨i, rfl⟩
        rw [hK']
        exact Finset.orderEmbOfFin_mem K'.1 K'.2 (σ' i)
    have hKeq : K' = K := Subtype.ext hs'
    subst hKeq
    have hσeq : σ' = σ := by
      refine Equiv.ext fun i => ?_
      apply (K.1.orderEmbOfFin K.2).injective
      have h1 : (K.1.orderEmbOfFin K.2) (σ' i) = f i := (congrFun hK' i).symm
      rw [h1, ← hg i]
      rfl
    exact Prod.ext rfl hσeq

/-- Cauchy-Binet theorem: the `r`-th compound matrix is multiplicative. -/
private lemma compound_mul {R : Type*} [CommRing R] {d : ℕ} (r : ℕ)
    (M N : Matrix (Fin d) (Fin d) R) :
    compound r (M * N) = compound r M * compound r N := by
  ext I J
  simp only [compound, Matrix.mul_apply]
  let A : Matrix (Fin r) (Fin d) R := M.submatrix (I.1.orderEmbOfFin I.2) id
  let B : Matrix (Fin d) (Fin r) R := N.submatrix id (J.1.orderEmbOfFin J.2)
  have hAB : (M * N).submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2) = A * B := by
    ext a b
    simp [A, B, Matrix.mul_apply]
  rw [hAB]
  have hrow : (A * B) = fun a => ∑ k : Fin d, A a k • B k := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hrow]
  change (Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R).toMultilinearMap
      (fun a => ∑ k : Fin d, A a k • B k) = _
  rw [MultilinearMap.map_sum_finset]
  simp_rw [MultilinearMap.map_smul_univ]
  change ∑ f : Fin r → Fin d,
      (∏ i : Fin r, A i (f i)) •
        (Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R) (fun i => B (f i)) = _
  have hzero : ∀ f : Fin r → Fin d, ¬ Function.Injective f →
      (∏ i : Fin r, A i (f i)) •
        (Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R) (fun i => B (f i)) = 0 := by
    intro f hni
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    rw [(Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R).map_eq_zero_of_eq _
      (by simp [hij]) hne, smul_zero]
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun f : Fin r → Fin d => Function.Injective f) Finset.univ)]
  swap
  · intro f _ hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact hzero f hf
  let φ : SubIdx d r × Equiv.Perm (Fin r) → (Fin r → Fin d) :=
    fun p => (p.1.1.orderEmbOfFin p.1.2) ∘ p.2
  have hbij : Finset.univ.filter (fun f : Fin r → Fin d => Function.Injective f) =
      Finset.univ.image φ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      obtain ⟨p, hp, _⟩ := inj_factor_unique f hf
      exact ⟨p, hp.symm⟩
    · rintro ⟨p, rfl⟩
      exact (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective
  have hφinj : Function.Injective φ := by
    intro p₁ p₂ h
    have hf : Function.Injective (φ p₁) :=
      (p₁.1.1.orderEmbOfFin p₁.1.2).injective.comp p₁.2.injective
    obtain ⟨p, _, huniq⟩ := inj_factor_unique (φ p₁) hf
    exact (huniq p₁ rfl).trans (huniq p₂ h).symm
  rw [hbij, Finset.sum_image (fun x _ y _ h => hφinj h)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro K _
  have hdet_factor : ∀ σ : Equiv.Perm (Fin r),
      (Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R) (fun i => B (φ (K, σ) i)) =
        Equiv.Perm.sign σ •
          (Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R)
            (fun i => B (K.1.orderEmbOfFin K.2 i)) := by
    intro σ
    exact (Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R).map_perm
      (fun i => B (K.1.orderEmbOfFin K.2 i)) σ
  simp_rw [hdet_factor, smul_eq_mul, Units.smul_def, zsmul_eq_mul]
  have hpull : ∑ σ : Equiv.Perm (Fin r),
      (∏ i : Fin r, A i (φ (K, σ) i)) *
        ((Equiv.Perm.sign σ : R) *
          (Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R)
            (fun i => B (K.1.orderEmbOfFin K.2 i))) =
      (∑ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ : R) * ∏ i : Fin r, A i (K.1.orderEmbOfFin K.2 (σ i))) *
        (Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R)
          (fun i => B (K.1.orderEmbOfFin K.2 i)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [φ, Function.comp_apply]
    ring
  rw [hpull]
  change _ * (B.submatrix (K.1.orderEmbOfFin K.2) id).det = _
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
  rfl

private lemma compound_pow {R : Type*} [CommRing R] {d : ℕ} (r : ℕ)
    (M : Matrix (Fin d) (Fin d) R) (n : ℕ) :
    compound r (M ^ n) = (compound r M) ^ n := by
  induction n with
  | zero => simp [compound_one]
  | succ n ih => rw [pow_succ, pow_succ, compound_mul, ih]

/-- Complex upper-triangularization: every `d × d` complex matrix is similar to an upper
triangular matrix (`BlockTriangular id`). -/
private lemma exists_upper_triangular_complex :
    ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ),
      ∃ P : (Matrix (Fin d) (Fin d) ℂ)ˣ, (P.1 * M * P⁻¹.1).BlockTriangular id := by
  intro d
  induction d with
  | zero =>
    intro M
    refine ⟨1, ?_⟩
    intro i; exact i.elim0
  | succ d ih =>
    intro M
    have hdeg : M.charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root M.charpoly hdeg
    have hdet0 : (M - μ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)).det = 0 := by
      have h2 : (μ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) - M).det = 0 := by
        have hch : M.charpoly.eval μ =
            (μ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) - M).det := by
          rw [Matrix.charpoly]
          change (Polynomial.evalRingHom μ) M.charmatrix.det = _
          rw [RingHom.map_det]
          congr 1
          ext i j
          by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
        rw [← hch, Polynomial.IsRoot.def.mp hμ]
      have hneg : M - μ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) =
          -(μ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) - M) := by abel
      rw [hneg, Matrix.det_neg, h2, mul_zero]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hMv : M.mulVec v = μ • v := by
      have hsub : M.mulVec v - μ • v = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv
      exact sub_eq_zero.mp hsub
    -- Pick an index k with v k ≠ 0, build Q replacing column k of I with v, then swap col 0 & k
    have hexk : ∃ k : Fin (d + 1), v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    obtain ⟨k, hvk⟩ := hexk
    -- Q₀ has column k equal to v and all other columns standard basis vectors
    let Q₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      fun i j => if j = k then v i else if i = j then 1 else 0
    have hQ₀det : Q₀.det = v k := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (d + 1)))]
      · simp only [Equiv.Perm.sign_one, Units.smul_def, Equiv.Perm.coe_one, id_eq]
        rw [Finset.prod_eq_single k]
        · simp [Q₀]
        · intro j _ hjk
          simp [Q₀, hjk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · intro σ _ hσ1
        suffices hprod : ∏ i : Fin (d + 1), Q₀ (σ i) i = 0 by simp [hprod]
        have hex : ∃ j : Fin (d + 1), j ≠ k ∧ σ j ≠ j := by
          by_contra hall
          push Not at hall
          apply hσ1
          refine Equiv.ext fun j => ?_
          by_cases hjk : j = k
          · subst hjk
            by_contra hne
            have h1 := hall (σ j) hne
            have h2 := σ.injective h1
            exact hne (by simpa using h2)
          · exact hall j hjk
        obtain ⟨j, hjk, hσj⟩ := hex
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [Q₀, hjk, hσj]
      · intro h; exact (h (Finset.mem_univ 1)).elim
    let swapM : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ).submatrix id (Equiv.swap 0 k)
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Q₀ * swapM
    have hQunit : IsUnit Q.det := by
      rw [Matrix.det_mul, hQ₀det]
      have hsw : swapM.det = Equiv.Perm.sign (Equiv.swap (0 : Fin (d + 1)) k) := by
        simp [swapM, Matrix.det_permute']
      rw [hsw]
      exact (isUnit_iff_ne_zero.mpr hvk).mul (by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (0 : Fin (d + 1)) k)) with h | h <;>
          simp [h])
    let Qu : (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)ˣ := Matrix.nonsingInvUnit Q hQunit
    let N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Qu⁻¹.1 * M * Qu.1
    have hQ0 : Qu.1.mulVec (Pi.single 0 1) = v := by
      funext i
      change (Q *ᵥ Pi.single 0 1) i = v i
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      change (Q₀ * swapM) i 0 = v i
      rw [Matrix.mul_apply]
      simp [swapM, Matrix.one_apply, Q₀]
    have hNcol0 : ∀ i : Fin (d + 1), N i 0 = if i = 0 then μ else 0 := by
      have hNQ0 : N.mulVec (Pi.single 0 1) = μ • Pi.single 0 1 := by
        calc N.mulVec (Pi.single 0 1)
            = Qu⁻¹.1.mulVec (M.mulVec (Qu.1.mulVec (Pi.single 0 1))) := by
                dsimp only [N]
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = Qu⁻¹.1.mulVec (M.mulVec v) := by rw [hQ0]
          _ = Qu⁻¹.1.mulVec (μ • v) := by rw [hMv]
          _ = μ • Qu⁻¹.1.mulVec (Qu.1.mulVec (Pi.single 0 1)) := by
                rw [Matrix.mulVec_smul, hQ0]
          _ = μ • Pi.single 0 1 := by
                rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      intro i
      have hi := congrFun hNQ0 i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    -- Apply IH to the bottom-right d × d block of N
    let N' : Matrix (Fin d) (Fin d) ℂ := N.submatrix Fin.succ Fin.succ
    obtain ⟨P', hP'⟩ := ih N'
    let liftM : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      fun X i j =>
        if hi : i = 0 then (if j = 0 then 1 else 0)
        else if hj : j = 0 then 0 else X (i.pred hi) (j.pred hj)
    have hlift_zero_zero : ∀ X, liftM X 0 0 = 1 := fun X => by simp [liftM]
    have hlift_zero_succ : ∀ X j', liftM X 0 (Fin.succ j') = 0 := fun X j' => by
      simp [liftM, Fin.succ_ne_zero]
    have hlift_succ_zero : ∀ X i', liftM X (Fin.succ i') 0 = 0 := fun X i' => by
      simp [liftM, Fin.succ_ne_zero]
    have hlift_succ_succ : ∀ X i' j', liftM X (Fin.succ i') (Fin.succ j') = X i' j' :=
      fun X i' j' => by simp [liftM, Fin.succ_ne_zero]
    have hlift_mul : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, liftM (X * Y) = liftM X * liftM Y := by
      intro X Y
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hlift_zero_zero, hlift_zero_succ, hlift_succ_zero]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hlift_zero_zero, hlift_zero_succ]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hlift_zero_zero, hlift_succ_zero]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hlift_succ_zero, hlift_zero_succ, hlift_succ_succ]
    have hlift_one : liftM 1 = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        simp [hlift_zero_zero, hlift_zero_succ, hlift_succ_zero, hlift_succ_succ, Matrix.one_apply,
          Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    let R : (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)ˣ :=
      ⟨liftM P'.1, liftM P'⁻¹.1, by rw [← hlift_mul, Units.mul_inv, hlift_one],
        by rw [← hlift_mul, Units.inv_mul, hlift_one]⟩
    refine ⟨R * Qu⁻¹, ?_⟩
    have hconj : (R * Qu⁻¹).1 * M * (R * Qu⁻¹)⁻¹.1 = R.1 * N * R⁻¹.1 := by
      simp [N, mul_assoc]
    rw [hconj]
    intro i j hij
    simp only [id_eq] at hij
    revert hij
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro hij; exfalso; exact Fin.not_lt_zero j hij
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro _
        simp only [R, Units.val_mk, Units.inv_mk, Matrix.mul_apply, Fin.sum_univ_succ,
          hlift_succ_zero, hlift_zero_zero, hlift_succ_succ,
          zero_mul, mul_zero, zero_add, add_zero, mul_one, Finset.sum_const_zero]
        apply Finset.sum_eq_zero
        intro m _
        rw [hNcol0 m.succ, if_neg (Fin.succ_ne_zero m), mul_zero]
      · intro hij
        have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hij
        have hblk : (R.1 * N * R⁻¹.1) i'.succ j'.succ = (P'.1 * N' * P'⁻¹.1) i' j' := by
          simp only [R, Units.val_mk, Units.inv_mk, N', Matrix.mul_apply, Matrix.submatrix_apply,
            Fin.sum_univ_succ, hlift_succ_zero, hlift_zero_succ, hlift_succ_succ,
            zero_mul, mul_zero, zero_add]
        rw [hblk]
        exact hP' hij'

private lemma sum_orderEmbOfFin_val {d r : ℕ} (I : SubIdx d r) :
    ∑ a : Fin r, (I.1.orderEmbOfFin I.2 a).val = I.1.sum Fin.val := by
  rw [← Finset.sum_image (f := fun i : Fin d => i.val)
    (g := I.1.orderEmbOfFin I.2) (fun a _ b _ h => (I.1.orderEmbOfFin I.2).injective h)]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ Finset.orderEmbOfFin_mem I.1 I.2 a,
    fun hx => by
      have : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact this⟩

private lemma prod_orderEmbOfFin {α : Type*} [CommMonoid α] {d r : ℕ}
    (I : SubIdx d r) (f : Fin d → α) :
    ∏ a : Fin r, f (I.1.orderEmbOfFin I.2 a) = ∏ i ∈ I.1, f i := by
  rw [← Finset.prod_image (f := f)
    (g := I.1.orderEmbOfFin I.2) (fun a _ b _ h => (I.1.orderEmbOfFin I.2).injective h)]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ Finset.orderEmbOfFin_mem I.1 I.2 a,
    fun hx => by
      have : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact this⟩

/-- For an upper-triangular complex matrix `U`, the characteristic polynomial of `compound r U`
is the product of `(X - C (∏ i ∈ I, U i i))` over all `r`-element subsets `I`. -/
private lemma charpoly_compound_of_upperTriangular {d : ℕ} (r : ℕ)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : U.BlockTriangular id) :
    (compound r U).charpoly =
      ∏ I : SubIdx d r, (X - C (∏ i ∈ I.1, U i i)) := by
  let wt : SubIdx d r → ℕ := fun I => I.1.sum Fin.val
  have htri_entry : ∀ I J : SubIdx d r,
      (wt J < wt I ∨ (wt I = wt J ∧ I ≠ J)) → compound r U I J = 0 := by
    intro I J hIJ
    simp only [compound, Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    suffices hprod : ∏ a : Fin r, U (I.1.orderEmbOfFin I.2 (σ a)) (J.1.orderEmbOfFin J.2 a) = 0 by
      simp [hprod]
    by_contra hne
    have hle : ∀ a : Fin r, (I.1.orderEmbOfFin I.2 (σ a)).val ≤ (J.1.orderEmbOfFin J.2 a).val := by
      intro a
      by_contra hlt
      push Not at hlt
      have h0 : U (I.1.orderEmbOfFin I.2 (σ a)) (J.1.orderEmbOfFin J.2 a) = 0 := hU hlt
      exact hne (Finset.prod_eq_zero (Finset.mem_univ a) h0)
    have hI : wt I = ∑ a : Fin r, (I.1.orderEmbOfFin I.2 (σ a)).val := by
      rw [Equiv.sum_comp σ (fun b : Fin r => (I.1.orderEmbOfFin I.2 b).val)]
      exact (sum_orderEmbOfFin_val I).symm
    have hJ : wt J = ∑ a : Fin r, (J.1.orderEmbOfFin J.2 a).val := (sum_orderEmbOfFin_val J).symm
    have hsum_le : wt I ≤ wt J := by
      rw [hI, hJ]
      exact Finset.sum_le_sum (fun a _ => hle a)
    rcases hIJ with hlt | ⟨heq, hneIJ⟩
    · exact not_lt.mpr hsum_le hlt
    · have hall_eq : ∀ a ∈ (Finset.univ : Finset (Fin r)),
          (I.1.orderEmbOfFin I.2 (σ a)).val = (J.1.orderEmbOfFin J.2 a).val :=
        (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).mp (by rw [← hI, ← hJ, heq])
      apply hneIJ
      apply Subtype.ext
      ext x
      constructor
      · intro hx
        have : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨b, rfl⟩ := this
        have hxb : I.1.orderEmbOfFin I.2 b = J.1.orderEmbOfFin J.2 (σ.symm b) := by
          have := Fin.ext (hall_eq (σ.symm b) (Finset.mem_univ _))
          simpa using this
        rw [hxb]
        exact Finset.orderEmbOfFin_mem J.1 J.2 (σ.symm b)
      · intro hx
        have : x ∈ Set.range (J.1.orderEmbOfFin J.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨a, rfl⟩ := this
        have hxa : I.1.orderEmbOfFin I.2 (σ a) = J.1.orderEmbOfFin J.2 a :=
          Fin.ext (hall_eq a (Finset.mem_univ a))
        rw [← hxa]
        exact Finset.orderEmbOfFin_mem I.1 I.2 (σ a)
  have hdiag_entry : ∀ I : SubIdx d r, compound r U I I = ∏ i ∈ I.1, U i i := by
    intro I
    simp only [compound]
    have hsub_tri : (U.submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2)).BlockTriangular id := by
      intro a b hab
      exact hU ((I.1.orderEmbOfFin I.2).lt_iff_lt.mpr hab)
    rw [Matrix.BlockTriangular.det hsub_tri]
    have himg : Finset.univ.image (id : Fin r → Fin r) = Finset.univ := by simp
    rw [himg]
    have h1 : ∀ a : Fin r,
        ((U.submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2)).toSquareBlock id a).det =
          U (I.1.orderEmbOfFin I.2 a) (I.1.orderEmbOfFin I.2 a) := by
      intro a
      let _ : Unique { b : Fin r // id b = a } := ⟨⟨⟨a, rfl⟩⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
      rw [Matrix.det_unique]
      rfl
    simp_rw [h1]
    exact prod_orderEmbOfFin I (fun i => U i i)
  have hch_tri : (compound r U).charmatrix.BlockTriangular wt := by
    intro I J hlt
    have hne : I ≠ J := fun h => by subst h; exact lt_irrefl _ hlt
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [if_neg hne, htri_entry I J (Or.inl hlt), map_zero, sub_zero]
  rw [Matrix.charpoly, Matrix.BlockTriangular.det hch_tri]
  have hblock : ∀ k : ℕ, ((compound r U).charmatrix.toSquareBlock wt k).det =
      ∏ I ∈ Finset.univ.filter (fun I : SubIdx d r => wt I = k),
        (X - C (∏ i ∈ I.1, U i i)) := by
    intro k
    have hdiag : (compound r U).charmatrix.toSquareBlock wt k =
        Matrix.diagonal (fun I : { I : SubIdx d r // wt I = k } =>
          X - C (∏ i ∈ I.1.1, U i i)) := by
      funext ⟨I, hI⟩ ⟨J, hJ⟩
      change (compound r U).charmatrix I J =
        Matrix.diagonal (fun K : { K : SubIdx d r // wt K = k } =>
          X - C (∏ i ∈ K.1.1, U i i)) ⟨I, hI⟩ ⟨J, hJ⟩
      simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply]
      by_cases hIJ : I = J
      · subst hIJ
        simp [hdiag_entry]
      · rw [if_neg hIJ, if_neg (fun h => hIJ (congrArg Subtype.val h)),
          htri_entry I J (Or.inr ⟨hI.trans hJ.symm, hIJ⟩), map_zero, sub_zero]
    rw [hdiag, Matrix.det_diagonal]
    rw [Finset.prod_subtype (Finset.univ.filter (fun I : SubIdx d r => wt I = k))]
    intro I; simp
  simp_rw [hblock]
  exact Finset.prod_fiberwise_of_maps_to (g := wt) (s := Finset.univ)
    (t := Finset.univ.image wt)
    (fun I _ => Finset.mem_image_of_mem wt (Finset.mem_univ I))
    (fun I => X - C (∏ i ∈ I.1, U i i))

/-- For any complex `d × d` matrix `M`, there is an ordering `μ : Fin d → ℂ` of its eigenvalues
such that `M.charpoly = ∏ i, (X - C (μ i))` and `(compound r M).charpoly = ∏ I, (X - C (∏ i ∈ I, μ i))`. -/
private lemma exists_eigs_charpoly_compound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ∃ μ : Fin d → ℂ,
      M.charpoly = ∏ i : Fin d, (X - C (μ i)) ∧
      ∀ r : ℕ, (compound r M).charpoly = ∏ I : SubIdx d r, (X - C (∏ i ∈ I.1, μ i)) := by
  obtain ⟨P, hU⟩ := exists_upper_triangular_complex M
  let U := P.1 * M * P⁻¹.1
  have hU' : U.BlockTriangular id := hU
  refine ⟨fun i => U i i, ?_, ?_⟩
  · have hsim : U.charpoly = M.charpoly := by
      calc U.charpoly = (P.1 * (M * P⁻¹.1)).charpoly := by simp [U, mul_assoc]
        _ = (M * P⁻¹.1 * P.1).charpoly := Matrix.charpoly_mul_comm _ _
        _ = M.charpoly := by simp [mul_assoc]
    rw [← hsim]
    have hch_tri : U.charmatrix.BlockTriangular id := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [if_neg hne, hU' hij, map_zero, sub_zero]
    rw [Matrix.charpoly, Matrix.BlockTriangular.det hch_tri]
    have himg : Finset.univ.image (id : Fin d → Fin d) = Finset.univ := by simp
    rw [himg]
    apply Finset.prod_congr rfl
    intro i _
    let _ : Unique { a : Fin d // id a = i } := ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
    rw [Matrix.det_unique]
    change U.charmatrix i i = X - C (U i i)
    simp [Matrix.charmatrix, Matrix.scalar_apply]
  · intro r
    have hcu : compound r U = compound r P.1 * compound r M * compound r P⁻¹.1 := by
      simp [U, compound_mul]
    have hunit : compound r P⁻¹.1 * compound r P.1 = 1 := by
      rw [← compound_mul, Units.inv_mul, compound_one]
    have hsim : (compound r U).charpoly = (compound r M).charpoly := by
      calc (compound r U).charpoly
          = (compound r P.1 * (compound r M * compound r P⁻¹.1)).charpoly := by
              rw [hcu, mul_assoc]
        _ = (compound r M * compound r P⁻¹.1 * compound r P.1).charpoly :=
              Matrix.charpoly_mul_comm _ _
        _ = (compound r M).charpoly := by rw [mul_assoc, hunit, mul_one]
    rw [← hsim]
    exact charpoly_compound_of_upperTriangular r U hU

/-! ### Module 2: Spectral radius, compound properties, matrix power decay, and rank-1 splitting -/

private lemma charpoly_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  Matrix.charpoly_map M Complex.ofRealHom

/-- Spectral radius of a real matrix indexed by any finite type `ι`. -/
private noncomputable def spectralRad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  (((M.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)).getD 0 0

private lemma charpoly_complex_splits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    M.charpoly.roots.card = Fintype.card ι ∧
      M.charpoly = (M.charpoly.roots.map (fun z => X - C z)).prod := by
  have hsp : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hdeg : M.charpoly.natDegree = Fintype.card ι := M.charpoly_natDegree_eq_dim
  have hcard : M.charpoly.roots.card = Fintype.card ι := by
    rw [← hdeg]
    exact Polynomial.splits_iff_card_roots.mp hsp
  refine ⟨hcard, ?_⟩
  have hprod := Polynomial.Splits.eq_prod_roots hsp
  rw [M.charpoly_monic.leadingCoeff, map_one, one_mul] at hprod
  exact hprod

private lemma charpoly_eval_zero_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    M.charpoly.eval 0 = (-1 : ℂ) ^ Fintype.card ι * M.det := by
  rw [Matrix.charpoly]
  change (Polynomial.evalRingHom 0) M.charmatrix.det = _
  rw [RingHom.map_det]
  have hmat : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix M.charmatrix = -M := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
  rw [hmat, Matrix.det_neg]

private lemma eigenvalueModulus_eq_spectralRad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    eigenvalueModulus M 0 = spectralRad M := rfl

private lemma sorted_moduli_length {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (((M.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)).length =
      Fintype.card ι := by
  rw [Multiset.length_sort, Multiset.card_map]
  exact (charpoly_complex_splits (M.map Complex.ofReal)).1

private lemma spectralRad_ge_norm_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {z : ℂ} (hz : z ∈ (M.map Complex.ofReal).charpoly.roots) :
    ‖z‖ ≤ spectralRad M := by
  set L := ((M.map Complex.ofReal).charpoly.roots.map (fun w : ℂ => ‖w‖)).sort (· ≥ ·)
  have hmem : ‖z‖ ∈ L := by
    rw [Multiset.mem_sort]
    exact Multiset.mem_map_of_mem _ hz
  have hsorted : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  cases hL : L with
  | nil => simp [hL] at hmem
  | cons a t =>
    simp only [spectralRad, L, hL, List.getD_cons_zero]
    rw [hL] at hmem hsorted
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact le_rfl
    · exact (List.pairwise_cons.mp hsorted).1 ‖z‖ ht

private lemma exists_root_norm_eq_spectralRad {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    ∃ z ∈ (M.map Complex.ofReal).charpoly.roots, ‖z‖ = spectralRad M := by
  set L := ((M.map Complex.ofReal).charpoly.roots.map (fun w : ℂ => ‖w‖)).sort (· ≥ ·)
  have hlen : 0 < L.length := by
    rw [sorted_moduli_length M]
    exact Fintype.card_pos
  cases hL : L with
  | nil => simp [hL] at hlen
  | cons a t =>
    have ha : a ∈ L := by rw [hL]; simp
    rw [Multiset.mem_sort, Multiset.mem_map] at ha
    obtain ⟨z, hz, hza⟩ := ha
    exact ⟨z, hz, by simpa [spectralRad, L, hL] using hza⟩

private lemma spectralRad_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    0 ≤ spectralRad M := by
  by_cases hne : Nonempty ι
  · obtain ⟨z, _, hz⟩ := exists_root_norm_eq_spectralRad M
    rw [← hz]; exact norm_nonneg z
  · have hlen : (((M.map Complex.ofReal).charpoly.roots.map (fun w : ℂ => ‖w‖)).sort (· ≥ ·)).length = 0 := by
      rw [sorted_moduli_length M, Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
    cases hL : (((M.map Complex.ofReal).charpoly.roots.map (fun w : ℂ => ‖w‖)).sort (· ≥ ·)) with
    | nil => simp [spectralRad, hL]
    | cons _ _ => simp [hL] at hlen

private lemma spectralRad_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) {r : ℝ} :
    spectralRad M ≤ r ↔ ∀ z ∈ (M.map Complex.ofReal).charpoly.roots, ‖z‖ ≤ r := by
  constructor
  · intro h z hz; exact (spectralRad_ge_norm_root M hz).trans h
  · intro h
    obtain ⟨z, hz, hzr⟩ := exists_root_norm_eq_spectralRad M
    rw [← hzr]; exact h z hz

private lemma spectralRad_lt_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) {r : ℝ} :
    spectralRad M < r ↔ ∀ z ∈ (M.map Complex.ofReal).charpoly.roots, ‖z‖ < r := by
  constructor
  · intro h z hz; exact lt_of_le_of_lt (spectralRad_ge_norm_root M hz) h
  · intro h
    obtain ⟨z, hz, hzr⟩ := exists_root_norm_eq_spectralRad M
    rw [← hzr]; exact h z hz

private lemma eigenvalueModulus_antitone {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {i j : ℕ} (hij : i ≤ j) (hj : j < d) :
    eigenvalueModulus M j ≤ eigenvalueModulus M i := by
  set L := ((M.map Complex.ofReal).charpoly.roots.map (fun w : ℂ => ‖w‖)).sort (· ≥ ·)
  have hlen : L.length = d := by
    change (((M.map Complex.ofReal).charpoly.roots.map (fun w : ℂ => ‖w‖)).sort (· ≥ ·)).length = d
    rw [sorted_moduli_length M, Fintype.card_fin]
  have hi : i < L.length := by omega
  have hj' : j < L.length := by omega
  simp only [eigenvalueModulus, L, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj', Option.getD_some]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _) i j hi hj' hlt

private lemma eigenvalueModulus_pos_of_det_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hdet : M.det ≠ 0) {i : ℕ} (hi : i < d) :
    0 < eigenvalueModulus M i := by
  set L := ((M.map Complex.ofReal).charpoly.roots.map (fun w : ℂ => ‖w‖)).sort (· ≥ ·)
  have hlen : L.length = d := by
    change (((M.map Complex.ofReal).charpoly.roots.map (fun w : ℂ => ‖w‖)).sort (· ≥ ·)).length = d
    rw [sorted_moduli_length M, Fintype.card_fin]
  have hi' : i < L.length := by omega
  simp only [eigenvalueModulus, L, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]
  have hmem : L[i] ∈ L := List.getElem_mem hi'
  rw [Multiset.mem_sort, Multiset.mem_map] at hmem
  obtain ⟨z, hz, hzeq⟩ := hmem
  rw [← hzeq, norm_pos_iff]
  intro hz0
  subst hz0
  have hroot : (M.map Complex.ofReal).charpoly.IsRoot 0 := Polynomial.isRoot_of_mem_roots hz
  have hdet0 : (M.map Complex.ofReal).det = 0 := by
    have hch : (M.map Complex.ofReal).charpoly.eval 0 = (-1 : ℂ) ^ d * (M.map Complex.ofReal).det := by
      simpa [Fintype.card_fin] using charpoly_eval_zero_eq (M.map Complex.ofReal)
    have h0 := Polynomial.IsRoot.def.mp hroot
    rw [hch] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exfalso; exact pow_ne_zero d (by norm_num) h
    · exact h
  have hdetC : (M.map Complex.ofReal).det = (M.det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom M).symm
  rw [hdetC, Complex.ofReal_eq_zero] at hdet0
  exact hdet hdet0

private lemma charpoly_smul_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (c : ℂ) (hc : c ≠ 0) :
    (c • M).charpoly.roots = M.charpoly.roots.map (fun z => c * z) := by
  have hsp1 := charpoly_complex_splits M
  have hpoly : (c • M).charpoly = (M.charpoly.roots.map (fun z => X - C (c * z))).prod := by
    apply Polynomial.funext
    intro x
    have h1 : (c • M).charpoly.eval x = (x • (1 : Matrix ι ι ℂ) - c • M).det := by
      rw [Matrix.charpoly]
      change (Polynomial.evalRingHom x) (c • M).charmatrix.det = _
      rw [RingHom.map_det]
      congr 1; ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
    have h2 : M.charpoly.eval (x / c) = ((x / c) • (1 : Matrix ι ι ℂ) - M).det := by
      rw [Matrix.charpoly]
      change (Polynomial.evalRingHom (x / c)) M.charmatrix.det = _
      rw [RingHom.map_det]
      congr 1; ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
    have hmat : x • (1 : Matrix ι ι ℂ) - c • M = c • ((x / c) • (1 : Matrix ι ι ℂ) - M) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, mul_div_cancel₀ _ hc, mul_sub]
    rw [h1, hmat, Matrix.det_smul, ← h2]
    conv_lhs => rw [hsp1.2]
    rw [← hsp1.1]
    simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    generalize M.charpoly.roots = s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
      calc c ^ s.card * c * ((x / c - a) * (Multiset.map (fun a => x / c - a) s).prod)
          = (c * (x / c - a)) * (c ^ s.card * (Multiset.map (fun a => x / c - a) s).prod) := by ring
        _ = (x - c * a) * (Multiset.map (fun a => x - c * a) s).prod := by
            rw [ih, mul_sub, mul_div_cancel₀ _ hc]
  rw [hpoly]
  have h1 : Multiset.map (fun z => X - C (c * z)) M.charpoly.roots =
      (M.charpoly.roots.map (fun z => c * z)).map (fun z => X - C z) := by
    rw [Multiset.map_map]; rfl
  rw [h1]
  exact Polynomial.roots_multiset_prod_X_sub_C _

private lemma list_eq_of_perm_of_pairwise_ge {l₁ l₂ : List ℝ}
    (hperm : l₁.Perm l₂) (h1 : l₁.Pairwise (· ≥ ·)) (h2 : l₂.Pairwise (· ≥ ·)) : l₁ = l₂ :=
  hperm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hba hab) h1 h2

private lemma sort_map_mul_pos (s : Multiset ℝ) {c : ℝ} (hc : 0 < c) :
    (s.map (fun x => c * x)).sort (· ≥ ·) = (s.sort (· ≥ ·)).map (fun x => c * x) := by
  have hperm : ((s.map (fun x => c * x)).sort (· ≥ ·)).Perm
      ((s.sort (· ≥ ·)).map (fun x => c * x)) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Multiset.sort_eq]
  have h1 : ((s.map (fun x => c * x)).sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have h2 : ((s.sort (· ≥ ·)).map (fun x => c * x)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    exact (Multiset.pairwise_sort s (· ≥ ·)).imp (fun {a b} hab => mul_le_mul_of_nonneg_left hab hc.le)
  exact list_eq_of_perm_of_pairwise_ge hperm h1 h2

private lemma eigenvalueModulus_smul_pos {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {c : ℝ} (hc : 0 < c) (i : ℕ) :
    eigenvalueModulus (c • M) i = c * eigenvalueModulus M i := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hmap : ((c • M).map Complex.ofReal) = (c : ℂ) • (M.map Complex.ofReal) := by
    ext a b; simp
  have hroots : ((c • M).map Complex.ofReal).charpoly.roots =
      (M.map Complex.ofReal).charpoly.roots.map (fun z => (c : ℂ) * z) := by
    rw [hmap]; exact charpoly_smul_roots _ _ hcC
  have hnorms : ((c • M).map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖) =
      ((M.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).map (fun x => c * x) := by
    rw [hroots, Multiset.map_map, Multiset.map_map]
    congr 1; funext z
    simp [Real.norm_of_nonneg hc.le]
  simp only [eigenvalueModulus, hnorms, sort_map_mul_pos _ hc]
  set L := ((M.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)
  by_cases hi : i < L.length
  · have hi' : i < (L.map (fun x => c * x)).length := by simpa using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
  · have hi' : ¬ i < (L.map (fun x => c * x)).length := by simpa using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi),
      List.getElem?_eq_none (not_lt.mp hi')]

private lemma spectralRad_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (c : ℝ) :
    spectralRad (c • M) = |c| * spectralRad M := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, abs_zero, zero_mul]
    by_cases hne : Nonempty ι
    · obtain ⟨z, hz, hzr⟩ := exists_root_norm_eq_spectralRad (0 : Matrix ι ι ℝ)
      rw [← hzr]
      have hch : ((0 : Matrix ι ι ℝ).map Complex.ofReal).charpoly = X ^ Fintype.card ι := by
        simp [Matrix.charpoly_zero]
      rw [hch, Polynomial.roots_X_pow] at hz
      have hz0 : z = 0 := by
        have := Multiset.mem_nsmul.mp hz
        exact Multiset.mem_singleton.mp this.2
      simp [hz0]
    · have hcard0 : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
      set L := (((0 : Matrix ι ι ℝ).map Complex.ofReal).charpoly.roots.map
        (fun w : ℂ => ‖w‖)).sort (· ≥ ·)
      have hlen : L.length = 0 := by
        change ((((0 : Matrix ι ι ℝ).map Complex.ofReal).charpoly.roots.map
          (fun w : ℂ => ‖w‖)).sort (· ≥ ·)).length = 0
        rw [sorted_moduli_length, hcard0]
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hlen
      change L.getD 0 0 = 0
      rw [hLnil]; rfl
  · have hcp : 0 < |c| := abs_pos.mpr hc
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hmap : ((c • M).map Complex.ofReal) = (c : ℂ) • (M.map Complex.ofReal) := by
      ext a b; simp
    have hroots : ((c • M).map Complex.ofReal).charpoly.roots =
        (M.map Complex.ofReal).charpoly.roots.map (fun z => (c : ℂ) * z) := by
      rw [hmap]; exact charpoly_smul_roots _ _ hcC
    have hnorms : ((c • M).map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖) =
        ((M.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).map (fun x => |c| * x) := by
      rw [hroots, Multiset.map_map, Multiset.map_map]
      congr 1; funext z
      simp [Complex.norm_real, Real.norm_eq_abs]
    simp only [spectralRad, hnorms, sort_map_mul_pos _ hcp]
    cases hL : (((M.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)) with
    | nil => simp
    | cons a t => simp

private lemma roots_prod_X_sub_C_univ {α : Type*} [Fintype α] (f : α → ℂ) :
    (∏ a : α, (X - C (f a))).roots = Finset.univ.val.map f := by
  have h : (∏ a : α, (X - C (f a))) = ((Finset.univ.val.map f).map (fun z => X - C z)).prod := by
    rw [Multiset.map_map]; rfl
  rw [h]
  exact Polynomial.roots_multiset_prod_X_sub_C _

private lemma fin_orderEmb_le {d r : ℕ} (e : Fin r ↪o Fin d) (a : Fin r) : a.val ≤ (e a).val := by
  obtain ⟨k, hk⟩ := a
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : e ⟨k, Nat.lt_of_succ_lt hk⟩ < e ⟨k + 1, hk⟩ :=
      e.strictMono (by exact Nat.lt_succ_self k)
    have hle := ih (Nat.lt_of_succ_lt hk)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hle hlt)

private lemma spectralRad_compound {d r : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (_hr1 : 1 ≤ r) (hrd : r ≤ d) :
    spectralRad (compound r M) = ∏ j : Fin r, eigenvalueModulus M j.val := by
  obtain ⟨μ, hM, hC⟩ := exists_eigs_charpoly_compound (M.map Complex.ofReal)
  have hMroots : (M.map Complex.ofReal).charpoly.roots = Finset.univ.val.map μ := by
    rw [hM]; exact roots_prod_X_sub_C_univ μ
  have hCroots : ((compound r M).map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map (fun I : SubIdx d r => ∏ i ∈ I.1, μ i) := by
    have hcm : (compound r M).map Complex.ofReal = compound r (M.map Complex.ofReal) :=
      compound_map Complex.ofRealHom r M
    rw [hcm, hC r]
    exact roots_prod_X_sub_C_univ (fun I : SubIdx d r => ∏ i ∈ I.1, μ i)
  let σ : Equiv.Perm (Fin d) := Tuple.sort (fun i : Fin d => OrderDual.toDual ‖μ i‖)
  have hσ_anti : Antitone (fun j : Fin d => ‖μ (σ j)‖) := by
    intro a b hab
    exact Tuple.monotone_sort (fun i : Fin d => OrderDual.toDual ‖μ i‖) hab
  set L := ((M.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)
  have hLlen : L.length = d := by
    change (((M.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)).length = d
    rw [sorted_moduli_length M, Fintype.card_fin]
  have hL_eq : L = List.ofFn (fun j : Fin d => ‖μ (σ j)‖) := by
    apply list_eq_of_perm_of_pairwise_ge
    · rw [← Multiset.coe_eq_coe]
      have h1 : (L : Multiset ℝ) = Finset.univ.val.map (fun i : Fin d => ‖μ i‖) := by
        simp only [L, Multiset.sort_eq, hMroots, Multiset.map_map, Function.comp_def]
      rw [h1]
      have h2 : (List.ofFn (fun j : Fin d => ‖μ (σ j)‖) : Multiset ℝ) =
          Finset.univ.val.map (fun j : Fin d => ‖μ (σ j)‖) := by
        rw [List.ofFn_eq_map, ← Multiset.map_coe]
        rfl
      rw [h2]
      have h3 : Finset.univ.val.map (fun j : Fin d => ‖μ (σ j)‖) =
          (Finset.univ.val.map σ).map (fun i : Fin d => ‖μ i‖) := by
        rw [Multiset.map_map]; rfl
      rw [h3]
      congr 1
      have hbij : Finset.univ.val.map σ = (Finset.univ : Finset (Fin d)).val := by
        have : Finset.univ.image σ = Finset.univ := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact ⟨σ.symm x, σ.apply_symm_apply x⟩
        have hnd : (Finset.univ.val.map σ).Nodup :=
          Finset.univ.nodup.map σ.injective
        rw [← Finset.val_inj] at this
        simp only [Finset.image_val, Multiset.dedup_eq_self.mpr hnd] at this
        exact this
      exact hbij.symm
    · exact Multiset.pairwise_sort _ _
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      exact hσ_anti (Fin.mk_le_mk.mpr hij.le)
  have hσ : ∀ j : Fin d, ‖μ (σ j)‖ = eigenvalueModulus M j.val := by
    intro j
    change ‖μ (σ j)‖ = L.getD j.val 0
    rw [hL_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
    simp
  have hne : Nonempty (SubIdx d r) := by
    let s : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => j.val < r)
    have hs : s.card = r := by
      have : s = (Finset.univ : Finset (Fin r)).image (fun j : Fin r => ⟨j.val, by omega⟩) := by
        ext x; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by subst hj; exact j.isLt⟩
      rw [this, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.card_fin]
    exact ⟨⟨s, hs⟩⟩
  apply le_antisymm
  · rw [spectralRad_le_iff]
    intro z hz
    rw [hCroots, Multiset.mem_map] at hz
    obtain ⟨I, _, rfl⟩ := hz
    rw [norm_prod]
    let J : Finset (Fin d) := I.1.image σ.symm
    have hJcard : J.card = r := by
      rw [Finset.card_image_of_injective _ σ.symm.injective, I.2]
    have hprod_eq : ∏ i ∈ I.1, ‖μ i‖ = ∏ j ∈ J, eigenvalueModulus M j.val := by
      rw [Finset.prod_image (fun a _ b _ h => σ.symm.injective h)]
      apply Finset.prod_congr rfl
      intro i _
      rw [← hσ (σ.symm i), Equiv.apply_symm_apply]
    rw [hprod_eq]
    rw [← prod_orderEmbOfFin ⟨J, hJcard⟩ (fun j : Fin d => eigenvalueModulus M j.val)]
    apply Finset.prod_le_prod
    · intro a _
      rw [← hσ ((J.orderEmbOfFin hJcard) a)]; exact norm_nonneg _
    · intro a _
      exact eigenvalueModulus_antitone M (fin_orderEmb_le (J.orderEmbOfFin hJcard) a)
        ((J.orderEmbOfFin hJcard) a).isLt
  · let topSet : Finset (Fin d) :=
      (Finset.univ : Finset (Fin r)).image (fun j : Fin r => σ ⟨j.val, by omega⟩)
    have htop_card : topSet.card = r := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := congrArg Fin.val (σ.injective h); simpa using this)), Finset.card_fin]
    let I₀ : SubIdx d r := ⟨topSet, htop_card⟩
    have hmem : (∏ i ∈ I₀.1, μ i) ∈ ((compound r M).map Complex.ofReal).charpoly.roots := by
      rw [hCroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ I₀)
    have hnorm : ‖∏ i ∈ I₀.1, μ i‖ = ∏ j : Fin r, eigenvalueModulus M j.val := by
      rw [norm_prod]
      simp only [I₀, topSet]
      rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by
        have := congrArg Fin.val (σ.injective h); simpa using this))]
      apply Finset.prod_congr rfl
      intro j _
      exact hσ ⟨j.val, by omega⟩
    rw [← hnorm]
    exact spectralRad_ge_norm_root (compound r M) hmem

private lemma det_compound_ne_zero {d r : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hdet : M.det ≠ 0) :
    (compound r M).det ≠ 0 := by
  obtain ⟨μ, hM, hC⟩ := exists_eigs_charpoly_compound (M.map Complex.ofReal)
  have hμ0 : ∀ i : Fin d, μ i ≠ 0 := by
    intro i hi
    have h0 : (M.map Complex.ofReal).charpoly.eval 0 = 0 := by
      rw [hM, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [charpoly_eval_zero_eq, Fintype.card_fin] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact pow_ne_zero d (by norm_num) h
    · have hdetC : (M.map Complex.ofReal).det = (M.det : ℂ) :=
        (RingHom.map_det Complex.ofRealHom M).symm
      rw [hdetC, Complex.ofReal_eq_zero] at h
      exact hdet h
  intro hcdet0
  have hc0 : ((compound r M).map Complex.ofReal).charpoly.eval 0 = 0 := by
    have hdetC : ((compound r M).map Complex.ofReal).det = ((compound r M).det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom (compound r M)).symm
    rw [charpoly_eval_zero_eq, hdetC, hcdet0, Complex.ofReal_zero, mul_zero]
  have hcm : (compound r M).map Complex.ofReal = compound r (M.map Complex.ofReal) :=
    compound_map Complex.ofRealHom r M
  rw [hcm, hC r, Polynomial.eval_prod] at hc0
  rw [Finset.prod_eq_zero_iff] at hc0
  obtain ⟨I, _, hI⟩ := hc0
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_eq_zero] at hI
  rw [Finset.prod_eq_zero_iff] at hI
  obtain ⟨i, _, hi⟩ := hI
  exact hμ0 i hi

/-- Elementary symmetric polynomial formula for coefficients of `∏ i ∈ s, (X - C (μ i))`. -/
private lemma prod_X_sub_C_coeff {α : Type*} [DecidableEq α] (s : Finset α) (μ : α → ℂ) :
    ∀ r : ℕ, r ≤ s.card →
      (∏ i ∈ s, (X - C (μ i))).coeff (s.card - r) =
        (-1 : ℂ) ^ r * ∑ I ∈ s.powersetCard r, ∏ i ∈ I, μ i := by
  induction s using Finset.induction_on with
  | empty =>
    intro r hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp
  | insert a s ha ih =>
    intro r hr
    rw [Finset.card_insert_of_notMem ha] at hr
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.sub_zero, pow_zero, one_mul, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.prod_empty]
      have hmon : (∏ i ∈ insert a s, (X - C (μ i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (μ i))
      have hdeg : (∏ i ∈ insert a s, (X - C (μ i))).natDegree = s.card + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (μ i))]
        simp [Finset.card_insert_of_notMem ha]
      rw [Finset.prod_insert ha] at hmon hdeg
      rw [← hdeg]
      exact hmon.leadingCoeff
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      have hk : k ≤ s.card := Nat.le_of_succ_le_succ hr
      have hsub_eq : (s.card + 1) - (k + 1) = s.card - k := by omega
      rw [hsub_eq, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hXcoeff : (X * ∏ i ∈ s, (X - C (μ i))).coeff (s.card - k) =
          if k = s.card then 0 else (∏ i ∈ s, (X - C (μ i))).coeff (s.card - (k + 1)) := by
        by_cases hks : k = s.card
        · subst hks; simp
        · have hpos : s.card - k = (s.card - (k + 1)) + 1 := by omega
          rw [if_neg hks, hpos, Polynomial.coeff_X_mul]
      rw [hXcoeff, ih k hk]
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      swap
      · rw [Finset.disjoint_left]
        intro I hI1 hI2
        rw [Finset.mem_powersetCard] at hI1
        rw [Finset.mem_image] at hI2
        obtain ⟨J, _, rfl⟩ := hI2
        exact ha (hI1.1 (Finset.mem_insert_self a J))
      rw [Finset.sum_image (fun J₁ hJ₁ J₂ hJ₂ h => by
        have h1 : a ∉ J₁ := fun hmem => ha ((Finset.mem_powersetCard.mp hJ₁).1 hmem)
        have h2 : a ∉ J₂ := fun hmem => ha ((Finset.mem_powersetCard.mp hJ₂).1 hmem)
        have := congrArg (fun t => t.erase a) h
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
      have hsum_ins : ∑ J ∈ s.powersetCard k, ∏ i ∈ insert a J, μ i =
          μ a * ∑ J ∈ s.powersetCard k, ∏ i ∈ J, μ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro J hJ
        have hna : a ∉ J := fun hmem => ha ((Finset.mem_powersetCard.mp hJ).1 hmem)
        exact Finset.prod_insert hna
      rw [hsum_ins]
      by_cases hks : k = s.card
      · subst hks
        have hemp : s.powersetCard (s.card + 1) = ∅ :=
          Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self _)
        rw [if_pos rfl, hemp, Finset.sum_empty, zero_add, pow_succ]
        ring
      · rw [if_neg hks, ih (k + 1) (by omega), pow_succ]
        ring

private lemma coeff_charpoly_eq_trace_compound {d r : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (_hr1 : 1 ≤ r) (hrd : r ≤ d) :
    (M.map Complex.ofReal).charpoly.coeff (d - r) =
      (-1 : ℂ) ^ r * ((compound r M).trace : ℂ) := by
  obtain ⟨μ, hM, hC⟩ := exists_eigs_charpoly_compound (M.map Complex.ofReal)
  have hcoeff := prod_X_sub_C_coeff (Finset.univ : Finset (Fin d)) μ r (by simpa using hrd)
  simp only [Finset.card_univ, Fintype.card_fin] at hcoeff
  rw [hM, hcoeff]
  congr 1
  have htr : ((compound r M).trace : ℂ) = ((compound r M).map Complex.ofReal).trace := by
    simp [Matrix.trace]
  have hcm : (compound r M).map Complex.ofReal = compound r (M.map Complex.ofReal) :=
    compound_map Complex.ofRealHom r M
  rw [htr, hcm]
  have hne : Nonempty (SubIdx d r) := by
    let s : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => j.val < r)
    have hs : s.card = r := by
      have : s = (Finset.univ : Finset (Fin r)).image (fun j : Fin r => ⟨j.val, by omega⟩) := by
        ext x; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by subst hj; exact j.isLt⟩
      rw [this, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.card_fin]
    exact ⟨⟨s, hs⟩⟩
  have htr_poly : (compound r (M.map Complex.ofReal)).trace =
      -((compound r (M.map Complex.ofReal)).charpoly.coeff (Fintype.card (SubIdx d r) - 1)) := by
    rw [Matrix.trace_eq_neg_charpoly_coeff]
  rw [htr_poly, hC r]
  have h1 := prod_X_sub_C_coeff (Finset.univ : Finset (SubIdx d r))
    (fun I => ∏ i ∈ I.1, μ i) 1
    (Nat.succ_le_of_lt (by simpa using Fintype.card_pos (α := SubIdx d r)))
  simp only [Finset.card_univ, pow_one, neg_mul, one_mul] at h1
  rw [h1, neg_neg, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
  exact Finset.sum_subtype (Finset.univ.powersetCard r)
    (p := fun s : Finset (Fin d) => s.card = r) (fun s => by simp) (fun s => ∏ i ∈ s, μ i)

/-! ### Module 2b: Root bounds, matrix power decay, rank-1 decomposition, and Vieta perturbation -/

/-- Cauchy root bound: any root `z` with `‖z‖ ≥ 1` of a monic degree-`N` polynomial satisfies
`‖z‖ ≤ ∑ k < N, ‖p.coeff k‖`. -/
private lemma root_norm_le_sum_coeffs {p : Polynomial ℂ} {N : ℕ}
    (hmon : p.Monic) (hdeg : p.natDegree = N) {z : ℂ} (hz : p.eval z = 0) (hz1 : 1 ≤ ‖z‖) :
    ‖z‖ ≤ ∑ k ∈ Finset.range N, ‖p.coeff k‖ := by
  cases N with
  | zero =>
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
    simp [hp1] at hz
  | succ m =>
    have heval : p.eval z = z ^ (m + 1) + ∑ k ∈ Finset.range (m + 1), p.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm]
      congr 1
      have hlc : p.coeff (m + 1) = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
      rw [hlc, one_mul]
    rw [heval] at hz
    have hzpow : z ^ (m + 1) = -(∑ k ∈ Finset.range (m + 1), p.coeff k * z ^ k) :=
      eq_neg_of_add_eq_zero_left hz
    have hnorm : ‖z‖ ^ (m + 1) ≤ (∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖) * ‖z‖ ^ m := by
      calc ‖z‖ ^ (m + 1) = ‖z ^ (m + 1)‖ := (norm_pow z (m + 1)).symm
        _ = ‖∑ k ∈ Finset.range (m + 1), p.coeff k * z ^ k‖ := by rw [hzpow, norm_neg]
        _ ≤ ∑ k ∈ Finset.range (m + 1), ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ * ‖z‖ ^ k := by
            simp_rw [norm_mul, norm_pow]
        _ ≤ ∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ * ‖z‖ ^ m := by
            apply Finset.sum_le_sum
            intro k hk
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkm) (norm_nonneg _)
        _ = (∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖) * ‖z‖ ^ m := (Finset.sum_mul _ _ _).symm
    have hzm : 0 < ‖z‖ ^ m := pow_pos (lt_of_lt_of_le zero_lt_one hz1) m
    rw [pow_succ'] at hnorm
    exact le_of_mul_le_mul_right hnorm hzm

/-- Entrywise convergence of powers to zero for a complex `Fin n × Fin n` matrix with all
eigenvalues strictly inside the unit disk. -/
private lemma matrix_pow_tendsto_zero_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hspec : ∀ z ∈ M.charpoly.roots, ‖z‖ < 1) :
    ∀ i j : Fin n, Tendsto (fun k => (M ^ k) i j) atTop (nhds 0) := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ m =>
    obtain ⟨P, hU⟩ := exists_upper_triangular_complex M
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := P.1 * M * P⁻¹.1
    have hU' : U.BlockTriangular id := hU
    have hUchar : U.charpoly = ∏ i : Fin (m + 1), (X - C (U i i)) := by
      have hch_tri : U.charmatrix.BlockTriangular id := by
        intro i j hij
        have hne : i ≠ j := ne_of_gt hij
        simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [if_neg hne, hU' hij, map_zero, sub_zero]
      rw [Matrix.charpoly, Matrix.BlockTriangular.det hch_tri]
      have himg : Finset.univ.image (id : Fin (m + 1) → Fin (m + 1)) = Finset.univ := by simp
      rw [himg]
      apply Finset.prod_congr rfl
      intro i _
      let _ : Unique { a : Fin (m + 1) // id a = i } := ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
      rw [Matrix.det_unique]
      change U.charmatrix i i = X - C (U i i)
      simp [Matrix.charmatrix, Matrix.scalar_apply]
    have hUsim : U.charpoly = M.charpoly := by
      calc U.charpoly = (P.1 * (M * P⁻¹.1)).charpoly := by simp [U, mul_assoc]
        _ = (M * P⁻¹.1 * P.1).charpoly := Matrix.charpoly_mul_comm _ _
        _ = M.charpoly := by simp [mul_assoc]
    have hdiag_lt : ∀ i : Fin (m + 1), ‖U i i‖ < 1 := by
      intro i
      apply hspec (U i i)
      rw [← hUsim, hUchar, roots_prod_X_sub_C_univ]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => ‖U i i‖)
    have hρ_lt : ρ < 1 := (Finset.sup'_lt_iff _).mpr (fun i _ => hdiag_lt i)
    have hρ_nonneg : 0 ≤ ρ := le_trans (norm_nonneg (U 0 0)) (Finset.le_sup' (fun i => ‖U i i‖) (Finset.mem_univ 0))
    let δ : ℝ := (1 - ρ) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let Moff : ℝ := 1 + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖U i j‖
    have hMoff_pos : 0 < Moff := by
      have h0 : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖U i j‖ :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      dsimp [Moff]; linarith
    have hU_le_Moff : ∀ i j : Fin (m + 1), ‖U i j‖ ≤ Moff := by
      intro i j
      have h1 : ‖U i j‖ ≤ ∑ j' : Fin (m + 1), ‖U i j'‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin (m + 1), ‖U i j'‖ ≤ ∑ i' : Fin (m + 1), ∑ j' : Fin (m + 1), ‖U i' j'‖ :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
      dsimp [Moff]; linarith
    let ε : ℝ := min 1 (δ / ((m + 1 : ℝ) * Moff))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos (mul_pos (by positivity) hMoff_pos))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_bound : (m + 1 : ℝ) * Moff * ε ≤ δ := by
      have h1 : ε ≤ δ / ((m + 1 : ℝ) * Moff) := min_le_right _ _
      have hden : 0 < (m + 1 : ℝ) * Moff := mul_pos (by positivity) hMoff_pos
      calc (m + 1 : ℝ) * Moff * ε ≤ (m + 1 : ℝ) * Moff * (δ / ((m + 1 : ℝ) * Moff)) :=
            mul_le_mul_of_nonneg_left h1 hden.le
        _ = δ := mul_div_cancel₀ δ hden.ne'
    let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal (fun i => (ε : ℂ) ^ i.val)
    let Dinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal (fun i => ((ε : ℂ) ^ i.val)⁻¹)
    have hDDinv : D * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (pow_ne_zero i.val (Complex.ofReal_ne_zero.mpr hε_pos.ne'))]
      · simp [hij]
    have hDinvD : Dinv * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (pow_ne_zero i.val (Complex.ofReal_ne_zero.mpr hε_pos.ne'))]
      · simp [hij]
    let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Dinv * U * D
    let r : ℝ := (1 + ρ) / 2
    have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith
    have hr_lt1 : r < 1 := by dsimp [r]; linarith
    have hrow_sum : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖V i j‖ ≤ r := by
      intro i
      have hVij : ∀ j : Fin (m + 1),
          ‖V i j‖ ≤ if j = i then ρ else ε * Moff := by
        intro j
        have hVval : V i j = ((ε : ℂ) ^ i.val)⁻¹ * U i j * (ε : ℂ) ^ j.val := by
          simp [V, D, Dinv, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [hVval]
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl]
          have hcan : ((ε : ℂ) ^ j.val)⁻¹ * U j j * (ε : ℂ) ^ j.val = U j j := by
            have hne : (ε : ℂ) ^ j.val ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε_pos.ne')
            calc ((ε : ℂ) ^ j.val)⁻¹ * U j j * (ε : ℂ) ^ j.val
                = (((ε : ℂ) ^ j.val)⁻¹ * (ε : ℂ) ^ j.val) * U j j := by ring
              _ = U j j := by rw [inv_mul_cancel₀ hne, one_mul]
          rw [hcan]
          exact Finset.le_sup' (fun k => ‖U k k‖) (Finset.mem_univ j)
        · rw [if_neg hji]
          by_cases hlt : j < i
          · have h0 : U i j = 0 := hU' hlt
            simp [h0]
            exact mul_nonneg hε_pos.le hMoff_pos.le
          · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hji)
            have hsub : 1 ≤ j.val - i.val := by omega
            have hpow_eq : ((ε : ℂ) ^ i.val)⁻¹ * U i j * (ε : ℂ) ^ j.val =
                (ε : ℂ) ^ (j.val - i.val) * U i j := by
              have hne : (ε : ℂ) ^ i.val ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε_pos.ne')
              have hj_eq : (ε : ℂ) ^ j.val = (ε : ℂ) ^ i.val * (ε : ℂ) ^ (j.val - i.val) := by
                rw [← pow_add, Nat.add_sub_of_le hgt.le]
              rw [hj_eq]
              calc ((ε : ℂ) ^ i.val)⁻¹ * U i j * ((ε : ℂ) ^ i.val * (ε : ℂ) ^ (j.val - i.val))
                  = (((ε : ℂ) ^ i.val)⁻¹ * (ε : ℂ) ^ i.val) * ((ε : ℂ) ^ (j.val - i.val) * U i j) := by ring
                _ = (ε : ℂ) ^ (j.val - i.val) * U i j := by rw [inv_mul_cancel₀ hne, one_mul]
            rw [hpow_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
            have hεp : ε ^ (j.val - i.val) ≤ ε := by
              calc ε ^ (j.val - i.val) ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le hε_le1 hsub
                _ = ε := pow_one ε
            exact mul_le_mul hεp (hU_le_Moff i j) (norm_nonneg _) hε_pos.le
      calc ∑ j : Fin (m + 1), ‖V i j‖
          ≤ ∑ j : Fin (m + 1), (if j = i then ρ else ε * Moff) :=
            Finset.sum_le_sum (fun j _ => hVij j)
        _ ≤ ρ + ∑ _j : Fin (m + 1), (ε * Moff) := by
            have hsplit : ∑ j : Fin (m + 1), (if j = i then ρ else ε * Moff) ≤
                ∑ j : Fin (m + 1), ((if j = i then ρ else 0) + ε * Moff) := by
              apply Finset.sum_le_sum; intro j _
              split_ifs
              · linarith [mul_nonneg hε_pos.le hMoff_pos.le]
              · linarith
            exact hsplit.trans (by
              rw [Finset.sum_add_distrib]
              simp)
        _ = ρ + (m + 1 : ℝ) * Moff * ε := by simp; ring
        _ ≤ ρ + δ := by linarith
        _ = r := by dsimp [r, δ]; ring
    have hVpow : ∀ k : ℕ, ∀ i j : Fin (m + 1), ‖(V ^ k) i j‖ ≤ r ^ k := by
      intro k
      induction k with
      | zero =>
        intro i j
        simp only [pow_zero, Matrix.one_apply]
        split_ifs <;> simp
      | succ k ih =>
        intro i j
        rw [pow_succ', Matrix.mul_apply]
        calc ‖∑ t : Fin (m + 1), V i t * (V ^ k) t j‖
            ≤ ∑ t : Fin (m + 1), ‖V i t * (V ^ k) t j‖ := norm_sum_le _ _
          _ = ∑ t : Fin (m + 1), ‖V i t‖ * ‖(V ^ k) t j‖ := by simp_rw [norm_mul]
          _ ≤ ∑ t : Fin (m + 1), ‖V i t‖ * r ^ k :=
              Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (ih t j) (norm_nonneg _))
          _ = (∑ t : Fin (m + 1), ‖V i t‖) * r ^ k := (Finset.sum_mul _ _ _).symm
          _ ≤ r * r ^ k := mul_le_mul_of_nonneg_right (hrow_sum i) (pow_nonneg hr_nonneg k)
          _ = r ^ (k + 1) := (pow_succ' r k).symm
    have hV_tendsto : ∀ a b : Fin (m + 1), Tendsto (fun k => (V ^ k) a b) atTop (nhds 0) := by
      intro a b
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => hVpow k a b)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1)
    have hM_eq : M = (P⁻¹.1 * D) * V * (Dinv * P.1) := by
      dsimp only [V, U]
      calc M = P⁻¹.1 * (P.1 * M * P⁻¹.1) * P.1 := by simp [mul_assoc]
        _ = P⁻¹.1 * ((D * Dinv) * (P.1 * M * P⁻¹.1) * (D * Dinv)) * P.1 := by
            rw [hDDinv, one_mul, mul_one]
        _ = (P⁻¹.1 * D) * (Dinv * (P.1 * M * P⁻¹.1) * D) * (Dinv * P.1) := by simp [mul_assoc]
    have hMpow : ∀ k : ℕ, M ^ k = (P⁻¹.1 * D) * (V ^ k) * (Dinv * P.1) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, mul_one]
        calc (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
            = P⁻¹.1 * (D * Dinv) * P.1 := by rw [hDDinv, mul_one, Units.inv_mul]
          _ = (P⁻¹.1 * D) * (Dinv * P.1) := by simp [mul_assoc]
      | succ k ih =>
        rw [pow_succ, ih, hM_eq]
        have hmid : (Dinv * P.1) * (P⁻¹.1 * D) = 1 := by
          calc (Dinv * P.1) * (P⁻¹.1 * D)
              = Dinv * (P.1 * P⁻¹.1) * D := by simp [mul_assoc]
            _ = Dinv * D := by rw [Units.mul_inv, mul_one]
            _ = 1 := hDinvD
        calc (P⁻¹.1 * D) * V ^ k * (Dinv * P.1) * ((P⁻¹.1 * D) * V * (Dinv * P.1))
            = (P⁻¹.1 * D) * V ^ k * ((Dinv * P.1) * (P⁻¹.1 * D)) * V * (Dinv * P.1) := by
                simp [mul_assoc]
          _ = (P⁻¹.1 * D) * (V ^ k * V) * (Dinv * P.1) := by rw [hmid]; simp [mul_assoc]
          _ = (P⁻¹.1 * D) * V ^ (k + 1) * (Dinv * P.1) := by rw [← pow_succ]
    intro i j
    set Lmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := P⁻¹.1 * D
    set Rmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Dinv * P.1
    have hentry : ∀ k : ℕ, (M ^ k) i j =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          Lmat i a * (V ^ k) a b * Rmat b j := by
      intro k
      rw [hMpow k]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hentry]
    have h0 : (0 : ℂ) = ∑ _a : Fin (m + 1), ∑ _b : Fin (m + 1),
        Lmat i _a * (0 : ℂ) * Rmat _b j := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
    exact ((tendsto_const_nhds.mul (hV_tendsto a b)).mul tendsto_const_nhds)

/-- Entrywise convergence of powers to zero for any finite index type `ι`. -/
private lemma matrix_pow_tendsto_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hspec : ∀ z ∈ M.charpoly.roots, ‖z‖ < 1) :
    ∀ i j : ι, Tendsto (fun k => (M ^ k) i j) atTop (nhds 0) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := M.reindex e e
  have hchar : M'.charpoly = M.charpoly := Matrix.charpoly_reindex e M
  have hspec' : ∀ z ∈ M'.charpoly.roots, ‖z‖ < 1 := by rwa [hchar]
  have hpow : ∀ k : ℕ, (M ^ k).reindex e e = M' ^ k := by
    intro k
    induction k with
    | zero => simp [Matrix.reindex_apply]
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; simp [M', Matrix.reindex_apply]
  intro i j
  have h := matrix_pow_tendsto_zero_fin M' hspec' (e i) (e j)
  have heq : ∀ k : ℕ, (M' ^ k) (e i) (e j) = (M ^ k) i j := by
    intro k
    rw [← hpow k]
    simp [Matrix.reindex_apply]
  simpa [heq] using h

/-- Gelfand-style upper bound via dyadic powers: if `uᵀ M^(2^p) v = c^(2^p)` for all `p`,
then `|c| ≤ spectralRad M`. -/
private lemma dot_pow_le_spectralRad {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (u v : ι → ℝ) (c : ℝ)
    (h : ∀ p : ℕ, dotProduct u ((M ^ (2 ^ p)).mulVec v) = c ^ (2 ^ p)) :
    |c| ≤ spectralRad M := by
  by_contra hgt
  push Not at hgt
  let r : ℝ := (spectralRad M + |c|) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [spectralRad_nonneg M, abs_nonneg c]
  have hsr_lt : spectralRad M < r := by dsimp [r]; linarith
  have hr_lt_c : r < |c| := by dsimp [r]; linarith
  let N : Matrix ι ι ℝ := r⁻¹ • M
  have hNsr : spectralRad N < 1 := by
    rw [spectralRad_smul, abs_of_pos (inv_pos.mpr hr_pos)]
    exact (inv_mul_lt_one₀ hr_pos).mpr hsr_lt
  have hNspec : ∀ z ∈ (N.map Complex.ofReal).charpoly.roots, ‖z‖ < 1 :=
    (spectralRad_lt_iff N).mp hNsr
  have hNpow := matrix_pow_tendsto_zero (N.map Complex.ofReal) hNspec
  have hdot_zero : Tendsto (fun k : ℕ =>
      ((dotProduct u ((N ^ k).mulVec v) : ℝ) : ℂ)) atTop (nhds 0) := by
    have hrew : ∀ k : ℕ, ((dotProduct u ((N ^ k).mulVec v) : ℝ) : ℂ) =
        ∑ i : ι, ∑ j : ι, (u i : ℂ) * ((N.map Complex.ofReal) ^ k) i j * (v j : ℂ) := by
      intro k
      have hpow_map : (N ^ k).map Complex.ofReal = (N.map Complex.ofReal) ^ k :=
        Matrix.map_pow N Complex.ofRealHom k
      simp only [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hij : ((N ^ k) i j : ℂ) = ((N.map Complex.ofReal) ^ k) i j := by
        rw [← hpow_map]; rfl
      rw [hij]; ring
    simp_rw [hrew]
    have h0 : (0 : ℂ) = ∑ i : ι, ∑ j : ι, (u i : ℂ) * (0 : ℂ) * (v j : ℂ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact ((tendsto_const_nhds.mul (hNpow i j)).mul tendsto_const_nhds)
  -- Restrict to k = 2^p
  have hsub : Tendsto (fun p : ℕ => ((c / r) ^ (2 ^ p) : ℂ)) atTop (nhds 0) := by
    have hpow2 : Tendsto (fun p : ℕ => 2 ^ p) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b, fun p hp => le_trans hp (Nat.le_of_lt Nat.lt_two_pow_self)⟩)
    have hcomp := hdot_zero.comp hpow2
    refine hcomp.congr fun p => ?_
    simp only [Function.comp_apply]
    have hNpow_eq : N ^ (2 ^ p) = (r⁻¹ ^ (2 ^ p)) • (M ^ (2 ^ p)) := by
      simp [N, _root_.smul_pow]
    rw [hNpow_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, h p]
    have : r⁻¹ ^ (2 ^ p) * c ^ (2 ^ p) = (c / r) ^ (2 ^ p) := by
      rw [div_pow, inv_pow, mul_comm, div_eq_mul_inv]
    rw [this]
    norm_cast
  have hnorm_zero : Tendsto (fun p : ℕ => ‖((c / r) ^ (2 ^ p) : ℂ)‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsub
  have hge1 : ∀ p : ℕ, 1 ≤ ‖((c / r) ^ (2 ^ p) : ℂ)‖ := by
    intro p
    rw [norm_pow, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hr_pos]
    have h1 : 1 ≤ |c| / r := (one_le_div hr_pos).mpr hr_lt_c.le
    exact one_le_pow₀ h1
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm_zero (Eventually.of_forall hge1)
  linarith

/-- Rank-1 spectral decomposition of a real matrix `M` with a unique simple real dominant
eigenvalue `μ ≠ 0`. -/
private lemma rank_one_spectral_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (μ : ℝ) (q : Polynomial ℝ) (hμ : μ ≠ 0)
    (hfac : M.charpoly = (X - C μ) * q)
    (hdom : ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |μ|) :
    q.eval μ ≠ 0 ∧
    let P : Matrix ι ι ℝ := (q.eval μ)⁻¹ • (Polynomial.aeval M q)
    let R : Matrix ι ι ℝ := M * (1 - P)
    P * P = P ∧ M * P = μ • P ∧ P * M = μ • P ∧ P * R = 0 ∧ R * P = 0 ∧ M = μ • P + R ∧
    (∀ n : ℕ, 1 ≤ n → M ^ n = μ ^ n • P + R ^ n) ∧
    (∃ v u : ι → ℝ, dotProduct u v = 1 ∧ P = Matrix.vecMulVec v u ∧
      M.mulVec v = μ • v ∧ M.transpose.mulVec u = μ • u) ∧
    (∀ z ∈ (R.map Complex.ofReal).charpoly.roots, ‖z‖ < |μ|) ∧
    (∀ i j : ι, Tendsto (fun n : ℕ => ((μ ^ n)⁻¹ • (M ^ n)) i j) atTop (nhds (P i j))) := by
  have hqμ : q.eval μ ≠ 0 := by
    intro h0
    have h0C : (q.map Complex.ofRealHom).eval (μ : ℂ) = 0 := by
      change (q.map Complex.ofRealHom).eval (Complex.ofRealHom μ) = 0
      rw [Polynomial.eval_map_apply, h0, map_zero]
    have hqne : q.map Complex.ofRealHom ≠ 0 := by
      intro hq0
      have hM0 : (M.map Complex.ofReal).charpoly = 0 := by
        have hcm : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
          Matrix.charpoly_map M Complex.ofRealHom
        rw [hcm, hfac, Polynomial.map_mul, hq0, mul_zero]
      exact (M.map Complex.ofReal).charpoly_monic.ne_zero hM0
    have hmem : (μ : ℂ) ∈ (q.map Complex.ofRealHom).roots :=
      (Polynomial.mem_roots hqne).mpr h0C
    have hlt := hdom (μ : ℂ) hmem
    simp [Complex.norm_real, Real.norm_eq_abs] at hlt
  set P : Matrix ι ι ℝ := (q.eval μ)⁻¹ • (Polynomial.aeval M q)
  set R : Matrix ι ι ℝ := M * (1 - P)
  have hMP : M * P = μ • P := by
    have hch : (M - μ • (1 : Matrix ι ι ℝ)) * Polynomial.aeval M q = 0 := by
      have h0 : Polynomial.aeval M ((X - C μ) * q) = 0 := by
        rw [← hfac]; exact Matrix.aeval_self_charpoly M
      rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at h0
      exact h0
    have hsub : M * Polynomial.aeval M q - μ • Polynomial.aeval M q = 0 := by
      rw [sub_mul, Matrix.smul_mul, one_mul] at hch
      exact hch
    have h1 : M * Polynomial.aeval M q = μ • Polynomial.aeval M q := sub_eq_zero.mp hsub
    dsimp only [P]
    rw [Matrix.mul_smul, h1, smul_comm]
  have hPM : P * M = μ • P := by
    have hch : Polynomial.aeval M q * (M - μ • (1 : Matrix ι ι ℝ)) = 0 := by
      have h0 : Polynomial.aeval M (q * (X - C μ)) = 0 := by
        rw [mul_comm, ← hfac]; exact Matrix.aeval_self_charpoly M
      rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at h0
      exact h0
    have hsub : Polynomial.aeval M q * M - μ • Polynomial.aeval M q = 0 := by
      rw [mul_sub, Matrix.mul_smul, mul_one] at hch
      exact hch
    have h1 : Polynomial.aeval M q * M = μ • Polynomial.aeval M q := sub_eq_zero.mp hsub
    dsimp only [P]
    rw [Matrix.smul_mul, h1, smul_comm]
  have hPP : P * P = P := by
    have hdvd : (X - C μ) ∣ (q - C (q.eval μ)) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C,
        sub_self]
    obtain ⟨h, hh⟩ := hdvd
    have h1 : (Polynomial.aeval M q - q.eval μ • (1 : Matrix ι ι ℝ)) * Polynomial.aeval M q = 0 := by
      have hpoly : (q - C (q.eval μ)) * q = h * ((X - C μ) * q) := by
        rw [hh]; ring
      have h2 : Polynomial.aeval M ((q - C (q.eval μ)) * q) = 0 := by
        rw [hpoly, ← hfac, map_mul, Matrix.aeval_self_charpoly, mul_zero]
      rw [map_mul, map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at h2
      exact h2
    have h2 : Polynomial.aeval M q * Polynomial.aeval M q = q.eval μ • Polynomial.aeval M q := by
      rw [sub_mul, Matrix.smul_mul, one_mul] at h1
      exact sub_eq_zero.mp h1
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul]
    congr 1
    field_simp [hqμ]
  have hPR : P * R = 0 := by
    calc P * R = P * (M * (1 - P)) := rfl
      _ = (P * M) * (1 - P) := by rw [mul_assoc]
      _ = (μ • P) * (1 - P) := by rw [hPM]
      _ = μ • (P * (1 - P)) := by rw [Matrix.smul_mul]
      _ = μ • (P - P * P) := by rw [mul_sub, mul_one]
      _ = 0 := by rw [hPP, sub_self, smul_zero]
  have hRP : R * P = 0 := by
    calc R * P = M * ((1 - P) * P) := by simp [R, mul_assoc]
      _ = M * (P - P * P) := by rw [sub_mul, one_mul]
      _ = 0 := by rw [hPP, sub_self, mul_zero]
  have hMsplit : M = μ • P + R := by
    dsimp only [R]
    rw [mul_sub, mul_one, hMP]
    abel
  have hMpow : ∀ n : ℕ, 1 ≤ n → M ^ n = μ ^ n • P + R ^ n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    induction m with
    | zero => simpa using hMsplit
    | succ m ih =>
      have h1 : (μ ^ (m + 1) • P) * (μ • P) = (μ ^ (m + 1) * μ) • P := by
        rw [Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul]
      have h2 : (μ ^ (m + 1) • P) * R = 0 := by rw [Matrix.smul_mul, hPR, smul_zero]
      have h3 : R ^ (m + 1) * (μ • P) = 0 := by
        rw [Matrix.mul_smul, pow_succ, mul_assoc, hRP, mul_zero, smul_zero]
      calc M ^ (m + 2)
          = M ^ (m + 1) * M := pow_succ M (m + 1)
        _ = (μ ^ (m + 1) • P + R ^ (m + 1)) * (μ • P + R) := by rw [ih (Nat.succ_pos m), ← hMsplit]
        _ = (μ ^ (m + 1) • P) * (μ • P) + (μ ^ (m + 1) • P) * R +
              (R ^ (m + 1) * (μ • P) + R ^ (m + 1) * R) := by rw [add_mul, mul_add, mul_add]
        _ = (μ ^ (m + 1) * μ) • P + R ^ (m + 1) * R := by rw [h1, h2, h3, add_zero, zero_add]
        _ = μ ^ (m + 2) • P + R ^ (m + 2) := by rw [← pow_succ, ← pow_succ]
  -- Upper-triangularize M_ℂ (after reindexing ι ≃ Fin N) to compute trace P = 1 and roots of R
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    (M.map Complex.ofReal).reindex e e
  obtain ⟨Q, hU⟩ := exists_upper_triangular_complex M'
  let U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := Q.1 * M' * Q⁻¹.1
  have hU' : U.BlockTriangular id := hU
  have hUchar : U.charpoly = ∏ i : Fin (Fintype.card ι), (X - C (U i i)) := by
    have hch_tri : U.charmatrix.BlockTriangular id := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [if_neg hne, hU' hij, map_zero, sub_zero]
    rw [Matrix.charpoly, Matrix.BlockTriangular.det hch_tri]
    have himg : Finset.univ.image (id : Fin (Fintype.card ι) → Fin (Fintype.card ι)) = Finset.univ := by simp
    rw [himg]
    apply Finset.prod_congr rfl; intro i _
    let _ : Unique { a : Fin (Fintype.card ι) // id a = i } := ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
    rw [Matrix.det_unique]
    change U.charmatrix i i = X - C (U i i)
    simp [Matrix.charmatrix, Matrix.scalar_apply]
  have hM'char : M'.charpoly = (M.map Complex.ofReal).charpoly := Matrix.charpoly_reindex e _
  have hUchar_eq : U.charpoly = (X - C (μ : ℂ)) * q.map Complex.ofRealHom := by
    have hsim : U.charpoly = M'.charpoly := by
      calc U.charpoly = (Q.1 * (M' * Q⁻¹.1)).charpoly := by simp [U, mul_assoc]
        _ = (M' * Q⁻¹.1 * Q.1).charpoly := Matrix.charpoly_mul_comm _ _
        _ = M'.charpoly := by simp [mul_assoc]
    rw [hsim, hM'char]
    have hcm : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
      Matrix.charpoly_map M Complex.ofRealHom
    rw [hcm, hfac, Polynomial.map_mul]
    simp
  -- Roots of U match {μ} + roots of q_ℂ
  have hUroots : Finset.univ.val.map (fun i => U i i) =
      (μ : ℂ) ::ₘ (q.map Complex.ofRealHom).roots := by
    have h1 := congrArg Polynomial.roots hUchar
    rw [roots_prod_X_sub_C_univ, hUchar_eq] at h1
    have hqne : q.map Complex.ofRealHom ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hUchar_eq
      exact U.charpoly_monic.ne_zero hUchar_eq
    have hmul := Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero (μ : ℂ)) hqne)
    rw [hmul, Polynomial.roots_X_sub_C] at h1
    simpa using h1.symm
  have hqC_ne : (q.map Complex.ofRealHom).eval (μ : ℂ) ≠ 0 := by
    change (q.map Complex.ofRealHom).eval (Complex.ofRealHom μ) ≠ 0
    rw [Polynomial.eval_map_apply]
    exact Complex.ofReal_ne_zero.mpr hqμ
  have hμ_not_q : (μ : ℂ) ∉ (q.map Complex.ofRealHom).roots := by
    intro hmem
    exact hqC_ne (Polynomial.isRoot_of_mem_roots hmem)
  -- There is a unique index i₀ with U i₀ i₀ = μ; all other U i i are roots of q_ℂ
  have hex_i0 : ∃! i₀ : Fin (Fintype.card ι), U i₀ i₀ = (μ : ℂ) := by
    have hcnt : Multiset.count (μ : ℂ) (Finset.univ.val.map (fun i => U i i)) = 1 := by
      rw [hUroots, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hμ_not_q]
    have hfilt : (Finset.univ.filter (fun i : Fin (Fintype.card ι) => U i i = (μ : ℂ))).card = 1 := by
      rw [Finset.card_filter]
      have : ∑ i : Fin (Fintype.card ι), (if U i i = (μ : ℂ) then 1 else 0) =
          Multiset.count (μ : ℂ) (Finset.univ.val.map (fun i => U i i)) := by
        rw [Multiset.count_map]
        have : ∀ s : Finset (Fin (Fintype.card ι)),
            ∑ i ∈ s, (if U i i = (μ : ℂ) then 1 else 0) =
              (s.val.filter (fun i => (μ : ℂ) = U i i)).card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, ih]
            simp only [Finset.insert_val_of_notMem ha, Multiset.filter_cons]
            by_cases h : U a a = (μ : ℂ)
            · rw [if_pos h, if_pos h.symm]; simp [add_comm]
            · rw [if_neg h, if_neg (Ne.symm h)]; simp
        exact this Finset.univ
      rw [this, hcnt]
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hfilt
    refine ⟨i₀, ?_, ?_⟩
    · have : i₀ ∈ Finset.univ.filter (fun i => U i i = (μ : ℂ)) := by rw [hi₀]; simp
      exact (Finset.mem_filter.mp this).2
    · intro j hj
      have : j ∈ Finset.univ.filter (fun i => U i i = (μ : ℂ)) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hi₀, Finset.mem_singleton] at this
      exact this
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ := hex_i0
  have hother_q : ∀ i : Fin (Fintype.card ι), i ≠ i₀ → U i i ∈ (q.map Complex.ofRealHom).roots := by
    intro i hi
    have hmem : U i i ∈ (μ : ℂ) ::ₘ (q.map Complex.ofRealHom).roots := by
      rw [← hUroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rcases Multiset.mem_cons.mp hmem with heq | hq
    · exfalso; exact hi (hi₀_uniq i heq)
    · exact hq
  -- Upper triangularity of polynomial evaluation aeval U f
  have haeval_tri : ∀ (f : Polynomial ℂ), (Polynomial.aeval U f).BlockTriangular id ∧
      ∀ i, (Polynomial.aeval U f) i i = f.eval (U i i) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      refine ⟨by rw [map_add]; exact ih₁.1.add ih₂.1, fun i => by simp [map_add, ih₁.2, ih₂.2]⟩
    | monomial k c =>
      have hpow_tri : ∀ m : ℕ, (U ^ m).BlockTriangular id ∧ ∀ i, (U ^ m) i i = (U i i) ^ m := by
        intro m
        induction m with
        | zero => exact ⟨Matrix.blockTriangular_one, fun i => by simp⟩
        | succ m ihm =>
          refine ⟨by rw [pow_succ]; exact ihm.1.mul hU', fun i => ?_⟩
          rw [pow_succ, pow_succ, Matrix.mul_apply]
          rw [Finset.sum_eq_single i]
          · rw [ihm.2 i]
          · intro j _ hji
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · rw [ihm.1 hlt, zero_mul]
            · rw [hU' hgt, mul_zero]
          · intro h; exact (h (Finset.mem_univ i)).elim
      refine ⟨?_, ?_⟩
      · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
        intro i j hij
        simp only [Matrix.smul_apply, smul_eq_mul, (hpow_tri k).1 hij, mul_zero]
      · intro i
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
        simp [(hpow_tri k).2 i]
  -- Conjugate P_ℂ and R_ℂ by Q
  let qC : Polynomial ℂ := q.map Complex.ofRealHom
  let P_U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    (((q.eval μ : ℝ) : ℂ)⁻¹) • Polynomial.aeval U qC
  let R_U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := U * (1 - P_U)
  have hPU_conj : Q.1 * ((P.map Complex.ofReal).reindex e e) * Q⁻¹.1 = P_U := by
    have hmap_aeval : (Polynomial.aeval M q).map Complex.ofReal =
        Polynomial.aeval (M.map Complex.ofReal) qC := by
      have h1 : ∀ f : Polynomial ℝ,
          (Polynomial.aeval M f).map Complex.ofReal =
            Polynomial.aeval (M.map Complex.ofReal) (f.map Complex.ofRealHom) := by
        intro f
        induction f using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => simp [map_add, Matrix.map_add, ih₁, ih₂]
        | monomial k c =>
          simp only [Polynomial.aeval_monomial, Polynomial.map_monomial,
            Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
          ext a b
          have hpow : (M ^ k).map Complex.ofReal = (M.map Complex.ofReal) ^ k := by
            exact Matrix.map_pow M Complex.ofRealHom k
          have hpow_ab : ((M ^ k) a b : ℂ) = ((M.map Complex.ofReal) ^ k) a b := by
            rw [← hpow]; rfl
          simp [hpow_ab]
      exact h1 q
    have hreidx_aeval : ∀ f : Polynomial ℂ,
        (Polynomial.aeval (M.map Complex.ofReal) f).reindex e e = Polynomial.aeval M' f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        ext a b
        have := congrFun (congrFun ih₁ a) b
        have := congrFun (congrFun ih₂ a) b
        simp_all [Matrix.reindex_apply]
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          one_mul]
        have hpow : ∀ m : ℕ, ((M.map Complex.ofReal) ^ m).reindex e e = M' ^ m := by
          intro m
          induction m with
          | zero => ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
          | succ m ihm =>
            rw [pow_succ, pow_succ, ← ihm]
            ext a b; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, M']
            exact (Equiv.sum_comp e.symm _).symm
        ext a b
        have hp := congrFun (congrFun (hpow k) a) b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at hp ⊢
        rw [hp]
    have hQ_aeval : ∀ f : Polynomial ℂ,
        Q.1 * Polynomial.aeval M' f * Q⁻¹.1 = Polynomial.aeval U f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [map_add, mul_add, add_mul, ih₁, ih₂]
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          one_mul, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        have hUpow : ∀ m : ℕ, Q.1 * M' ^ m * Q⁻¹.1 = U ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, pow_succ, ← ihm]
            dsimp only [U]
            simp [mul_assoc]
        exact hUpow k
    have hPmap : (P.map Complex.ofReal).reindex e e =
        (((q.eval μ : ℝ) : ℂ)⁻¹) • Polynomial.aeval M' qC := by
      have h1 : P.map Complex.ofReal = (((q.eval μ : ℝ) : ℂ)⁻¹) • Polynomial.aeval (M.map Complex.ofReal) qC := by
        rw [← hmap_aeval]; ext a b; simp [P]
      rw [h1]
      ext a b
      have hr := congrFun (congrFun (hreidx_aeval qC) a) b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at hr ⊢
      rw [hr]
    rw [hPmap, Matrix.mul_smul, Matrix.smul_mul, hQ_aeval]
  have hRU_conj : Q.1 * ((R.map Complex.ofReal).reindex e e) * Q⁻¹.1 = R_U := by
    have hRmap : (R.map Complex.ofReal).reindex e e = M' * (1 - (P.map Complex.ofReal).reindex e e) := by
      have h1 : R.map Complex.ofReal = M.map Complex.ofReal * (1 - P.map Complex.ofReal) := by
        dsimp only [R]
        ext a b
        simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
          Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> simp
      rw [h1]
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.one_apply, M']
      rw [← Equiv.sum_comp e.symm]
      apply Finset.sum_congr rfl; intro j _
      simp [e.symm.injective.eq_iff]
    rw [hRmap]
    dsimp only [R_U]
    calc Q.1 * (M' * (1 - (P.map Complex.ofReal).reindex e e)) * Q⁻¹.1
        = (Q.1 * M' * Q⁻¹.1) * (Q.1 * (1 - (P.map Complex.ofReal).reindex e e) * Q⁻¹.1) := by
            simp [mul_assoc]
      _ = U * (1 - P_U) := by
          rw [mul_sub, mul_one, sub_mul, Units.mul_inv, hPU_conj]
  -- Compute trace P = 1 from P_U
  have htraceP : P.trace = 1 := by
    have htrC : (P.trace : ℂ) = P_U.trace := by
      calc (P.trace : ℂ) = (P.map Complex.ofReal).trace := by simp [Matrix.trace]
        _ = ((P.map Complex.ofReal).reindex e e).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
            exact (Equiv.sum_comp e.symm _).symm
        _ = (Q.1 * ((P.map Complex.ofReal).reindex e e) * Q⁻¹.1).trace := by
            rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
        _ = P_U.trace := by rw [hPU_conj]
    have hPU_tr : P_U.trace = 1 := by
      simp only [P_U, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₀]
      · rw [(haeval_tri qC).2 i₀, hi₀]
        have hqe : qC.eval (μ : ℂ) = ((q.eval μ : ℝ) : ℂ) := by
          change (q.map Complex.ofRealHom).eval (Complex.ofRealHom μ) = Complex.ofRealHom (q.eval μ)
          exact Polynomial.eval_map_apply Complex.ofRealHom μ
        rw [hqe, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hqμ)]
      · intro i _ hi
        rw [(haeval_tri qC).2 i, Polynomial.isRoot_of_mem_roots (hother_q i hi), mul_zero]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hPU_tr] at htrC
    exact Complex.ofReal_injective (by simpa using htrC)
  -- Show R_U is upper triangular with all diagonal entries of norm < |μ|
  have hRspec : ∀ z ∈ (R.map Complex.ofReal).charpoly.roots, ‖z‖ < |μ| := by
    have hRU_tri : R_U.BlockTriangular id := by
      have hPU_tri : P_U.BlockTriangular id := by
        intro i j hij
        simp only [P_U, Matrix.smul_apply, smul_eq_mul, (haeval_tri qC).1 hij, mul_zero]
      exact hU'.mul (Matrix.blockTriangular_one.sub hPU_tri)
    have hRU_diag : ∀ i, R_U i i = if i = i₀ then 0 else U i i := by
      intro i
      dsimp only [R_U]
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [Matrix.sub_apply, Matrix.one_apply_eq, P_U, Matrix.smul_apply, smul_eq_mul,
          (haeval_tri qC).2 i]
        by_cases hi : i = i₀
        · subst hi
          rw [if_pos rfl, hi₀]
          have hqe : qC.eval (μ : ℂ) = ((q.eval μ : ℝ) : ℂ) := by
            change (q.map Complex.ofRealHom).eval (Complex.ofRealHom μ) = Complex.ofRealHom (q.eval μ)
            exact Polynomial.eval_map_apply Complex.ofRealHom μ
          rw [hqe, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hqμ), sub_self, mul_zero]
        · rw [if_neg hi, Polynomial.isRoot_of_mem_roots (hother_q i hi), mul_zero, sub_zero, mul_one]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [hU' hlt, zero_mul]
        · have hPU_tri : P_U.BlockTriangular id := by
            intro a b hab
            simp only [P_U, Matrix.smul_apply, smul_eq_mul, (haeval_tri qC).1 hab, mul_zero]
          have h1P : (1 - P_U).BlockTriangular id := Matrix.blockTriangular_one.sub hPU_tri
          rw [h1P hgt, mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hRU_char : R_U.charpoly = ∏ i : Fin (Fintype.card ι), (X - C (R_U i i)) := by
      have hch_tri : R_U.charmatrix.BlockTriangular id := by
        intro i j hij
        have hne : i ≠ j := ne_of_gt hij
        simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [if_neg hne, hRU_tri hij, map_zero, sub_zero]
      rw [Matrix.charpoly, Matrix.BlockTriangular.det hch_tri]
      have himg : Finset.univ.image (id : Fin (Fintype.card ι) → Fin (Fintype.card ι)) = Finset.univ := by simp
      rw [himg]
      apply Finset.prod_congr rfl; intro i _
      let _ : Unique { a : Fin (Fintype.card ι) // id a = i } := ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
      rw [Matrix.det_unique]
      change R_U.charmatrix i i = X - C (R_U i i)
      simp [Matrix.charmatrix, Matrix.scalar_apply]
    have hRchar : (R.map Complex.ofReal).charpoly = R_U.charpoly := by
      rw [← hRU_conj]
      calc (R.map Complex.ofReal).charpoly
          = ((R.map Complex.ofReal).reindex e e).charpoly := (Matrix.charpoly_reindex e _).symm
        _ = (((R.map Complex.ofReal).reindex e e) * Q⁻¹.1 * Q.1).charpoly := by simp [mul_assoc]
        _ = (Q.1 * (((R.map Complex.ofReal).reindex e e) * Q⁻¹.1)).charpoly :=
            (Matrix.charpoly_mul_comm _ _).symm
        _ = (Q.1 * ((R.map Complex.ofReal).reindex e e) * Q⁻¹.1).charpoly := by simp [mul_assoc]
    intro z hz
    rw [hRchar, hRU_char, roots_prod_X_sub_C_univ, Multiset.mem_map] at hz
    obtain ⟨i, _, rfl⟩ := hz
    rw [hRU_diag i]
    split_ifs with hi
    · simp [abs_pos.mpr hμ]
    · exact hdom (U i i) (hother_q i hi)
  -- Factor P = vecMulVec v u via finrank (range P.toLin') = P.trace = 1
  have hrank1 : ∃ v u : ι → ℝ, dotProduct u v = 1 ∧ P = Matrix.vecMulVec v u ∧
      M.mulVec v = μ • v ∧ M.transpose.mulVec u = μ • u := by
    let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' P
    have hff : ∀ x, f (f x) = f x := by
      intro x
      simp only [f, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hPP]
    have hdisj : Disjoint (LinearMap.range f) (LinearMap.ker f) := by
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx1
      have h0 : f (f y) = 0 := LinearMap.mem_ker.mp hx2
      rwa [hff y] at h0
    have hcodisj : LinearMap.range f ⊔ LinearMap.ker f = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have h1 : f x ∈ LinearMap.range f := LinearMap.mem_range_self f x
      have h2 : x - f x ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, hff x, sub_self]
      have hadd : x = f x + (x - f x) := by abel
      rw [hadd]
      exact Submodule.add_mem_sup h1 h2
    have htr_finrank : P.trace = (Module.finrank ℝ (LinearMap.range f) : ℝ) := by
      -- Compute trace of f in a basis adapted to range f ⊕ ker f
      let b1 := Module.finBasis ℝ (LinearMap.range f)
      let b2 := Module.finBasis ℝ (LinearMap.ker f)
      let e_sum : (LinearMap.range f × LinearMap.ker f) ≃ₗ[ℝ] (ι → ℝ) :=
        Submodule.prodEquivOfIsCompl (LinearMap.range f) (LinearMap.ker f)
          ⟨hdisj, codisjoint_iff.mpr hcodisj⟩
      let b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range f)) ⊕
          Fin (Module.finrank ℝ (LinearMap.ker f))) ℝ (ι → ℝ) :=
        (b1.prod b2).map e_sum
      have htr_eq : P.trace = LinearMap.trace ℝ (ι → ℝ) f := by
        rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι) f]
        congr 1
        ext i j
        simp [f, Matrix.toLin'_apply]
      rw [htr_eq, LinearMap.trace_eq_matrix_trace ℝ b f]
      have hmat : ∀ k, LinearMap.toMatrix b b f k k = Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) k := by
        intro k
        rcases k with k1 | k2
        · have hfk : f (b (Sum.inl k1)) = b (Sum.inl k1) := by
            have hmem : b (Sum.inl k1) ∈ LinearMap.range f := by
              have hbeq : b (Sum.inl k1) = (b1 k1 : ι → ℝ) := by
                simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
                  Function.comp_apply, LinearMap.coe_inl, e_sum]
                exact add_zero _
              rw [hbeq]; exact (b1 k1).2
            obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hmem
            rw [← hy, hff y]
          simp [LinearMap.toMatrix_apply, hfk]
        · have hfk : f (b (Sum.inr k2)) = 0 := by
            have hmem : b (Sum.inr k2) ∈ LinearMap.ker f := by
              have hbeq : b (Sum.inr k2) = (b2 k2 : ι → ℝ) := by
                simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
                  Function.comp_apply, LinearMap.coe_inr, e_sum]
                exact zero_add _
              rw [hbeq]; exact (b2 k2).2
            exact LinearMap.mem_ker.mp hmem
          simp [LinearMap.toMatrix_apply, hfk]
      simp [Matrix.trace, Matrix.diag_apply, hmat]
    have hfr1 : Module.finrank ℝ (LinearMap.range f) = 1 := by
      have hcast : ((Module.finrank ℝ (LinearMap.range f) : ℕ) : ℝ) = (1 : ℕ) := by
        simpa using htr_finrank.symm.trans htraceP
      exact Nat.cast_injective hcast
    have hne_range : LinearMap.range f ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hfr1
      omega
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_range
    have hspan_v : ∀ w ∈ LinearMap.range f, ∃ c : ℝ, w = c • v := by
      intro w hw
      have hv_ne : (⟨v, hv_mem⟩ : LinearMap.range f) ≠ 0 := by
        intro h; exact hv0 (congrArg Subtype.val h)
      have hli : LinearIndependent ℝ ![ (⟨v, hv_mem⟩ : LinearMap.range f) ] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        fin_cases i
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Matrix.cons_val_zero, smul_eq_zero] at hg
        exact hg.resolve_right hv_ne
      have hsp : Submodule.span ℝ (Set.range ![ (⟨v, hv_mem⟩ : LinearMap.range f) ]) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Fintype.card_fin, hfr1]
      have hmem : (⟨w, hw⟩ : LinearMap.range f) ∈ Submodule.span ℝ { (⟨v, hv_mem⟩ : LinearMap.range f) } := by
        have : Set.range ![ (⟨v, hv_mem⟩ : LinearMap.range f) ] = { ⟨v, hv_mem⟩ } := by
          ext x; simp
        rw [← this, hsp]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    have hcol : ∀ j : ι, ∃ c : ℝ, P.mulVec (Pi.single j 1) = c • v := fun j =>
      hspan_v _ (LinearMap.mem_range_self f (Pi.single j 1))
    choose u hu using hcol
    have hPeq : P = Matrix.vecMulVec v u := by
      ext i j
      have hj := congrFun (hu j) i
      have hcol_ij : (P.mulVec (Pi.single j 1)) i = P i j := by
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
      rw [hcol_ij] at hj
      simpa [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    have huv : dotProduct u v = 1 := by
      have : P.trace = dotProduct u v := by
        rw [hPeq]
        simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]
      rw [← this, htraceP]
    have hPv : P.mulVec v = v := by
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hv_mem
      exact hff y
    have hMv : M.mulVec v = μ • v := by
      calc M.mulVec v = M.mulVec (P.mulVec v) := by rw [hPv]
        _ = (M * P).mulVec v := Matrix.mulVec_mulVec v M P
        _ = (μ • P).mulVec v := by rw [hMP]
        _ = μ • P.mulVec v := Matrix.smul_mulVec μ P v
        _ = μ • v := by rw [hPv]
    have hMu : M.transpose.mulVec u = μ • u := by
      obtain ⟨i₁, hi₁⟩ : ∃ i₁ : ι, v i₁ ≠ 0 := by
        by_contra h; push Not at h; exact hv0 (funext h)
      funext j
      have hPM_ij := congrFun (congrFun hPM i₁) j
      rw [hPeq] at hPM_ij
      have hlhs : (Matrix.vecMulVec v u * M) i₁ j = v i₁ * (M.transpose.mulVec u) j := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hlhs] at hPM_ij
      have hrhs : (μ • Matrix.vecMulVec v u) i₁ j = v i₁ * (μ * u j) := by
        simp [Matrix.vecMulVec_apply]; ring
      rw [hrhs] at hPM_ij
      exact mul_left_cancel₀ hi₁ hPM_ij
    exact ⟨v, u, huv, hPeq, hMv, hMu⟩
  -- Convergence (μ^n)⁻¹ • M^n → P entrywise
  have hconv : ∀ i j : ι, Tendsto (fun n : ℕ => ((μ ^ n)⁻¹ • (M ^ n)) i j) atTop (nhds (P i j)) := by
    have hRdiv : ∀ z ∈ (((μ⁻¹ • R).map Complex.ofReal)).charpoly.roots, ‖z‖ < 1 := by
      intro z hz
      have hmap : (μ⁻¹ • R).map Complex.ofReal = ((μ : ℂ)⁻¹) • (R.map Complex.ofReal) := by
        ext a b; simp
      rw [hmap, charpoly_smul_roots _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hμ)),
        Multiset.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact (inv_mul_lt_one₀ (abs_pos.mpr hμ)).mpr (hRspec w hw)
    have hRzero := matrix_pow_tendsto_zero ((μ⁻¹ • R).map Complex.ofReal) hRdiv
    intro i j
    have hRzero_re : Tendsto (fun n : ℕ => ((μ ^ n)⁻¹ • (R ^ n)) i j) atTop (nhds 0) := by
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp (hRzero i j)
      simp only [Complex.zero_re] at h1
      refine h1.congr fun n => ?_
      have hpow_map : ((μ⁻¹ • R) ^ n).map Complex.ofReal = ((μ⁻¹ • R).map Complex.ofReal) ^ n :=
        Matrix.map_pow (μ⁻¹ • R) Complex.ofRealHom n
      have h2 : (((μ⁻¹ • R) ^ n) i j : ℂ) = (((μ⁻¹ • R).map Complex.ofReal) ^ n) i j := by
        rw [← hpow_map]; rfl
      simp only [Function.comp_apply, ← h2, Complex.ofReal_re, _root_.smul_pow, inv_pow]
    have hev : ∀ᶠ n : ℕ in atTop,
        ((μ ^ n)⁻¹ • (M ^ n)) i j = P i j + ((μ ^ n)⁻¹ • (R ^ n)) i j := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hMpow n hn, smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hμ), one_smul]
      rfl
    have hsum : Tendsto (fun n : ℕ => P i j + ((μ ^ n)⁻¹ • (R ^ n)) i j) atTop (nhds (P i j + 0)) :=
      tendsto_const_nhds.add hRzero_re
    rw [add_zero] at hsum
    exact hsum.congr' (hev.mono fun _ h => h.symm)
  exact ⟨hqμ, hPP, hMP, hPM, hPR, hRP, hMsplit, hMpow, hrank1, hRspec, hconv⟩

/-- Coefficient-wise convergence of polynomial products. -/
private lemma poly_coeff_tendsto_mul {p q : ℕ → Polynomial ℂ} {p₀ q₀ : Polynomial ℂ}
    (hp : ∀ k, Tendsto (fun n => (p n).coeff k) atTop (nhds (p₀.coeff k)))
    (hq : ∀ k, Tendsto (fun n => (q n).coeff k) atTop (nhds (q₀.coeff k))) :
    ∀ k, Tendsto (fun n => (p n * q n).coeff k) atTop (nhds ((p₀ * q₀).coeff k)) := by
  intro k
  simp_rw [Polynomial.coeff_mul]
  exact tendsto_finsetSum _ fun x _ => (hp x.1).mul (hq x.2)

private lemma poly_coeff_tendsto_prod {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ → Polynomial ℂ) (g : α → Polynomial ℂ)
    (h : ∀ a ∈ s, ∀ k, Tendsto (fun n => (f a n).coeff k) atTop (nhds ((g a).coeff k))) :
    ∀ k, Tendsto (fun n => (∏ a ∈ s, f a n).coeff k) atTop (nhds ((∏ a ∈ s, g a).coeff k)) := by
  induction s using Finset.induction_on with
  | empty => intro k; simp
  | insert a s ha ih =>
    intro k
    simp_rw [Finset.prod_insert ha]
    exact poly_coeff_tendsto_mul (h a (Finset.mem_insert_self a s))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb))) k

/-- Entrywise convergence of matrices implies coefficient-wise convergence of characteristic polynomials. -/
private lemma charpoly_coeff_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : ℕ → Matrix ι ι ℂ} {Y₀ : Matrix ι ι ℂ}
    (hconv : ∀ i j, Tendsto (fun n => Y n i j) atTop (nhds (Y₀ i j))) :
    ∀ k, Tendsto (fun n => (Y n).charpoly.coeff k) atTop (nhds (Y₀.charpoly.coeff k)) := by
  intro k
  have hdet : ∀ M : Matrix ι ι ℂ, M.charpoly.coeff k =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * (∏ i : ι, M.charmatrix (σ i) i).coeff k := by
    intro M
    rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  simp_rw [hdet]
  refine tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul ?_
  refine poly_coeff_tendsto_prod Finset.univ (fun i n => (Y n).charmatrix (σ i) i)
    (fun i => Y₀.charmatrix (σ i) i) ?_ k
  intro i _ m
  have hcm : ∀ M : Matrix ι ι ℂ, (M.charmatrix (σ i) i).coeff m =
      (if σ i = i then (X : Polynomial ℂ).coeff m else 0) - (if m = 0 then M (σ i) i else 0) := by
    intro M
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coeff_sub, Polynomial.coeff_C]
    split_ifs <;> simp
  simp_rw [hcm]
  refine tendsto_const_nhds.sub ?_
  split_ifs
  · exact hconv (σ i) i
  · exact tendsto_const_nhds

/-- Powers of a rank-1 matrix `vecMulVec v w`. -/
private lemma vecMulVec_pow_pred {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (v w : ι → ℝ) (hα : dotProduct w v ≠ 0) :
    ((dotProduct w v) ^ (Fintype.card ι - 1))⁻¹ •
        (Matrix.vecMulVec v w) ^ (Fintype.card ι - 1) =
      (dotProduct w v)⁻¹ • Matrix.vecMulVec v w := by
  set α := dotProduct w v
  have hsq : Matrix.vecMulVec v w * Matrix.vecMulVec v w = α • Matrix.vecMulVec v w := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, α,
      dotProduct, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  have hpow : ∀ m : ℕ, (Matrix.vecMulVec v w) ^ (m + 1) = α ^ m • Matrix.vecMulVec v w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Matrix.smul_mul, hsq, smul_smul, pow_succ]
  by_cases hcard : Fintype.card ι = 1
  · rw [hcard, Nat.sub_self, pow_zero, inv_one, one_smul, pow_zero]
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hα_eq : α = w i * v i := by
      simp only [α, dotProduct]
      rw [Finset.sum_eq_single i]
      · intro k _ hki; exact (hki (Subsingleton.elim k i)).elim
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hα_eq] at hα ⊢
    rw [mul_comm (v i) (w i), inv_mul_cancel₀ hα]
  · have hge2 : 2 ≤ Fintype.card ι := by
      have := Fintype.card_pos (α := ι); omega
    have hsub : Fintype.card ι - 1 = (Fintype.card ι - 2) + 1 := by omega
    rw [hsub, hpow, smul_smul]
    congr 1
    rw [pow_succ, mul_inv, mul_comm (α ^ (Fintype.card ι - 2))⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hα), mul_one]

private lemma multiset_norm_sum_le (s : Multiset ℂ) : ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (norm_add_le a s.sum).trans (add_le_add le_rfl ih)

private lemma charpoly_vecMulVec_mul {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (v w : ι → ℂ) :
    (Matrix.vecMulVec v w).charpoly = X ^ (Fintype.card ι - 1) * (X - C (dotProduct w v)) := by
  rw [Matrix.charpoly_vecMulVec, mul_sub, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos,
    mul_comm (X ^ (Fintype.card ι - 1)) (C _), Polynomial.C_mul', dotProduct_comm]

/-- Vieta perturbation lemma for a sequence of real matrices converging entrywise to a rank-1 matrix
`Matrix.vecMulVec v w`: spectral radii converge to `|w ⬝ᵥ v|`, and when `w ⬝ᵥ v ≠ 0` the matrices
eventually have a unique simple real dominant eigenvalue `ξ n → w ⬝ᵥ v` whose rank-1 spectral
projection converges to `(w ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v w`. -/
private lemma vieta_single_dominant_root {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Y : ℕ → Matrix ι ι ℝ) (v w : ι → ℝ)
    (hconv : ∀ i j, Tendsto (fun n => Y n i j) atTop (nhds (Matrix.vecMulVec v w i j))) :
    let α := dotProduct w v
    Tendsto (fun n => spectralRad (Y n)) atTop (nhds |α|) ∧
    (α ≠ 0 →
      (∀ᶠ n : ℕ in atTop,
        ∃ ξ : ℝ, ∃ q : Polynomial ℝ,
          ξ ≠ 0 ∧ (Y n).charpoly = (X - C ξ) * q ∧
          (∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |ξ|) ∧
          |ξ - α| < |α| / 3)) := by
  set α : ℝ := dotProduct w v
  set N : ℕ := Fintype.card ι
  have hNpos : 0 < N := Fintype.card_pos
  set Y₀ : Matrix ι ι ℝ := Matrix.vecMulVec v w
  have hconvC : ∀ i j, Tendsto (fun n => (Y n).map Complex.ofReal i j) atTop
      (nhds (Y₀.map Complex.ofReal i j)) := by
    intro i j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hconv i j)
  have hcoeff : ∀ k, Tendsto (fun n => ((Y n).map Complex.ofReal).charpoly.coeff k) atTop
      (nhds ((Y₀.map Complex.ofReal).charpoly.coeff k)) :=
    charpoly_coeff_tendsto hconvC
  have hY₀_char : (Y₀.map Complex.ofReal).charpoly = X ^ (N - 1) * (X - C (α : ℂ)) := by
    have hmap : Y₀.map Complex.ofReal = Matrix.vecMulVec (fun i => (v i : ℂ)) (fun j => (w j : ℂ)) := by
      ext i j; simp [Y₀, Matrix.vecMulVec_apply]
    rw [hmap, charpoly_vecMulVec_mul]
    congr 2
    simp [α, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  -- Uniform bound M ≥ 1 on all roots of Y n
  have hsum_tendsto : Tendsto (fun n => ∑ k ∈ Finset.range N, ‖((Y n).map Complex.ofReal).charpoly.coeff k‖)
      atTop (nhds (∑ k ∈ Finset.range N, ‖(Y₀.map Complex.ofReal).charpoly.coeff k‖)) :=
    tendsto_finsetSum _ fun k _ => (hcoeff k).norm
  set M : ℝ := 1 + ∑ k ∈ Finset.range N, ‖(Y₀.map Complex.ofReal).charpoly.coeff k‖ + 1
  have hMge1 : 1 ≤ M := by
    have : 0 ≤ ∑ k ∈ Finset.range N, ‖(Y₀.map Complex.ofReal).charpoly.coeff k‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    dsimp [M]; linarith
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hMge1
  have hroots_bdd : ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ ((Y n).map Complex.ofReal).charpoly.roots, ‖z‖ ≤ M := by
    have hev := (tendsto_order.mp hsum_tendsto).2 M (by dsimp [M]; linarith)
    filter_upwards [hev] with n hn z hz
    by_cases hz1 : 1 ≤ ‖z‖
    · have hle := root_norm_le_sum_coeffs ((Y n).map Complex.ofReal).charpoly_monic
        ((Y n).map Complex.ofReal).charpoly_natDegree_eq_dim (Polynomial.isRoot_of_mem_roots hz) hz1
      exact hle.trans hn.le
    · linarith
  -- Key localization: for every ε > 0, eventually every root lies in D(0, ε) ∪ D(α, ε)
  have hroots_loc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ ((Y n).map Complex.ofReal).charpoly.roots, ‖z‖ < ε ∨ ‖z - (α : ℂ)‖ < ε := by
    intro ε hε
    have hdiff_tendsto : Tendsto (fun n => ∑ k ∈ Finset.range N,
        ‖((Y n).map Complex.ofReal).charpoly.coeff k - (Y₀.map Complex.ofReal).charpoly.coeff k‖ * M ^ k)
        atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ k ∈ Finset.range N, (0 : ℝ) * M ^ k := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun k _ => ?_
      have hk0 : Tendsto (fun n => ((Y n).map Complex.ofReal).charpoly.coeff k -
          (Y₀.map Complex.ofReal).charpoly.coeff k) atTop (nhds 0) := by
        simpa using (hcoeff k).sub
          (tendsto_const_nhds (x := (Y₀.map Complex.ofReal).charpoly.coeff k))
      exact (tendsto_zero_iff_norm_tendsto_zero.mp hk0).mul tendsto_const_nhds
    have hev_small := (tendsto_order.mp hdiff_tendsto).2 (ε ^ N) (pow_pos hε N)
    filter_upwards [hroots_bdd, hev_small] with n hbdd hsmall z hz
    by_contra hfar
    push Not at hfar
    have hval_ge : ε ^ N ≤ ‖(Y₀.map Complex.ofReal).charpoly.eval z‖ := by
      rw [hY₀_char, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_pow]
      have h1 : ε ^ (N - 1) ≤ ‖z‖ ^ (N - 1) := pow_le_pow_left₀ hε.le hfar.1 _
      have h2 : ε ≤ ‖z - (α : ℂ)‖ := hfar.2
      calc ε ^ N = ε ^ (N - 1) * ε := by rw [← pow_succ, Nat.sub_add_cancel hNpos]
        _ ≤ ‖z‖ ^ (N - 1) * ‖z - (α : ℂ)‖ :=
            mul_le_mul h1 h2 hε.le (pow_nonneg (norm_nonneg z) _)
    have hval_lt : ‖(Y₀.map Complex.ofReal).charpoly.eval z‖ < ε ^ N := by
      have hyn0 : ((Y n).map Complex.ofReal).charpoly.eval z = 0 := Polynomial.isRoot_of_mem_roots hz
      have hsub : (Y₀.map Complex.ofReal).charpoly.eval z =
          (Y₀.map Complex.ofReal).charpoly.eval z - ((Y n).map Complex.ofReal).charpoly.eval z := by
        rw [hyn0, sub_zero]
      rw [hsub]
      have hdeg1 : ((Y n).map Complex.ofReal).charpoly.natDegree = N :=
        ((Y n).map Complex.ofReal).charpoly_natDegree_eq_dim
      have hdeg0 : (Y₀.map Complex.ofReal).charpoly.natDegree = N :=
        (Y₀.map Complex.ofReal).charpoly_natDegree_eq_dim
      have hlc1 : ((Y n).map Complex.ofReal).charpoly.coeff N = 1 := by
        rw [← hdeg1]; exact ((Y n).map Complex.ofReal).charpoly_monic.leadingCoeff
      have hlc0 : (Y₀.map Complex.ofReal).charpoly.coeff N = 1 := by
        rw [← hdeg0]; exact (Y₀.map Complex.ofReal).charpoly_monic.leadingCoeff
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hdeg0, hdeg1,
        Finset.sum_range_succ, Finset.sum_range_succ, hlc0, hlc1, one_mul,
        add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range N,
              ((Y₀.map Complex.ofReal).charpoly.coeff k * z ^ k -
                ((Y n).map Complex.ofReal).charpoly.coeff k * z ^ k)‖
          ≤ ∑ k ∈ Finset.range N,
              ‖((Y n).map Complex.ofReal).charpoly.coeff k - (Y₀.map Complex.ofReal).charpoly.coeff k‖ * ‖z‖ ^ k := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            have : (Y₀.map Complex.ofReal).charpoly.coeff k * z ^ k -
                ((Y n).map Complex.ofReal).charpoly.coeff k * z ^ k =
                -((((Y n).map Complex.ofReal).charpoly.coeff k -
                  (Y₀.map Complex.ofReal).charpoly.coeff k) * z ^ k) := by ring
            rw [this, norm_neg, norm_mul, norm_pow]
        _ ≤ ∑ k ∈ Finset.range N,
              ‖((Y n).map Complex.ofReal).charpoly.coeff k - (Y₀.map Complex.ofReal).charpoly.coeff k‖ * M ^ k := by
            apply Finset.sum_le_sum; intro k _
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (hbdd z hz) k) (norm_nonneg _)
        _ < ε ^ N := hsmall
    linarith
  -- Vieta counting when α ≠ 0: for any small ε, eventually there is a UNIQUE simple real root in D(α, ε)
  have hvieta_unique : α ≠ 0 → ∀ ε > 0, ε < |α| / (4 * (N : ℝ) + 4) →
      ∀ᶠ n : ℕ in atTop,
        ∃ ξ : ℝ, ∃ q : Polynomial ℝ,
          (Y n).charpoly = (X - C ξ) * q ∧
          |ξ - α| < ε ∧
          (∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < ε) := by
    intro hα ε hε hε_small
    have htr_tendsto : Tendsto (fun n => ((Y n).map Complex.ofReal).trace) atTop (nhds (α : ℂ)) := by
      have hY₀_tr : (Y₀.map Complex.ofReal).trace = (α : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Y₀, Matrix.vecMulVec_apply,
          α, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [← hY₀_tr]
      exact tendsto_finsetSum _ fun i _ => hconvC i i
    have hev_tr : ∀ᶠ n : ℕ in atTop, ‖((Y n).map Complex.ofReal).trace - (α : ℂ)‖ < |α| / 4 := by
      have htr_sub : Tendsto (fun n => ((Y n).map Complex.ofReal).trace - (α : ℂ)) atTop (nhds 0) := by
        simpa using htr_tendsto.sub (tendsto_const_nhds (x := (α : ℂ)))
      have h0 := tendsto_zero_iff_norm_tendsto_zero.mp htr_sub
      exact (tendsto_order.mp h0).2 (|α| / 4) (by positivity)
    filter_upwards [hroots_loc ε hε, hev_tr] with n hloc htr
    set R := ((Y n).map Complex.ofReal).charpoly.roots
    have hRcard : R.card = N := (charpoly_complex_splits ((Y n).map Complex.ofReal)).1
    -- Sum of roots equals trace
    have hRsum : R.sum = ((Y n).map Complex.ofReal).trace := by
      have htr_eq := Matrix.trace_eq_neg_charpoly_coeff ((Y n).map Complex.ofReal)
      have hsp := (charpoly_complex_splits ((Y n).map Complex.ofReal)).2
      -- Prove (s.map (X - C ·)).prod.coeff (s.card - 1) = - s.sum by Multiset induction!
      have hsum_coeff : ∀ s : Multiset ℂ, 1 ≤ s.card →
          (s.map (fun z => X - C z)).prod.coeff (s.card - 1) = -s.sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          intro _
          by_cases hs0 : s = 0
          · subst hs0; simp
          · have hsc : 1 ≤ s.card := Nat.succ_le_of_lt (Multiset.card_pos.mpr hs0)
            simp only [Multiset.card_cons, Nat.add_sub_cancel, Multiset.map_cons, Multiset.prod_cons,
              Multiset.sum_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have hX : (X * (s.map (fun z => X - C z)).prod).coeff s.card =
                (s.map (fun z => X - C z)).prod.coeff (s.card - 1) := by
              have : s.card = (s.card - 1) + 1 := (Nat.sub_add_cancel hsc).symm
              conv_lhs => rw [this]
              exact Polynomial.coeff_X_mul _ _
            have hmon : (s.map (fun z => X - C z)).prod.Monic :=
              Polynomial.monic_multiset_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)
            have hdeg : (s.map (fun z => X - C z)).prod.natDegree = s.card := by
              rw [Polynomial.natDegree_multiset_prod_of_monic
                (t := s.map (fun z => X - C z))
                (fun p hp => by
                  rw [Multiset.mem_map] at hp; obtain ⟨z, _, rfl⟩ := hp; exact Polynomial.monic_X_sub_C z)]
              simp [Multiset.map_map]
            have hlc : (s.map (fun z => X - C z)).prod.coeff s.card = 1 := by
              rw [← hdeg]; exact hmon.leadingCoeff
            rw [hX, ih hsc, hlc, mul_one]; ring
      rw [htr_eq, hsp]
      change R.sum = -(R.map (fun z => X - C z)).prod.coeff (N - 1)
      rw [← hRcard, hsum_coeff R (by omega), neg_neg]
    -- Partition R into R_α = {z ∈ R | ‖z - α‖ < ε} and R_0 = {z ∈ R | ‖z - α‖ ≥ ε}
    let Rα : Multiset ℂ := R.filter (fun z => ‖z - (α : ℂ)‖ < ε)
    let R0 : Multiset ℂ := R.filter (fun z => ¬ ‖z - (α : ℂ)‖ < ε)
    have hRsplit : R = Rα + R0 := (Multiset.filter_add_not _ R).symm
    have hR0_small : ∀ z ∈ R0, ‖z‖ < ε := by
      intro z hz
      rw [Multiset.mem_filter] at hz
      exact (hloc z hz.1).resolve_right hz.2
    -- Estimate ‖R.sum - Rα.card * α‖ ≤ N * ε
    have hsum_err : ‖R.sum - (Rα.card : ℂ) * (α : ℂ)‖ ≤ (N : ℝ) * ε := by
      have hdiff_eq : R.sum - (Rα.card : ℂ) * (α : ℂ) =
          (Rα.map (fun z => z - (α : ℂ))).sum + R0.sum := by
        have h1 : (Rα.map (fun z => z - (α : ℂ))).sum = Rα.sum - (Rα.card : ℂ) * (α : ℂ) := by
          clear hRsplit hR0_small hloc htr hRsum hRcard
          induction Rα using Multiset.induction_on with
          | empty => simp
          | cons z s ih => simp [ih]; ring
        rw [hRsplit, Multiset.sum_add, h1]; ring
      rw [hdiff_eq]
      have h1 : ‖(Rα.map (fun z => z - (α : ℂ))).sum‖ ≤ (Rα.card : ℝ) * ε := by
        have := multiset_norm_sum_le (Rα.map (fun z => z - (α : ℂ)))
        refine this.trans ?_
        have hle : ∀ x ∈ Rα.map (fun z => ‖z - (α : ℂ)‖), x ≤ ε := by
          intro x hx
          rw [Multiset.mem_map] at hx
          obtain ⟨z, hz, rfl⟩ := hx
          exact (Multiset.mem_filter.mp hz).2.le
        have hsum_le : (Rα.map (fun z => ‖z - (α : ℂ)‖)).sum ≤ (Rα.card : ℝ) * ε := by
          have := Multiset.sum_le_card_nsmul (Rα.map (fun z => ‖z - (α : ℂ)‖)) ε hle
          simpa [nsmul_eq_mul] using this
        simpa [Multiset.map_map, Function.comp_def] using hsum_le
      have h2 : ‖R0.sum‖ ≤ (R0.card : ℝ) * ε := by
        have := multiset_norm_sum_le R0
        refine this.trans ?_
        have hle : ∀ x ∈ R0.map (fun z : ℂ => ‖z‖), x ≤ ε := by
          intro x hx
          rw [Multiset.mem_map] at hx
          obtain ⟨z, hz, rfl⟩ := hx
          exact (hR0_small z hz).le
        have hsum_le := Multiset.sum_le_card_nsmul (R0.map (fun z : ℂ => ‖z‖)) ε hle
        simpa [nsmul_eq_mul] using hsum_le
      have hcard_add : (Rα.card : ℝ) + (R0.card : ℝ) = (N : ℝ) := by
        have : Rα.card + R0.card = N := by
          rw [← Multiset.card_add, ← hRsplit, hRcard]
        exact_mod_cast this
      calc ‖(Rα.map (fun z => z - (α : ℂ))).sum + R0.sum‖
          ≤ ‖(Rα.map (fun z => z - (α : ℂ))).sum‖ + ‖R0.sum‖ := norm_add_le _ _
        _ ≤ (Rα.card : ℝ) * ε + (R0.card : ℝ) * ε := add_le_add h1 h2
        _ = ((Rα.card : ℝ) + (R0.card : ℝ)) * ε := by ring
        _ = (N : ℝ) * ε := by rw [hcard_add]
    have hm1 : Rα.card = 1 := by
      have hNε : (N : ℝ) * ε < |α| / 4 := by
        have hden : (0 : ℝ) < 4 * (N : ℝ) + 4 := by positivity
        have h1 : ε * (4 * (N : ℝ) + 4) < |α| := (lt_div_iff₀ hden).mp hε_small
        nlinarith
      have htri : ‖((Rα.card : ℂ) - 1) * (α : ℂ)‖ < |α| / 2 := by
        have heq : ((Rα.card : ℂ) - 1) * (α : ℂ) =
            (R.sum - (α : ℂ)) - (R.sum - (Rα.card : ℂ) * (α : ℂ)) := by ring
        rw [heq]
        calc ‖(R.sum - (α : ℂ)) - (R.sum - (Rα.card : ℂ) * (α : ℂ))‖
            ≤ ‖R.sum - (α : ℂ)‖ + ‖R.sum - (Rα.card : ℂ) * (α : ℂ)‖ := norm_sub_le _ _
          _ < |α| / 4 + (N : ℝ) * ε := add_lt_add_of_lt_of_le (by rwa [hRsum]) hsum_err
          _ < |α| / 2 := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
      have hsub_norm : ‖((Rα.card : ℂ) - 1)‖ = |(Rα.card : ℝ) - 1| := by
        have : ((Rα.card : ℂ) - 1) = (((Rα.card : ℝ) - 1 : ℝ) : ℂ) := by norm_cast
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      rw [hsub_norm] at htri
      have habs : |(Rα.card : ℝ) - 1| < 1 / 2 := by
        have hpos : 0 < |α| := abs_pos.mpr hα
        nlinarith
      have h1 : (1 : ℝ) / 2 < (Rα.card : ℝ) := by linarith [(abs_lt.mp habs).1]
      have h2 : (Rα.card : ℝ) < 3 / 2 := by linarith [(abs_lt.mp habs).2]
      have hge1 : 1 ≤ Rα.card := by
        by_contra h0; push Not at h0
        have : Rα.card = 0 := by omega
        rw [this] at h1; norm_num at h1
      have hle1 : Rα.card ≤ 1 := by
        by_contra h2'; push Not at h2'
        have : (2 : ℝ) ≤ (Rα.card : ℝ) := by exact_mod_cast h2'
        linarith
      omega
    obtain ⟨ξC, hRα_eq⟩ := Multiset.card_eq_one.mp hm1
    have hξC_mem : ξC ∈ Rα := by rw [hRα_eq]; simp
    have hξC_R : ξC ∈ R := (Multiset.mem_filter.mp hξC_mem).1
    have hξC_close : ‖ξC - (α : ℂ)‖ < ε := (Multiset.mem_filter.mp hξC_mem).2
    -- ξC must be real since star ξC is also a root in Rα and Rα = {ξC}!
    have hξC_real : ξC.im = 0 := by
      have hconj_root : star ξC ∈ R := by
        have hcm : ((Y n).map Complex.ofReal).charpoly = (Y n).charpoly.map Complex.ofRealHom :=
          Matrix.charpoly_map (Y n) Complex.ofRealHom
        have h0 : ((Y n).map Complex.ofReal).charpoly.eval ξC = 0 := Polynomial.isRoot_of_mem_roots hξC_R
        have h0' : ((Y n).map Complex.ofReal).charpoly.eval (star ξC) = 0 := by
          rw [hcm] at h0 ⊢
          have := congrArg star h0
          simp only [star_zero] at this
          rw [← this]
          clear this h0
          induction (Y n).charpoly using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
            rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, star_add, ih₁, ih₂]
          | monomial k c => simp [Polynomial.map_monomial]
        exact (Polynomial.mem_roots ((Y n).map Complex.ofReal).charpoly_monic.ne_zero).mpr h0'
      have hconj_close : ‖star ξC - (α : ℂ)‖ < ε := by
        have : star ξC - (α : ℂ) = star (ξC - (α : ℂ)) := by simp
        rw [this, norm_star]
        exact hξC_close
      have hconj_Rα : star ξC ∈ Rα := Multiset.mem_filter.mpr ⟨hconj_root, hconj_close⟩
      rw [hRα_eq, Multiset.mem_singleton] at hconj_Rα
      have him := congrArg Complex.im hconj_Rα
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    set ξ : ℝ := ξC.re
    have hξ_eq : (ξ : ℂ) = ξC := Complex.ext rfl (by simp [hξC_real])
    have hξ_close : |ξ - α| < ε := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      simpa [hξ_eq] using hξC_close
    -- Factor (Y n).charpoly = (X - C ξ) * q over ℝ
    have hξ_root : (Y n).charpoly.IsRoot ξ := by
      have h0 : ((Y n).map Complex.ofReal).charpoly.eval (ξ : ℂ) = 0 := by
        rw [hξ_eq]; exact Polynomial.isRoot_of_mem_roots hξC_R
      have hcm : ((Y n).map Complex.ofReal).charpoly = (Y n).charpoly.map Complex.ofRealHom :=
        Matrix.charpoly_map (Y n) Complex.ofRealHom
      rw [hcm] at h0
      change ((Y n).charpoly.map Complex.ofRealHom).eval (Complex.ofRealHom ξ) = 0 at h0
      rw [Polynomial.eval_map_apply] at h0
      exact Complex.ofReal_eq_zero.mp h0
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hξ_root
    have hq_roots : (q.map Complex.ofRealHom).roots = R0 := by
      have hcm : ((Y n).map Complex.ofReal).charpoly = (X - C (ξ : ℂ)) * q.map Complex.ofRealHom := by
        rw [charpoly_map_ofReal, hq, Polynomial.map_mul]; simp
      have hqne : q.map Complex.ofRealHom ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hcm
        exact ((Y n).map Complex.ofReal).charpoly_monic.ne_zero hcm
      have hR_eq : R = (ξ : ℂ) ::ₘ (q.map Complex.ofRealHom).roots := by
        change ((Y n).map Complex.ofReal).charpoly.roots = _
        rw [hcm, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hqne),
          Polynomial.roots_X_sub_C]
        simp
      have hR_eq2 : R = (ξ : ℂ) ::ₘ R0 := by
        rw [hRsplit, hRα_eq, hξ_eq]; simp
      exact (Multiset.cons_inj_right (ξ : ℂ)).mp (hR_eq.symm.trans hR_eq2)
    refine ⟨ξ, q, hq, hξ_close, ?_⟩
    intro z hz
    rw [hq_roots] at hz
    exact hR0_small z hz
  -- Now prove both parts of the conclusion!
  refine ⟨?_, ?_⟩
  · by_cases hα : α = 0
    · rw [hα, abs_zero]
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hroots_loc ε hε)
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (spectralRad_nonneg _)]
      rw [spectralRad_lt_iff]
      intro z hz
      rcases hN₀ n hn z hz with h | h <;> simpa [hα] using h
    · rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := min ε (|α| / (4 * (N : ℝ) + 5))
      have hδ_pos : 0 < δ := lt_min hε (div_pos (abs_pos.mpr hα) (by positivity))
      have hδ_small : δ < |α| / (4 * (N : ℝ) + 4) := by
        have h1 : δ ≤ |α| / (4 * (N : ℝ) + 5) := min_le_right _ _
        have h2 : |α| / (4 * (N : ℝ) + 5) < |α| / (4 * (N : ℝ) + 4) :=
          div_lt_div_of_pos_left (abs_pos.mpr hα) (by positivity) (by linarith)
        exact lt_of_le_of_lt h1 h2
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hvieta_unique hα δ hδ_pos hδ_small)
      refine ⟨N₀, fun n hn => ?_⟩
      obtain ⟨ξ, q, hq, hξ_close, hq_small⟩ := hN₀ n hn
      have hδ_lt_half : δ < |α| / 2 := by
        have : (4 * (N : ℝ) + 4) ≥ 2 := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
          linarith
        exact lt_of_lt_of_le hδ_small (div_le_div_of_nonneg_left (abs_nonneg α) (by norm_num) this)
      have hξ_ge : |α| - δ < |ξ| := by
        have := abs_sub_abs_le_abs_sub α ξ
        rw [abs_sub_comm] at this
        linarith
      have hδ_lt_ξ : δ < |ξ| := by linarith
      have hsr : spectralRad (Y n) = |ξ| := by
        have hcm : ((Y n).map Complex.ofReal).charpoly = (X - C (ξ : ℂ)) * q.map Complex.ofRealHom := by
          rw [charpoly_map_ofReal, hq, Polynomial.map_mul]; simp
        have hqne : q.map Complex.ofRealHom ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hcm
          exact ((Y n).map Complex.ofReal).charpoly_monic.ne_zero hcm
        have hroots : ((Y n).map Complex.ofReal).charpoly.roots =
            (ξ : ℂ) ::ₘ (q.map Complex.ofRealHom).roots := by
          rw [hcm, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hqne),
            Polynomial.roots_X_sub_C]; simp
        apply le_antisymm
        · rw [spectralRad_le_iff]
          intro z hz
          rw [hroots, Multiset.mem_cons] at hz
          rcases hz with rfl | hz'
          · simp [Complex.norm_real, Real.norm_eq_abs]
          · exact ((hq_small z hz').trans hδ_lt_ξ).le
        · have hmem : (ξ : ℂ) ∈ ((Y n).map Complex.ofReal).charpoly.roots := by
            rw [hroots]; exact Multiset.mem_cons_self _ _
          simpa [Complex.norm_real, Real.norm_eq_abs] using spectralRad_ge_norm_root (Y n) hmem
      rw [hsr, Real.dist_eq]
      calc |(|ξ| - |α|)| ≤ |ξ - α| := abs_abs_sub_abs_le_abs_sub ξ α
        _ < δ := hξ_close
        _ ≤ ε := min_le_left _ _
  · intro hα
    let δ : ℝ := |α| / (4 * (N : ℝ) + 5)
    have hδ_pos : 0 < δ := div_pos (abs_pos.mpr hα) (by positivity)
    have hδ_small : δ < |α| / (4 * (N : ℝ) + 4) :=
      div_lt_div_of_pos_left (abs_pos.mpr hα) (by positivity) (by linarith)
    have hδ_lt_third : δ < |α| / 3 := by
      have h1 : (3 : ℝ) < 4 * (N : ℝ) + 5 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
        linarith
      exact div_lt_div_of_pos_left (abs_pos.mpr hα) (by norm_num) h1
    filter_upwards [hvieta_unique hα δ hδ_pos hδ_small] with n ⟨ξ, q, hq, hξ_close, hq_small⟩
    have hξ_ge : |α| - δ < |ξ| := by
      have := abs_sub_abs_le_abs_sub α ξ
      rw [abs_sub_comm] at this; linarith
    have hδ_lt_ξ : δ < |ξ| := by linarith
    have hξ_ne : ξ ≠ 0 := by intro h0; rw [h0, abs_zero] at hδ_lt_ξ; linarith
    exact ⟨ξ, q, hξ_ne, hq, fun z hz => (hq_small z hz).trans hδ_lt_ξ, hξ_close.trans hδ_lt_third⟩

/-- Companion projection convergence for `vieta_single_dominant_root`: when `Y n → vecMulVec v w`
with `α = w ⬝ᵥ v ≠ 0`, any sequence of dominant simple factors `(X - C (ξ n)) * q n` satisfies
`ξ n → α` and `((q n).eval (ξ n))⁻¹ • aeval (Y n) (q n) → α⁻¹ • vecMulVec v w` entrywise. -/
private lemma vieta_proj_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Y : ℕ → Matrix ι ι ℝ) (v w : ι → ℝ) (hα : dotProduct w v ≠ 0)
    (hconv : ∀ i j, Tendsto (fun n => Y n i j) atTop (nhds (Matrix.vecMulVec v w i j)))
    (ξ : ℕ → ℝ) (q : ℕ → Polynomial ℝ)
    (hfac : ∀ᶠ n in atTop, (Y n).charpoly = (X - C (ξ n)) * q n ∧
      (∀ z ∈ ((q n).map Complex.ofRealHom).roots, ‖z‖ < |ξ n|)) :
    Tendsto ξ atTop (nhds (dotProduct w v)) ∧
    ∀ i j : ι, Tendsto (fun n => (((q n).eval (ξ n))⁻¹ • Polynomial.aeval (Y n) (q n)) i j)
      atTop (nhds (((dotProduct w v)⁻¹ • Matrix.vecMulVec v w) i j)) := by
  set α : ℝ := dotProduct w v
  set N : ℕ := Fintype.card ι
  have hNpos : 0 < N := Fintype.card_pos
  set Y₀ : Matrix ι ι ℝ := Matrix.vecMulVec v w
  have hconvC : ∀ i j, Tendsto (fun n => (Y n).map Complex.ofReal i j) atTop
      (nhds (Y₀.map Complex.ofReal i j)) :=
    fun i j => Complex.continuous_ofReal.continuousAt.tendsto.comp (hconv i j)
  have hcoeff := charpoly_coeff_tendsto hconvC
  have hY₀_char : (Y₀.map Complex.ofReal).charpoly = X ^ (N - 1) * (X - C (α : ℂ)) := by
    have hmap : Y₀.map Complex.ofReal = Matrix.vecMulVec (fun i => (v i : ℂ)) (fun j => (w j : ℂ)) := by
      ext i j; simp [Y₀, Matrix.vecMulVec_apply]
    rw [hmap, charpoly_vecMulVec_mul]
    congr 2
    simp [α, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  -- Re-use vieta_single_dominant_root to show ξ n must match the unique root near α!
  -- Actually, even simpler: (Y n) has a UNIQUE simple dominant root ξ n, and by vieta_single_dominant_root
  -- we get ξ' n close to α with all other roots < δ; uniqueness of the dominant root forces ξ n = ξ' n!
  have hξ_tendsto : Tendsto ξ atTop (nhds α) := by
    -- For any ε ∈ (0, |α|/2), apply localization to Y n: every root of Y n is in D(0, ε) or D(α, ε).
    -- Since |ξ n| > ‖z‖ for all z ∈ roots(q n), and spectralRad (Y n) = |ξ n| → |α|, for small ε
    -- we have |ξ n| > ε so ξ n ∈ D(α, ε), i.e., |ξ n - α| < ε!
    have hsr_tendsto : Tendsto (fun n => spectralRad (Y n)) atTop (nhds |α|) :=
      (vieta_single_dominant_root Y v w hconv).1
    have hsr_eq : ∀ᶠ n in atTop, spectralRad (Y n) = |ξ n| := by
      filter_upwards [hfac] with n ⟨hf, hdom⟩
      have hcm : ((Y n).map Complex.ofReal).charpoly =
          (X - C (ξ n : ℂ)) * (q n).map Complex.ofRealHom := by
        rw [charpoly_map_ofReal, hf, Polynomial.map_mul]; simp
      have hqne : (q n).map Complex.ofRealHom ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hcm
        exact ((Y n).map Complex.ofReal).charpoly_monic.ne_zero hcm
      have hroots : ((Y n).map Complex.ofReal).charpoly.roots =
          (ξ n : ℂ) ::ₘ ((q n).map Complex.ofRealHom).roots := by
        rw [hcm, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hqne),
          Polynomial.roots_X_sub_C]; simp
      apply le_antisymm
      · rw [spectralRad_le_iff]; intro z hz
        rw [hroots, Multiset.mem_cons] at hz
        rcases hz with rfl | hz'
        · simp [Complex.norm_real, Real.norm_eq_abs]
        · exact (hdom z hz').le
      · have hmem : (ξ n : ℂ) ∈ ((Y n).map Complex.ofReal).charpoly.roots := by
          rw [hroots]; exact Multiset.mem_cons_self _ _
        simpa [Complex.norm_real, Real.norm_eq_abs] using spectralRad_ge_norm_root (Y n) hmem
    -- Also localize all roots of Y n into D(0, δ) ∪ D(α, δ)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min ε (|α| / 3)
    have hδ_pos : 0 < δ := lt_min hε (div_pos (abs_pos.mpr hα) (by norm_num))
    have hδ_lt_half : δ < |α| / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [abs_pos.mpr hα])
    -- Use vieta_single_dominant_root's localization directly via |((Y₀).charpoly.eval (ξ n))| → 0!
    have heval0 : Tendsto (fun n => (Y₀.map Complex.ofReal).charpoly.eval (ξ n : ℂ)) atTop (nhds 0) := by
      have hbdd : ∀ᶠ n in atTop, |ξ n| ≤ |α| + 1 := by
        have h1 := (tendsto_order.mp hsr_tendsto).2 (|α| + 1) (by linarith)
        filter_upwards [h1, hsr_eq] with n hn heq; linarith
      have hbound_seq : Tendsto (fun n => ∑ k ∈ Finset.range N,
          ‖((Y n).map Complex.ofReal).charpoly.coeff k - (Y₀.map Complex.ofReal).charpoly.coeff k‖ *
            (|α| + 1) ^ k) atTop (nhds 0) := by
        have h0 : (0 : ℝ) = ∑ k ∈ Finset.range N, (0 : ℝ) * (|α| + 1) ^ k := by simp
        rw [h0]
        refine tendsto_finsetSum _ fun k _ => ?_
        have hk0 : Tendsto (fun n => ((Y n).map Complex.ofReal).charpoly.coeff k -
            (Y₀.map Complex.ofReal).charpoly.coeff k) atTop (nhds 0) := by
          simpa using (hcoeff k).sub
            (tendsto_const_nhds (x := (Y₀.map Complex.ofReal).charpoly.coeff k))
        exact (tendsto_zero_iff_norm_tendsto_zero.mp hk0).mul tendsto_const_nhds
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_seq
      filter_upwards [hfac, hbdd] with n ⟨hf, _⟩ hbn
      have hyn0 : ((Y n).map Complex.ofReal).charpoly.eval (ξ n : ℂ) = 0 := by
        rw [charpoly_map_ofReal, hf, Polynomial.map_mul]
        simp
      have hsub : (Y₀.map Complex.ofReal).charpoly.eval (ξ n : ℂ) =
          (Y₀.map Complex.ofReal).charpoly.eval (ξ n : ℂ) -
            ((Y n).map Complex.ofReal).charpoly.eval (ξ n : ℂ) := by rw [hyn0, sub_zero]
      rw [hsub]
      have hdeg1 : ((Y n).map Complex.ofReal).charpoly.natDegree = N :=
        ((Y n).map Complex.ofReal).charpoly_natDegree_eq_dim
      have hdeg0 : (Y₀.map Complex.ofReal).charpoly.natDegree = N :=
        (Y₀.map Complex.ofReal).charpoly_natDegree_eq_dim
      have hlc1 : ((Y n).map Complex.ofReal).charpoly.coeff N = 1 := by
        rw [← hdeg1]; exact ((Y n).map Complex.ofReal).charpoly_monic.leadingCoeff
      have hlc0 : (Y₀.map Complex.ofReal).charpoly.coeff N = 1 := by
        rw [← hdeg0]; exact (Y₀.map Complex.ofReal).charpoly_monic.leadingCoeff
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hdeg0, hdeg1,
        Finset.sum_range_succ, Finset.sum_range_succ, hlc0, hlc1, one_mul,
        add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have : (Y₀.map Complex.ofReal).charpoly.coeff k * (ξ n : ℂ) ^ k -
          ((Y n).map Complex.ofReal).charpoly.coeff k * (ξ n : ℂ) ^ k =
          -((((Y n).map Complex.ofReal).charpoly.coeff k -
            (Y₀.map Complex.ofReal).charpoly.coeff k) * (ξ n : ℂ) ^ k) := by ring
      rw [this, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbn k) (norm_nonneg _)
    have hnorm0 : Tendsto (fun n => |ξ n| ^ (N - 1) * |ξ n - α|) atTop (nhds 0) := by
      have h1 := tendsto_zero_iff_norm_tendsto_zero.mp heval0
      refine h1.congr fun n => ?_
      rw [hY₀_char, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      congr 1
      have : (ξ n : ℂ) - (α : ℂ) = ((ξ n - α : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    have hev_ge : ∀ᶠ n in atTop, |α| / 2 ≤ |ξ n| := by
      have h1 := (tendsto_order.mp hsr_tendsto).1 (|α| / 2) (by linarith [abs_pos.mpr hα])
      filter_upwards [h1, hsr_eq] with n hn heq; linarith
    have hev_prod := (tendsto_order.mp hnorm0).2 ((|α| / 2) ^ (N - 1) * ε)
      (mul_pos (pow_pos (by positivity) _) hε)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_ge.and hev_prod)
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨hge, hprod⟩ := hN₀ n hn
    rw [Real.dist_eq]
    have hpow_ge : (|α| / 2) ^ (N - 1) ≤ |ξ n| ^ (N - 1) := pow_le_pow_left₀ (by positivity) hge _
    have hmul : (|α| / 2) ^ (N - 1) * |ξ n - α| < (|α| / 2) ^ (N - 1) * ε :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow_ge (abs_nonneg _)) hprod
    exact lt_of_mul_lt_mul_left hmul (pow_nonneg (by positivity) _)
  -- Now show every coefficient of q n converges to that of X ^ (N - 1) by synthetic division!
  have hq_coeff : ∀ k : ℕ, Tendsto (fun n => (q n).coeff k) atTop
      (nhds ((X ^ (N - 1) : Polynomial ℝ).coeff k)) := by
    have hcoeffR : ∀ k, Tendsto (fun n => (Y n).charpoly.coeff k) atTop
        (nhds (Y₀.charpoly.coeff k)) := by
      intro k
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp (hcoeff k)
      have hre : ∀ M : Matrix ι ι ℝ, ((M.map Complex.ofReal).charpoly.coeff k).re = M.charpoly.coeff k := by
        intro M
        change ((M.map Complex.ofRealHom).charpoly.coeff k).re = M.charpoly.coeff k
        rw [Matrix.charpoly_map M Complex.ofRealHom, Polynomial.coeff_map]
        rfl
      simpa [Function.comp_def, hre] using h1
    have hY₀_charR : Y₀.charpoly = X ^ (N - 1) * (X - C α) := by
      apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
      rw [← Matrix.charpoly_map Y₀ Complex.ofRealHom]
      change (Y₀.map Complex.ofReal).charpoly = _
      rw [hY₀_char]
      simp [Polynomial.map_mul, Polynomial.map_pow]
    have hq_deg : ∀ᶠ n in atTop, (q n).natDegree = N - 1 ∧ (q n).Monic := by
      filter_upwards [hfac] with n ⟨hf, _⟩
      have hqn : q n ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hf
        exact (Y n).charpoly_monic.ne_zero hf
      have hmon : (q n).Monic := by
        have h1 := (Y n).charpoly_monic
        rw [hf, Polynomial.Monic.def, Polynomial.leadingCoeff_mul,
          (Polynomial.monic_X_sub_C (ξ n)).leadingCoeff, one_mul] at h1
        exact h1
      have hdeg : (q n).natDegree = N - 1 := by
        have h1 := (Y n).charpoly_natDegree_eq_dim
        rw [hf, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hqn,
          Polynomial.natDegree_X_sub_C] at h1
        omega
      exact ⟨hdeg, hmon⟩
    -- Prove by downward induction on k (starting above N - 1 where coeff = 0)!
    -- Actually, prove by induction on d = (N - 1) - k (i.e., m = 0, 1, ..., N - 1, for k = (N - 1) - m):
    have hhigh : ∀ k, N - 1 < k → Tendsto (fun n => (q n).coeff k) atTop (nhds 0) := by
      intro k hk
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hq_deg] with n ⟨hd, _⟩
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hdown : ∀ m : ℕ, m ≤ N - 1 →
        Tendsto (fun n => (q n).coeff ((N - 1) - m)) atTop
          (nhds ((X ^ (N - 1) : Polynomial ℝ).coeff ((N - 1) - m))) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.sub_zero, Polynomial.coeff_X_pow_self]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hq_deg] with n ⟨hd, hm⟩
        rw [← hd]; exact hm.leadingCoeff.symm
      | succ m ih =>
        intro hm
        -- From (Y n).charpoly = (X - C (ξ n)) * q n:
        -- coeff ((N - 1) - m) (Y n).charpoly = (q n).coeff ((N - 1) - (m + 1)) - ξ n * (q n).coeff ((N - 1) - m)
        have hrec : ∀ᶠ n in atTop,
            (q n).coeff ((N - 1) - (m + 1)) =
              (Y n).charpoly.coeff ((N - 1) - m) + ξ n * (q n).coeff ((N - 1) - m) := by
          filter_upwards [hfac] with n ⟨hf, _⟩
          have hc := congrArg (fun p : Polynomial ℝ => p.coeff ((N - 1) - m)) hf
          have hpos : (N - 1) - m = ((N - 1) - (m + 1)) + 1 := by omega
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hc
          have hX : (X * q n).coeff ((N - 1) - m) = (q n).coeff ((N - 1) - (m + 1)) := by
            rw [hpos, Polynomial.coeff_X_mul]
          rw [hX] at hc
          linarith
        have hlim : Tendsto (fun n => (Y n).charpoly.coeff ((N - 1) - m) +
            ξ n * (q n).coeff ((N - 1) - m)) atTop
            (nhds (Y₀.charpoly.coeff ((N - 1) - m) +
              α * (X ^ (N - 1) : Polynomial ℝ).coeff ((N - 1) - m))) :=
          (hcoeffR _).add (hξ_tendsto.mul (ih (by omega)))
        have htarget : Y₀.charpoly.coeff ((N - 1) - m) +
            α * (X ^ (N - 1) : Polynomial ℝ).coeff ((N - 1) - m) =
            (X ^ (N - 1) : Polynomial ℝ).coeff ((N - 1) - (m + 1)) := by
          rw [hY₀_charR, mul_comm, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hpos : (N - 1) - m = ((N - 1) - (m + 1)) + 1 := by omega
          have hX : (X * (X ^ (N - 1) : Polynomial ℝ)).coeff ((N - 1) - m) =
              (X ^ (N - 1) : Polynomial ℝ).coeff ((N - 1) - (m + 1)) := by
            rw [hpos, Polynomial.coeff_X_mul]
          rw [hX]
          ring
        rw [htarget] at hlim
        exact hlim.congr' (hrec.mono fun _ h => h.symm)
    intro k
    by_cases hk : k ≤ N - 1
    · have hk_eq : k = (N - 1) - ((N - 1) - k) := by omega
      rw [hk_eq]
      exact hdown ((N - 1) - k) (by omega)
    · push Not at hk
      rw [Polynomial.coeff_X_pow, if_neg (ne_of_gt hk)]
      exact hhigh k hk
  -- From coefficient convergence of q n to X^(N-1):
  -- (1) (q n).eval (ξ n) → α ^ (N - 1)
  -- (2) (aeval (Y n) (q n)) i j → (Y₀ ^ (N - 1)) i j
  have hq_eval : Tendsto (fun n => (q n).eval (ξ n)) atTop (nhds (α ^ (N - 1))) := by
    have hlim : Tendsto (fun n => ∑ k ∈ Finset.range N, (q n).coeff k * (ξ n) ^ k) atTop
        (nhds (∑ k ∈ Finset.range N, (X ^ (N - 1) : Polynomial ℝ).coeff k * α ^ k)) :=
      tendsto_finsetSum _ fun k _ => (hq_coeff k).mul (hξ_tendsto.pow k)
    have htarget : ∑ k ∈ Finset.range N, (X ^ (N - 1) : Polynomial ℝ).coeff k * α ^ k = α ^ (N - 1) := by
      rw [Finset.sum_eq_single (N - 1)]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_X_pow, hk]
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [hfac] with n ⟨hf, _⟩
    have hqn : q n ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hf; exact (Y n).charpoly_monic.ne_zero hf
    have hdeg : (q n).natDegree = N - 1 := by
      have h1 := (Y n).charpoly_natDegree_eq_dim
      rw [hf, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hqn,
        Polynomial.natDegree_X_sub_C] at h1
      omega
    rw [Polynomial.eval_eq_sum_range, hdeg, Nat.sub_add_cancel hNpos]
  have hpow_conv : ∀ k : ℕ, ∀ i j : ι, Tendsto (fun n => (Y n ^ k) i j) atTop (nhds ((Y₀ ^ k) i j)) := by
    intro k
    induction k with
    | zero => intro i j; simp
    | succ k ih =>
      intro i j
      simp_rw [pow_succ, Matrix.mul_apply]
      exact tendsto_finsetSum _ fun m _ => (ih i m).mul (hconv m j)
  have haeval_conv : ∀ i j : ι,
      Tendsto (fun n => (Polynomial.aeval (Y n) (q n)) i j) atTop (nhds ((Y₀ ^ (N - 1)) i j)) := by
    intro i j
    have hlim : Tendsto (fun n => ∑ k ∈ Finset.range N, (q n).coeff k * (Y n ^ k) i j) atTop
        (nhds (∑ k ∈ Finset.range N, (X ^ (N - 1) : Polynomial ℝ).coeff k * (Y₀ ^ k) i j)) :=
      tendsto_finsetSum _ fun k _ => (hq_coeff k).mul (hpow_conv k i j)
    have htarget : ∑ k ∈ Finset.range N, (X ^ (N - 1) : Polynomial ℝ).coeff k * (Y₀ ^ k) i j =
        (Y₀ ^ (N - 1)) i j := by
      rw [Finset.sum_eq_single (N - 1)]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_X_pow, hk]
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [hfac] with n ⟨hf, _⟩
    have hqn : q n ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hf; exact (Y n).charpoly_monic.ne_zero hf
    have hdeg : (q n).natDegree = N - 1 := by
      have h1 := (Y n).charpoly_natDegree_eq_dim
      rw [hf, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hqn,
        Polynomial.natDegree_X_sub_C] at h1
      omega
    have haeval_eq : Polynomial.aeval (Y n) (q n) =
        ∑ k ∈ Finset.range N, (q n).coeff k • (Y n) ^ k := by
      rw [Polynomial.aeval_eq_sum_range, hdeg, Nat.sub_add_cancel hNpos]
    rw [haeval_eq]
    simp [Matrix.sum_apply, Matrix.smul_apply]
  refine ⟨hξ_tendsto, fun i j => ?_⟩
  have hcomb : Tendsto (fun n => ((q n).eval (ξ n))⁻¹ * (Polynomial.aeval (Y n) (q n)) i j) atTop
      (nhds ((α ^ (N - 1))⁻¹ * (Y₀ ^ (N - 1)) i j)) :=
    (hq_eval.inv₀ (pow_ne_zero _ hα)).mul (haeval_conv i j)
  have htarget_eq : (α ^ (N - 1))⁻¹ * (Y₀ ^ (N - 1)) i j = (α⁻¹ • Y₀) i j := by
    have := congrFun (congrFun (vecMulVec_pow_pred v w hα) i) j
    simpa [Y₀, α, N] using this
  rw [htarget_eq] at hcomb
  exact hcomb

/-! ### Module 3: Exponential polynomials, primary decomposition, Vandermonde, and real-analytic vanishing -/

/-- A formal exponential polynomial `∑ γ, P_γ(m) γ^m` represented as a finitely supported function
from bases `γ ∈ ℂ` to polynomials `P_γ ∈ ℂ[X]`. -/
private abbrev ExpPoly := ℂ →₀ Polynomial ℂ

private noncomputable def evalExpPoly (E : ExpPoly) (m : ℕ) : ℂ :=
  E.sum fun γ P => P.eval (m : ℂ) * γ ^ m

private noncomputable def evalExpPolyAt (E : ExpPoly) (m₀ : ℕ) (x : ℝ) : ℂ :=
  E.sum fun γ P => P.eval (m₀ : ℂ) * γ ^ m₀ * (Real.exp (x * Real.log ‖γ‖) : ℂ)

private noncomputable def normExpPolyAt (E : ExpPoly) (m₀ : ℕ) (X₀ : ℝ) : ℝ :=
  E.sum fun γ P => ‖P.eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖)

private noncomputable def mulExpPoly (E₁ E₂ : ExpPoly) : ExpPoly :=
  E₁.sum fun γ₁ P₁ => E₂.sum fun γ₂ P₂ => Finsupp.single (γ₁ * γ₂) (P₁ * P₂)

private noncomputable def powExpPoly (E : ExpPoly) : ℕ → ExpPoly
  | 0 => Finsupp.single 1 1
  | n + 1 => mulExpPoly (powExpPoly E n) E

private lemma evalExpPoly_zero (m : ℕ) : evalExpPoly 0 m = 0 := by
  simp [evalExpPoly]

private lemma evalExpPoly_single (γ : ℂ) (P : Polynomial ℂ) (m : ℕ) :
    evalExpPoly (Finsupp.single γ P) m = P.eval (m : ℂ) * γ ^ m := by
  simp only [evalExpPoly]
  rw [Finsupp.sum_single_index (by simp)]

private lemma evalExpPoly_add (E₁ E₂ : ExpPoly) (m : ℕ) :
    evalExpPoly (E₁ + E₂) m = evalExpPoly E₁ m + evalExpPoly E₂ m := by
  simp only [evalExpPoly]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

private lemma evalExpPoly_smul (c : ℂ) (E : ExpPoly) (m : ℕ) :
    evalExpPoly (c • E) m = c * evalExpPoly E m := by
  simp only [evalExpPoly]
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  apply Finset.sum_congr rfl; intro γ _
  simp [mul_assoc]

private lemma evalExpPoly_finsetSum {α : Type*} (s : Finset α) (f : α → ExpPoly) (m : ℕ) :
    evalExpPoly (∑ a ∈ s, f a) m = ∑ a ∈ s, evalExpPoly (f a) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalExpPoly_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalExpPoly_add, ih]

private lemma evalExpPoly_mul (E₁ E₂ : ExpPoly) (m : ℕ) :
    evalExpPoly (mulExpPoly E₁ E₂) m = evalExpPoly E₁ m * evalExpPoly E₂ m := by
  simp only [mulExpPoly]
  rw [Finsupp.sum, evalExpPoly_finsetSum]
  simp_rw [Finsupp.sum, evalExpPoly_finsetSum, evalExpPoly_single]
  simp only [evalExpPoly, Finsupp.sum]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro γ₁ _
  apply Finset.sum_congr rfl; intro γ₂ _
  rw [Polynomial.eval_mul, mul_pow]
  ring

private lemma evalExpPoly_pow (E : ExpPoly) (n m : ℕ) :
    evalExpPoly (powExpPoly E n) m = (evalExpPoly E m) ^ n := by
  induction n with
  | zero => simp [powExpPoly, evalExpPoly_single]
  | succ n ih => rw [powExpPoly, evalExpPoly_mul, ih, pow_succ]

private lemma evalExpPolyAt_zero (m₀ : ℕ) (x : ℝ) : evalExpPolyAt 0 m₀ x = 0 := by
  simp [evalExpPolyAt]

private lemma evalExpPolyAt_single (γ : ℂ) (P : Polynomial ℂ) (m₀ : ℕ) (x : ℝ) :
    evalExpPolyAt (Finsupp.single γ P) m₀ x =
      P.eval (m₀ : ℂ) * γ ^ m₀ * (Real.exp (x * Real.log ‖γ‖) : ℂ) := by
  simp only [evalExpPolyAt]
  rw [Finsupp.sum_single_index (by simp)]

private lemma evalExpPolyAt_add (E₁ E₂ : ExpPoly) (m₀ : ℕ) (x : ℝ) :
    evalExpPolyAt (E₁ + E₂) m₀ x = evalExpPolyAt E₁ m₀ x + evalExpPolyAt E₂ m₀ x := by
  simp only [evalExpPolyAt]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

private lemma evalExpPolyAt_smul (c : ℂ) (E : ExpPoly) (m₀ : ℕ) (x : ℝ) :
    evalExpPolyAt (c • E) m₀ x = c * evalExpPolyAt E m₀ x := by
  simp only [evalExpPolyAt]
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  apply Finset.sum_congr rfl; intro γ _
  simp [mul_assoc]

private lemma evalExpPolyAt_finsetSum {α : Type*} (s : Finset α) (f : α → ExpPoly)
    (m₀ : ℕ) (x : ℝ) :
    evalExpPolyAt (∑ a ∈ s, f a) m₀ x = ∑ a ∈ s, evalExpPolyAt (f a) m₀ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalExpPolyAt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalExpPolyAt_add, ih]

private lemma evalExpPolyAt_mul {E₁ E₂ : ExpPoly}
    (h1 : ∀ γ ∈ E₁.support, γ ≠ 0) (h2 : ∀ γ ∈ E₂.support, γ ≠ 0) (m₀ : ℕ) (x : ℝ) :
    evalExpPolyAt (mulExpPoly E₁ E₂) m₀ x = evalExpPolyAt E₁ m₀ x * evalExpPolyAt E₂ m₀ x := by
  simp only [mulExpPoly]
  rw [Finsupp.sum, evalExpPolyAt_finsetSum]
  simp_rw [Finsupp.sum, evalExpPolyAt_finsetSum, evalExpPolyAt_single]
  simp only [evalExpPolyAt, Finsupp.sum]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro γ₁ hγ₁
  apply Finset.sum_congr rfl; intro γ₂ hγ₂
  have h1' : ‖γ₁‖ ≠ 0 := norm_ne_zero_iff.mpr (h1 γ₁ hγ₁)
  have h2' : ‖γ₂‖ ≠ 0 := norm_ne_zero_iff.mpr (h2 γ₂ hγ₂)
  rw [Polynomial.eval_mul, mul_pow, norm_mul, Real.log_mul h1' h2', mul_add, Real.exp_add,
    Complex.ofReal_mul]
  ring

private lemma support_finsetSum_expPoly {α : Type*} (s : Finset α) (f : α → ExpPoly)
    {ω : ℂ} (hω : ω ∈ (∑ a ∈ s, f a).support) :
    ∃ a ∈ s, ω ∈ (f a).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hω
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hω
    rcases Finset.mem_union.mp (Finsupp.support_add hω) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨b, hb, hωb⟩ := ih h2
      exact ⟨b, Finset.mem_insert_of_mem hb, hωb⟩

private lemma support_mulExpPoly_subset (E₁ E₂ : ExpPoly) :
    ∀ ω ∈ (mulExpPoly E₁ E₂).support,
      ∃ γ₁ ∈ E₁.support, ∃ γ₂ ∈ E₂.support, ω = γ₁ * γ₂ := by
  intro ω hω
  simp only [mulExpPoly, Finsupp.sum] at hω
  obtain ⟨γ₁, hγ₁, hω1⟩ := support_finsetSum_expPoly E₁.support _ hω
  obtain ⟨γ₂, hγ₂, hω2⟩ := support_finsetSum_expPoly E₂.support _ hω1
  have hEq : ω = γ₁ * γ₂ := Finset.mem_singleton.mp (Finsupp.support_single_subset hω2)
  exact ⟨γ₁, hγ₁, γ₂, hγ₂, hEq⟩

private lemma support_powExpPoly_bound {E : ExpPoly} {r : ℝ}
    (hE : ∀ γ ∈ E.support, 0 < ‖γ‖ ∧ ‖γ‖ ≤ r) :
    ∀ n : ℕ, ∀ ω ∈ (powExpPoly E n).support, 0 < ‖ω‖ ∧ ‖ω‖ ≤ r ^ n := by
  intro n
  induction n with
  | zero =>
    intro ω hω
    have h1 : ω = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hω)
    subst h1; simp
  | succ n ih =>
    intro ω hω
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := support_mulExpPoly_subset _ _ ω hω
    have h1 := ih γ₁ hγ₁
    have h2 := hE γ₂ hγ₂
    rw [norm_mul, pow_succ]
    exact ⟨mul_pos h1.1 h2.1, mul_le_mul h1.2 h2.2 h2.1.le (le_trans h1.1.le h1.2)⟩

private lemma evalExpPolyAt_pow {E : ExpPoly} (hE : ∀ γ ∈ E.support, γ ≠ 0)
    (n m₀ : ℕ) (x : ℝ) :
    evalExpPolyAt (powExpPoly E n) m₀ x = (evalExpPolyAt E m₀ x) ^ n := by
  induction n with
  | zero => simp [powExpPoly, evalExpPolyAt_single]
  | succ n ih =>
    have hne : ∀ ω ∈ (powExpPoly E n).support, ω ≠ 0 := by
      clear ih
      induction n with
      | zero =>
        intro ω hω
        have h1 : ω = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hω)
        subst h1; exact one_ne_zero
      | succ k ihk =>
        intro ω hω
        obtain ⟨a, ha, b, hb, rfl⟩ := support_mulExpPoly_subset _ _ ω hω
        exact mul_ne_zero (ihk a ha) (hE b hb)
    rw [powExpPoly, evalExpPolyAt_mul hne hE, ih, pow_succ]

private lemma normExpPolyAt_add (E₁ E₂ : ExpPoly) (m₀ : ℕ) (X₀ : ℝ) :
    normExpPolyAt (E₁ + E₂) m₀ X₀ ≤ normExpPolyAt E₁ m₀ X₀ + normExpPolyAt E₂ m₀ X₀ := by
  classical
  simp only [normExpPolyAt, Finsupp.sum]
  have hsub : (E₁ + E₂).support ⊆ E₁.support ∪ E₂.support := Finsupp.support_add
  have h1 : ∑ γ ∈ (E₁ + E₂).support, ‖((E₁ + E₂) γ).eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖) ≤
      ∑ γ ∈ E₁.support ∪ E₂.support, ‖((E₁ + E₂) γ).eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  have h2 : ∑ γ ∈ E₁.support ∪ E₂.support, ‖((E₁ + E₂) γ).eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖) ≤
      ∑ γ ∈ E₁.support ∪ E₂.support, (‖(E₁ γ).eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖) +
        ‖(E₂ γ).eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖)) := by
    apply Finset.sum_le_sum; intro γ _
    rw [Finsupp.add_apply, Polynomial.eval_add, add_mul]
    calc ‖(E₁ γ).eval (m₀ : ℂ) * γ ^ m₀ + (E₂ γ).eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖)
        ≤ (‖(E₁ γ).eval (m₀ : ℂ) * γ ^ m₀‖ + ‖(E₂ γ).eval (m₀ : ℂ) * γ ^ m₀‖) * Real.exp (X₀ * Real.log ‖γ‖) :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
      _ = _ := add_mul _ _ _
  have h3 : ∑ γ ∈ E₁.support ∪ E₂.support, ‖(E₁ γ).eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖) =
      ∑ γ ∈ E₁.support, ‖(E₁ γ).eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖) := by
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro γ _ hγ
    simp [Finsupp.notMem_support_iff.mp hγ]
  have h4 : ∑ γ ∈ E₁.support ∪ E₂.support, ‖(E₂ γ).eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖) =
      ∑ γ ∈ E₂.support, ‖(E₂ γ).eval (m₀ : ℂ) * γ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ‖) := by
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro γ _ hγ
    simp [Finsupp.notMem_support_iff.mp hγ]
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := by rw [Finset.sum_add_distrib, h3, h4]

private lemma normExpPolyAt_smul (c : ℂ) (E : ExpPoly) (m₀ : ℕ) (X₀ : ℝ) :
    normExpPolyAt (c • E) m₀ X₀ ≤ ‖c‖ * normExpPolyAt E m₀ X₀ := by
  simp only [normExpPolyAt, Finsupp.sum, Finset.mul_sum]
  have hsub : (c • E).support ⊆ E.support := Finsupp.support_smul
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).trans ?_
  apply Finset.sum_le_sum; intro γ _
  simp only [Finsupp.smul_apply, Polynomial.eval_smul, smul_eq_mul, mul_assoc, norm_mul]
  exact le_rfl

private lemma normExpPolyAt_finsetSum {α : Type*} (s : Finset α) (f : α → ExpPoly)
    (m₀ : ℕ) (X₀ : ℝ) :
    normExpPolyAt (∑ a ∈ s, f a) m₀ X₀ ≤ ∑ a ∈ s, normExpPolyAt (f a) m₀ X₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normExpPolyAt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (normExpPolyAt_add _ _ _ _).trans (add_le_add le_rfl ih)

private lemma normExpPolyAt_mul {E₁ E₂ : ExpPoly}
    (h1 : ∀ γ ∈ E₁.support, γ ≠ 0) (h2 : ∀ γ ∈ E₂.support, γ ≠ 0) (m₀ : ℕ) (X₀ : ℝ) :
    normExpPolyAt (mulExpPoly E₁ E₂) m₀ X₀ ≤
      normExpPolyAt E₁ m₀ X₀ * normExpPolyAt E₂ m₀ X₀ := by
  simp only [mulExpPoly, Finsupp.sum]
  refine (normExpPolyAt_finsetSum _ _ _ _).trans ?_
  calc ∑ γ₁ ∈ E₁.support, normExpPolyAt (∑ γ₂ ∈ E₂.support, Finsupp.single (γ₁ * γ₂) (E₁ γ₁ * E₂ γ₂)) m₀ X₀
      ≤ ∑ γ₁ ∈ E₁.support, ∑ γ₂ ∈ E₂.support,
          normExpPolyAt (Finsupp.single (γ₁ * γ₂) (E₁ γ₁ * E₂ γ₂)) m₀ X₀ :=
        Finset.sum_le_sum fun γ₁ _ => normExpPolyAt_finsetSum _ _ _ _
    _ = ∑ γ₁ ∈ E₁.support, ∑ γ₂ ∈ E₂.support,
          (‖(E₁ γ₁).eval (m₀ : ℂ) * γ₁ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ₁‖)) *
          (‖(E₂ γ₂).eval (m₀ : ℂ) * γ₂ ^ m₀‖ * Real.exp (X₀ * Real.log ‖γ₂‖)) := by
        apply Finset.sum_congr rfl; intro γ₁ hγ₁
        apply Finset.sum_congr rfl; intro γ₂ hγ₂
        simp only [normExpPolyAt]
        rw [Finsupp.sum_single_index (by simp)]
        have h1' : ‖γ₁‖ ≠ 0 := norm_ne_zero_iff.mpr (h1 γ₁ hγ₁)
        have h2' : ‖γ₂‖ ≠ 0 := norm_ne_zero_iff.mpr (h2 γ₂ hγ₂)
        simp only [Polynomial.eval_mul, mul_pow, norm_mul]
        rw [Real.log_mul h1' h2', mul_add, Real.exp_add]
        ring
    _ = normExpPolyAt E₁ m₀ X₀ * normExpPolyAt E₂ m₀ X₀ := by
        simp only [normExpPolyAt, Finsupp.sum]
        rw [Finset.sum_mul_sum]

private lemma normExpPolyAt_pow {E : ExpPoly} (hE : ∀ γ ∈ E.support, γ ≠ 0)
    (n m₀ : ℕ) (X₀ : ℝ) :
    normExpPolyAt (powExpPoly E n) m₀ X₀ ≤ (normExpPolyAt E m₀ X₀) ^ n := by
  induction n with
  | zero => simp [powExpPoly, normExpPolyAt]
  | succ n ih =>
    have hne : ∀ ω ∈ (powExpPoly E n).support, ω ≠ 0 := by
      clear ih
      induction n with
      | zero =>
        intro ω hω
        have h1 : ω = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hω)
        subst h1; exact one_ne_zero
      | succ k ihk =>
        intro ω hω
        obtain ⟨a, ha, b, hb, rfl⟩ := support_mulExpPoly_subset _ _ ω hω
        exact mul_ne_zero (ihk a ha) (hE b hb)
    have hnonneg : 0 ≤ normExpPolyAt E m₀ X₀ :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    rw [powExpPoly, pow_succ]
    exact (normExpPolyAt_mul hne hE m₀ X₀).trans (mul_le_mul_of_nonneg_right ih hnonneg)

/-- Vandermonde uniqueness on the unit circle: if `∑ ζ ∈ T, a ζ * ζ ^ m → 0` for distinct points
`ζ ∈ T` with `‖ζ‖ = 1`, then `a ζ = 0` for all `ζ ∈ T`. -/
private lemma vandermonde_unit_circle_tendsto_zero (T : Finset ℂ) (a : ℂ → ℂ)
    (hunit : ∀ ζ ∈ T, ‖ζ‖ = 1)
    (h0 : Tendsto (fun m : ℕ => ∑ ζ ∈ T, a ζ * ζ ^ m) atTop (nhds 0)) :
    ∀ ζ ∈ T, a ζ = 0 := by
  let L := T.card
  let e : Fin L ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let ζ : Fin L → ℂ := fun i => (e i).1
  have hζ_inj : Function.Injective ζ := fun i j hij => e.injective (Subtype.ext hij)
  let V : Matrix (Fin L) (Fin L) ℂ := Matrix.vandermonde ζ
  have hVdet : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr; intro i _
    apply Finset.prod_ne_zero_iff.mpr; intro j hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (hζ_inj h))
  let Vu : (Matrix (Fin L) (Fin L) ℂ)ˣ := Matrix.nonsingInvUnit V hVdet
  let x : ℕ → Fin L → ℂ := fun m i => a (ζ i) * (ζ i) ^ m
  let b : ℕ → Fin L → ℂ := fun m j => (V.transpose.mulVec (x m)) j
  have hb_eq : ∀ m : ℕ, ∀ j : Fin L, b m j = ∑ z ∈ T, a z * z ^ (m + j.val) := by
    intro m j
    simp only [b, Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply, x]
    have hsum : ∑ i : Fin L, (ζ i) ^ j.val * (a (ζ i) * (ζ i) ^ m) =
        ∑ i : Fin L, a (ζ i) * (ζ i) ^ (m + j.val) := by
      apply Finset.sum_congr rfl; intro i _
      rw [pow_add]; ring
    rw [hsum]
    have heq : ∑ i : Fin L, a (ζ i) * (ζ i) ^ (m + j.val) =
        ∑ t : T, a t.1 * t.1 ^ (m + j.val) := Equiv.sum_comp e (fun t : T => a t.1 * t.1 ^ (m + j.val))
    exact heq.trans (Finset.sum_coe_sort T (fun z => a z * z ^ (m + j.val)))
  have hb_tendsto : ∀ j : Fin L, Tendsto (fun m => b m j) atTop (nhds 0) := by
    intro j
    simp_rw [hb_eq]
    exact h0.comp (tendsto_add_atTop_nat j.val)
  have hx_eq : ∀ m : ℕ, x m = Vu⁻¹.1.transpose.mulVec (b m) := by
    intro m
    dsimp only [b]
    have hmul : V * Vu⁻¹.1 = 1 := Vu.mul_inv
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hmul, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hx_tendsto : ∀ i : Fin L, Tendsto (fun m => x m i) atTop (nhds 0) := by
    intro i
    have hrew : ∀ m, x m i = ∑ j : Fin L, Vu⁻¹.1.transpose i j * b m j := by
      intro m; rw [hx_eq m]; rfl
    simp_rw [hrew]
    have hzero : (0 : ℂ) = ∑ j : Fin L, Vu⁻¹.1.transpose i j * (0 : ℂ) := by simp
    rw [hzero]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hb_tendsto j)
  intro z hz
  let i : Fin L := e.symm ⟨z, hz⟩
  have hζi : ζ i = z := by simp [ζ, i]
  have hnorm_const : ∀ m : ℕ, ‖x m i‖ = ‖a z‖ := by
    intro m
    simp only [x, hζi, norm_mul, norm_pow, hunit z hz, one_pow, mul_one]
  have hnorm_zero : Tendsto (fun m => ‖x m i‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (hx_tendsto i)
  simp_rw [hnorm_const] at hnorm_zero
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hnorm_zero)

/-- Polynomial Chinese Remainder / Bezout decomposition for pairwise coprime polynomials. -/
private lemma poly_crt_bezout (T : Finset ℂ) (f : ℂ → Polynomial ℂ)
    (hcop : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → IsCoprime (f a) (f b)) :
    ∃ e : ℂ → Polynomial ℂ,
      (∃ h : Polynomial ℂ, ∑ a ∈ T, e a = 1 + h * ∏ a ∈ T, f a) ∧
      ∀ a ∈ T, ∃ g : Polynomial ℂ, e a = g * ∏ b ∈ T.erase a, f b := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, ⟨-1, by simp⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a T ha ih =>
    have hcopT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → IsCoprime (f x) (f y) :=
      fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    obtain ⟨eT, ⟨hT, hsumT⟩, hdvdT⟩ := ih hcopT
    have hcop_a : IsCoprime (f a) (∏ b ∈ T, f b) :=
      IsCoprime.prod_right (fun b hb => hcop a (Finset.mem_insert_self a T) b
        (Finset.mem_insert_of_mem hb) (fun h : a = b => ha (h ▸ hb)))
    obtain ⟨u, v, huv⟩ := hcop_a
    refine ⟨fun x => if x = a then v * ∏ b ∈ T, f b else u * f a * eT x, ?_, ?_⟩
    · refine ⟨u * hT, ?_⟩
      rw [Finset.sum_insert ha, if_pos rfl]
      have hsum_rest : ∑ x ∈ T, (if x = a then v * ∏ b ∈ T, f b else u * f a * eT x) =
          u * f a * ∑ x ∈ T, eT x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x hx
        rw [if_neg (fun h : x = a => ha (h ▸ hx))]
      rw [hsum_rest, hsumT, Finset.prod_insert ha]
      calc v * ∏ b ∈ T, f b + u * f a * (1 + hT * ∏ b ∈ T, f b)
          = (u * f a + v * ∏ b ∈ T, f b) + u * hT * (f a * ∏ b ∈ T, f b) := by ring
        _ = 1 + u * hT * (f a * ∏ b ∈ T, f b) := by rw [huv]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · refine ⟨v, ?_⟩
        dsimp only
        rw [if_pos rfl, Finset.erase_insert ha]
      · have hne : x ≠ a := fun h : x = a => ha (h ▸ hxT)
        obtain ⟨g, hg⟩ := hdvdT x hxT
        refine ⟨u * g, ?_⟩
        dsimp only
        rw [if_neg hne, hg]
        have her : (insert a T).erase x = insert a (T.erase x) :=
          Finset.erase_insert_of_ne (Ne.symm hne)
        rw [her, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        ring

/-- Truncated binomial expansion of `A ^ m * E` when `(A - α • 1) ^ d * E = 0` and `α ≠ 0`. -/
private lemma matrix_pow_mul_of_nilpotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A E : Matrix ι ι ℂ) (α : ℂ) (d : ℕ) (hα0 : α ≠ 0)
    (hnilp : (A - α • (1 : Matrix ι ι ℂ)) ^ d * E = 0) (m : ℕ) :
    A ^ m * E =
      ∑ k ∈ Finset.range d,
        ((m.choose k : ℂ) * α ^ m * α⁻¹ ^ k) • ((A - α • (1 : Matrix ι ι ℂ)) ^ k * E) := by
  have hcomm : Commute (A - α • (1 : Matrix ι ι ℂ)) (α • (1 : Matrix ι ι ℂ)) := by
    simp [Commute, SemiconjBy, smul_sub, mul_sub]
  have hA_eq : A = (A - α • (1 : Matrix ι ι ℂ)) + α • (1 : Matrix ι ι ℂ) := by abel
  conv_lhs => rw [hA_eq]
  rw [hcomm.add_pow, Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((A - α • (1 : Matrix ι ι ℂ)) ^ k * (α • (1 : Matrix ι ι ℂ)) ^ (m - k) *
        ((m.choose k : ℕ) : Matrix ι ι ℂ)) * E =
        ((m.choose k : ℂ) * α ^ m * α⁻¹ ^ k) • ((A - α • (1 : Matrix ι ι ℂ)) ^ k * E) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_smul : (α • (1 : Matrix ι ι ℂ)) ^ (m - k) = (α ^ (m - k)) • (1 : Matrix ι ι ℂ) := by
      rw [_root_.smul_pow, one_pow]
    have hcast : ∀ n : ℕ, (n : Matrix ι ι ℂ) = (n : ℂ) • (1 : Matrix ι ι ℂ) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => simp [Nat.cast_succ, add_smul, ih]
    have hpow_sub : α ^ (m - k) = α ^ m * α⁻¹ ^ k := by
      rw [inv_pow, ← div_eq_mul_inv]
      symm; rw [div_eq_iff (pow_ne_zero k hα0), ← pow_add, Nat.sub_add_cancel hkm]
    rw [hpow_smul, hcast (m.choose k), Matrix.mul_smul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      mul_one, Matrix.smul_mul, smul_smul, hpow_sub]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm]
  have hL : ∑ k ∈ Finset.range (m + 1),
      ((m.choose k : ℂ) * α ^ m * α⁻¹ ^ k) • ((A - α • (1 : Matrix ι ι ℂ)) ^ k * E) =
      ∑ k ∈ Finset.range (min (m + 1) d),
        ((m.choose k : ℂ) * α ^ m * α⁻¹ ^ k) • ((A - α • (1 : Matrix ι ι ℂ)) ^ k * E) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1 hk2
    have hge : d ≤ k := by omega
    have hpow_split : (A - α • (1 : Matrix ι ι ℂ)) ^ k =
        (A - α • (1 : Matrix ι ι ℂ)) ^ (k - d) * (A - α • (1 : Matrix ι ι ℂ)) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    rw [hpow_split, Matrix.mul_assoc, hnilp, mul_zero, smul_zero]
  have hR : ∑ k ∈ Finset.range d,
      ((m.choose k : ℂ) * α ^ m * α⁻¹ ^ k) • ((A - α • (1 : Matrix ι ι ℂ)) ^ k * E) =
      ∑ k ∈ Finset.range (min (m + 1) d),
        ((m.choose k : ℂ) * α ^ m * α⁻¹ ^ k) • ((A - α • (1 : Matrix ι ι ℂ)) ^ k * E) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (min_le_right _ _))
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1 hk2
    have hgt : m < k := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp
  rw [hL, hR]

/-- Primary decomposition: for a real matrix `M` with `det M ≠ 0` and a unique simple real
dominant eigenvalue `μ ≠ 0` (`M.charpoly = (X - C μ) * q`, all roots of `q` have norm `< |μ|`),
the remainder sequence `m ↦ c • (uᵀ (μ⁻¹ • R)^m v)` (`m ≥ 1`) equals `evalExpPoly E m` for an
`ExpPoly` `E` whose bases ALL satisfy `0 < ‖γ‖ < 1`. -/
private lemma remainder_pow_eq_expPoly {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (hdet : M.det ≠ 0) (μ : ℝ) (q : Polynomial ℝ) (hμ : μ ≠ 0)
    (hfac : M.charpoly = (X - C μ) * q)
    (hdom : ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |μ|)
    (u v : ι → ℝ) (c : ℝ) :
    let P : Matrix ι ι ℝ := (q.eval μ)⁻¹ • (Polynomial.aeval M q)
    let R : Matrix ι ι ℝ := M * (1 - P)
    ∃ E : ExpPoly,
      (∀ γ ∈ E.support, 0 < ‖γ‖ ∧ ‖γ‖ < 1) ∧
      ∀ m : ℕ, 1 ≤ m → (c * dotProduct u (((μ⁻¹ • R) ^ m).mulVec v) : ℂ) = evalExpPoly E m := by
  set P : Matrix ι ι ℝ := (q.eval μ)⁻¹ • (Polynomial.aeval M q)
  set R : Matrix ι ι ℝ := M * (1 - P)
  have hdecomp := rank_one_spectral_decomp M μ q hμ hfac hdom
  have hqμ : q.eval μ ≠ 0 := hdecomp.1
  have hPP : P * P = P := hdecomp.2.1
  -- Work over ℂ with qC := q.map Complex.ofRealHom
  let MC : Matrix ι ι ℂ := M.map Complex.ofReal
  let PC : Matrix ι ι ℂ := P.map Complex.ofReal
  let RC : Matrix ι ι ℂ := R.map Complex.ofReal
  let qC : Polynomial ℂ := q.map Complex.ofRealHom
  have hMcharC : MC.charpoly = (X - C (μ : ℂ)) * qC := by
    rw [charpoly_map_ofReal, hfac, Polynomial.map_mul]; simp [qC]
  have hqC_monic : qC.Monic := by
    have h1 := MC.charpoly_monic
    rw [hMcharC, Polynomial.Monic.def, Polynomial.leadingCoeff_mul,
      (Polynomial.monic_X_sub_C (μ : ℂ)).leadingCoeff, one_mul] at h1
    exact h1
  have hqC_splits : qC = (qC.roots.map (fun z => X - C z)).prod := by
    have hsp := IsAlgClosed.splits qC
    have h1 := Polynomial.Splits.eq_prod_roots hsp
    rw [hqC_monic.leadingCoeff, map_one, one_mul] at h1
    exact h1
  -- Group roots of qC by distinct values
  let S : Finset ℂ := qC.roots.toFinset
  let mult : ℂ → ℕ := fun α => qC.roots.count α
  have hqC_prod : qC = ∏ α ∈ S, (X - C α) ^ (mult α) := by
    conv_lhs => rw [hqC_splits]
    have h1 : ∀ s : Multiset ℂ, (s.map (fun z => X - C z)).prod =
        ∏ α ∈ s.toFinset, (X - C α) ^ (s.count α) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
        by_cases ha : a ∈ s.toFinset
        · rw [Finset.insert_eq_of_mem ha]
          have hsplit := Finset.mul_prod_erase s.toFinset (fun α => (X - C α) ^ ((a ::ₘ s).count α)) ha
          rw [← hsplit]
          have hsplit2 := Finset.mul_prod_erase s.toFinset (fun α => (X - C α) ^ (s.count α)) ha
          rw [← hsplit2, ← mul_assoc, Multiset.count_cons_self, pow_succ']
          congr 1
          apply Finset.prod_congr rfl; intro α hα
          have hne : α ≠ a := (Finset.mem_erase.mp hα).1
          rw [Multiset.count_cons_of_ne hne]
        · rw [Finset.prod_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (by simpa using ha), zero_add, pow_one]
          congr 1
          apply Finset.prod_congr rfl; intro α hα
          have hne : α ≠ a := fun h => ha (h ▸ hα)
          rw [Multiset.count_cons_of_ne hne]
    exact h1 qC.roots
  -- All α ∈ S are nonzero (since det M ≠ 0) and satisfy ‖α‖ < |μ|
  have hS_prop : ∀ α ∈ S, α ≠ 0 ∧ ‖α‖ < |μ| := by
    intro α hα
    have hmem : α ∈ qC.roots := Multiset.mem_toFinset.mp hα
    refine ⟨?_, hdom α hmem⟩
    intro h0; subst h0
    have hroot : MC.charpoly.eval 0 = 0 := by
      rw [hMcharC, Polynomial.eval_mul, Polynomial.isRoot_of_mem_roots hmem, mul_zero]
    rw [charpoly_eval_zero_eq] at hroot
    rcases mul_eq_zero.mp hroot with h | h
    · exact pow_ne_zero _ (by norm_num) h
    · have hdetC : MC.det = (M.det : ℂ) := (RingHom.map_det Complex.ofRealHom M).symm
      rw [hdetC, Complex.ofReal_eq_zero] at h
      exact hdet h
  -- Construct primary idempotents e_α ∈ ℂ[X] such that ∑_{α ∈ S} e_α ≡ 1 (mod qC)
  obtain ⟨e, ⟨hbez, hsum_e_prod⟩, hdvd_e⟩ :=
    poly_crt_bezout S (fun α => (X - C α) ^ (mult α))
      (fun a _ b _ hab =>
        (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow)
  have hsum_e : ∑ α ∈ S, e α = 1 + hbez * qC := by
    rw [hqC_prod]; exact hsum_e_prod
  -- qC(MC) * (1 - PC) = 0
  have hqC_ann : Polynomial.aeval MC qC * (1 - PC) = 0 := by
    have hP_aeval : PC = ((q.eval μ : ℝ) : ℂ)⁻¹ • Polynomial.aeval MC qC := by
      have h1 : ∀ f : Polynomial ℝ,
          (Polynomial.aeval M f).map Complex.ofReal =
            Polynomial.aeval MC (f.map Complex.ofRealHom) := by
        intro f
        induction f using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => simp [map_add, Matrix.map_add, ih₁, ih₂]
        | monomial k a =>
          simp only [Polynomial.aeval_monomial, Polynomial.map_monomial,
            Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
          ext i j
          have hpow : (M ^ k).map Complex.ofReal = MC ^ k := Matrix.map_pow M Complex.ofRealHom k
          have hij : ((M ^ k) i j : ℂ) = (MC ^ k) i j := by rw [← hpow]; rfl
          simp [hij]
      ext i j; simp only [PC, P, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_inv]
      have hij := congrFun (congrFun (h1 q) i) j
      simpa [qC] using congrArg (((q.eval μ : ℝ) : ℂ)⁻¹ * ·) hij
    have hPC2 : PC * PC = PC := by
      have hmul : (P * P).map Complex.ofReal = PC * PC := by
        ext i j; simp [PC, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [← hmul, hPP]
    have hq_eq : Polynomial.aeval MC qC = ((q.eval μ : ℝ) : ℂ) • PC := by
      rw [hP_aeval, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hqμ), one_smul]
    rw [hq_eq, Matrix.smul_mul, mul_sub, mul_one, hPC2, sub_self, smul_zero]
  -- Define E_α := aeval MC (e α) * (1 - PC)
  let Emat : ℂ → Matrix ι ι ℂ := fun α => Polynomial.aeval MC (e α) * (1 - PC)
  have hsum_Emat : ∑ α ∈ S, Emat α = 1 - PC := by
    simp only [Emat, ← Finset.sum_mul, ← map_sum, hsum_e, map_add, map_one, map_mul]
    rw [add_mul, one_mul, mul_assoc, hqC_ann, mul_zero, add_zero]
  have hnilp : ∀ α ∈ S, (MC - α • (1 : Matrix ι ι ℂ)) ^ (mult α) * Emat α = 0 := by
    intro α hα
    obtain ⟨g, hg⟩ := hdvd_e α hα
    have hpoly : (X - C α) ^ (mult α) * e α = g * qC := by
      rw [hg]
      conv_rhs => rw [hqC_prod]
      rw [← Finset.mul_prod_erase S (fun β => (X - C β) ^ (mult β)) hα]
      ring
    have haev : Polynomial.aeval MC ((X - C α) ^ (mult α) * e α) =
        Polynomial.aeval MC g * Polynomial.aeval MC qC := by
      rw [hpoly, map_mul]
    have hpow_aev : Polynomial.aeval MC ((X - C α) ^ (mult α)) =
        (MC - α • (1 : Matrix ι ι ℂ)) ^ (mult α) := by
      rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [map_mul, hpow_aev] at haev
    calc (MC - α • (1 : Matrix ι ι ℂ)) ^ (mult α) * Emat α
        = ((MC - α • (1 : Matrix ι ι ℂ)) ^ (mult α) * Polynomial.aeval MC (e α)) * (1 - PC) := by
            simp [Emat, mul_assoc]
      _ = Polynomial.aeval MC g * (Polynomial.aeval MC qC * (1 - PC)) := by
            rw [haev, mul_assoc]
      _ = 0 := by rw [hqC_ann, mul_zero]
  -- For m ≥ 1, RC^m = MC^m * (1 - PC) = ∑ α ∈ S, MC^m * Emat α
  have hRC_pow : ∀ m : ℕ, 1 ≤ m → RC ^ m = MC ^ m * (1 - PC) := by
    intro m hm
    have hR_eq : ∀ k : ℕ, 1 ≤ k → R ^ k = M ^ k * (1 - P) := by
      intro k hk
      rw [hdecomp.2.2.2.2.2.2.2.1 k hk, add_mul, Matrix.smul_mul, mul_sub, mul_one, hPP, sub_self,
        smul_zero, zero_add, mul_sub, mul_one]
      have hRP_pow : R ^ k * P = 0 := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
        rw [pow_succ, mul_assoc, hdecomp.2.2.2.2.2.1, mul_zero]
      rw [hRP_pow, sub_zero]
    have hmap_pow : (R ^ m).map Complex.ofReal = RC ^ m := Matrix.map_pow R Complex.ofRealHom m
    have hmap_Mpow : (M ^ m).map Complex.ofReal = MC ^ m := Matrix.map_pow M Complex.ofRealHom m
    rw [← hmap_pow, hR_eq m hm, ← hmap_Mpow]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, PC]
    apply Finset.sum_congr rfl; intro k _
    split_ifs <;> simp
  -- Build the polynomial P_α(X) for each α ∈ S with base γ = α / μ
  let choosePoly : ℕ → Polynomial ℂ := fun k => ((k.factorial : ℂ)⁻¹) • descPochhammer ℂ k
  have hchoose_eval : ∀ k m : ℕ, (choosePoly k).eval (m : ℂ) = (m.choose k : ℂ) := by
    intro k m
    simp only [choosePoly, Polynomial.eval_smul, smul_eq_mul]
    have hpoch : (descPochhammer ℂ k).eval (m : ℂ) = (m.descFactorial k : ℂ) := by
      have h1 := descPochhammer_eval_eq_descFactorial ℂ m k
      simpa using h1
    rw [hpoch, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have hfac0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac0]
  let coeffMat : ℂ → ℕ → ℂ := fun α k =>
    (c : ℂ) * α⁻¹ ^ k *
      dotProduct (fun i => (u i : ℂ)) (((MC - α • (1 : Matrix ι ι ℂ)) ^ k * Emat α).mulVec (fun j => (v j : ℂ)))
  let E : ExpPoly :=
    ∑ α ∈ S, Finsupp.single (α / (μ : ℂ))
      (∑ k ∈ Finset.range (mult α), coeffMat α k • choosePoly k)
  refine ⟨E, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨α, hα, hγ1⟩ := support_finsetSum_expPoly S _ hγ
    have hEq : γ = α / (μ : ℂ) := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ1)
    subst hEq
    have ⟨hα0, hαlt⟩ := hS_prop α hα
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨div_pos (norm_pos_iff.mpr hα0) (abs_pos.mpr hμ), (div_lt_one (abs_pos.mpr hμ)).mpr hαlt⟩
  · intro m hm
    rw [evalExpPoly_finsetSum]
    simp_rw [evalExpPoly_single]
    have hLHS : (c * dotProduct u (((μ⁻¹ • R) ^ m).mulVec v) : ℂ) =
        (c : ℂ) * ((μ : ℂ)⁻¹) ^ m *
          dotProduct (fun i => (u i : ℂ)) ((RC ^ m).mulVec (fun j => (v j : ℂ))) := by
      rw [_root_.smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
      have hmap_pow : (R ^ m).map Complex.ofReal = RC ^ m := Matrix.map_pow R Complex.ofRealHom m
      have hdot : ((dotProduct u ((R ^ m).mulVec v) : ℝ) : ℂ) =
          dotProduct (fun i => (u i : ℂ)) ((RC ^ m).mulVec (fun j => (v j : ℂ))) := by
        simp only [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
        apply Finset.sum_congr rfl; intro i _
        congr 1; apply Finset.sum_congr rfl; intro j _
        have hij : ((R ^ m) i j : ℂ) = (RC ^ m) i j := by rw [← hmap_pow]; rfl
        rw [hij]
      rw [hdot]; ring
    rw [hLHS, hRC_pow m hm, ← hsum_Emat, Finset.mul_sum]
    have hdot_sum : ∀ {β : Type} (T : Finset β) (F : β → Matrix ι ι ℂ),
        dotProduct (fun i => (u i : ℂ)) ((∑ α ∈ T, F α).mulVec (fun j => (v j : ℂ))) =
          ∑ α ∈ T, dotProduct (fun i => (u i : ℂ)) ((F α).mulVec (fun j => (v j : ℂ))) := by
      intro β T F
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih]
    rw [hdot_sum S (fun α => MC ^ m * Emat α), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro α hα
    rw [matrix_pow_mul_of_nilpotent MC (Emat α) α (mult α) (hS_prop α hα).1 (hnilp α hα) m,
      hdot_sum (Finset.range (mult α))
        (fun k => ((m.choose k : ℂ) * α ^ m * α⁻¹ ^ k) • ((MC - α • (1 : Matrix ι ι ℂ)) ^ k * Emat α)),
      Polynomial.eval_finsetSum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [Polynomial.eval_smul, smul_eq_mul, hchoose_eval, Matrix.smul_mulVec, dotProduct_smul,
      coeffMat, div_pow, inv_pow]
    ring

/-! ### Module 3b: Vandermonde support bounds, Taylor remainder, and real-analytic vanishing -/

private lemma tendsto_pow_mul_geom_zero (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ k * q ^ m) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [zero_pow (Nat.one_le_iff_ne_zero.mp hm), mul_zero]
  · set c : ℝ := -Real.log q
    have hc : 0 < c := by
      have : Real.log q < 0 := Real.log_neg hqpos hq1
      linarith
    have hbound : ∀ m : ℕ, 1 ≤ m →
        (m : ℝ) ^ k * q ^ m ≤ ((k + 1).factorial / c ^ (k + 1)) * (m : ℝ)⁻¹ := by
      intro m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hy : 0 ≤ (m : ℝ) * c := by positivity
      have hexp_ge : ((m : ℝ) * c) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp ((m : ℝ) * c) := by
        have hsum := Real.sum_le_exp_of_nonneg hy (k + 2)
        have hmem : k + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (Nat.lt_succ_self _)
        have hle := Finset.single_le_sum (f := fun i => ((m : ℝ) * c) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) hmem
        exact hle.trans hsum
      have hqm : q ^ m = (Real.exp ((m : ℝ) * c))⁻¹ := by
        rw [← Real.exp_neg, show -((m : ℝ) * c) = (m : ℝ) * Real.log q by simp [c],
          Real.exp_nat_mul, Real.exp_log hqpos]
      have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hpow_pos : (0 : ℝ) < ((m : ℝ) * c) ^ (k + 1) := by positivity
      have hqm_le : q ^ m ≤ ((k + 1).factorial : ℝ) / ((m : ℝ) * c) ^ (k + 1) := by
        rw [hqm]
        have h1 := (div_le_iff₀ hfac_pos).mp hexp_ge
        rw [le_div_iff₀ hpow_pos, inv_mul_le_iff₀ (Real.exp_pos _)]
        linarith
      calc (m : ℝ) ^ k * q ^ m
          ≤ (m : ℝ) ^ k * (((k + 1).factorial : ℝ) / ((m : ℝ) * c) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hqm_le (by positivity)
        _ = ((k + 1).factorial / c ^ (k + 1)) * (m : ℝ)⁻¹ := by
            rw [mul_pow, pow_succ]
            have hmc : c ^ (k + 1) ≠ 0 := pow_ne_zero _ hc.ne'
            have hmk : (m : ℝ) ^ k ≠ 0 := pow_ne_zero _ hmpos.ne'
            field_simp [hmpos.ne', hmc, hmk]
    have hlim : Tendsto (fun m : ℕ => ((k + 1).factorial / c ^ (k + 1)) * (m : ℝ)⁻¹) atTop (nhds 0) := by
      have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := ((k + 1).factorial : ℝ) / c ^ (k + 1))).mul hinv
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact hbound m hm

/-- Key Vandermonde support bound: if `E : ExpPoly` has nonzero bases and `‖evalExpPoly E m‖ ≤ C * R^m`
eventually (`R > 0`), then every base `γ ∈ E.support` satisfies `‖γ‖ ≤ R`. -/
private lemma expPoly_support_norm_le_of_bigO (E : ExpPoly) (R : ℝ) (hR : 0 < R)
    (_hne0 : ∀ γ ∈ E.support, γ ≠ 0)
    (hbigO : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ‖evalExpPoly E m‖ ≤ C * R ^ m) :
    ∀ γ ∈ E.support, ‖γ‖ ≤ R := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨γ_big, hγ_big, hR_lt⟩ := hnot
  have hne : E.support.Nonempty := ⟨γ_big, hγ_big⟩
  let r : ℝ := E.support.sup' hne (fun γ => ‖γ‖)
  have hR_lt_r : R < r := lt_of_lt_of_le hR_lt (Finset.le_sup' (fun γ => ‖γ‖) hγ_big)
  have hr_pos : 0 < r := lt_trans hR hR_lt_r
  have hle_r : ∀ γ ∈ E.support, ‖γ‖ ≤ r := fun γ hγ => Finset.le_sup' (fun γ => ‖γ‖) hγ
  let S_top : Finset ℂ := E.support.filter (fun γ => ‖γ‖ = r)
  have hStop_ne : S_top.Nonempty := by
    obtain ⟨γ₁, hγ₁, hγ₁r⟩ := Finset.exists_mem_eq_sup' hne (fun γ => ‖γ‖)
    exact ⟨γ₁, Finset.mem_filter.mpr ⟨hγ₁, hγ₁r.symm⟩⟩
  let D : ℕ := S_top.sup' hStop_ne (fun γ => (E γ).natDegree)
  have hdeg_le : ∀ γ ∈ S_top, (E γ).natDegree ≤ D :=
    fun γ hγ => Finset.le_sup' (fun γ => (E γ).natDegree) hγ
  obtain ⟨C, hC⟩ := hbigO
  -- Step 1: evalExpPoly E m / (r^m * m^D) → 0
  have hdiv_zero : Tendsto (fun m : ℕ => evalExpPoly E m / ((r : ℂ) ^ m * (m : ℂ) ^ D))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hq_tend : Tendsto (fun m : ℕ => |C| * (R / r) ^ m) atTop (nhds 0) := by
      have hlt : R / r < 1 := (div_lt_one hr_pos).mpr hR_lt_r
      have hnn : 0 ≤ R / r := div_nonneg hR.le hr_pos.le
      simpa using (tendsto_const_nhds (x := |C|)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hq_tend
    filter_upwards [hC, Filter.eventually_ge_atTop 1] with m hmC hm1
    have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hnorm_m : ‖(m : ℂ)‖ = (m : ℝ) := by rw [Complex.norm_natCast]
    have hmD_ge : (1 : ℝ) ≤ (m : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hm1)
    rw [norm_div, norm_mul, norm_pow, norm_pow, hnorm_r, hnorm_m]
    calc ‖evalExpPoly E m‖ / (r ^ m * (m : ℝ) ^ D)
        ≤ (C * R ^ m) / (r ^ m * (m : ℝ) ^ D) :=
          div_le_div_of_nonneg_right hmC (by positivity)
      _ ≤ (|C| * R ^ m) / (r ^ m * (m : ℝ) ^ D) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity)
      _ ≤ (|C| * R ^ m) / (r ^ m * 1) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hmD_ge (by positivity)
      _ = |C| * (R / r) ^ m := by rw [mul_one, div_pow, mul_div_assoc]
  -- Step 2: Terms with γ ∈ E.support \ S_top go to 0 after dividing by r^m * m^D
  have hsub_zero : ∀ γ ∈ E.support \ S_top,
      Tendsto (fun m : ℕ => (E γ).eval (m : ℂ) * γ ^ m / ((r : ℂ) ^ m * (m : ℂ) ^ D))
        atTop (nhds 0) := by
    intro γ hγ
    have hγ_supp : γ ∈ E.support := (Finset.mem_sdiff.mp hγ).1
    have hγ_ne_r : ‖γ‖ ≠ r := fun h => (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨hγ_supp, h⟩)
    have hγ_lt : ‖γ‖ < r := lt_of_le_of_ne (hle_r γ hγ_supp) hγ_ne_r
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum_zero : Tendsto (fun m : ℕ =>
        ∑ j ∈ Finset.range ((E γ).natDegree + 1), ‖(E γ).coeff j‖ * ((m : ℝ) ^ j * (‖γ‖ / r) ^ m))
        atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ j ∈ Finset.range ((E γ).natDegree + 1), ‖(E γ).coeff j‖ * (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum _ fun j _ =>
        tendsto_const_nhds.mul (tendsto_pow_mul_geom_zero j (div_nonneg (norm_nonneg _) hr_pos.le)
          ((div_lt_one hr_pos).mpr hγ_lt))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum_zero
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
    have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hnorm_m : ‖(m : ℂ)‖ = (m : ℝ) := by rw [Complex.norm_natCast]
    have hmD_ge : (1 : ℝ) ≤ (m : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hm1)
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hnorm_r, hnorm_m]
    have heval_le : ‖(E γ).eval (m : ℂ)‖ ≤
        ∑ j ∈ Finset.range ((E γ).natDegree + 1), ‖(E γ).coeff j‖ * (m : ℝ) ^ j := by
      rw [Polynomial.eval_eq_sum_range]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_pow, hnorm_m]
    calc ‖(E γ).eval (m : ℂ)‖ * ‖γ‖ ^ m / (r ^ m * (m : ℝ) ^ D)
        ≤ ‖(E γ).eval (m : ℂ)‖ * ‖γ‖ ^ m / (r ^ m * 1) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hmD_ge (by positivity)
      _ = ‖(E γ).eval (m : ℂ)‖ * (‖γ‖ / r) ^ m := by rw [mul_one, div_pow, mul_div_assoc]
      _ ≤ (∑ j ∈ Finset.range ((E γ).natDegree + 1), ‖(E γ).coeff j‖ * (m : ℝ) ^ j) * (‖γ‖ / r) ^ m :=
          mul_le_mul_of_nonneg_right heval_le (by positivity)
      _ = ∑ j ∈ Finset.range ((E γ).natDegree + 1), ‖(E γ).coeff j‖ * ((m : ℝ) ^ j * (‖γ‖ / r) ^ m) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
  -- Step 3: For γ ∈ S_top, difference from leading coeff D term goes to 0
  have htop_diff : ∀ γ ∈ S_top,
      Tendsto (fun m : ℕ =>
        (E γ).eval (m : ℂ) * γ ^ m / ((r : ℂ) ^ m * (m : ℂ) ^ D) -
          (E γ).coeff D * (γ / (r : ℂ)) ^ m) atTop (nhds 0) := by
    intro γ hγ
    have hγr : ‖γ‖ = r := (Finset.mem_filter.mp hγ).2
    have hunit : ‖γ / (r : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hγr, div_self hr_pos.ne']
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum_zero : Tendsto (fun m : ℕ =>
        ∑ j ∈ Finset.range D, ‖(E γ).coeff j‖ * ((m : ℝ) ^ (D - j))⁻¹) atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ j ∈ Finset.range D, ‖(E γ).coeff j‖ * (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun j hj => tendsto_const_nhds.mul ?_
      have hpos : 1 ≤ D - j := by have := Finset.mem_range.mp hj; omega
      have hpow_inf : Tendsto (fun m : ℕ => (m : ℝ) ^ (D - j)) atTop atTop :=
        (tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp hpos)).comp tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp hpow_inf
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum_zero
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm1)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have heval_split : (E γ).eval (m : ℂ) =
        (E γ).coeff D * (m : ℂ) ^ D + ∑ j ∈ Finset.range D, (E γ).coeff j * (m : ℂ) ^ j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg_le γ hγ)), Finset.sum_range_succ,
        add_comm]
    have hdiff_eq : (E γ).eval (m : ℂ) * γ ^ m / ((r : ℂ) ^ m * (m : ℂ) ^ D) -
        (E γ).coeff D * (γ / (r : ℂ)) ^ m =
        (∑ j ∈ Finset.range D, (E γ).coeff j * (m : ℂ) ^ j / (m : ℂ) ^ D) * (γ / (r : ℂ)) ^ m := by
      rw [heval_split, add_mul, add_div, Finset.sum_mul, Finset.sum_div, Finset.sum_mul, div_pow]
      have hfirst : (E γ).coeff D * (m : ℂ) ^ D * γ ^ m / ((r : ℂ) ^ m * (m : ℂ) ^ D) =
          (E γ).coeff D * (γ ^ m / (r : ℂ) ^ m) := by
        field_simp [pow_ne_zero D hmC, pow_ne_zero m hrC]
      rw [hfirst, add_sub_cancel_left]
      apply Finset.sum_congr rfl; intro j _
      field_simp [pow_ne_zero D hmC, pow_ne_zero m hrC]
    rw [hdiff_eq, norm_mul, norm_pow, hunit, one_pow, mul_one]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjD : j ≤ D := le_of_lt (Finset.mem_range.mp hj)
    have hnorm_m : ‖(m : ℂ)‖ = (m : ℝ) := Complex.norm_natCast m
    rw [norm_div, norm_mul, norm_pow, norm_pow, hnorm_m]
    have hrat : (m : ℝ) ^ j / (m : ℝ) ^ D = ((m : ℝ) ^ (D - j))⁻¹ := by
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hsplit : (m : ℝ) ^ D = (m : ℝ) ^ j * (m : ℝ) ^ (D - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjD]
      rw [hsplit, div_mul_eq_div_div, div_self (pow_ne_zero j hmpos.ne'), one_div]
    rw [mul_div_assoc, hrat]
  -- Step 4: Combine to get ∑ γ ∈ S_top, (E γ).coeff D * (γ / r) ^ m → 0
  have hmain_zero : Tendsto (fun m : ℕ => ∑ γ ∈ S_top, (E γ).coeff D * (γ / (r : ℂ)) ^ m)
      atTop (nhds 0) := by
    have hrew : ∀ m : ℕ,
        ∑ γ ∈ S_top, (E γ).coeff D * (γ / (r : ℂ)) ^ m =
          evalExpPoly E m / ((r : ℂ) ^ m * (m : ℂ) ^ D) -
          ∑ γ ∈ E.support \ S_top, (E γ).eval (m : ℂ) * γ ^ m / ((r : ℂ) ^ m * (m : ℂ) ^ D) -
          ∑ γ ∈ S_top, ((E γ).eval (m : ℂ) * γ ^ m / ((r : ℂ) ^ m * (m : ℂ) ^ D) -
            (E γ).coeff D * (γ / (r : ℂ)) ^ m) := by
      intro m
      have hsplit : evalExpPoly E m / ((r : ℂ) ^ m * (m : ℂ) ^ D) =
          (∑ γ ∈ S_top, (E γ).eval (m : ℂ) * γ ^ m / ((r : ℂ) ^ m * (m : ℂ) ^ D)) +
          (∑ γ ∈ E.support \ S_top, (E γ).eval (m : ℂ) * γ ^ m / ((r : ℂ) ^ m * (m : ℂ) ^ D)) := by
        simp only [evalExpPoly, Finsupp.sum, Finset.sum_div]
        rw [← Finset.sum_sdiff (Finset.filter_subset (fun γ => ‖γ‖ = r) E.support), add_comm]
      rw [hsplit, add_sub_cancel_right, Finset.sum_sub_distrib, sub_sub_cancel]
    simp_rw [hrew]
    have h0 : (0 : ℂ) = 0 - ∑ _γ ∈ E.support \ S_top, (0 : ℂ) - ∑ _γ ∈ S_top, (0 : ℂ) := by simp
    rw [h0]
    exact (hdiv_zero.sub (tendsto_finsetSum _ hsub_zero)).sub (tendsto_finsetSum _ htop_diff)
  -- Step 5: Apply Vandermonde on unit circle T := S_top.image (· / r)
  let T : Finset ℂ := S_top.image (fun γ => γ / (r : ℂ))
  have hunitT : ∀ ζ ∈ T, ‖ζ‖ = 1 := by
    intro ζ hζ
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hζ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      (Finset.mem_filter.mp hγ).2, div_self hr_pos.ne']
  have hsumT : ∀ m : ℕ,
      ∑ ζ ∈ T, (E ((r : ℂ) * ζ)).coeff D * ζ ^ m =
        ∑ γ ∈ S_top, (E γ).coeff D * (γ / (r : ℂ)) ^ m := by
    intro m
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    rw [Finset.sum_image (fun a _ b _ hab => by
      have := congrArg ((r : ℂ) * ·) hab
      simpa [mul_div_cancel₀ _ hrC] using this)]
    apply Finset.sum_congr rfl; intro γ _
    rw [mul_div_cancel₀ _ hrC]
  simp_rw [← hsumT] at hmain_zero
  have hvand := vandermonde_unit_circle_tendsto_zero T (fun ζ => (E ((r : ℂ) * ζ)).coeff D) hunitT hmain_zero
  obtain ⟨γ₀, hγ₀, hγ₀D⟩ := Finset.exists_mem_eq_sup' hStop_ne (fun γ => (E γ).natDegree)
  have hζ₀ : γ₀ / (r : ℂ) ∈ T := Finset.mem_image.mpr ⟨γ₀, hγ₀, rfl⟩
  have hcoeff0 : (E γ₀).coeff D = 0 := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    simpa [mul_div_cancel₀ _ hrC] using hvand (γ₀ / (r : ℂ)) hζ₀
  have hlead0 : (E γ₀).leadingCoeff = 0 := by
    rw [Polynomial.leadingCoeff, ← hγ₀D]; exact hcoeff0
  have hE0 : E γ₀ = 0 := Polynomial.leadingCoeff_eq_zero.mp hlead0
  exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hγ₀).1 hE0

private lemma expPoly_eq_zero_of_eventually_zero (E : ExpPoly)
    (hne0 : ∀ γ ∈ E.support, γ ≠ 0)
    (h0 : ∀ᶠ m : ℕ in atTop, evalExpPoly E m = 0) :
    E = 0 := by
  by_contra hE
  have hne : E.support.Nonempty := Finsupp.support_nonempty_iff.mpr hE
  obtain ⟨γ, hγ⟩ := hne
  have hγpos : 0 < ‖γ‖ := norm_pos_iff.mpr (hne0 γ hγ)
  have hle := expPoly_support_norm_le_of_bigO E (‖γ‖ / 2) (by linarith) hne0
    ⟨0, by filter_upwards [h0] with m hm; simp [hm]⟩ γ hγ
  linarith

private noncomputable def conjExpPoly (E : ExpPoly) : ExpPoly :=
  E.sum fun γ P => Finsupp.single (star γ) (P.map (starRingEnd ℂ))

private lemma support_conjExpPoly_subset (E : ExpPoly) :
    ∀ ω ∈ (conjExpPoly E).support, ∃ γ ∈ E.support, ω = star γ := by
  intro ω hω
  simp only [conjExpPoly, Finsupp.sum] at hω
  obtain ⟨γ, hγ, hω1⟩ := support_finsetSum_expPoly E.support _ hω
  exact ⟨γ, hγ, Finset.mem_singleton.mp (Finsupp.support_single_subset hω1)⟩

private lemma evalExpPoly_conjExpPoly (E : ExpPoly) (m : ℕ) :
    evalExpPoly (conjExpPoly E) m = star (evalExpPoly E m) := by
  simp only [conjExpPoly, Finsupp.sum, evalExpPoly_finsetSum, evalExpPoly_single]
  simp only [evalExpPoly, Finsupp.sum, star_sum]
  apply Finset.sum_congr rfl; intro γ _
  rw [star_mul', star_pow]
  have heval : ((E γ).map (starRingEnd ℂ)).eval (m : ℂ) = star ((E γ).eval (m : ℂ)) := by
    have h1 : ((E γ).map (starRingEnd ℂ)).eval ((starRingEnd ℂ) (m : ℂ)) =
        (starRingEnd ℂ) ((E γ).eval (m : ℂ)) := Polynomial.eval_map_apply (starRingEnd ℂ) (m : ℂ)
    have hm : (starRingEnd ℂ) (m : ℂ) = (m : ℂ) := map_natCast _ m
    rw [hm] at h1
    exact h1
  rw [heval]

private lemma evalExpPolyAt_conjExpPoly (E : ExpPoly) (m₀ : ℕ) (x : ℝ) :
    evalExpPolyAt (conjExpPoly E) m₀ x = star (evalExpPolyAt E m₀ x) := by
  simp only [conjExpPoly, Finsupp.sum, evalExpPolyAt_finsetSum, evalExpPolyAt_single]
  simp only [evalExpPolyAt, Finsupp.sum, star_sum]
  apply Finset.sum_congr rfl; intro γ _
  have hnorm : ‖star γ‖ = ‖γ‖ := norm_star γ
  have hexp : star ((Real.exp (x * Real.log ‖γ‖) : ℝ) : ℂ) = (Real.exp (x * Real.log ‖γ‖) : ℂ) :=
    Complex.conj_ofReal _
  have heval : ((E γ).map (starRingEnd ℂ)).eval (m₀ : ℂ) = star ((E γ).eval (m₀ : ℂ)) := by
    have h1 : ((E γ).map (starRingEnd ℂ)).eval ((starRingEnd ℂ) (m₀ : ℂ)) =
        (starRingEnd ℂ) ((E γ).eval (m₀ : ℂ)) := Polynomial.eval_map_apply (starRingEnd ℂ) (m₀ : ℂ)
    have hm : (starRingEnd ℂ) (m₀ : ℂ) = (m₀ : ℂ) := map_natCast _ m₀
    rw [hm] at h1
    exact h1
  rw [hnorm, heval, star_mul', star_mul', star_pow, hexp]

private lemma expPoly_eq_conjExpPoly_of_im_zero (E : ExpPoly)
    (hne0 : ∀ γ ∈ E.support, γ ≠ 0)
    (hreal : ∀ m : ℕ, 1 ≤ m → (evalExpPoly E m).im = 0) :
    E = conjExpPoly E := by
  have hne_sub : ∀ ω ∈ (E - conjExpPoly E).support, ω ≠ 0 := by
    intro ω hω
    rcases Finset.mem_union.mp (Finsupp.support_sub hω) with h1 | h2
    · exact hne0 ω h1
    · obtain ⟨γ, hγ, rfl⟩ := support_conjExpPoly_subset E ω h2
      exact star_ne_zero.mpr (hne0 γ hγ)
  have h0 : ∀ᶠ m : ℕ in atTop, evalExpPoly (E - conjExpPoly E) m = 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [sub_eq_add_neg, evalExpPoly_add, show -conjExpPoly E = (-1 : ℂ) • conjExpPoly E by simp,
      evalExpPoly_smul, evalExpPoly_conjExpPoly]
    have hstar : star (evalExpPoly E m) = evalExpPoly E m :=
      Complex.conj_eq_iff_im.mpr (hreal m hm)
    rw [hstar]; ring
  exact sub_eq_zero.mp (expPoly_eq_zero_of_eventually_zero (E - conjExpPoly E) hne_sub h0)

private lemma evalExpPolyAt_im_zero_of_im_zero (E : ExpPoly)
    (hne0 : ∀ γ ∈ E.support, γ ≠ 0)
    (hreal : ∀ m : ℕ, 1 ≤ m → (evalExpPoly E m).im = 0)
    (m₀ : ℕ) (x : ℝ) :
    (evalExpPolyAt E m₀ x).im = 0 := by
  have hconj := expPoly_eq_conjExpPoly_of_im_zero E hne0 hreal
  have hstar : star (evalExpPolyAt E m₀ x) = evalExpPolyAt E m₀ x := by
    rw [← evalExpPolyAt_conjExpPoly, ← hconj]
  exact Complex.conj_eq_iff_im.mp hstar

/-- Elementary Taylor remainder for `log(1 + y)` via MVT: for `|y| ≤ 1/2` and `N ≥ 1`,
`|log(1 + y) - ∑_{k=0}^{N-2} (-1)^k y^{k+1} / (k+1)| ≤ 2 * |y|^N`. -/
private lemma abs_log_one_add_sub_sum_le {y : ℝ} (hy : |y| ≤ 1 / 2) {N : ℕ} (hN : 1 ≤ N) :
    |Real.log (1 + y) - ∑ k ∈ Finset.range (N - 1), (-1 : ℝ) ^ k * y ^ (k + 1) / ((k + 1 : ℕ) : ℝ)| ≤
      2 * |y| ^ N := by
  let f : ℝ → ℝ := fun t =>
    Real.log (1 + t) - ∑ k ∈ Finset.range (N - 1), (-1 : ℝ) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t : ℝ, |t| ≤ 1 / 2 →
      HasDerivAt f ((-t) ^ (N - 1) / (1 + t)) t := by
    intro t ht
    have h1t : (1 : ℝ) / 2 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
    have h1t_ne : 1 + t ≠ 0 := by linarith
    have hlog : HasDerivAt (fun u => Real.log (1 + u)) (1 + t)⁻¹ t := by
      have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.log h1t_ne
    have hpoly : HasDerivAt
        (fun u => ∑ k ∈ Finset.range (N - 1), (-1 : ℝ) ^ k * u ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        (∑ k ∈ Finset.range (N - 1), (-t) ^ k) t := by
      have hterm : ∀ k ∈ Finset.range (N - 1),
          HasDerivAt (fun u : ℝ => (-1 : ℝ) ^ k * u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ((-t) ^ k) t := by
        intro k _
        have h1 : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
          simpa using hasDerivAt_pow (k + 1) t
        have h2 := (h1.const_mul ((-1 : ℝ) ^ k)).div_const ((k + 1 : ℕ) : ℝ)
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hsimp : (-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * t ^ k) / ((k + 1 : ℕ) : ℝ) = (-t) ^ k := by
          rw [show (-t) ^ k = (-1 : ℝ) ^ k * t ^ k by rw [← mul_pow]; ring]
          field_simp [hne]
        rwa [hsimp] at h2
      exact HasDerivAt.fun_sum hterm
    have hsub := hlog.sub hpoly
    have hval : (1 + t)⁻¹ - ∑ k ∈ Finset.range (N - 1), (-t) ^ k = (-t) ^ (N - 1) / (1 + t) := by
      have htele : (1 + t) * ∑ k ∈ Finset.range (N - 1), (-t) ^ k = 1 - (-t) ^ (N - 1) := by
        have h1 : (1 + t) * ∑ k ∈ Finset.range (N - 1), (-t) ^ k =
            ∑ k ∈ Finset.range (N - 1), ((-t) ^ k - (-t) ^ (k + 1)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
        rw [h1, Finset.sum_range_sub' (fun k => (-t) ^ k) (N - 1), pow_zero]
      apply mul_left_cancel₀ h1t_ne
      rw [mul_sub, mul_inv_cancel₀ h1t_ne, htele, mul_div_cancel₀ _ h1t_ne]
      ring
    rwa [hval] at hsub
  have hderiv_bound : ∀ c : ℝ, |c| ≤ |y| → |deriv f c| ≤ 2 * |y| ^ (N - 1) := by
    intro c hc
    have hc_half : |c| ≤ 1 / 2 := hc.trans hy
    have h1c : (1 : ℝ) / 2 ≤ 1 + c := by linarith [(abs_le.mp hc_half).1]
    rw [(hderiv c hc_half).deriv, abs_div, abs_pow, abs_neg, abs_of_pos (by linarith : 0 < 1 + c)]
    calc |c| ^ (N - 1) / (1 + c)
        ≤ |y| ^ (N - 1) / (1 / 2) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hc _) (by norm_num) h1c
      _ = 2 * |y| ^ (N - 1) := by ring
  rcases lt_trichotomy y 0 with hylt | rfl | hygt
  · have hcont : ContinuousOn f (Set.Icc y 0) := fun t ht =>
      (hderiv t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, (abs_le.mp hy).1])).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo y 0) := fun t ht =>
      (hderiv t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, (abs_le.mp hy).1])).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hylt hcont hdiff
    have hc_le : |c| ≤ |y| := by
      rw [abs_of_neg hylt, abs_of_neg hc.2]; linarith [hc.1]
    have hfy : f y = deriv f c * y := by
      rw [hslope, hf0]; field_simp [hylt.ne]; ring
    show |f y| ≤ 2 * |y| ^ N
    rw [hfy, abs_mul]
    calc |deriv f c| * |y|
        ≤ (2 * |y| ^ (N - 1)) * |y| := mul_le_mul_of_nonneg_right (hderiv_bound c hc_le) (abs_nonneg _)
      _ = 2 * |y| ^ N := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
  · show |f 0| ≤ 2 * |0| ^ N; simp [hf0, pow_nonneg]
  · have hcont : ContinuousOn f (Set.Icc 0 y) := fun t ht =>
      (hderiv t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, (abs_le.mp hy).2])).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 y) := fun t ht =>
      (hderiv t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, (abs_le.mp hy).2])).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hygt hcont hdiff
    have hc_le : |c| ≤ |y| := by
      rw [abs_of_pos hygt, abs_of_pos hc.1]; linarith [hc.2]
    have hfy : f y = deriv f c * y := by
      rw [hslope, hf0]; field_simp [hygt.ne']; ring
    show |f y| ≤ 2 * |y| ^ N
    rw [hfy, abs_mul]
    calc |deriv f c| * |y|
        ≤ (2 * |y| ^ (N - 1)) * |y| := mul_le_mul_of_nonneg_right (hderiv_bound c hc_le) (abs_nonneg _)
      _ = 2 * |y| ^ N := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]

/-- Real-analytic non-vanishing: if `F, G : ℝ → ℝ` are entire real-analytic with `F, G → 1` at `+∞`
and `(1 - s) F' G + s F G' = 0` everywhere (`s ∈ (0, 1)`), then `F > 0` and `G > 0` everywhere. -/
private lemma analytic_no_zeros_of_log_deriv_combo (F G : ℝ → ℝ) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1)
    (hF_an : AnalyticOnNhd ℝ F Set.univ) (hG_an : AnalyticOnNhd ℝ G Set.univ)
    (hF_inf : Tendsto F atTop (nhds 1)) (hG_inf : Tendsto G atTop (nhds 1))
    (hode : ∀ x : ℝ, (1 - s) * deriv F x * G x + s * F x * deriv G x = 0) :
    ∀ x : ℝ, 0 < F x ∧ 0 < G x := by
  have hex_deriv : ∀ (f : ℝ → ℝ), AnalyticOnNhd ℝ f Set.univ → Tendsto f atTop (nhds 1) →
      ∀ x₀ : ℝ, ∃ m : ℕ, iteratedDeriv m f x₀ ≠ 0 := by
    intro f hf_an hf_inf x₀
    by_contra hnot
    push Not at hnot
    have hfps : HasFPowerSeriesAt (𝕜 := ℝ) f 0 x₀ := by
      have h1 := (hf_an x₀ trivial).hasFPowerSeriesAt
      have h0 : (FormalMultilinearSeries.ofScalars ℝ
            (fun n => iteratedDeriv n f x₀ / (n.factorial : ℝ)) :
            FormalMultilinearSeries ℝ ℝ ℝ) = 0 := by
        ext n
        simp [FormalMultilinearSeries.ofScalars, hnot n]
      rwa [h0] at h1
    have hev : f =ᶠ[nhds x₀] 0 := hfps.eventually_eq_zero
    have hall := hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hev
    have hf0 : Tendsto f atTop (nhds 0) :=
      tendsto_const_nhds.congr (fun x => (hall (Set.mem_univ x)).symm)
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hf_inf hf0
    norm_num at h10
  have hne : ∀ x₀ : ℝ, F x₀ ≠ 0 ∧ G x₀ ≠ 0 := by
    intro x₀
    by_contra hzero
    push Not at hzero
    have hF0_or_G0 : F x₀ = 0 ∨ G x₀ = 0 := by
      by_cases hF : F x₀ = 0
      · exact Or.inl hF
      · exact Or.inr (hzero hF)
    classical
    let mF := Nat.find (hex_deriv F hF_an hF_inf x₀)
    let mG := Nat.find (hex_deriv G hG_an hG_inf x₀)
    have hmF_ne : iteratedDeriv mF F x₀ ≠ 0 := Nat.find_spec (hex_deriv F hF_an hF_inf x₀)
    have hmG_ne : iteratedDeriv mG G x₀ ≠ 0 := Nat.find_spec (hex_deriv G hG_an hG_inf x₀)
    have hmF_min : ∀ k < mF, iteratedDeriv k F x₀ = 0 := fun k hk =>
      not_not.mp (Nat.find_min (hex_deriv F hF_an hF_inf x₀) hk)
    have hmG_min : ∀ k < mG, iteratedDeriv k G x₀ = 0 := fun k hk =>
      not_not.mp (Nat.find_min (hex_deriv G hG_an hG_inf x₀) hk)
    have hsum_pos : 1 ≤ mF + mG := by
      rcases hF0_or_G0 with hF0 | hG0
      · have : mF ≠ 0 := fun h => hmF_ne (by simp [h, hF0])
        omega
      · have : mG ≠ 0 := fun h => hmG_ne (by simp [h, hG0])
        omega
    let n := mF + mG - 1
    have hn_eq : n + 1 = mF + mG := Nat.sub_add_cancel hsum_pos
    have hF_cd : ∀ k : ℕ, ContDiffAt ℝ k F x₀ := fun k => (hF_an x₀ trivial).contDiffAt
    have hG_cd : ∀ k : ℕ, ContDiffAt ℝ k G x₀ := fun k => (hG_an x₀ trivial).contDiffAt
    have hdF_cd : ∀ k : ℕ, ContDiffAt ℝ k (deriv F) x₀ := fun k => (hF_an x₀ trivial).deriv.contDiffAt
    have hdG_cd : ∀ k : ℕ, ContDiffAt ℝ k (deriv G) x₀ := fun k => (hG_an x₀ trivial).deriv.contDiffAt
    -- Compute iteratedDeriv n of the zero ODE function at x₀
    have hzero_n : iteratedDeriv n (fun x => (1 - s) * (deriv F x * G x) + s * (F x * deriv G x)) x₀ = 0 := by
      have hfun : (fun x => (1 - s) * (deriv F x * G x) + s * (F x * deriv G x)) = fun _ => (0 : ℝ) := by
        ext x; linarith [hode x]
      rw [hfun]
      simp
    have hadd_n : iteratedDeriv n (fun x => (1 - s) * (deriv F x * G x) + s * (F x * deriv G x)) x₀ =
        (1 - s) * iteratedDeriv n (deriv F * G) x₀ + s * iteratedDeriv n (F * deriv G) x₀ := by
      have hcd1 : ContDiffAt ℝ n (fun x => (1 - s) * (deriv F x * G x)) x₀ :=
        contDiffAt_const.mul ((hdF_cd n).mul (hG_cd n))
      have hcd2 : ContDiffAt ℝ n (fun x => s * (F x * deriv G x)) x₀ :=
        contDiffAt_const.mul ((hF_cd n).mul (hdG_cd n))
      rw [iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      rfl
    have hterm1 : iteratedDeriv n (deriv F * G) x₀ =
        (if mF = 0 then (0 : ℝ) else (n.choose (mF - 1) : ℝ)) *
          (iteratedDeriv mF F x₀ * iteratedDeriv mG G x₀) := by
      rw [iteratedDeriv_mul (hdF_cd n) (hG_cd n)]
      have hsucc : ∀ i : ℕ, iteratedDeriv i (deriv F) x₀ = iteratedDeriv (i + 1) F x₀ := fun i => by
        rw [← iteratedDeriv_succ']
      simp_rw [hsucc]
      by_cases hmF0 : mF = 0
      · rw [if_pos hmF0, zero_mul]
        apply Finset.sum_eq_zero; intro i hi
        have hlt : n - i < mG := by have := Finset.mem_range.mp hi; omega
        rw [hmG_min (n - i) hlt, mul_zero]
      · rw [if_neg hmF0]
        have hmem : mF - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (mF - 1)]
        · have h1 : mF - 1 + 1 = mF := by omega
          have h2 : n - (mF - 1) = mG := by omega
          rw [h1, h2]; ring
        · intro i hi hne_i
          by_cases hlt : i + 1 < mF
          · rw [hmF_min (i + 1) hlt, mul_zero, zero_mul]
          · have hltG : n - i < mG := by have := Finset.mem_range.mp hi; omega
            rw [hmG_min (n - i) hltG, mul_zero]
        · intro hnot; exact (hnot hmem).elim
    have hterm2 : iteratedDeriv n (F * deriv G) x₀ =
        (if mG = 0 then (0 : ℝ) else (n.choose mF : ℝ)) *
          (iteratedDeriv mF F x₀ * iteratedDeriv mG G x₀) := by
      rw [iteratedDeriv_mul (hF_cd n) (hdG_cd n)]
      have hsucc : ∀ i : ℕ, iteratedDeriv i (deriv G) x₀ = iteratedDeriv (i + 1) G x₀ := fun i => by
        rw [← iteratedDeriv_succ']
      simp_rw [hsucc]
      by_cases hmG0 : mG = 0
      · rw [if_pos hmG0, zero_mul]
        apply Finset.sum_eq_zero; intro i hi
        have hlt : i < mF := by have := Finset.mem_range.mp hi; omega
        rw [hmF_min i hlt, mul_zero, zero_mul]
      · rw [if_neg hmG0]
        have hmem : mF ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single mF]
        · have h2 : n - mF + 1 = mG := by omega
          rw [h2]; ring
        · intro i hi hne_i
          by_cases hlt : i < mF
          · rw [hmF_min i hlt, mul_zero, zero_mul]
          · have hltG : n - i + 1 < mG := by have := Finset.mem_range.mp hi; omega
            rw [hmG_min (n - i + 1) hltG, mul_zero]
        · intro hnot; exact (hnot hmem).elim
    rw [hadd_n, hterm1, hterm2] at hzero_n
    have hcomb : ((1 - s) * (if mF = 0 then (0 : ℝ) else (n.choose (mF - 1) : ℝ)) +
        s * (if mG = 0 then (0 : ℝ) else (n.choose mF : ℝ))) *
        (iteratedDeriv mF F x₀ * iteratedDeriv mG G x₀) = 0 := by linarith
    have hcoeff_pos : 0 < (1 - s) * (if mF = 0 then (0 : ℝ) else (n.choose (mF - 1) : ℝ)) +
        s * (if mG = 0 then (0 : ℝ) else (n.choose mF : ℝ)) := by
      by_cases hmF0 : mF = 0
      · have hmG_pos : 0 < mG := by omega
        rw [if_pos hmF0, if_neg hmG_pos.ne', hmF0, Nat.choose_zero_right]
        simp [hs0]
      · by_cases hmG0 : mG = 0
        · rw [if_neg hmF0, if_pos hmG0]
          have hchoose : 0 < n.choose (mF - 1) := Nat.choose_pos (by omega)
          have h1 : (0 : ℝ) < (n.choose (mF - 1) : ℝ) := Nat.cast_pos.mpr hchoose
          nlinarith
        · rw [if_neg hmF0, if_neg hmG0]
          have h1 : (0 : ℝ) < (n.choose (mF - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          have h2 : (0 : ℝ) < (n.choose mF : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          nlinarith
    exact mul_ne_zero hcoeff_pos.ne' (mul_ne_zero hmF_ne hmG_ne) hcomb
  -- Upgrade ≠ 0 to > 0 using IVT and limit 1 at +∞
  have hpos : ∀ (f : ℝ → ℝ), AnalyticOnNhd ℝ f Set.univ → Tendsto f atTop (nhds 1) →
      (∀ x, f x ≠ 0) → ∀ x, 0 < f x := by
    intro f hf_an hf_inf hf_ne x
    by_contra hle
    push Not at hle
    have hlt : f x < 0 := lt_of_le_of_ne hle (hf_ne x)
    have hev : ∀ᶠ y : ℝ in atTop, 0 < f y := (tendsto_order.mp hf_inf).1 0 zero_lt_one
    obtain ⟨y, hypos, hyx⟩ := (hev.and (Filter.eventually_ge_atTop x)).exists
    have hcont : ContinuousOn f (Set.Icc x y) := fun t _ => (hf_an t trivial).continuousAt.continuousWithinAt
    have h0mem : (0 : ℝ) ∈ Set.Icc (f x) (f y) := ⟨hlt.le, hypos.le⟩
    obtain ⟨c, _, hfc⟩ := intermediate_value_Icc hyx hcont h0mem
    exact hf_ne c hfc
  intro x
  exact ⟨hpos F hF_an hF_inf (fun t => (hne t).1) x, hpos G hG_an hG_inf (fun t => (hne t).2) x⟩

/-- A real exponential sum `1 + ∑ r ∈ R_set, a r * exp(x * log r)` with `R_set ⊆ (0, 1)` cannot
tend to `0` as `x → -∞`. -/
private lemma exp_sum_not_tendsto_zero_atBot (R_set : Finset ℝ) (a : ℝ → ℝ)
    (hR : ∀ r ∈ R_set, 0 < r ∧ r < 1) :
    ¬ Tendsto (fun x : ℝ => 1 + ∑ r ∈ R_set, a r * Real.exp (x * Real.log r)) atBot (nhds 0) := by
  classical
  intro h0
  let R_nz := R_set.filter (fun r => a r ≠ 0)
  by_cases hne : R_nz.Nonempty
  · let r₀ := R_nz.inf' hne id
    have hr₀_mem : r₀ ∈ R_nz := by
      obtain ⟨r', hr', hr'eq⟩ := Finset.exists_mem_eq_inf' hne id
      have : r₀ = r' := hr'eq
      rwa [this]
    have hr₀_pos : 0 < r₀ := (hR r₀ (Finset.mem_filter.mp hr₀_mem).1).1
    have hr₀_lt1 : r₀ < 1 := (hR r₀ (Finset.mem_filter.mp hr₀_mem).1).2
    have ha₀ : a r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
    have hlog_neg : Real.log r₀ < 0 := Real.log_neg hr₀_pos hr₀_lt1
    have hexp_inv_zero : Tendsto (fun x : ℝ => Real.exp (-(x * Real.log r₀))) atBot (nhds 0) := by
      have hneg_inf : Tendsto (fun x : ℝ => -(x * Real.log r₀)) atBot atBot := by
        have h1 : Tendsto (fun x : ℝ => x * (-Real.log r₀)) atBot atBot :=
          Tendsto.atBot_mul_const (by linarith : 0 < -Real.log r₀) tendsto_id
        simpa [mul_neg, neg_mul] using h1
      exact Real.tendsto_exp_atBot.comp hneg_inf
    have hprod_zero : Tendsto (fun x : ℝ =>
        (1 + ∑ r ∈ R_set, a r * Real.exp (x * Real.log r)) * Real.exp (-(x * Real.log r₀)))
        atBot (nhds 0) := by
      simpa using h0.mul hexp_inv_zero
    have hprod_a₀ : Tendsto (fun x : ℝ =>
        (1 + ∑ r ∈ R_set, a r * Real.exp (x * Real.log r)) * Real.exp (-(x * Real.log r₀)))
        atBot (nhds (a r₀)) := by
      have hrew : ∀ x : ℝ,
          (1 + ∑ r ∈ R_set, a r * Real.exp (x * Real.log r)) * Real.exp (-(x * Real.log r₀)) =
            Real.exp (-(x * Real.log r₀)) + a r₀ +
              ∑ r ∈ R_nz.erase r₀, a r * Real.exp (x * (Real.log r - Real.log r₀)) := by
        intro x
        have hfilt : ∑ r ∈ R_set, a r * Real.exp (x * Real.log r) =
            ∑ r ∈ R_nz, a r * Real.exp (x * Real.log r) := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro r hr hnot
          have ha0 : a r = 0 := by
            by_contra h; exact hnot (Finset.mem_filter.mpr ⟨hr, h⟩)
          simp [ha0]
        rw [hfilt, ← Finset.add_sum_erase _ _ hr₀_mem, add_mul, one_mul, add_mul, Finset.sum_mul]
        have hdiag : a r₀ * Real.exp (x * Real.log r₀) * Real.exp (-(x * Real.log r₀)) = a r₀ := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        rw [hdiag, ← add_assoc]
        congr 1
        apply Finset.sum_congr rfl; intro r _
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      simp_rw [hrew]
      have hrest : Tendsto (fun x : ℝ =>
          ∑ r ∈ R_nz.erase r₀, a r * Real.exp (x * (Real.log r - Real.log r₀))) atBot (nhds 0) := by
        have hzero : (0 : ℝ) = ∑ r ∈ R_nz.erase r₀, a r * (0 : ℝ) := by simp
        rw [hzero]
        refine tendsto_finsetSum _ fun r hr => tendsto_const_nhds.mul ?_
        have hr_mem : r ∈ R_nz := Finset.mem_of_mem_erase hr
        have hr_ne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have hr_le : r₀ ≤ r := Finset.inf'_le id hr_mem
        have hr_gt : r₀ < r := lt_of_le_of_ne hr_le hr_ne.symm
        have hdiff_pos : 0 < Real.log r - Real.log r₀ :=
          sub_pos.mpr (Real.log_lt_log hr₀_pos hr_gt)
        exact Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hdiff_pos tendsto_id)
      simpa using (hexp_inv_zero.add tendsto_const_nhds).add hrest
    exact ha₀ (tendsto_nhds_unique hprod_a₀ hprod_zero)
  · have hconst : ∀ x : ℝ, 1 + ∑ r ∈ R_set, a r * Real.exp (x * Real.log r) = 1 := by
      intro x
      have hsum0 : ∑ r ∈ R_set, a r * Real.exp (x * Real.log r) = 0 := by
        apply Finset.sum_eq_zero; intro r hr
        have ha0 : a r = 0 := by
          by_contra h; exact hne ⟨r, Finset.mem_filter.mpr ⟨hr, h⟩⟩
        simp [ha0]
      rw [hsum0, add_zero]
    simp_rw [hconst] at h0
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    norm_num at h10

/-- One-sided helper for `expPoly_log_combo_zero`: proves `u = 0`. -/
private lemma expPoly_log_combo_left_zero (u v : ExpPoly) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1)
    (hu_supp : ∀ γ ∈ u.support, 0 < ‖γ‖ ∧ ‖γ‖ < 1)
    (hv_supp : ∀ γ ∈ v.support, 0 < ‖γ‖ ∧ ‖γ‖ < 1)
    (hu_real : ∀ m : ℕ, 1 ≤ m → (evalExpPoly u m).im = 0)
    (hv_real : ∀ m : ℕ, 1 ≤ m → (evalExpPoly v m).im = 0)
    (hlog : ∀ᶠ m : ℕ in atTop,
      -1 < (evalExpPoly u m).re ∧ -1 < (evalExpPoly v m).re ∧
      (1 - s) * Real.log (1 + (evalExpPoly u m).re) + s * Real.log (1 + (evalExpPoly v m).re) = 0) :
    u = 0 := by
  classical
  by_contra hu_ne0
  have hu_ne : u.support.Nonempty := Finsupp.support_nonempty_iff.mpr hu_ne0
  have hu_nz : ∀ γ ∈ u.support, γ ≠ 0 := fun γ hγ => norm_pos_iff.mp (hu_supp γ hγ).1
  have hv_nz : ∀ γ ∈ v.support, γ ≠ 0 := fun γ hγ => norm_pos_iff.mp (hv_supp γ hγ).1
  -- Step 1: r_max < ρ < 1
  have huv_ne : (u.support ∪ v.support).Nonempty := hu_ne.mono Finset.subset_union_left
  let r_max : ℝ := (u.support ∪ v.support).sup' huv_ne (fun γ => ‖γ‖)
  have hr_max_pos : 0 < r_max := by
    obtain ⟨γ, hγ⟩ := hu_ne
    exact lt_of_lt_of_le (hu_supp γ hγ).1 (Finset.le_sup' (fun γ => ‖γ‖) (Finset.mem_union_left _ hγ))
  have hr_max_lt1 : r_max < 1 := by
    obtain ⟨γ, hγ, hγeq⟩ := Finset.exists_mem_eq_sup' huv_ne (fun γ => ‖γ‖)
    dsimp only [r_max]; rw [hγeq]
    rcases Finset.mem_union.mp hγ with h | h
    · exact (hu_supp γ h).2
    · exact (hv_supp γ h).2
  let ρ : ℝ := (r_max + 1) / 2
  have hρ_gt : r_max < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_trans hr_max_pos hρ_gt
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
  -- Step 2: Eventually ‖evalExpPoly u m‖ ≤ ρ^m and ‖evalExpPoly v m‖ ≤ ρ^m (and ≤ 1/2)
  have hbig_bound : ∀ E : ExpPoly, (∀ γ ∈ E.support, 0 < ‖γ‖ ∧ ‖γ‖ ≤ r_max) →
      ∀ᶠ m : ℕ in atTop, ‖evalExpPoly E m‖ ≤ ρ ^ m ∧ ‖evalExpPoly E m‖ ≤ 1 / 2 := by
    intro E hE
    have hratio : Tendsto (fun m : ℕ => ‖evalExpPoly E m‖ / ρ ^ m) atTop (nhds 0) := by
      have hsum_zero : Tendsto (fun m : ℕ =>
          ∑ γ ∈ E.support, ∑ j ∈ Finset.range ((E γ).natDegree + 1),
            ‖(E γ).coeff j‖ * ((m : ℝ) ^ j * (‖γ‖ / ρ) ^ m)) atTop (nhds 0) := by
        have h0 : (0 : ℝ) = ∑ γ ∈ E.support, ∑ j ∈ Finset.range ((E γ).natDegree + 1),
            ‖(E γ).coeff j‖ * (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_finsetSum _ fun γ hγ => tendsto_finsetSum _ fun j _ =>
          tendsto_const_nhds.mul (tendsto_pow_mul_geom_zero j (div_nonneg (norm_nonneg _) hρ_pos.le)
            ((div_lt_one hρ_pos).mpr (lt_of_le_of_lt (hE γ hγ).2 hρ_gt)))
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hsum_zero
      filter_upwards with m
      simp only [evalExpPoly, Finsupp.sum]
      calc ‖∑ γ ∈ E.support, (E γ).eval (m : ℂ) * γ ^ m‖ / ρ ^ m
          ≤ (∑ γ ∈ E.support, ‖(E γ).eval (m : ℂ) * γ ^ m‖) / ρ ^ m :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
        _ = ∑ γ ∈ E.support, ‖(E γ).eval (m : ℂ)‖ * (‖γ‖ / ρ) ^ m := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro γ _
            rw [norm_mul, norm_pow, mul_div_assoc, ← div_pow]
        _ ≤ ∑ γ ∈ E.support,
              (∑ j ∈ Finset.range ((E γ).natDegree + 1), ‖(E γ).coeff j‖ * (m : ℝ) ^ j) * (‖γ‖ / ρ) ^ m := by
            apply Finset.sum_le_sum; intro γ _
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Polynomial.eval_eq_sum_range]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul, norm_pow, Complex.norm_natCast]
        _ = ∑ γ ∈ E.support, ∑ j ∈ Finset.range ((E γ).natDegree + 1),
              ‖(E γ).coeff j‖ * ((m : ℝ) ^ j * (‖γ‖ / ρ) ^ m) := by
            apply Finset.sum_congr rfl; intro γ _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    have hev1 : ∀ᶠ m : ℕ in atTop, ‖evalExpPoly E m‖ / ρ ^ m < 1 :=
      (tendsto_order.mp hratio).2 1 zero_lt_one
    have hev2 : ∀ᶠ m : ℕ in atTop, ρ ^ m < 1 / 2 :=
      (tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1)).2 (1 / 2) (by norm_num)
    filter_upwards [hev1, hev2] with m hm1 hm2
    have hle : ‖evalExpPoly E m‖ ≤ ρ ^ m := by
      have := (div_lt_one (pow_pos hρ_pos m)).mp hm1
      linarith
    exact ⟨hle, hle.trans hm2.le⟩
  have hu_rmax : ∀ γ ∈ u.support, 0 < ‖γ‖ ∧ ‖γ‖ ≤ r_max := fun γ hγ =>
    ⟨(hu_supp γ hγ).1, Finset.le_sup' (fun γ => ‖γ‖) (Finset.mem_union_left _ hγ)⟩
  have hv_rmax : ∀ γ ∈ v.support, 0 < ‖γ‖ ∧ ‖γ‖ ≤ r_max := fun γ hγ =>
    ⟨(hv_supp γ hγ).1, Finset.le_sup' (fun γ => ‖γ‖) (Finset.mem_union_right _ hγ)⟩
  -- Step 3: Truncated log ExpPoly E_N has all support norms ≤ ρ^N
  let E_N : ℕ → ExpPoly := fun N =>
    ∑ k ∈ Finset.range (N - 1),
      (((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) •
        ((1 - s : ℂ) • powExpPoly u (k + 1) + (s : ℂ) • powExpPoly v (k + 1)))
  have hEN_support_bound : ∀ N : ℕ, 1 ≤ N → ∀ ω ∈ (E_N N).support, 0 < ‖ω‖ ∧ ‖ω‖ ≤ ρ ^ N := by
    intro N hN
    have hEN_nz : ∀ ω ∈ (E_N N).support, ω ≠ 0 := by
      intro ω hω
      obtain ⟨k, _, hk⟩ := support_finsetSum_expPoly (Finset.range (N - 1)) _ hω
      have hk1 := Finsupp.support_smul hk
      rcases Finset.mem_union.mp (Finsupp.support_add hk1) with h1 | h2
      · exact norm_pos_iff.mp (support_powExpPoly_bound hu_rmax (k + 1) ω (Finsupp.support_smul h1)).1
      · exact norm_pos_iff.mp (support_powExpPoly_bound hv_rmax (k + 1) ω (Finsupp.support_smul h2)).1
    have hbigO : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ‖evalExpPoly (E_N N) m‖ ≤ C * (ρ ^ N) ^ m := by
      refine ⟨2, ?_⟩
      filter_upwards [hbig_bound u hu_rmax, hbig_bound v hv_rmax, hlog,
        Filter.eventually_ge_atTop 1] with m ⟨hu_ρ, hu_half⟩ ⟨hv_ρ, hv_half⟩ ⟨_, _, hlog_m⟩ hm1
      have hu_re_eq : evalExpPoly u m = ((evalExpPoly u m).re : ℂ) :=
        Complex.ext rfl (by simp [hu_real m hm1])
      have hv_re_eq : evalExpPoly v m = ((evalExpPoly v m).re : ℂ) :=
        Complex.ext rfl (by simp [hv_real m hm1])
      have hu_abs_half : |(evalExpPoly u m).re| ≤ 1 / 2 := by
        rw [hu_re_eq, Complex.norm_real, Real.norm_eq_abs] at hu_half; exact hu_half
      have hv_abs_half : |(evalExpPoly v m).re| ≤ 1 / 2 := by
        rw [hv_re_eq, Complex.norm_real, Real.norm_eq_abs] at hv_half; exact hv_half
      have hu_abs_ρ : |(evalExpPoly u m).re| ≤ ρ ^ m := by
        rw [hu_re_eq, Complex.norm_real, Real.norm_eq_abs] at hu_ρ; exact hu_ρ
      have hv_abs_ρ : |(evalExpPoly v m).re| ≤ ρ ^ m := by
        rw [hv_re_eq, Complex.norm_real, Real.norm_eq_abs] at hv_ρ; exact hv_ρ
      let Tu : ℝ := ∑ k ∈ Finset.range (N - 1),
        (-1 : ℝ) ^ k * (evalExpPoly u m).re ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
      let Tv : ℝ := ∑ k ∈ Finset.range (N - 1),
        (-1 : ℝ) ^ k * (evalExpPoly v m).re ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
      have hEN_eq : evalExpPoly (E_N N) m = (((1 - s) * Tu + s * Tv : ℝ) : ℂ) := by
        simp only [E_N, evalExpPoly_finsetSum, evalExpPoly_smul, evalExpPoly_add, evalExpPoly_pow,
          Tu, Tv]
        conv_lhs => rw [hu_re_eq, hv_re_eq]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hEN_eq, Complex.norm_real, Real.norm_eq_abs]
      have hdiff : (1 - s) * Tu + s * Tv =
          -((1 - s) * (Real.log (1 + (evalExpPoly u m).re) - Tu) +
            s * (Real.log (1 + (evalExpPoly v m).re) - Tv)) := by linarith [hlog_m]
      rw [hdiff, abs_neg]
      have htu := abs_log_one_add_sub_sum_le hu_abs_half hN
      have htv := abs_log_one_add_sub_sum_le hv_abs_half hN
      calc |(1 - s) * (Real.log (1 + (evalExpPoly u m).re) - Tu) +
              s * (Real.log (1 + (evalExpPoly v m).re) - Tv)|
          ≤ |(1 - s) * (Real.log (1 + (evalExpPoly u m).re) - Tu)| +
            |s * (Real.log (1 + (evalExpPoly v m).re) - Tv)| := abs_add_le _ _
        _ = (1 - s) * |Real.log (1 + (evalExpPoly u m).re) - Tu| +
            s * |Real.log (1 + (evalExpPoly v m).re) - Tv| := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - s), abs_of_pos hs0]
        _ ≤ (1 - s) * (2 * |(evalExpPoly u m).re| ^ N) +
            s * (2 * |(evalExpPoly v m).re| ^ N) := by
            have h1 := mul_le_mul_of_nonneg_left htu (by linarith : 0 ≤ 1 - s)
            have h2 := mul_le_mul_of_nonneg_left htv hs0.le
            linarith
        _ ≤ (1 - s) * (2 * (ρ ^ m) ^ N) + s * (2 * (ρ ^ m) ^ N) := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) hu_abs_ρ N
            have h2 := pow_le_pow_left₀ (abs_nonneg _) hv_abs_ρ N
            nlinarith
        _ = 2 * (ρ ^ N) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm m N]; ring
    intro ω hω
    exact ⟨norm_pos_iff.mpr (hEN_nz ω hω),
      expPoly_support_norm_le_of_bigO (E_N N) (ρ ^ N) (pow_pos hρ_pos N) hEN_nz hbigO ω hω⟩
  -- Step 4: Choose m₀ witnessing nonzero lowest-norm layer of u
  let r_min : ℝ := u.support.inf' hu_ne (fun γ => ‖γ‖)
  have hr_min_pos : 0 < r_min := by
    obtain ⟨γ, hγ, hγeq⟩ := Finset.exists_mem_eq_inf' hu_ne (fun γ => ‖γ‖)
    dsimp only [r_min]; rw [hγeq]; exact (hu_supp γ hγ).1
  have hr_min_lt1 : r_min < 1 := by
    obtain ⟨γ, hγ, hγeq⟩ := Finset.exists_mem_eq_inf' hu_ne (fun γ => ‖γ‖)
    dsimp only [r_min]; rw [hγeq]; exact (hu_supp γ hγ).2
  let S_bot : Finset ℂ := u.support.filter (fun γ => ‖γ‖ = r_min)
  have hSbot_ne : S_bot.Nonempty := by
    obtain ⟨γ, hγ, hγeq⟩ := Finset.exists_mem_eq_inf' hu_ne (fun γ => ‖γ‖)
    exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, hγeq.symm⟩⟩
  let u_bot : ExpPoly := ∑ γ ∈ S_bot, Finsupp.single γ (u γ)
  have hu_bot_ne0 : u_bot ≠ 0 := by
    intro h0
    obtain ⟨γ₀, hγ₀⟩ := hSbot_ne
    have hval : u_bot γ₀ = u γ₀ := by
      simp only [u_bot, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single γ₀]
      · simp
      · intro γ _ hne; exact Finsupp.single_eq_of_ne hne.symm
      · intro hnot; exact (hnot hγ₀).elim
    rw [h0, Finsupp.zero_apply] at hval
    exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hγ₀).1 hval.symm
  have hu_bot_nz : ∀ γ ∈ u_bot.support, γ ≠ 0 := by
    intro γ hγ
    obtain ⟨α, hα, hγ1⟩ := support_finsetSum_expPoly S_bot _ hγ
    have hEq : γ = α := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ1)
    rw [hEq]; exact hu_nz α (Finset.mem_filter.mp hα).1
  have hex_m0 : ∃ m₀ : ℕ, evalExpPoly u_bot m₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu_bot_ne0 (expPoly_eq_zero_of_eventually_zero u_bot hu_bot_nz (Eventually.of_forall hall))
  obtain ⟨m₀, hm₀_ne⟩ := hex_m0
  -- Note: u_bot is also conjugate-symmetric, so evalExpPoly u_bot m₀ is REAL!
  have hm₀_im0 : (evalExpPoly u_bot m₀).im = 0 := by
    have hu_conj := expPoly_eq_conjExpPoly_of_im_zero u hu_nz hu_real
    have hSbot_star : ∀ γ ∈ S_bot, star γ ∈ S_bot := by
      intro γ hγ
      have hγu : γ ∈ u.support := (Finset.mem_filter.mp hγ).1
      have hγr : ‖γ‖ = r_min := (Finset.mem_filter.mp hγ).2
      have hstar_u : star γ ∈ u.support := by
        rw [Finsupp.mem_support_iff]
        have hval : u (star γ) = (u γ).map (starRingEnd ℂ) := by
          conv_lhs => rw [hu_conj]
          simp only [conjExpPoly, Finsupp.sum, Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single γ]
          · simp
          · intro α _ hne
            have hne' : star α ≠ star γ := fun h => hne (star_injective h)
            exact Finsupp.single_eq_of_ne hne'.symm
          · intro hnot; exact (hnot hγu).elim
        rw [hval]
        intro hmap0
        have h0 : u γ = 0 := Polynomial.map_injective (starRingEnd ℂ) (star_injective) (by simpa using hmap0)
        exact Finsupp.mem_support_iff.mp hγu h0
      exact Finset.mem_filter.mpr ⟨hstar_u, by rw [norm_star, hγr]⟩
    have hu_star_val : ∀ γ ∈ S_bot, u (star γ) = (u γ).map (starRingEnd ℂ) := by
      intro γ hγ
      have hγu : γ ∈ u.support := (Finset.mem_filter.mp hγ).1
      conv_lhs => rw [hu_conj]
      simp only [conjExpPoly, Finsupp.sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single γ]
      · simp
      · intro α _ hne
        have hne' : star α ≠ star γ := fun h => hne (star_injective h)
        exact Finsupp.single_eq_of_ne hne'.symm
      · intro hnot; exact (hnot hγu).elim
    have hstar_eq : star (evalExpPoly u_bot m₀) = evalExpPoly u_bot m₀ := by
      simp only [u_bot, evalExpPoly_finsetSum, evalExpPoly_single, star_sum]
      calc ∑ γ ∈ S_bot, star ((u γ).eval (m₀ : ℂ) * γ ^ m₀)
          = ∑ γ ∈ S_bot, (u (star γ)).eval (m₀ : ℂ) * (star γ) ^ m₀ := by
              apply Finset.sum_congr rfl; intro γ hγ
              rw [hu_star_val γ hγ, star_mul', star_pow]
              have heval : ((u γ).map (starRingEnd ℂ)).eval (m₀ : ℂ) = star ((u γ).eval (m₀ : ℂ)) := by
                have h1 : ((u γ).map (starRingEnd ℂ)).eval ((starRingEnd ℂ) (m₀ : ℂ)) =
                    (starRingEnd ℂ) ((u γ).eval (m₀ : ℂ)) := Polynomial.eval_map_apply (starRingEnd ℂ) (m₀ : ℂ)
                have hm : (starRingEnd ℂ) (m₀ : ℂ) = (m₀ : ℂ) := map_natCast _ m₀
                rw [hm] at h1; exact h1
              rw [heval]
        _ = ∑ γ ∈ S_bot, (u γ).eval (m₀ : ℂ) * γ ^ m₀ := by
              refine Finset.sum_bij (fun γ _ => star γ) hSbot_star
                (fun _ _ _ _ h => star_injective h)
                (fun γ hγ => ⟨star γ, hSbot_star γ hγ, star_star γ⟩)
                (fun _ _ => rfl)
    exact Complex.conj_eq_iff_im.mp hstar_eq
  have hm₀_re_ne : (evalExpPoly u_bot m₀).re ≠ 0 := by
    intro h0; exact hm₀_ne (Complex.ext h0 hm₀_im0)
  -- Step 5: Define entire real-analytic functions F, G at m₀
  let F : ℝ → ℝ := fun x => 1 + (evalExpPolyAt u m₀ x).re
  let G : ℝ → ℝ := fun x => 1 + (evalExpPolyAt v m₀ x).re
  have hre_form : ∀ E : ExpPoly, ∀ x : ℝ,
      (evalExpPolyAt E m₀ x).re =
        ∑ γ ∈ E.support, ((E γ).eval (m₀ : ℂ) * γ ^ m₀).re * Real.exp (x * Real.log ‖γ‖) := by
    intro E x
    simp only [evalExpPolyAt, Finsupp.sum, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hsum_an_gen : ∀ (S : Finset ℂ) (c : ℂ → ℝ),
      AnalyticOnNhd ℝ (fun x : ℝ => ∑ γ ∈ S, c γ * Real.exp (x * Real.log ‖γ‖)) Set.univ := by
    intro S c
    induction S using Finset.induction_on with
    | empty => simpa using (analyticOnNhd_const (v := (0 : ℝ)))
    | insert a S ha ih =>
      have hterm : AnalyticOnNhd ℝ (fun x : ℝ => c a * Real.exp (x * Real.log ‖a‖)) Set.univ :=
        analyticOnNhd_const.mul ((analyticOnNhd_id.mul analyticOnNhd_const).rexp)
      have hEq : (fun x : ℝ => ∑ γ ∈ insert a S, c γ * Real.exp (x * Real.log ‖γ‖)) =
          (fun x : ℝ => c a * Real.exp (x * Real.log ‖a‖)) +
            (fun x : ℝ => ∑ γ ∈ S, c γ * Real.exp (x * Real.log ‖γ‖)) := by
        ext x; exact Finset.sum_insert ha
      rw [hEq]
      exact hterm.add ih
  have hF_an : AnalyticOnNhd ℝ F Set.univ := by
    have hfun : F = (fun _ : ℝ => (1 : ℝ)) + fun x => ∑ γ ∈ u.support,
        ((u γ).eval (m₀ : ℂ) * γ ^ m₀).re * Real.exp (x * Real.log ‖γ‖) := by
      ext x; simp only [F, hre_form, Pi.add_apply]
    rw [hfun]
    exact analyticOnNhd_const.add (hsum_an_gen u.support _)
  have hG_an : AnalyticOnNhd ℝ G Set.univ := by
    have hfun : G = (fun _ : ℝ => (1 : ℝ)) + fun x => ∑ γ ∈ v.support,
        ((v γ).eval (m₀ : ℂ) * γ ^ m₀).re * Real.exp (x * Real.log ‖γ‖) := by
      ext x; simp only [G, hre_form, Pi.add_apply]
    rw [hfun]
    exact analyticOnNhd_const.add (hsum_an_gen v.support _)
  -- Step 6: normExpPolyAt u m₀ x → 0 and normExpPolyAt v m₀ x → 0 as x → +∞
  have hnorm_zero : ∀ E : ExpPoly, (∀ γ ∈ E.support, 0 < ‖γ‖ ∧ ‖γ‖ < 1) →
      Tendsto (fun x : ℝ => normExpPolyAt E m₀ x) atTop (nhds 0) := by
    intro E hE
    simp only [normExpPolyAt, Finsupp.sum]
    have h0 : (0 : ℝ) = ∑ γ ∈ E.support, ‖(E γ).eval (m₀ : ℂ) * γ ^ m₀‖ * (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun γ hγ => tendsto_const_nhds.mul ?_
    have hneg : Real.log ‖γ‖ < 0 := Real.log_neg (hE γ hγ).1 (hE γ hγ).2
    exact Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hneg tendsto_id)
  have hF_inf : Tendsto F atTop (nhds 1) := by
    have h0 : Tendsto (fun x => (evalExpPolyAt u m₀ x).re) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) (hnorm_zero u hu_supp)
      calc ‖(evalExpPolyAt u m₀ x).re‖ ≤ ‖evalExpPolyAt u m₀ x‖ := Complex.abs_re_le_norm _
        _ ≤ normExpPolyAt u m₀ x := by
            simp only [evalExpPolyAt, normExpPolyAt, Finsupp.sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [F] using tendsto_const_nhds.add h0
  have hG_inf : Tendsto G atTop (nhds 1) := by
    have h0 : Tendsto (fun x => (evalExpPolyAt v m₀ x).re) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) (hnorm_zero v hv_supp)
      calc ‖(evalExpPolyAt v m₀ x).re‖ ≤ ‖evalExpPolyAt v m₀ x‖ := Complex.abs_re_le_norm _
        _ ≤ normExpPolyAt v m₀ x := by
            simp only [evalExpPolyAt, normExpPolyAt, Finsupp.sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [G] using tendsto_const_nhds.add h0
  -- Step 7: Pick X₀ with normExpPolyAt u m₀ X₀ ≤ 1/2 and normExpPolyAt v m₀ X₀ ≤ 1/2
  obtain ⟨X₀, hXu, hXv⟩ :=
    (((tendsto_order.mp (hnorm_zero u hu_supp)).2 (1 / 2) (by norm_num)).and
      ((tendsto_order.mp (hnorm_zero v hv_supp)).2 (1 / 2) (by norm_num))).exists
  -- Step 8: Show (1 - s) log F(x) + s log G(x) = 0 for all x ≥ X₀ + 1
  have hlog_ray : ∀ x : ℝ, X₀ + 1 ≤ x →
      (1 - s) * Real.log (F x) + s * Real.log (G x) = 0 ∧ 1 / 2 ≤ F x ∧ 1 / 2 ≤ G x := by
    intro x hx
    have hux_le : ‖evalExpPolyAt u m₀ x‖ ≤ 1 / 2 := by
      have h1 : ‖evalExpPolyAt u m₀ x‖ ≤ normExpPolyAt u m₀ x := by
        simp only [evalExpPolyAt, normExpPolyAt, Finsupp.sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h2 : normExpPolyAt u m₀ x ≤ normExpPolyAt u m₀ X₀ := by
        simp only [normExpPolyAt, Finsupp.sum]
        apply Finset.sum_le_sum; intro γ hγ
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        have hneg : Real.log ‖γ‖ < 0 := Real.log_neg (hu_supp γ hγ).1 (hu_supp γ hγ).2
        nlinarith
      exact h1.trans (h2.trans hXu.le)
    have hvx_le : ‖evalExpPolyAt v m₀ x‖ ≤ 1 / 2 := by
      have h1 : ‖evalExpPolyAt v m₀ x‖ ≤ normExpPolyAt v m₀ x := by
        simp only [evalExpPolyAt, normExpPolyAt, Finsupp.sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h2 : normExpPolyAt v m₀ x ≤ normExpPolyAt v m₀ X₀ := by
        simp only [normExpPolyAt, Finsupp.sum]
        apply Finset.sum_le_sum; intro γ hγ
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        have hneg : Real.log ‖γ‖ < 0 := Real.log_neg (hv_supp γ hγ).1 (hv_supp γ hγ).2
        nlinarith
      exact h1.trans (h2.trans hXv.le)
    have hux_im : (evalExpPolyAt u m₀ x).im = 0 := evalExpPolyAt_im_zero_of_im_zero u hu_nz hu_real m₀ x
    have hvx_im : (evalExpPolyAt v m₀ x).im = 0 := evalExpPolyAt_im_zero_of_im_zero v hv_nz hv_real m₀ x
    have hux_eq : evalExpPolyAt u m₀ x = ((evalExpPolyAt u m₀ x).re : ℂ) := Complex.ext rfl (by simp [hux_im])
    have hvx_eq : evalExpPolyAt v m₀ x = ((evalExpPolyAt v m₀ x).re : ℂ) := Complex.ext rfl (by simp [hvx_im])
    have hux_abs : |(evalExpPolyAt u m₀ x).re| ≤ 1 / 2 := by
      rw [hux_eq, Complex.norm_real, Real.norm_eq_abs] at hux_le; exact hux_le
    have hvx_abs : |(evalExpPolyAt v m₀ x).re| ≤ 1 / 2 := by
      rw [hvx_eq, Complex.norm_real, Real.norm_eq_abs] at hvx_le; exact hvx_le
    have hFx_ge : 1 / 2 ≤ F x := by dsimp [F]; linarith [(abs_le.mp hux_abs).1]
    have hGx_ge : 1 / 2 ≤ G x := by dsimp [G]; linarith [(abs_le.mp hvx_abs).1]
    -- Show evalExpPolyAt (E_N N) m₀ x → 0 AND → (1-s) log(F x) + s log(G x)
    have hEN_to_zero : Tendsto (fun N : ℕ => evalExpPolyAt (E_N N) m₀ x) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1)
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hEN_norm_le : normExpPolyAt (E_N N) m₀ X₀ ≤ 1 := by
        calc normExpPolyAt (E_N N) m₀ X₀
            ≤ ∑ k ∈ Finset.range (N - 1),
                normExpPolyAt (((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) •
                  ((1 - s : ℂ) • powExpPoly u (k + 1) + (s : ℂ) • powExpPoly v (k + 1))) m₀ X₀ :=
              normExpPolyAt_finsetSum _ _ _ _
          _ ≤ ∑ k ∈ Finset.range (N - 1), ((1 / 2 : ℝ) ^ (k + 1)) := by
              apply Finset.sum_le_sum; intro k _
              have hsc : ‖(-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 := by
                rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
                exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity)
              have h1s : ‖(1 - s : ℂ)‖ = 1 - s := by
                rw [show (1 - s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith)]
              have hs_n : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
              have hnorm_inner : normExpPolyAt
                  ((1 - s : ℂ) • powExpPoly u (k + 1) + (s : ℂ) • powExpPoly v (k + 1)) m₀ X₀ ≤
                  (1 / 2 : ℝ) ^ (k + 1) := by
                calc _ ≤ normExpPolyAt ((1 - s : ℂ) • powExpPoly u (k + 1)) m₀ X₀ +
                         normExpPolyAt ((s : ℂ) • powExpPoly v (k + 1)) m₀ X₀ :=
                       normExpPolyAt_add _ _ _ _
                  _ ≤ (1 - s) * normExpPolyAt (powExpPoly u (k + 1)) m₀ X₀ +
                      s * normExpPolyAt (powExpPoly v (k + 1)) m₀ X₀ := by
                        have hu_sm := normExpPolyAt_smul (1 - s : ℂ) (powExpPoly u (k + 1)) m₀ X₀
                        rw [h1s] at hu_sm
                        have hv_sm := normExpPolyAt_smul (s : ℂ) (powExpPoly v (k + 1)) m₀ X₀
                        rw [hs_n] at hv_sm
                        exact add_le_add hu_sm hv_sm
                  _ ≤ (1 - s) * (normExpPolyAt u m₀ X₀) ^ (k + 1) +
                      s * (normExpPolyAt v m₀ X₀) ^ (k + 1) := by
                        exact add_le_add
                          (mul_le_mul_of_nonneg_left (normExpPolyAt_pow hu_nz (k + 1) m₀ X₀) (by linarith))
                          (mul_le_mul_of_nonneg_left (normExpPolyAt_pow hv_nz (k + 1) m₀ X₀) hs0.le)
                  _ ≤ (1 - s) * (1 / 2 : ℝ) ^ (k + 1) + s * (1 / 2 : ℝ) ^ (k + 1) := by
                        have hnn_u : 0 ≤ normExpPolyAt u m₀ X₀ :=
                          Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
                        have hnn_v : 0 ≤ normExpPolyAt v m₀ X₀ :=
                          Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
                        have h1 := pow_le_pow_left₀ hnn_u hXu.le (k + 1)
                        have h2 := pow_le_pow_left₀ hnn_v hXv.le (k + 1)
                        nlinarith
                  _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
              have hnn_in : 0 ≤ normExpPolyAt
                  ((1 - s : ℂ) • powExpPoly u (k + 1) + (s : ℂ) • powExpPoly v (k + 1)) m₀ X₀ :=
                Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
              calc _ ≤ ‖(-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)‖ *
                       normExpPolyAt ((1 - s : ℂ) • powExpPoly u (k + 1) + (s : ℂ) • powExpPoly v (k + 1)) m₀ X₀ :=
                     normExpPolyAt_smul _ _ _ _
                _ ≤ 1 * (1 / 2 : ℝ) ^ (k + 1) :=
                     mul_le_mul hsc hnorm_inner hnn_in zero_le_one
                _ = (1 / 2 : ℝ) ^ (k + 1) := one_mul _
          _ ≤ 1 := by
              have hgeom : ∑ k ∈ Finset.range (N - 1), (1 / 2 : ℝ) ^ (k + 1) =
                  1 - (1 / 2 : ℝ) ^ (N - 1) := by
                induction (N - 1) with
                | zero => simp
                | succ j ih => rw [Finset.sum_range_succ, ih]; ring
              rw [hgeom]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N - 1)]
      calc ‖evalExpPolyAt (E_N N) m₀ x‖
          ≤ ∑ ω ∈ (E_N N).support,
              ‖((E_N N) ω).eval (m₀ : ℂ) * ω ^ m₀‖ * Real.exp (x * Real.log ‖ω‖) := by
            simp only [evalExpPolyAt, Finsupp.sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ ∑ ω ∈ (E_N N).support,
              ρ ^ N * (‖((E_N N) ω).eval (m₀ : ℂ) * ω ^ m₀‖ * Real.exp (X₀ * Real.log ‖ω‖)) := by
            apply Finset.sum_le_sum; intro ω hω
            have ⟨hωpos, hωle⟩ := hEN_support_bound N hN ω hω
            have hlog_le : Real.log ‖ω‖ ≤ Real.log (ρ ^ N) := Real.log_le_log hωpos hωle
            have hlog_neg : Real.log (ρ ^ N) < 0 := Real.log_neg (pow_pos hρ_pos N) (pow_lt_one₀ hρ_pos.le hρ_lt1 (by omega))
            have hexp_le : Real.exp ((x - X₀) * Real.log ‖ω‖) ≤ ρ ^ N := by
              calc Real.exp ((x - X₀) * Real.log ‖ω‖)
                  ≤ Real.exp (1 * Real.log (ρ ^ N)) := by
                    apply Real.exp_le_exp.mpr
                    have : (x - X₀) * Real.log ‖ω‖ ≤ (x - X₀) * Real.log (ρ ^ N) :=
                      mul_le_mul_of_nonneg_left hlog_le (by linarith)
                    nlinarith
                _ = ρ ^ N := by rw [one_mul, Real.exp_log (pow_pos hρ_pos N)]
            have hsplit : Real.exp (x * Real.log ‖ω‖) =
                Real.exp ((x - X₀) * Real.log ‖ω‖) * Real.exp (X₀ * Real.log ‖ω‖) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hsplit]
            have h1 := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (X₀ * Real.log ‖ω‖)).le
            have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (((E_N N) ω).eval (m₀ : ℂ) * ω ^ m₀))
            linarith
        _ = ρ ^ N * normExpPolyAt (E_N N) m₀ X₀ := by
            simp only [normExpPolyAt, Finsupp.sum, Finset.mul_sum]
        _ ≤ ρ ^ N * 1 := mul_le_mul_of_nonneg_left hEN_norm_le (by positivity)
        _ = ρ ^ N := mul_one _
    have hEN_to_log : Tendsto (fun N : ℕ => evalExpPolyAt (E_N N) m₀ x) atTop
        (nhds (((1 - s) * Real.log (F x) + s * Real.log (G x) : ℝ) : ℂ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hgeom0 : Tendsto (fun N : ℕ => 2 * (1 / 2 : ℝ) ^ N) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hgeom0
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      let Tu : ℝ := ∑ k ∈ Finset.range (N - 1),
        (-1 : ℝ) ^ k * (evalExpPolyAt u m₀ x).re ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
      let Tv : ℝ := ∑ k ∈ Finset.range (N - 1),
        (-1 : ℝ) ^ k * (evalExpPolyAt v m₀ x).re ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
      have hEN_eq : evalExpPolyAt (E_N N) m₀ x = (((1 - s) * Tu + s * Tv : ℝ) : ℂ) := by
        simp only [E_N, evalExpPolyAt_finsetSum, evalExpPolyAt_smul, evalExpPolyAt_add,
          evalExpPolyAt_pow hu_nz, evalExpPolyAt_pow hv_nz, Tu, Tv]
        conv_lhs => rw [hux_eq, hvx_eq]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hEN_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have htu := abs_log_one_add_sub_sum_le hux_abs hN
      have htv := abs_log_one_add_sub_sum_le hvx_abs hN
      have hsub_eq : (1 - s) * Tu + s * Tv - ((1 - s) * Real.log (F x) + s * Real.log (G x)) =
          -((1 - s) * (Real.log (1 + (evalExpPolyAt u m₀ x).re) - Tu) +
            s * (Real.log (1 + (evalExpPolyAt v m₀ x).re) - Tv)) := by dsimp [F, G]; ring
      rw [hsub_eq, abs_neg]
      calc |(1 - s) * (Real.log (1 + (evalExpPolyAt u m₀ x).re) - Tu) +
              s * (Real.log (1 + (evalExpPolyAt v m₀ x).re) - Tv)|
          ≤ (1 - s) * |Real.log (1 + (evalExpPolyAt u m₀ x).re) - Tu| +
            s * |Real.log (1 + (evalExpPolyAt v m₀ x).re) - Tv| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - s), abs_of_pos hs0]
        _ ≤ (1 - s) * (2 * |(evalExpPolyAt u m₀ x).re| ^ N) +
            s * (2 * |(evalExpPolyAt v m₀ x).re| ^ N) := by
            have h1 := mul_le_mul_of_nonneg_left htu (by linarith : 0 ≤ 1 - s)
            have h2 := mul_le_mul_of_nonneg_left htv hs0.le
            linarith
        _ ≤ (1 - s) * (2 * (1 / 2 : ℝ) ^ N) + s * (2 * (1 / 2 : ℝ) ^ N) := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) hux_abs N
            have h2 := pow_le_pow_left₀ (abs_nonneg _) hvx_abs N
            nlinarith
        _ = 2 * (1 / 2 : ℝ) ^ N := by ring
    have heqC := tendsto_nhds_unique hEN_to_log hEN_to_zero
    exact ⟨Complex.ofReal_eq_zero.mp heqC, hFx_ge, hGx_ge⟩
  -- Step 9: Differentiate on (X₀ + 1, ∞) and extend ODE to all of ℝ
  let H : ℝ → ℝ := fun x => (1 - s) * deriv F x * G x + s * F x * deriv G x
  have hH_an : AnalyticOnNhd ℝ H Set.univ := by
    have hdF : AnalyticOnNhd ℝ (deriv F) Set.univ := fun x _ => (hF_an x trivial).deriv
    have hdG : AnalyticOnNhd ℝ (deriv G) Set.univ := fun x _ => (hG_an x trivial).deriv
    exact ((analyticOnNhd_const.mul hdF).mul hG_an).add ((analyticOnNhd_const.mul hF_an).mul hdG)
  have hH_ray : ∀ x : ℝ, X₀ + 1 < x → H x = 0 := by
    intro x hx
    have hL_ev : (fun t => (1 - s) * Real.log (F t) + s * Real.log (G t)) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact (hlog_ray t (le_of_lt ht)).1
    have hderiv0 : deriv (fun t => (1 - s) * Real.log (F t) + s * Real.log (G t)) x = 0 := by
      rw [hL_ev.deriv_eq, deriv_const]
    have hFpos : 0 < F x := lt_of_lt_of_le (by norm_num) (hlog_ray x hx.le).2.1
    have hGpos : 0 < G x := lt_of_lt_of_le (by norm_num) (hlog_ray x hx.le).2.2
    have hhdF : HasDerivAt F (deriv F x) x := (hF_an x trivial).differentiableAt.hasDerivAt
    have hhdG : HasDerivAt G (deriv G x) x := (hG_an x trivial).differentiableAt.hasDerivAt
    have hhdL : HasDerivAt (fun t => (1 - s) * Real.log (F t) + s * Real.log (G t))
        ((1 - s) * (deriv F x / F x) + s * (deriv G x / G x)) x :=
      ((hhdF.log hFpos.ne').const_mul (1 - s)).add ((hhdG.log hGpos.ne').const_mul s)
    have hEq0 : (1 - s) * (deriv F x / F x) + s * (deriv G x / G x) = 0 :=
      hhdL.deriv.symm.trans hderiv0
    have hmul := congrArg (· * (F x * G x)) hEq0
    dsimp only [H]
    have : ((1 - s) * (deriv F x / F x) + s * (deriv G x / G x)) * (F x * G x) =
        (1 - s) * deriv F x * G x + s * F x * deriv G x := by
      field_simp [hFpos.ne', hGpos.ne']
    linarith
  have hH_all : ∀ x : ℝ, H x = 0 := by
    have hev : H =ᶠ[nhds (X₀ + 2)] 0 := by
      filter_upwards [Ioi_mem_nhds (by linarith : X₀ + 1 < X₀ + 2)] with t ht
      exact hH_ray t ht
    intro x
    exact hH_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hev trivial
  -- Step 10: F > 0 and G > 0 on all of ℝ, hence (1 - s) log F + s log G = 0 on all of ℝ
  have hFG_pos := analytic_no_zeros_of_log_deriv_combo F G s hs0 hs1 hF_an hG_an hF_inf hG_inf hH_all
  have hlog_all : ∀ x : ℝ, (1 - s) * Real.log (F x) + s * Real.log (G x) = 0 := by
    let L : ℝ → ℝ := fun x => (1 - s) * Real.log (F x) + s * Real.log (G x)
    have hdL : ∀ x : ℝ, deriv L x = 0 := by
      intro x
      have hFpos := (hFG_pos x).1
      have hGpos := (hFG_pos x).2
      have hhdF : HasDerivAt F (deriv F x) x := (hF_an x trivial).differentiableAt.hasDerivAt
      have hhdG : HasDerivAt G (deriv G x) x := (hG_an x trivial).differentiableAt.hasDerivAt
      have hhdL : HasDerivAt L ((1 - s) * (deriv F x / F x) + s * (deriv G x / G x)) x :=
        ((hhdF.log hFpos.ne').const_mul (1 - s)).add ((hhdG.log hGpos.ne').const_mul s)
      rw [hhdL.deriv]
      have hHx : (1 - s) * deriv F x * G x + s * F x * deriv G x = 0 := hH_all x
      field_simp [hFpos.ne', hGpos.ne']
      linarith
    have hdiffL : Differentiable ℝ L := fun x =>
      ((((hF_an x trivial).differentiableAt.hasDerivAt.log (hFG_pos x).1.ne').const_mul (1 - s)).add
        (((hG_an x trivial).differentiableAt.hasDerivAt.log (hFG_pos x).2.ne').const_mul s)).differentiableAt
    intro x
    have hconst := is_const_of_deriv_eq_zero hdiffL hdL x (X₀ + 2)
    exact hconst.trans (hlog_ray (X₀ + 2) (by linarith)).1
  -- Step 11: As x → -∞, F(x) → +∞, so G(x) → 0, contradicting exp_sum_not_tendsto_zero_atBot!
  have hF_atBot : Tendsto F atBot atTop := by
    let c_bot : ℝ := (evalExpPoly u_bot m₀).re
    have hF_ratio : Tendsto (fun x : ℝ => F x * Real.exp (-(x * Real.log r_min))) atBot (nhds c_bot) := by
      have hrew : ∀ x : ℝ, F x * Real.exp (-(x * Real.log r_min)) =
          Real.exp (-(x * Real.log r_min)) + c_bot +
            ∑ γ ∈ u.support \ S_bot,
              ((u γ).eval (m₀ : ℂ) * γ ^ m₀).re * Real.exp (x * (Real.log ‖γ‖ - Real.log r_min)) := by
        intro x
        have hF_split : F x = 1 + c_bot * Real.exp (x * Real.log r_min) +
            ∑ γ ∈ u.support \ S_bot,
              ((u γ).eval (m₀ : ℂ) * γ ^ m₀).re * Real.exp (x * Real.log ‖γ‖) := by
          simp only [F, hre_form]
          rw [← Finset.sum_sdiff (Finset.filter_subset (fun γ => ‖γ‖ = r_min) u.support)]
          have hbot_eq : ∑ γ ∈ S_bot, ((u γ).eval (m₀ : ℂ) * γ ^ m₀).re * Real.exp (x * Real.log ‖γ‖) =
              c_bot * Real.exp (x * Real.log r_min) := by
            have h1 : c_bot = ∑ γ ∈ S_bot, ((u γ).eval (m₀ : ℂ) * γ ^ m₀).re := by
              simp only [c_bot, u_bot, evalExpPoly_finsetSum, evalExpPoly_single, Complex.re_sum]
            rw [h1, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro γ hγ
            rw [(Finset.mem_filter.mp hγ).2]
          rw [hbot_eq]; ring
        rw [hF_split, add_mul, add_mul, one_mul, Finset.sum_mul]
        have hdiag : c_bot * Real.exp (x * Real.log r_min) * Real.exp (-(x * Real.log r_min)) = c_bot := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        rw [hdiag]
        congr 1
        apply Finset.sum_congr rfl; intro γ _
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simp_rw [hrew]
      have hlog_neg : Real.log r_min < 0 := Real.log_neg hr_min_pos hr_min_lt1
      have hexp0 : Tendsto (fun x : ℝ => Real.exp (-(x * Real.log r_min))) atBot (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ => x * (-Real.log r_min)) atBot atBot :=
          Tendsto.atBot_mul_const (by linarith : 0 < -Real.log r_min) tendsto_id
        exact Real.tendsto_exp_atBot.comp (by simpa [mul_neg, neg_mul] using h1)
      have hrest0 : Tendsto (fun x : ℝ =>
          ∑ γ ∈ u.support \ S_bot,
            ((u γ).eval (m₀ : ℂ) * γ ^ m₀).re * Real.exp (x * (Real.log ‖γ‖ - Real.log r_min)))
          atBot (nhds 0) := by
        have h0 : (0 : ℝ) = ∑ γ ∈ u.support \ S_bot, ((u γ).eval (m₀ : ℂ) * γ ^ m₀).re * (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_finsetSum _ fun γ hγ => tendsto_const_nhds.mul ?_
        have hγu : γ ∈ u.support := (Finset.mem_sdiff.mp hγ).1
        have hγne : ‖γ‖ ≠ r_min := fun h => (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨hγu, h⟩)
        have hγgt : r_min < ‖γ‖ := lt_of_le_of_ne (Finset.inf'_le (fun γ => ‖γ‖) hγu) hγne.symm
        have hdiff_pos : 0 < Real.log ‖γ‖ - Real.log r_min :=
          sub_pos.mpr (Real.log_lt_log hr_min_pos hγgt)
        exact Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hdiff_pos tendsto_id)
      simpa using (hexp0.add tendsto_const_nhds).add hrest0
    have hc_pos : 0 < c_bot := by
      have hc_nn : 0 ≤ c_bot :=
        ge_of_tendsto' hF_ratio (fun x => mul_nonneg (hFG_pos x).1.le (Real.exp_pos _).le)
      exact lt_of_le_of_ne hc_nn hm₀_re_ne.symm
    have hexp_inf : Tendsto (fun x : ℝ => Real.exp (x * Real.log r_min)) atBot atTop := by
      have hlog_neg : Real.log r_min < 0 := Real.log_neg hr_min_pos hr_min_lt1
      exact Real.tendsto_exp_atTop.comp (Tendsto.atBot_mul_const_of_neg hlog_neg tendsto_id)
    have hmul_inf : Tendsto (fun x : ℝ =>
        (F x * Real.exp (-(x * Real.log r_min))) * Real.exp (x * Real.log r_min)) atBot atTop :=
      Tendsto.pos_mul_atTop hc_pos hF_ratio hexp_inf
    refine hmul_inf.congr (fun x => ?_)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hG_zero : Tendsto G atBot (nhds 0) := by
    have hlogF_inf : Tendsto (fun x => Real.log (F x)) atBot atTop :=
      Real.tendsto_log_atTop.comp hF_atBot
    have hlogG_bot : Tendsto (fun x => Real.log (G x)) atBot atBot := by
      have hEq : ∀ x : ℝ, Real.log (G x) = Real.log (F x) * (-((1 - s) / s)) := by
        intro x
        have := hlog_all x
        field_simp [hs0.ne']
        linarith
      simp_rw [hEq]
      have hneg : -((1 - s) / s) < 0 := by
        have : 0 < (1 - s) / s := div_pos (by linarith) hs0
        linarith
      exact Tendsto.atTop_mul_const_of_neg hneg hlogF_inf
    have hexpG := Real.tendsto_exp_atBot.comp hlogG_bot
    refine hexpG.congr (fun x => Real.exp_log (hFG_pos x).2)
  -- Group G(x) by distinct norms r = ‖γ‖ ∈ (0, 1) and contradict exp_sum_not_tendsto_zero_atBot
  let R_set : Finset ℝ := v.support.image (fun γ => ‖γ‖)
  let a : ℝ → ℝ := fun r =>
    ∑ γ ∈ v.support.filter (fun γ => ‖γ‖ = r), ((v γ).eval (m₀ : ℂ) * γ ^ m₀).re
  have hG_eq : ∀ x : ℝ, G x = 1 + ∑ r ∈ R_set, a r * Real.exp (x * Real.log r) := by
    intro x
    simp only [G, hre_form, a]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to (s := v.support) (t := R_set)
      (g := fun γ => ‖γ‖) (fun γ hγ => Finset.mem_image.mpr ⟨γ, hγ, rfl⟩)
      (fun γ => ((v γ).eval (m₀ : ℂ) * γ ^ m₀).re * Real.exp (x * Real.log ‖γ‖))
    rw [← hfib]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro γ hγ
    rw [(Finset.mem_filter.mp hγ).2]
  have hR_prop : ∀ r ∈ R_set, 0 < r ∧ r < 1 := by
    intro r hr
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hr
    exact hv_supp γ hγ
  have hG_zero' : Tendsto (fun x : ℝ => 1 + ∑ r ∈ R_set, a r * Real.exp (x * Real.log r)) atBot (nhds 0) :=
    hG_zero.congr hG_eq
  exact exp_sum_not_tendsto_zero_atBot R_set a hR_prop hG_zero'

/-- Main real-analytic vanishing theorem for `ExpPoly` log combinations:
if `u, v : ExpPoly` have bases in `(0, 1)`, are real-valued on `m ≥ 1`, and satisfy
`(1 - s) log(1 + u(m)) + s log(1 + v(m)) = 0` eventually (`0 < s < 1`), then `u = 0 ∧ v = 0`. -/
private lemma expPoly_log_combo_zero (u v : ExpPoly) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1)
    (hu_supp : ∀ γ ∈ u.support, 0 < ‖γ‖ ∧ ‖γ‖ < 1)
    (hv_supp : ∀ γ ∈ v.support, 0 < ‖γ‖ ∧ ‖γ‖ < 1)
    (hu_real : ∀ m : ℕ, 1 ≤ m → (evalExpPoly u m).im = 0)
    (hv_real : ∀ m : ℕ, 1 ≤ m → (evalExpPoly v m).im = 0)
    (hlog : ∀ᶠ m : ℕ in atTop,
      -1 < (evalExpPoly u m).re ∧ -1 < (evalExpPoly v m).re ∧
      (1 - s) * Real.log (1 + (evalExpPoly u m).re) + s * Real.log (1 + (evalExpPoly v m).re) = 0) :
    u = 0 ∧ v = 0 := by
  refine ⟨expPoly_log_combo_left_zero u v s hs0 hs1 hu_supp hv_supp hu_real hv_real hlog, ?_⟩
  apply expPoly_log_combo_left_zero v u (1 - s) (by linarith) (by linarith) hv_supp hu_supp hv_real hu_real
  filter_upwards [hlog] with m ⟨hu, hv, heq⟩
  exact ⟨hv, hu, by linarith⟩

/-! ### Module 4: Downward induction, squaring identity, and main assembly -/

private lemma dotProduct_transpose_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (u w : ι → ℝ) :
    dotProduct (A.transpose.mulVec u) w = dotProduct u (A.mulVec w) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Downward induction via Cayley-Hamilton: if `M.det ≠ 0` and `u ⬝ᵥ (M^m *ᵥ v) = 0` for all `m ≥ m₀`,
then `u ⬝ᵥ v = 0`. -/
private lemma downward_induction_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hdet : M.det ≠ 0) (u v : ι → ℝ) :
    ∀ m₀ : ℕ, (∀ m : ℕ, m₀ ≤ m → dotProduct u ((M ^ m).mulVec v) = 0) →
      dotProduct u v = 0 := by
  have hc0 : M.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have hC : ((M.charpoly.coeff 0 : ℝ) : ℂ) = 0 := by rw [h0]; simp
    have hev : (M.map Complex.ofReal).charpoly.eval 0 = ((M.charpoly.coeff 0 : ℝ) : ℂ) := by
      rw [charpoly_map_ofReal, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      rfl
    rw [charpoly_eval_zero_eq] at hev
    have hdetC : (M.map Complex.ofReal).det = (M.det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom M).symm
    rw [hC, hdetC] at hev
    rcases mul_eq_zero.mp hev with h | h
    · exact pow_ne_zero _ (by norm_num) h
    · exact hdet (Complex.ofReal_eq_zero.mp h)
  intro m₀
  induction m₀ with
  | zero =>
    intro hvan
    simpa using hvan 0 le_rfl
  | succ n ih =>
    intro hvan
    apply ih
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hch : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
      have hexp : M.charpoly = ∑ k ∈ Finset.range (M.charpoly.natDegree + 1),
          Polynomial.C (M.charpoly.coeff k) * X ^ k :=
        Polynomial.as_sum_range_C_mul_X_pow M.charpoly
      have haev : ∑ k ∈ Finset.range (M.charpoly.natDegree + 1),
          M.charpoly.coeff k • M ^ k = 0 := by
        have h1 : Polynomial.aeval M M.charpoly =
            ∑ k ∈ Finset.range (M.charpoly.natDegree + 1), M.charpoly.coeff k • M ^ k := by
          conv_lhs => rw [hexp]
          rw [map_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
        rw [← h1, hch]
      have hmul : (∑ k ∈ Finset.range (M.charpoly.natDegree + 1),
          M.charpoly.coeff k • M ^ k) * M ^ n = 0 := by rw [haev, zero_mul]
      rw [Finset.sum_mul] at hmul
      have hdot_sum : ∀ (T : Finset ℕ) (F : ℕ → Matrix ι ι ℝ),
          dotProduct u ((∑ k ∈ T, F k).mulVec v) =
            ∑ k ∈ T, dotProduct u ((F k).mulVec v) := by
        intro T F
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ihT =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ihT]
      have h0 : ∑ k ∈ Finset.range (M.charpoly.natDegree + 1),
          M.charpoly.coeff k * dotProduct u ((M ^ (k + n)).mulVec v) = 0 := by
        have h1 : dotProduct u (((∑ k ∈ Finset.range (M.charpoly.natDegree + 1),
            (M.charpoly.coeff k • M ^ k) * M ^ n)).mulVec v) = 0 := by
          rw [hmul, Matrix.zero_mulVec, dotProduct_zero]
        rw [hdot_sum] at h1
        convert h1 using 1
        apply Finset.sum_congr rfl; intro k _
        rw [Matrix.smul_mul, ← pow_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [Finset.sum_range_succ', zero_add] at h0
      have htail : ∑ k ∈ Finset.range M.charpoly.natDegree,
          M.charpoly.coeff (k + 1) * dotProduct u ((M ^ (k + 1 + n)).mulVec v) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        rw [hvan (k + 1 + n) (by omega), mul_zero]
      rw [htail, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc0
    · exact hvan m (Nat.succ_le_of_lt hlt)

/-- If a real matrix `M`'s complex characteristic polynomial splits as `∏ a, (X - C (ν a))`
with a unique index `a₀` of strictly largest modulus (`‖ν a₀‖ > 0` and `∀ a ≠ a₀, ‖ν a‖ < ‖ν a₀‖`),
then `μ := (ν a₀).re` is a unique simple real dominant eigenvalue of `M`. -/
private lemma dominant_real_root_of_unique_max {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (M : Matrix ι ι ℝ) (ν : α → ℂ) (a₀ : α)
    (hchar : (M.map Complex.ofReal).charpoly = ∏ a : α, (X - C (ν a)))
    (hpos : 0 < ‖ν a₀‖) (huniq : ∀ a : α, a ≠ a₀ → ‖ν a‖ < ‖ν a₀‖) :
    ∃ μ : ℝ, ∃ q : Polynomial ℝ,
      μ ≠ 0 ∧ |μ| = ‖ν a₀‖ ∧
      M.charpoly = (X - C μ) * q ∧
      ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |μ| := by
  set p := M.charpoly
  set pC := p.map Complex.ofRealHom
  have hpC_eq : pC = ∏ a : α, (X - C (ν a)) := by
    dsimp only [pC, p]; rw [← charpoly_map_ofReal]; exact hchar
  have hpC_ne : pC ≠ 0 := by
    dsimp only [pC, p]; rw [← charpoly_map_ofReal]; exact (M.map Complex.ofReal).charpoly_monic.ne_zero
  have hpC_roots : pC.roots = Finset.univ.val.map ν := by
    rw [hpC_eq, roots_prod_X_sub_C_univ]
  have hz₀_mem : ν a₀ ∈ pC.roots := by
    rw [hpC_roots]
    exact Multiset.mem_map_of_mem ν (Finset.mem_univ a₀)
  have hstar_root : pC.IsRoot (star (ν a₀)) := by
    rw [Polynomial.IsRoot.def]
    have h1 : pC.eval (star (ν a₀)) = star (pC.eval (ν a₀)) := by
      have hev1 : (pC.map (starRingEnd ℂ)).eval ((starRingEnd ℂ) (ν a₀)) =
          (starRingEnd ℂ) (pC.eval (ν a₀)) := Polynomial.eval_map_apply (starRingEnd ℂ) (ν a₀)
      have hmap : pC.map (starRingEnd ℂ) = pC := by
        simp only [pC, Polynomial.map_map]
        congr 1; ext r; simp
      rw [hmap] at hev1; exact hev1
    rw [h1, Polynomial.isRoot_of_mem_roots hz₀_mem, star_zero]
  have hstar_mem : star (ν a₀) ∈ pC.roots := (Polynomial.mem_roots hpC_ne).mpr hstar_root
  rw [hpC_roots, Multiset.mem_map] at hstar_mem
  obtain ⟨a₁, _, ha₁⟩ := hstar_mem
  have ha₁_eq : a₁ = a₀ := by
    by_contra hne
    have hlt := huniq a₁ hne
    rw [ha₁, norm_star] at hlt
    exact lt_irrefl _ hlt
  have hstar_eq : star (ν a₀) = ν a₀ := by rw [← ha₁, ha₁_eq]
  have him0 : (ν a₀).im = 0 := Complex.conj_eq_iff_im.mp hstar_eq
  let μ : ℝ := (ν a₀).re
  have hμC : (μ : ℂ) = ν a₀ := Complex.ext rfl (by simp [him0])
  have hμ_abs : |μ| = ‖ν a₀‖ := by
    rw [← hμC, Complex.norm_real, Real.norm_eq_abs]
  have hμ_ne : μ ≠ 0 := abs_pos.mp (by rw [hμ_abs]; exact hpos)
  have hrootR : p.IsRoot μ := by
    rw [Polynomial.IsRoot.def]
    have hC : ((p.eval μ : ℝ) : ℂ) = 0 := by
      have h1 : pC.eval (μ : ℂ) = ((p.eval μ : ℝ) : ℂ) := by
        simpa [pC] using Polynomial.eval_map_apply (p := p) Complex.ofRealHom μ
      rw [← h1, hμC]
      exact Polynomial.isRoot_of_mem_roots hz₀_mem
    exact Complex.ofReal_eq_zero.mp hC
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hrootR
  refine ⟨μ, q, hμ_ne, hμ_abs, hq, ?_⟩
  set qC := q.map Complex.ofRealHom
  have hpC_fac : pC = (X - C (ν a₀)) * qC := by
    simp only [pC, hq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.ofRealHom_eq_coe, hμC, qC]
  have hqC_ne : qC ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpC_fac; exact hpC_ne hpC_fac
  have hroots_fac : pC.roots = ν a₀ ::ₘ qC.roots := by
    rw [hpC_fac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hqC_ne),
      Polynomial.roots_X_sub_C, Multiset.singleton_add]
  have hroots_univ : pC.roots = ν a₀ ::ₘ (Finset.univ.erase a₀).val.map ν := by
    rw [hpC_roots]
    have hcons : Finset.univ.val = a₀ ::ₘ (Finset.univ.erase a₀).val := by
      have h1 := Finset.insert_erase (Finset.mem_univ a₀)
      conv_lhs => rw [← h1]
      exact Finset.insert_val_of_notMem (Finset.notMem_erase a₀ Finset.univ)
    rw [hcons, Multiset.map_cons]
  have hqC_roots : qC.roots = (Finset.univ.erase a₀).val.map ν :=
    (Multiset.cons_inj_right (ν a₀)).mp (hroots_fac.symm.trans hroots_univ)
  intro z hz
  rw [hqC_roots, Multiset.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
  rw [hμ_abs]
  exact huniq a hne

/-- Auxiliary lemma: if `M` has `det ≠ 0`, unique real dominant eigenvalue `μ` with projection `P`
and remainder `R = M * (1 - P)`, and `u ⬝ᵥ (R ^ m *ᵥ v) = 0` for all `m ≥ 1` while `u ⬝ᵥ v = 1`,
then `u ⬝ᵥ (M ^ 2 *ᵥ v) = (u ⬝ᵥ (M *ᵥ v)) ^ 2`. -/
private lemma squaring_of_remainder_vanishes {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (hdet : M.det ≠ 0) (μ : ℝ) (q : Polynomial ℝ) (hμ : μ ≠ 0)
    (hfac : M.charpoly = (X - C μ) * q)
    (hdom : ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |μ|)
    (u v : ι → ℝ) (huv : dotProduct u v = 1)
    (hrem0 : ∀ m : ℕ, 1 ≤ m →
      let P : Matrix ι ι ℝ := (q.eval μ)⁻¹ • (Polynomial.aeval M q)
      let R : Matrix ι ι ℝ := M * (1 - P)
      dotProduct u ((R ^ m).mulVec v) = 0) :
    dotProduct u ((M ^ 2).mulVec v) = (dotProduct u (M.mulVec v)) ^ 2 := by
  set P : Matrix ι ι ℝ := (q.eval μ)⁻¹ • (Polynomial.aeval M q)
  set R : Matrix ι ι ℝ := M * (1 - P)
  have hdec := rank_one_spectral_decomp M μ q hμ hfac hdom
  have hPP : P * P = P := hdec.2.1
  have hPR : P * R = 0 := hdec.2.2.2.2.1
  have hRP : R * P = 0 := hdec.2.2.2.2.2.1
  have hMpow : ∀ n : ℕ, 1 ≤ n → M ^ n = μ ^ n • P + R ^ n := hdec.2.2.2.2.2.2.2.1
  -- Downward induction on u' = (1 - P)ᵀ u, v' = (1 - P) v
  let u' : ι → ℝ := (1 - P).transpose.mulVec u
  let v' : ι → ℝ := (1 - P).mulVec v
  have h1P_sq : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hPP]; abel
  have h1P_Mpow : ∀ m : ℕ, 1 ≤ m → (1 - P) * M ^ m * (1 - P) = R ^ m := by
    intro m hm
    rw [hMpow m hm, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, sub_mul, one_mul, hPP,
      sub_self, zero_mul, smul_zero, zero_add]
    have hPR_pow : P * R ^ m = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
      rw [pow_succ', ← mul_assoc, hPR, zero_mul]
    have hRP_pow : R ^ m * P = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
      rw [pow_succ, mul_assoc, hRP, mul_zero]
    rw [sub_mul, one_mul, hPR_pow, sub_zero, mul_sub, mul_one, hRP_pow, sub_zero]
  have hvan : ∀ m : ℕ, 1 ≤ m → dotProduct u' ((M ^ m).mulVec v') = 0 := by
    intro m hm
    have h1 : dotProduct u' ((M ^ m).mulVec v') =
        dotProduct u (((1 - P) * M ^ m * (1 - P)).mulVec v) := by
      simp only [u', v']
      rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, h1P_Mpow m hm]
    exact hrem0 m hm
  have h0 : dotProduct u' v' = 0 := downward_induction_charpoly M hdet u' v' 1 hvan
  have hc1 : dotProduct u (P.mulVec v) = 1 := by
    have h1 : dotProduct u' v' = dotProduct u ((1 - P).mulVec v) := by
      simp only [u', v']
      rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, h1P_sq]
    rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, huv] at h0
    linarith
  have hm1 : dotProduct u (M.mulVec v) = μ := by
    have hM1 := hMpow 1 le_rfl
    rw [pow_one, pow_one] at hM1
    rw [hM1, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hc1, mul_one]
    have hr1 : dotProduct u (R.mulVec v) = 0 := by simpa using hrem0 1 le_rfl
    rw [pow_one, hr1, add_zero]
  have hm2 : dotProduct u ((M ^ 2).mulVec v) = μ ^ 2 := by
    rw [hMpow 2 (by omega), Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hc1, mul_one, hrem0 2 (by omega), add_zero]
  rw [hm1, hm2]

/-- Descend from eventually-all `r` squaring of `A^r * B` to squaring of `B` via downward induction. -/
private lemma descend_squaring_from_powers {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) (hdetA : A.det ≠ 0) (μ : ℝ) (q : Polynomial ℝ) (hμ : μ ≠ 0)
    (hfac : A.charpoly = (X - C μ) * q)
    (hdom : ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |μ|)
    (v u : ι → ℝ)
    (hP_eq : (q.eval μ)⁻¹ • Polynomial.aeval A q = Matrix.vecMulVec v u)
    (hAu : A.transpose.mulVec u = μ • u)
    (hev : ∀ᶠ r : ℕ in atTop,
      dotProduct u (((A ^ r * B) ^ 2).mulVec v) = (dotProduct u ((A ^ r * B).mulVec v)) ^ 2) :
    dotProduct u ((B ^ 2).mulVec v) = (dotProduct u (B.mulVec v)) ^ 2 := by
  have hdec := rank_one_spectral_decomp A μ q hμ hfac hdom
  set P := (q.eval μ)⁻¹ • Polynomial.aeval A q
  set R := A * (1 - P)
  have hPP : P * P = P := hdec.2.1
  have hPR : P * R = 0 := hdec.2.2.2.2.1
  have hRP : R * P = 0 := hdec.2.2.2.2.2.1
  have hApow : ∀ r, 1 ≤ r → A ^ r = μ ^ r • P + R ^ r := hdec.2.2.2.2.2.2.2.1
  have hAu_pow : ∀ r : ℕ, (A ^ r).transpose.mulVec u = μ ^ r • u := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ']
  have h1P_sq : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hPP]; abel
  have h1P_Apow : ∀ r, 1 ≤ r → (1 - P) * A ^ r * (1 - P) = R ^ r := by
    intro r hr
    rw [hApow r hr, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, sub_mul, one_mul, hPP,
      sub_self, zero_mul, smul_zero, zero_add]
    have hPR_p : P * R ^ r = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
      rw [pow_succ', ← mul_assoc, hPR, zero_mul]
    have hRP_p : R ^ r * P = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
      rw [pow_succ, mul_assoc, hRP, mul_zero]
    rw [sub_mul, one_mul, hPR_p, sub_zero, mul_sub, mul_one, hRP_p, sub_zero]
  have hP_dot : dotProduct u ((B * P * B).mulVec v) = (dotProduct u (B.mulVec v)) ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hPv : P.mulVec (B.mulVec v) = (dotProduct u (B.mulVec v)) • v := by
      ext i; simp only [hP_eq, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hPv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, sq]
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 1))
  let u'' : ι → ℝ := (B * (1 - P)).transpose.mulVec u
  let v'' : ι → ℝ := (1 - P).mulVec (B.mulVec v)
  have hvan : ∀ r : ℕ, r₀ ≤ r → dotProduct u'' ((A ^ r).mulVec v'') = 0 := by
    intro r hr
    obtain ⟨hsq_r, hr1⟩ := hr₀ r hr
    have hLHS : dotProduct u (((A ^ r * B) ^ 2).mulVec v) =
        μ ^ r * (μ ^ r * (dotProduct u (B.mulVec v)) ^ 2 +
          dotProduct u ((B * R ^ r * B).mulVec v)) := by
      have hsq2 : (A ^ r * B) ^ 2 = A ^ r * (B * A ^ r * B) := by rw [sq]; simp [Matrix.mul_assoc]
      rw [hsq2, ← Matrix.mulVec_mulVec, ← dotProduct_transpose_mulVec, hAu_pow r,
        smul_dotProduct, smul_eq_mul]
      congr 1
      rw [hApow r hr1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        hP_dot]
    have hRHS : (dotProduct u ((A ^ r * B).mulVec v)) ^ 2 =
        μ ^ r * (μ ^ r * (dotProduct u (B.mulVec v)) ^ 2) := by
      rw [← Matrix.mulVec_mulVec, ← dotProduct_transpose_mulVec, hAu_pow r,
        smul_dotProduct, smul_eq_mul, mul_pow, sq (μ ^ r), mul_assoc]
    rw [hLHS, hRHS] at hsq_r
    have hR0 : dotProduct u ((B * R ^ r * B).mulVec v) = 0 := by
      have := mul_left_cancel₀ (pow_ne_zero r hμ) hsq_r
      linarith
    have hrew : dotProduct u'' ((A ^ r).mulVec v'') = dotProduct u ((B * R ^ r * B).mulVec v) := by
      rw [← h1P_Apow r hr1]
      simp only [u'', v'']
      rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    rw [hrew, hR0]
  have h0 := downward_induction_charpoly A hdetA u'' v'' r₀ hvan
  have h0_eq : dotProduct u'' v'' = dotProduct u ((B ^ 2).mulVec v) - (dotProduct u (B.mulVec v)) ^ 2 := by
    have h1 : dotProduct u'' v'' = dotProduct u ((B * (1 - P) * B).mulVec v) := by
      simp only [u'', v'']
      rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hmat : B * (1 - P) * (1 - P) * B = B * (1 - P) * B := by
        rw [Matrix.mul_assoc B, h1P_sq]
      rw [hmat]
    rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub,
      hP_dot, sq B]
  linarith

/-- Core squaring theorem: given two invertible matrices `A₁, A₂` with unique simple real dominant
eigenvalues `μ₁, μ₂` satisfying `|μ₁|^(1-s) * |μ₂|^s = 1`, and two invertible matrices `B₁, B₂`
whose projections are nonzero (`u₁ ⬝ᵥ (B₁ *ᵥ v₁) ≠ 0`, `u₂ ⬝ᵥ (B₂ *ᵥ v₂) ≠ 0`), if for all `r ≥ 1`
and `m ≥ 1` the power law `|u₁ ⬝ᵥ ((A₁^r * B₁)^m *ᵥ v₁)|^(1-s) * |u₂ ⬝ᵥ ((A₂^r * B₂)^m *ᵥ v₂)|^s = 1`
holds, then `u₁ ⬝ᵥ (B₁^2 *ᵥ v₁) = (u₁ ⬝ᵥ (B₁ *ᵥ v₁))^2` and similarly for `B₂`. -/
private lemma scalar_power_law_forces_squaring
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (A₁ B₁ : Matrix ι₁ ι₁ ℝ) (A₂ B₂ : Matrix ι₂ ι₂ ℝ)
    (hdetA₁ : A₁.det ≠ 0) (hdetB₁ : B₁.det ≠ 0) (hdetA₂ : A₂.det ≠ 0) (hdetB₂ : B₂.det ≠ 0)
    (μ₁ : ℝ) (q₁ : Polynomial ℝ) (hμ₁ : μ₁ ≠ 0)
    (hfac₁ : A₁.charpoly = (X - C μ₁) * q₁)
    (hdom₁ : ∀ z ∈ (q₁.map Complex.ofRealHom).roots, ‖z‖ < |μ₁|)
    (μ₂ : ℝ) (q₂ : Polynomial ℝ) (hμ₂ : μ₂ ≠ 0)
    (hfac₂ : A₂.charpoly = (X - C μ₂) * q₂)
    (hdom₂ : ∀ z ∈ (q₂.map Complex.ofRealHom).roots, ‖z‖ < |μ₂|)
    (v₁ u₁ : ι₁ → ℝ) (huv₁ : dotProduct u₁ v₁ = 1)
    (hP₁_eq : (q₁.eval μ₁)⁻¹ • Polynomial.aeval A₁ q₁ = Matrix.vecMulVec v₁ u₁)
    (_hAv₁ : A₁.mulVec v₁ = μ₁ • v₁) (hAu₁ : A₁.transpose.mulVec u₁ = μ₁ • u₁)
    (v₂ u₂ : ι₂ → ℝ) (huv₂ : dotProduct u₂ v₂ = 1)
    (hP₂_eq : (q₂.eval μ₂)⁻¹ • Polynomial.aeval A₂ q₂ = Matrix.vecMulVec v₂ u₂)
    (_hAv₂ : A₂.mulVec v₂ = μ₂ • v₂) (hAu₂ : A₂.transpose.mulVec u₂ = μ₂ • u₂)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hμ_bal : |μ₁| ^ (1 - s) * |μ₂| ^ s = 1)
    (hα₁ : dotProduct u₁ (B₁.mulVec v₁) ≠ 0)
    (hα₂ : dotProduct u₂ (B₂.mulVec v₂) ≠ 0)
    (hpow_law : ∀ r m : ℕ, 1 ≤ r → 1 ≤ m →
      |dotProduct u₁ (((A₁ ^ r * B₁) ^ m).mulVec v₁)| ^ (1 - s) *
        |dotProduct u₂ (((A₂ ^ r * B₂) ^ m).mulVec v₂)| ^ s = 1) :
    dotProduct u₁ ((B₁ ^ 2).mulVec v₁) = (dotProduct u₁ (B₁.mulVec v₁)) ^ 2 ∧
      dotProduct u₂ ((B₂ ^ 2).mulVec v₂) = (dotProduct u₂ (B₂.mulVec v₂)) ^ 2 := by
  have hdec₁ := rank_one_spectral_decomp A₁ μ₁ q₁ hμ₁ hfac₁ hdom₁
  have hdec₂ := rank_one_spectral_decomp A₂ μ₂ q₂ hμ₂ hfac₂ hdom₂
  set P₁ := (q₁.eval μ₁)⁻¹ • Polynomial.aeval A₁ q₁
  set R₁ := A₁ * (1 - P₁)
  set P₂ := (q₂.eval μ₂)⁻¹ • Polynomial.aeval A₂ q₂
  set R₂ := A₂ * (1 - P₂)
  let Y₁ : ℕ → Matrix ι₁ ι₁ ℝ := fun r => (μ₁ ^ r)⁻¹ • (A₁ ^ r * B₁)
  let Y₂ : ℕ → Matrix ι₂ ι₂ ℝ := fun r => (μ₂ ^ r)⁻¹ • (A₂ ^ r * B₂)
  let w₁ : ι₁ → ℝ := B₁.transpose.mulVec u₁
  let w₂ : ι₂ → ℝ := B₂.transpose.mulVec u₂
  have hw₁_dot : dotProduct w₁ v₁ = dotProduct u₁ (B₁.mulVec v₁) := by
    simp only [w₁, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  have hw₂_dot : dotProduct w₂ v₂ = dotProduct u₂ (B₂.mulVec v₂) := by
    simp only [w₂, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  have hY₁_conv : ∀ i j, Tendsto (fun r => Y₁ r i j) atTop (nhds (Matrix.vecMulVec v₁ w₁ i j)) := by
    intro i j
    have hrew : ∀ r, Y₁ r i j = ∑ k : ι₁, (((μ₁ ^ r)⁻¹ • A₁ ^ r) i k) * B₁ k j := by
      intro r
      simp only [Y₁, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    have hlim : Matrix.vecMulVec v₁ w₁ i j = ∑ k : ι₁, P₁ i k * B₁ k j := by
      simp only [hP₁_eq, Matrix.vecMulVec_apply, w₁, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    simp_rw [hrew]; rw [hlim]
    exact tendsto_finsetSum _ fun k _ => (hdec₁.2.2.2.2.2.2.2.2.2.2 i k).mul tendsto_const_nhds
  have hY₂_conv : ∀ i j, Tendsto (fun r => Y₂ r i j) atTop (nhds (Matrix.vecMulVec v₂ w₂ i j)) := by
    intro i j
    have hrew : ∀ r, Y₂ r i j = ∑ k : ι₂, (((μ₂ ^ r)⁻¹ • A₂ ^ r) i k) * B₂ k j := by
      intro r
      simp only [Y₂, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    have hlim : Matrix.vecMulVec v₂ w₂ i j = ∑ k : ι₂, P₂ i k * B₂ k j := by
      simp only [hP₂_eq, Matrix.vecMulVec_apply, w₂, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    simp_rw [hrew]; rw [hlim]
    exact tendsto_finsetSum _ fun k _ => (hdec₂.2.2.2.2.2.2.2.2.2.2 i k).mul tendsto_const_nhds
  have hv₁ := (vieta_single_dominant_root Y₁ v₁ w₁ hY₁_conv).2 (by rwa [hw₁_dot])
  have hv₂ := (vieta_single_dominant_root Y₂ v₂ w₂ hY₂_conv).2 (by rwa [hw₂_dot])
  -- Choose sequences ξ₁, qY₁ and ξ₂, qY₂ on the eventually-good set
  classical
  have hpick₁ : ∀ᶠ r : ℕ in atTop,
      ∃ ξ : ℝ, ∃ q : Polynomial ℝ, ξ ≠ 0 ∧ (Y₁ r).charpoly = (X - C ξ) * q ∧
        ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |ξ| := by
    filter_upwards [hv₁] with r ⟨ξ, q, hξ, hfac, hdom, _⟩
    exact ⟨ξ, q, hξ, hfac, hdom⟩
  have hpick₂ : ∀ᶠ r : ℕ in atTop,
      ∃ ξ : ℝ, ∃ q : Polynomial ℝ, ξ ≠ 0 ∧ (Y₂ r).charpoly = (X - C ξ) * q ∧
        ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |ξ| := by
    filter_upwards [hv₂] with r ⟨ξ, q, hξ, hfac, hdom, _⟩
    exact ⟨ξ, q, hξ, hfac, hdom⟩
  let ξ₁ : ℕ → ℝ := fun r =>
    if h : ∃ ξ : ℝ, ∃ q : Polynomial ℝ, ξ ≠ 0 ∧ (Y₁ r).charpoly = (X - C ξ) * q ∧
        ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |ξ|
    then h.choose else 1
  let qY₁ : ℕ → Polynomial ℝ := fun r =>
    if h : ∃ ξ : ℝ, ∃ q : Polynomial ℝ, ξ ≠ 0 ∧ (Y₁ r).charpoly = (X - C ξ) * q ∧
        ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |ξ|
    then h.choose_spec.choose else 1
  let ξ₂ : ℕ → ℝ := fun r =>
    if h : ∃ ξ : ℝ, ∃ q : Polynomial ℝ, ξ ≠ 0 ∧ (Y₂ r).charpoly = (X - C ξ) * q ∧
        ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |ξ|
    then h.choose else 1
  let qY₂ : ℕ → Polynomial ℝ := fun r =>
    if h : ∃ ξ : ℝ, ∃ q : Polynomial ℝ, ξ ≠ 0 ∧ (Y₂ r).charpoly = (X - C ξ) * q ∧
        ∀ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < |ξ|
    then h.choose_spec.choose else 1
  have hspec₁ : ∀ᶠ r in atTop, ξ₁ r ≠ 0 ∧ (Y₁ r).charpoly = (X - C (ξ₁ r)) * qY₁ r ∧
      ∀ z ∈ ((qY₁ r).map Complex.ofRealHom).roots, ‖z‖ < |ξ₁ r| := by
    filter_upwards [hpick₁] with r hr
    simp only [ξ₁, qY₁, dif_pos hr]
    exact hr.choose_spec.choose_spec
  have hspec₂ : ∀ᶠ r in atTop, ξ₂ r ≠ 0 ∧ (Y₂ r).charpoly = (X - C (ξ₂ r)) * qY₂ r ∧
      ∀ z ∈ ((qY₂ r).map Complex.ofRealHom).roots, ‖z‖ < |ξ₂ r| := by
    filter_upwards [hpick₂] with r hr
    simp only [ξ₂, qY₂, dif_pos hr]
    exact hr.choose_spec.choose_spec
  have hproj₁ := (vieta_proj_tendsto Y₁ v₁ w₁ (by rwa [hw₁_dot]) hY₁_conv ξ₁ qY₁
    (by filter_upwards [hspec₁] with r hr; exact hr.2)).2
  have hproj₂ := (vieta_proj_tendsto Y₂ v₂ w₂ (by rwa [hw₂_dot]) hY₂_conv ξ₂ qY₂
    (by filter_upwards [hspec₂] with r hr; exact hr.2)).2
  -- Projection scalars c₁(r) → 1 and c₂(r) → 1
  let PY₁ : ℕ → Matrix ι₁ ι₁ ℝ := fun r => ((qY₁ r).eval (ξ₁ r))⁻¹ • Polynomial.aeval (Y₁ r) (qY₁ r)
  let PY₂ : ℕ → Matrix ι₂ ι₂ ℝ := fun r => ((qY₂ r).eval (ξ₂ r))⁻¹ • Polynomial.aeval (Y₂ r) (qY₂ r)
  have hc₁_tend : Tendsto (fun r => dotProduct u₁ ((PY₁ r).mulVec v₁)) atTop (nhds 1) := by
    have hlim : dotProduct u₁ (((dotProduct w₁ v₁)⁻¹ • Matrix.vecMulVec v₁ w₁).mulVec v₁) = 1 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hvec : (Matrix.vecMulVec v₁ w₁).mulVec v₁ = (dotProduct w₁ v₁) • v₁ := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hvec, dotProduct_smul, smul_eq_mul, huv₁, mul_one, inv_mul_cancel₀ (by rwa [hw₁_dot])]
    rw [← hlim]
    simp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (hproj₁ i j).mul tendsto_const_nhds)
  have hc₂_tend : Tendsto (fun r => dotProduct u₂ ((PY₂ r).mulVec v₂)) atTop (nhds 1) := by
    have hlim : dotProduct u₂ (((dotProduct w₂ v₂)⁻¹ • Matrix.vecMulVec v₂ w₂).mulVec v₂) = 1 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hvec : (Matrix.vecMulVec v₂ w₂).mulVec v₂ = (dotProduct w₂ v₂) • v₂ := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hvec, dotProduct_smul, smul_eq_mul, huv₂, mul_one, inv_mul_cancel₀ (by rwa [hw₂_dot])]
    rw [← hlim]
    simp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (hproj₂ i j).mul tendsto_const_nhds)
  -- For all sufficiently large r, both Y₁ r and Y₂ r satisfy the exact squaring identity!
  have hev_sq : ∀ᶠ r : ℕ in atTop,
      dotProduct u₁ (((A₁ ^ r * B₁) ^ 2).mulVec v₁) = (dotProduct u₁ ((A₁ ^ r * B₁).mulVec v₁)) ^ 2 ∧
      dotProduct u₂ (((A₂ ^ r * B₂) ^ 2).mulVec v₂) = (dotProduct u₂ ((A₂ ^ r * B₂).mulVec v₂)) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hspec₁, hspec₂,
      (tendsto_order.mp hc₁_tend).1 (1 / 2) (by norm_num),
      (tendsto_order.mp hc₂_tend).1 (1 / 2) (by norm_num)] with
        r hr1 ⟨hξ₁, hfacY₁, hdomY₁⟩ ⟨hξ₂, hfacY₂, hdomY₂⟩ hc₁_pos hc₂_pos
    set PY₁r : Matrix ι₁ ι₁ ℝ := ((qY₁ r).eval (ξ₁ r))⁻¹ • Polynomial.aeval (Y₁ r) (qY₁ r)
    set PY₂r : Matrix ι₂ ι₂ ℝ := ((qY₂ r).eval (ξ₂ r))⁻¹ • Polynomial.aeval (Y₂ r) (qY₂ r)
    set c₁ := dotProduct u₁ (PY₁r.mulVec v₁)
    set c₂ := dotProduct u₂ (PY₂r.mulVec v₂)
    have hc₁_ne : c₁ ≠ 0 := by linarith
    have hc₂_ne : c₂ ≠ 0 := by linarith
    have hdetY₁ : (Y₁ r).det ≠ 0 := by
      simp only [Y₁, Matrix.det_smul, Matrix.det_mul, Matrix.det_pow]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hμ₁)))
        (mul_ne_zero (pow_ne_zero _ hdetA₁) hdetB₁)
    have hdetY₂ : (Y₂ r).det ≠ 0 := by
      simp only [Y₂, Matrix.det_smul, Matrix.det_mul, Matrix.det_pow]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hμ₂)))
        (mul_ne_zero (pow_ne_zero _ hdetA₂) hdetB₂)
    set RY₁ := Y₁ r * (1 - PY₁r)
    set RY₂ := Y₂ r * (1 - PY₂r)
    have hdecY₁ := rank_one_spectral_decomp (Y₁ r) (ξ₁ r) (qY₁ r) hξ₁ hfacY₁ hdomY₁
    have hdecY₂ := rank_one_spectral_decomp (Y₂ r) (ξ₂ r) (qY₂ r) hξ₂ hfacY₂ hdomY₂
    obtain ⟨E₁, hE₁_supp, hE₁_eq⟩ :=
      remainder_pow_eq_expPoly (Y₁ r) hdetY₁ (ξ₁ r) (qY₁ r) hξ₁ hfacY₁ hdomY₁ u₁ v₁ c₁⁻¹
    obtain ⟨E₂, hE₂_supp, hE₂_eq⟩ :=
      remainder_pow_eq_expPoly (Y₂ r) hdetY₂ (ξ₂ r) (qY₂ r) hξ₂ hfacY₂ hdomY₂ u₂ v₂ c₂⁻¹
    -- Power law for Y₁ r and Y₂ r
    have hY_pow_law : ∀ m : ℕ, 1 ≤ m →
        |dotProduct u₁ (((Y₁ r) ^ m).mulVec v₁)| ^ (1 - s) *
          |dotProduct u₂ (((Y₂ r) ^ m).mulVec v₂)| ^ s = 1 := by
      intro m hm
      have h1 : |dotProduct u₁ (((Y₁ r) ^ m).mulVec v₁)| =
          (|μ₁| ^ (r * m))⁻¹ * |dotProduct u₁ (((A₁ ^ r * B₁) ^ m).mulVec v₁)| := by
        simp only [Y₁, _root_.smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          abs_mul, abs_pow, abs_inv]
        rw [inv_pow, ← pow_mul]
      have h2 : |dotProduct u₂ (((Y₂ r) ^ m).mulVec v₂)| =
          (|μ₂| ^ (r * m))⁻¹ * |dotProduct u₂ (((A₂ ^ r * B₂) ^ m).mulVec v₂)| := by
        simp only [Y₂, _root_.smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          abs_mul, abs_pow, abs_inv]
        rw [inv_pow, ← pow_mul]
      rw [h1, h2, Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (by positivity) (abs_nonneg _)]
      have hbal_rm : ((|μ₁| ^ (r * m))⁻¹) ^ (1 - s) * ((|μ₂| ^ (r * m))⁻¹) ^ s = 1 := by
        rw [Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
          ← mul_inv, inv_eq_one,
          ← Real.rpow_natCast |μ₁|, ← Real.rpow_natCast |μ₂|,
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
          mul_comm ((r * m : ℕ) : ℝ), mul_comm ((r * m : ℕ) : ℝ),
          Real.rpow_mul (abs_nonneg _), Real.rpow_mul (abs_nonneg _),
          ← Real.mul_rpow (by positivity) (by positivity), hμ_bal, Real.one_rpow]
      calc ((|μ₁| ^ (r * m))⁻¹) ^ (1 - s) * |dotProduct u₁ (((A₁ ^ r * B₁) ^ m).mulVec v₁)| ^ (1 - s) *
            (((|μ₂| ^ (r * m))⁻¹) ^ s * |dotProduct u₂ (((A₂ ^ r * B₂) ^ m).mulVec v₂)| ^ s)
          = (((|μ₁| ^ (r * m))⁻¹) ^ (1 - s) * ((|μ₂| ^ (r * m))⁻¹) ^ s) *
            (|dotProduct u₁ (((A₁ ^ r * B₁) ^ m).mulVec v₁)| ^ (1 - s) *
              |dotProduct u₂ (((A₂ ^ r * B₂) ^ m).mulVec v₂)| ^ s) := by ring
        _ = 1 * 1 := by rw [hbal_rm, hpow_law r m hr1 hm]
        _ = 1 := one_mul 1
    -- Both E₁ and E₂ are real-valued and tend to 0 as m → ∞
    have hE₁_im : ∀ m : ℕ, 1 ≤ m → (evalExpPoly E₁ m).im = 0 := by
      intro m hm; rw [← hE₁_eq m hm]; simp
    have hE₂_im : ∀ m : ℕ, 1 ≤ m → (evalExpPoly E₂ m).im = 0 := by
      intro m hm; rw [← hE₂_eq m hm]; simp
    have hE₁_re : ∀ m : ℕ, 1 ≤ m →
        (evalExpPoly E₁ m).re = c₁⁻¹ * dotProduct u₁ ((((ξ₁ r)⁻¹ • RY₁) ^ m).mulVec v₁) := by
      intro m hm
      rw [← hE₁_eq m hm]
      simp [RY₁, PY₁r]
    have hE₂_re : ∀ m : ℕ, 1 ≤ m →
        (evalExpPoly E₂ m).re = c₂⁻¹ * dotProduct u₂ ((((ξ₂ r)⁻¹ • RY₂) ^ m).mulVec v₂) := by
      intro m hm
      rw [← hE₂_eq m hm]
      simp [RY₂, PY₂r]
    have hE_zero : ∀ E : ExpPoly, (∀ γ ∈ E.support, 0 < ‖γ‖ ∧ ‖γ‖ < 1) →
        Tendsto (fun m : ℕ => (evalExpPoly E m).re) atTop (nhds 0) := by
      intro E hEs
      have h0 : Tendsto (fun m : ℕ => evalExpPoly E m) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hsum : Tendsto (fun m : ℕ => ∑ γ ∈ E.support, ∑ j ∈ Finset.range ((E γ).natDegree + 1),
            ‖(E γ).coeff j‖ * ((m : ℝ) ^ j * ‖γ‖ ^ m)) atTop (nhds 0) := by
          have h0' : (0 : ℝ) = ∑ γ ∈ E.support, ∑ j ∈ Finset.range ((E γ).natDegree + 1),
              ‖(E γ).coeff j‖ * (0 : ℝ) := by simp
          rw [h0']
          refine tendsto_finsetSum _ fun γ hγ => tendsto_finsetSum _ fun j _ =>
            tendsto_const_nhds.mul (tendsto_pow_mul_geom_zero j (norm_nonneg _) (hEs γ hγ).2)
        refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hsum
        simp only [evalExpPoly, Finsupp.sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
        rw [norm_mul, norm_pow]
        have heval : ‖(E γ).eval (m : ℂ)‖ ≤
            ∑ j ∈ Finset.range ((E γ).natDegree + 1), ‖(E γ).coeff j‖ * (m : ℝ) ^ j := by
          rw [Polynomial.eval_eq_sum_range]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, norm_pow, Complex.norm_natCast]
        calc ‖(E γ).eval (m : ℂ)‖ * ‖γ‖ ^ m
            ≤ (∑ j ∈ Finset.range ((E γ).natDegree + 1), ‖(E γ).coeff j‖ * (m : ℝ) ^ j) * ‖γ‖ ^ m :=
              mul_le_mul_of_nonneg_right heval (by positivity)
          _ = ∑ j ∈ Finset.range ((E γ).natDegree + 1), ‖(E γ).coeff j‖ * ((m : ℝ) ^ j * ‖γ‖ ^ m) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp h0
    have hE₁_tend := hE_zero E₁ hE₁_supp
    have hE₂_tend := hE_zero E₂ hE₂_supp
    -- Log identity for all large m
    have hlog_eq_all : ∀ᶠ m : ℕ in atTop,
        -1 / 2 < (evalExpPoly E₁ m).re ∧ -1 / 2 < (evalExpPoly E₂ m).re ∧
        ((1 - s) * Real.log |c₁| + s * Real.log |c₂|) +
          (m : ℝ) * ((1 - s) * Real.log |ξ₁ r| + s * Real.log |ξ₂ r|) +
          ((1 - s) * Real.log (1 + (evalExpPoly E₁ m).re) +
            s * Real.log (1 + (evalExpPoly E₂ m).re)) = 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1,
        (tendsto_order.mp hE₁_tend).1 (-1 / 2) (by norm_num),
        (tendsto_order.mp hE₂_tend).1 (-1 / 2) (by norm_num)] with m hm hu1 hv1
      refine ⟨hu1, hv1, ?_⟩
      have hY1_m : dotProduct u₁ (((Y₁ r) ^ m).mulVec v₁) =
          c₁ * (ξ₁ r) ^ m * (1 + (evalExpPoly E₁ m).re) := by
        have hpow1 : (Y₁ r) ^ m = (ξ₁ r) ^ m • PY₁r + RY₁ ^ m := hdecY₁.2.2.2.2.2.2.2.1 m hm
        have hc1_eq : dotProduct u₁ (PY₁r.mulVec v₁) = c₁ := rfl
        rw [hpow1, Matrix.add_mulVec, Matrix.smul_mulVec ((ξ₁ r) ^ m) PY₁r, dotProduct_add,
          dotProduct_smul, smul_eq_mul, hc1_eq, hE₁_re m hm, _root_.smul_pow, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, inv_pow]
        have hξm : (ξ₁ r) ^ m ≠ 0 := pow_ne_zero m hξ₁
        field_simp [hc₁_ne, hξm]
      have hY2_m : dotProduct u₂ (((Y₂ r) ^ m).mulVec v₂) =
          c₂ * (ξ₂ r) ^ m * (1 + (evalExpPoly E₂ m).re) := by
        have hpow2 : (Y₂ r) ^ m = (ξ₂ r) ^ m • PY₂r + RY₂ ^ m := hdecY₂.2.2.2.2.2.2.2.1 m hm
        have hc2_eq : dotProduct u₂ (PY₂r.mulVec v₂) = c₂ := rfl
        rw [hpow2, Matrix.add_mulVec, Matrix.smul_mulVec ((ξ₂ r) ^ m) PY₂r, dotProduct_add,
          dotProduct_smul, smul_eq_mul, hc2_eq, hE₂_re m hm, _root_.smul_pow, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, inv_pow]
        have hξm : (ξ₂ r) ^ m ≠ 0 := pow_ne_zero m hξ₂
        field_simp [hc₂_ne, hξm]
      have hlaw := hY_pow_law m hm
      have hlog0 : Real.log (|dotProduct u₁ (((Y₁ r) ^ m).mulVec v₁)| ^ (1 - s) *
          |dotProduct u₂ (((Y₂ r) ^ m).mulVec v₂)| ^ s) = 0 := by rw [hlaw, Real.log_one]
      have hp1 : 0 < |dotProduct u₁ (((Y₁ r) ^ m).mulVec v₁)| := by
        have h1u : 0 < 1 + (evalExpPoly E₁ m).re := by linarith
        rw [hY1_m, abs_mul, abs_mul, abs_pow, abs_of_pos h1u]
        have : 0 < |c₁| := abs_pos.mpr hc₁_ne
        have : 0 < |ξ₁ r| ^ m := pow_pos (abs_pos.mpr hξ₁) m
        positivity
      have hp2 : 0 < |dotProduct u₂ (((Y₂ r) ^ m).mulVec v₂)| := by
        have h1v : 0 < 1 + (evalExpPoly E₂ m).re := by linarith
        rw [hY2_m, abs_mul, abs_mul, abs_pow, abs_of_pos h1v]
        have : 0 < |c₂| := abs_pos.mpr hc₂_ne
        have : 0 < |ξ₂ r| ^ m := pow_pos (abs_pos.mpr hξ₂) m
        positivity
      rw [Real.log_mul (Real.rpow_pos_of_pos hp1 _).ne' (Real.rpow_pos_of_pos hp2 _).ne',
        Real.log_rpow hp1, Real.log_rpow hp2] at hlog0
      have hlog1 : Real.log |dotProduct u₁ (((Y₁ r) ^ m).mulVec v₁)| =
          Real.log |c₁| + (m : ℝ) * Real.log |ξ₁ r| + Real.log (1 + (evalExpPoly E₁ m).re) := by
        rw [hY1_m, abs_mul, abs_mul, abs_pow, abs_of_pos (by linarith : 0 < 1 + (evalExpPoly E₁ m).re),
          Real.log_mul (mul_ne_zero (abs_pos.mpr hc₁_ne).ne' (pow_pos (abs_pos.mpr hξ₁) m).ne')
            (by linarith : 1 + (evalExpPoly E₁ m).re ≠ 0),
          Real.log_mul (abs_pos.mpr hc₁_ne).ne' (pow_pos (abs_pos.mpr hξ₁) m).ne',
          Real.log_pow]
      have hlog2 : Real.log |dotProduct u₂ (((Y₂ r) ^ m).mulVec v₂)| =
          Real.log |c₂| + (m : ℝ) * Real.log |ξ₂ r| + Real.log (1 + (evalExpPoly E₂ m).re) := by
        rw [hY2_m, abs_mul, abs_mul, abs_pow, abs_of_pos (by linarith : 0 < 1 + (evalExpPoly E₂ m).re),
          Real.log_mul (mul_ne_zero (abs_pos.mpr hc₂_ne).ne' (pow_pos (abs_pos.mpr hξ₂) m).ne')
            (by linarith : 1 + (evalExpPoly E₂ m).re ≠ 0),
          Real.log_mul (abs_pos.mpr hc₂_ne).ne' (pow_pos (abs_pos.mpr hξ₂) m).ne',
          Real.log_pow]
      rw [hlog1, hlog2] at hlog0
      linarith
    -- Extract slope = 0 and constant = 0 as m → ∞
    have hlog_u0 : Tendsto (fun m => Real.log (1 + (evalExpPoly E₁ m).re)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m => 1 + (evalExpPoly E₁ m).re) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add hE₁_tend
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hlog_v0 : Tendsto (fun m => Real.log (1 + (evalExpPoly E₂ m).re)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m => 1 + (evalExpPoly E₂ m).re) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add hE₂_tend
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hslope0 : (1 - s) * Real.log |ξ₁ r| + s * Real.log |ξ₂ r| = 0 := by
      have hinv0 : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have htend : Tendsto (fun m : ℕ =>
          -((1 - s) * Real.log |c₁| + s * Real.log |c₂|) * (m : ℝ)⁻¹ -
          ((1 - s) * Real.log (1 + (evalExpPoly E₁ m).re) +
            s * Real.log (1 + (evalExpPoly E₂ m).re)) * (m : ℝ)⁻¹) atTop (nhds 0) := by
        have h1 : Tendsto (fun m : ℕ => -((1 - s) * Real.log |c₁| + s * Real.log |c₂|) * (m : ℝ)⁻¹)
            atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hinv0
        have h2 : Tendsto (fun m : ℕ =>
            ((1 - s) * Real.log (1 + (evalExpPoly E₁ m).re) +
              s * Real.log (1 + (evalExpPoly E₂ m).re)) * (m : ℝ)⁻¹) atTop (nhds 0) := by
          have ha : Tendsto (fun m : ℕ =>
              (1 - s) * Real.log (1 + (evalExpPoly E₁ m).re) +
              s * Real.log (1 + (evalExpPoly E₂ m).re)) atTop (nhds 0) := by
            simpa using (tendsto_const_nhds.mul hlog_u0).add (tendsto_const_nhds.mul hlog_v0)
          simpa using ha.mul hinv0
        simpa using h1.sub h2
      have hconst_tend : Tendsto (fun _ : ℕ => (1 - s) * Real.log |ξ₁ r| + s * Real.log |ξ₂ r|)
          atTop (nhds 0) := by
        refine htend.congr' ?_
        filter_upwards [hlog_eq_all, Filter.eventually_ge_atTop 1] with m ⟨_, _, heq⟩ hm1
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm1)
        field_simp [hm0]
        linarith
      exact tendsto_nhds_unique tendsto_const_nhds hconst_tend
    have hconst0 : (1 - s) * Real.log |c₁| + s * Real.log |c₂| = 0 := by
      have htend : Tendsto (fun m : ℕ =>
          -((1 - s) * Real.log (1 + (evalExpPoly E₁ m).re) +
            s * Real.log (1 + (evalExpPoly E₂ m).re))) atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds.mul hlog_u0).add (tendsto_const_nhds.mul hlog_v0)).neg
      have hconst_tend : Tendsto (fun _ : ℕ => (1 - s) * Real.log |c₁| + s * Real.log |c₂|)
          atTop (nhds 0) := by
        refine htend.congr' ?_
        filter_upwards [hlog_eq_all] with m ⟨_, _, heq⟩
        rw [hslope0, mul_zero, add_zero] at heq; linarith
      exact tendsto_nhds_unique tendsto_const_nhds hconst_tend
    -- Apply expPoly_log_combo_zero to get E₁ = 0 ∧ E₂ = 0!
    have hE_zero_both : E₁ = 0 ∧ E₂ = 0 := by
      apply expPoly_log_combo_zero E₁ E₂ s hs0 hs1 hE₁_supp hE₂_supp hE₁_im hE₂_im
      filter_upwards [hlog_eq_all] with m ⟨hu1, hv1, heq⟩
      rw [hconst0, hslope0, mul_zero, add_zero, zero_add] at heq
      exact ⟨by linarith, by linarith, heq⟩
    have hrem₁ : ∀ m : ℕ, 1 ≤ m → dotProduct u₁ ((RY₁ ^ m).mulVec v₁) = 0 := by
      intro m hm
      have h1 := hE₁_re m hm
      rw [hE_zero_both.1, evalExpPoly_zero, Complex.zero_re, _root_.smul_pow,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
      have hnz : c₁⁻¹ * ((ξ₁ r)⁻¹) ^ m ≠ 0 := mul_ne_zero (inv_ne_zero hc₁_ne) (pow_ne_zero m (inv_ne_zero hξ₁))
      have : c₁⁻¹ * ((ξ₁ r)⁻¹) ^ m * dotProduct u₁ ((RY₁ ^ m).mulVec v₁) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hnz
    have hrem₂ : ∀ m : ℕ, 1 ≤ m → dotProduct u₂ ((RY₂ ^ m).mulVec v₂) = 0 := by
      intro m hm
      have h1 := hE₂_re m hm
      rw [hE_zero_both.2, evalExpPoly_zero, Complex.zero_re, _root_.smul_pow,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
      have hnz : c₂⁻¹ * ((ξ₂ r)⁻¹) ^ m ≠ 0 := mul_ne_zero (inv_ne_zero hc₂_ne) (pow_ne_zero m (inv_ne_zero hξ₂))
      have : c₂⁻¹ * ((ξ₂ r)⁻¹) ^ m * dotProduct u₂ ((RY₂ ^ m).mulVec v₂) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hnz
    have hsqY₁ := squaring_of_remainder_vanishes (Y₁ r) hdetY₁ (ξ₁ r) (qY₁ r) hξ₁ hfacY₁ hdomY₁ u₁ v₁ huv₁ hrem₁
    have hsqY₂ := squaring_of_remainder_vanishes (Y₂ r) hdetY₂ (ξ₂ r) (qY₂ r) hξ₂ hfacY₂ hdomY₂ u₂ v₂ huv₂ hrem₂
    constructor
    · simp only [Y₁, _root_.smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_pow] at hsqY₁
      have hnz : ((μ₁ ^ r)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (pow_ne_zero r hμ₁))
      exact mul_left_cancel₀ hnz hsqY₁
    · simp only [Y₂, _root_.smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_pow] at hsqY₂
      have hnz : ((μ₂ ^ r)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (pow_ne_zero r hμ₂))
      exact mul_left_cancel₀ hnz hsqY₂
  exact ⟨descend_squaring_from_powers A₁ B₁ hdetA₁ μ₁ q₁ hμ₁ hfac₁ hdom₁ v₁ u₁ hP₁_eq hAu₁
      (by filter_upwards [hev_sq] with r hr; exact hr.1),
    descend_squaring_from_powers A₂ B₂ hdetA₂ μ₂ q₂ hμ₂ hfac₂ hdom₂ v₂ u₂ hP₂_eq hAu₂
      (by filter_upwards [hev_sq] with r hr; exact hr.2)⟩

/-- Main theorem proving Ian Morris's MathOverflow 244854 conjecture. -/
private theorem main_proof :
    ∀ (d : ℕ), 2 ≤ d → ∀ (S : Subsemigroup (Matrix (Fin d) (Fin d) ℝ)),
    (∀ A ∈ S, A.det ≠ 0) → ∀ (t : ℝ), t ∈ Set.Ioo 0 1 →
    (∀ A ∈ S, ∀ B ∈ S,
      eigenvalueModulus (A * B) 0 * eigenvalueModulus (A * B) 1 ^ t =
        (eigenvalueModulus A 0 * eigenvalueModulus A 1 ^ t) *
        (eigenvalueModulus B 0 * eigenvalueModulus B 1 ^ t)) →
    ∀ A ∈ S, ∀ B ∈ S, ∀ i < 2,
      eigenvalueModulus (A * B) i = eigenvalueModulus A i * eigenvalueModulus B i := by
  classical
  intro d hd S hdet t ht hmul
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let φ : Matrix (Fin d) (Fin d) ℝ → ℝ := fun M =>
    eigenvalueModulus M 0 * eigenvalueModulus M 1 ^ t
  have hφ_pos : ∀ A ∈ S, 0 < φ A := by
    intro A hA
    have h0 := eigenvalueModulus_pos_of_det_ne_zero A (hdet A hA) (i := 0) (by omega)
    have h1 := eigenvalueModulus_pos_of_det_ne_zero A (hdet A hA) (i := 1) (by omega)
    exact mul_pos h0 (Real.rpow_pos_of_pos h1 t)
  -- Step 1: Rescale S into S_tilde where φ(M) = 1
  let cscale : Matrix (Fin d) (Fin d) ℝ → ℝ := fun A => (φ A) ^ (-(1 / (1 + t)))
  let rescale : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A => cscale A • A
  have hcscale_pos : ∀ A ∈ S, 0 < cscale A := fun A hA =>
    Real.rpow_pos_of_pos (hφ_pos A hA) _
  have hrescale_mul : ∀ A ∈ S, ∀ B ∈ S, rescale (A * B) = rescale A * rescale B := by
    intro A hA B hB
    have hcmul : cscale (A * B) = cscale A * cscale B := by
      dsimp only [cscale, φ]
      rw [hmul A hA B hB, Real.mul_rpow (hφ_pos A hA).le (hφ_pos B hB).le]
    simp only [rescale, hcmul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (cscale A)]
  let St : Set (Matrix (Fin d) (Fin d) ℝ) := rescale '' (S : Set _)
  have hSt_mul : ∀ M₁ ∈ St, ∀ M₂ ∈ St, M₁ * M₂ ∈ St := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A * B, S.mul_mem hA hB, hrescale_mul A hA B hB⟩
  have hSt_pow : ∀ M ∈ St, ∀ n : ℕ, 1 ≤ n → M ^ n ∈ St := by
    intro M hM n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    clear hn
    induction m with
    | zero => simpa using hM
    | succ m ih => rw [pow_succ]; exact hSt_mul _ ih _ hM
  have hSt_det : ∀ M ∈ St, M.det ≠ 0 := by
    rintro _ ⟨A, hA, rfl⟩
    simp only [rescale, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero d (hcscale_pos A hA).ne') (hdet A hA)
  have hSt_φ : ∀ M ∈ St, φ M = 1 := by
    rintro _ ⟨A, hA, rfl⟩
    have hc := hcscale_pos A hA
    simp only [φ, rescale, eigenvalueModulus_smul_pos A hc,
      Real.mul_rpow hc.le (eigenvalueModulus_pos_of_det_ne_zero A (hdet A hA) (i := 1) (by omega)).le]
    have hpow : cscale A * (cscale A) ^ t = (φ A)⁻¹ := by
      have h1 : cscale A * (cscale A) ^ t = (cscale A) ^ (1 + t) := by
        rw [Real.rpow_add hc, Real.rpow_one]
      rw [h1]
      simp only [cscale]
      rw [← Real.rpow_mul (hφ_pos A hA).le]
      have hneg : -(1 / (1 + t)) * (1 + t) = -1 := by
        have h1t : (1 : ℝ) + t ≠ 0 := by linarith
        field_simp [h1t]
      rw [hneg, Real.rpow_neg_one]
    calc cscale A * eigenvalueModulus A 0 * ((cscale A) ^ t * eigenvalueModulus A 1 ^ t)
        = (cscale A * (cscale A) ^ t) * φ A := by simp only [φ]; ring
      _ = (φ A)⁻¹ * φ A := by rw [hpow]
      _ = 1 := inv_mul_cancel₀ (hφ_pos A hA).ne'
  have hSt_bounds : ∀ M ∈ St,
      1 ≤ eigenvalueModulus M 0 ∧
      eigenvalueModulus M 1 = (eigenvalueModulus M 0) ^ (-(1 / t)) ∧
      eigenvalueModulus M 1 ≤ 1 := by
    intro M hM
    have h0pos := eigenvalueModulus_pos_of_det_ne_zero M (hSt_det M hM) (i := 0) (by omega)
    have h1pos := eigenvalueModulus_pos_of_det_ne_zero M (hSt_det M hM) (i := 1) (by omega)
    have hanti := eigenvalueModulus_antitone M (i := 0) (j := 1) (by omega) (by omega)
    have hφ1 := hSt_φ M hM
    have hge1 : 1 ≤ eigenvalueModulus M 0 := by
      by_contra hlt
      push Not at hlt
      have h1lt : eigenvalueModulus M 1 < 1 := lt_of_le_of_lt hanti hlt
      have hpow_lt : eigenvalueModulus M 1 ^ t < 1 := Real.rpow_lt_one h1pos.le h1lt ht0
      have hprod_lt : φ M < 1 := by
        dsimp only [φ]; nlinarith
      linarith
    have h1eq : eigenvalueModulus M 1 = (eigenvalueModulus M 0) ^ (-(1 / t)) := by
      have hpow_t : eigenvalueModulus M 1 ^ t = (eigenvalueModulus M 0)⁻¹ := by
        dsimp only [φ] at hφ1
        exact eq_inv_of_mul_eq_one_right (by linarith)
      calc eigenvalueModulus M 1
          = (eigenvalueModulus M 1 ^ t) ^ t⁻¹ := (Real.rpow_rpow_inv h1pos.le ht0.ne').symm
        _ = ((eigenvalueModulus M 0)⁻¹) ^ t⁻¹ := by rw [hpow_t]
        _ = (eigenvalueModulus M 0) ^ (-(1 / t)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul h0pos.le]; congr 1; ring
    have h1le1 : eigenvalueModulus M 1 ≤ 1 := by
      rw [h1eq]
      exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by
        have : 0 < 1 / t := by positivity
        linarith)
    exact ⟨hge1, h1eq, h1le1⟩
  -- Suffices to show eigenvalueModulus (M₁ * M₂) 0 = eigenvalueModulus M₁ 0 * eigenvalueModulus M₂ 0 on St!
  suffices hSt_mult : ∀ M₁ ∈ St, ∀ M₂ ∈ St,
      eigenvalueModulus (M₁ * M₂) 0 = eigenvalueModulus M₁ 0 * eigenvalueModulus M₂ 0 by
    intro A hA B hB i hi
    have h0AB : eigenvalueModulus (A * B) 0 = eigenvalueModulus A 0 * eigenvalueModulus B 0 := by
      have h1 := hSt_mult (rescale A) ⟨A, hA, rfl⟩ (rescale B) ⟨B, hB, rfl⟩
      rw [← hrescale_mul A hA B hB] at h1
      simp only [rescale, eigenvalueModulus_smul_pos (A * B) (hcscale_pos (A * B) (S.mul_mem hA hB)),
        eigenvalueModulus_smul_pos A (hcscale_pos A hA),
        eigenvalueModulus_smul_pos B (hcscale_pos B hB)] at h1
      have hcmul : cscale (A * B) = cscale A * cscale B := by
        simp only [cscale, φ] at *
        rw [hmul A hA B hB, Real.mul_rpow (hφ_pos A hA).le (hφ_pos B hB).le]
      rw [hcmul] at h1
      have hnz : cscale A * cscale B ≠ 0 := mul_ne_zero (hcscale_pos A hA).ne' (hcscale_pos B hB).ne'
      have h1' : (cscale A * cscale B) * eigenvalueModulus (A * B) 0 =
          (cscale A * cscale B) * (eigenvalueModulus A 0 * eigenvalueModulus B 0) := by linarith
      exact mul_left_cancel₀ hnz h1'
    interval_cases i
    · exact h0AB
    · have h0posA := eigenvalueModulus_pos_of_det_ne_zero A (hdet A hA) (i := 0) (by omega)
      have h0posB := eigenvalueModulus_pos_of_det_ne_zero B (hdet B hB) (i := 0) (by omega)
      have h1posAB := eigenvalueModulus_pos_of_det_ne_zero (A * B) (hdet (A * B) (S.mul_mem hA hB)) (i := 1) (by omega)
      have h1posA := eigenvalueModulus_pos_of_det_ne_zero A (hdet A hA) (i := 1) (by omega)
      have h1posB := eigenvalueModulus_pos_of_det_ne_zero B (hdet B hB) (i := 1) (by omega)
      have hmulAB := hmul A hA B hB
      rw [h0AB] at hmulAB
      have hpow_eq : eigenvalueModulus (A * B) 1 ^ t = (eigenvalueModulus A 1 * eigenvalueModulus B 1) ^ t := by
        rw [Real.mul_rpow h1posA.le h1posB.le]
        have hnz : eigenvalueModulus A 0 * eigenvalueModulus B 0 ≠ 0 := mul_ne_zero h0posA.ne' h0posB.ne'
        have h1' : (eigenvalueModulus A 0 * eigenvalueModulus B 0) * eigenvalueModulus (A * B) 1 ^ t =
            (eigenvalueModulus A 0 * eigenvalueModulus B 0) *
              (eigenvalueModulus A 1 ^ t * eigenvalueModulus B 1 ^ t) := by linarith
        exact mul_left_cancel₀ hnz h1'
      calc eigenvalueModulus (A * B) 1
          = (eigenvalueModulus (A * B) 1 ^ t) ^ t⁻¹ := (Real.rpow_rpow_inv h1posAB.le ht0.ne').symm
        _ = ((eigenvalueModulus A 1 * eigenvalueModulus B 1) ^ t) ^ t⁻¹ := by rw [hpow_eq]
        _ = eigenvalueModulus A 1 * eigenvalueModulus B 1 :=
            Real.rpow_rpow_inv (mul_nonneg h1posA.le h1posB.le) ht0.ne'
  -- Step 2: Case split on whether some M ∈ St has λ_0(M) > 1
  by_cases hall1 : ∀ M ∈ St, eigenvalueModulus M 0 = 1
  · intro M₁ hM₁ M₂ hM₂
    rw [hall1 (M₁ * M₂) (hSt_mul M₁ hM₁ M₂ hM₂), hall1 M₁ hM₁, hall1 M₂ hM₂, mul_one]
  push Not at hall1
  obtain ⟨M₀, hM₀, hM₀_ne1⟩ := hall1
  have hM₀_gt1 : 1 < eigenvalueModulus M₀ 0 :=
    lt_of_le_of_ne (hSt_bounds M₀ hM₀).1 (Ne.symm hM₀_ne1)
  -- Step 3: Pick A ∈ St with λ_0(A) > 1 minimizing mult2(A)
  let mult2 : Matrix (Fin d) (Fin d) ℝ → ℕ := fun M =>
    ((Finset.Ico 1 d).filter (fun j => eigenvalueModulus M j = eigenvalueModulus M 1)).card
  have hex_k : ∃ k : ℕ, ∃ M ∈ St, 1 < eigenvalueModulus M 0 ∧ mult2 M = k :=
    ⟨mult2 M₀, M₀, hM₀, hM₀_gt1, rfl⟩
  let k : ℕ := Nat.find hex_k
  obtain ⟨A, hA_St, hA_gt1, hA_mult⟩ := Nat.find_spec hex_k
  have hk_min : ∀ M ∈ St, 1 < eigenvalueModulus M 0 → k ≤ mult2 M := by
    intro M hM hgt
    exact Nat.find_min' hex_k ⟨M, hM, hgt, rfl⟩
  have hk_ge1 : 1 ≤ k := by
    dsimp only [k]; rw [← hA_mult]
    exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩
  have hk_le : k + 1 ≤ d := by
    have hle : mult2 A ≤ (Finset.Ico 1 d).card := Finset.card_filter_le _ _
    dsimp only [k]; rw [← hA_mult]
    rw [Nat.card_Ico] at hle
    omega
  set a : ℝ := eigenvalueModulus A 0
  have ha_gt1 : 1 < a := hA_gt1
  have ha_pos : 0 < a := lt_trans zero_lt_one ha_gt1
  have hA_lam1_eq : eigenvalueModulus A 1 = a ^ (-(1 / t)) := (hSt_bounds A hA_St).2.1
  have hA_lam1_lt1 : eigenvalueModulus A 1 < 1 := by
    rw [hA_lam1_eq]
    exact Real.rpow_lt_one_of_one_lt_of_neg ha_gt1 (by
      have : 0 < 1 / t := by positivity
      linarith)
  -- Helper: mult2 M = m implies λ_j M = λ_1 M for 1 ≤ j ≤ m and λ_j M < λ_1 M for m < j < d
  have hmult2_ge : ∀ M : Matrix (Fin d) (Fin d) ℝ, ∀ m : ℕ, m ≤ mult2 M →
      ∀ j : ℕ, 1 ≤ j → j ≤ m → eigenvalueModulus M j = eigenvalueModulus M 1 := by
    intro M m hm j hj1 hjm
    have hmd : m < d := by
      have hle : mult2 M ≤ (Finset.Ico 1 d).card := Finset.card_filter_le _ _
      rw [Nat.card_Ico] at hle; omega
    have hle1 : eigenvalueModulus M j ≤ eigenvalueModulus M 1 :=
      eigenvalueModulus_antitone M hj1 (by omega)
    by_contra hne
    have hlt : eigenvalueModulus M j < eigenvalueModulus M 1 := lt_of_le_of_ne hle1 hne
    have hsub : (Finset.Ico 1 d).filter (fun i => eigenvalueModulus M i = eigenvalueModulus M 1) ⊆
        Finset.Ico 1 j := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_Ico] at hi
      rw [Finset.mem_Ico]
      refine ⟨hi.1.1, ?_⟩
      by_contra hge
      push Not at hge
      have h1 := eigenvalueModulus_antitone M hge hi.1.2
      linarith [hi.2]
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    dsimp only [mult2] at hm
    omega
  have hA_below : ∀ j : ℕ, k + 1 ≤ j → j < d → eigenvalueModulus A j < eigenvalueModulus A 1 := by
    intro j hj hjd
    have hle1 : eigenvalueModulus A j ≤ eigenvalueModulus A 1 :=
      eigenvalueModulus_antitone A (by omega) hjd
    by_contra hnot
    push Not at hnot
    have heq1 : eigenvalueModulus A j = eigenvalueModulus A 1 := le_antisymm hle1 hnot
    have hsub : Finset.Ico 1 (k + 2) ⊆
        (Finset.Ico 1 d).filter (fun i => eigenvalueModulus A i = eigenvalueModulus A 1) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hi.1, by omega⟩, ?_⟩
      have hup := eigenvalueModulus_antitone A hi.1 (by omega)
      have hdn := eigenvalueModulus_antitone A (i := i) (j := j) (by omega) hjd
      linarith
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    dsimp only [mult2] at hA_mult
    omega
  -- Step 4: Nonempty SubIdx d (k + 1), s = t / k ∈ (0, 1), and sorted complex eigenvalues of A
  let I₀_set : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val < k + 1)
  have hI₀_card : I₀_set.card = k + 1 := by
    have hbij : I₀_set = Finset.univ.image (fun j : Fin (k + 1) => (⟨j.val, by omega⟩ : Fin d)) := by
      ext i; simp only [I₀_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_fin]
  let I₀ : SubIdx d (k + 1) := ⟨I₀_set, hI₀_card⟩
  have : Nonempty (SubIdx d (k + 1)) := ⟨I₀⟩
  let s : ℝ := t / (k : ℝ)
  have hs0 : 0 < s := div_pos ht0 (Nat.cast_pos.mpr hk_ge1)
  have hs1 : s < 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_ge1
    dsimp only [s]
    rw [div_lt_one (by linarith)]
    linarith
  -- Sort eigenvalues of A by decreasing modulus
  obtain ⟨μ_raw, hchar_raw, hcomp_raw⟩ := exists_eigs_charpoly_compound (A.map Complex.ofReal)
  let σ : Equiv.Perm (Fin d) := Tuple.sort (fun i : Fin d => OrderDual.toDual ‖μ_raw i‖)
  let lam_eig : Fin d → ℂ := μ_raw ∘ σ
  have hlam_char : (A.map Complex.ofReal).charpoly = ∏ i : Fin d, (X - C (lam_eig i)) := by
    rw [hchar_raw]
    exact (Equiv.prod_comp σ (fun i => X - C (μ_raw i))).symm
  have hlam_comp : ∀ r : ℕ, ((compound r A).map Complex.ofReal).charpoly =
      ∏ I : SubIdx d r, (X - C (∏ i ∈ I.1, lam_eig i)) := by
    intro r
    have hmap : (compound r A).map Complex.ofReal = compound r (A.map Complex.ofReal) :=
      compound_map Complex.ofRealHom r A
    rw [hmap, hcomp_raw r]
    let eSub : SubIdx d r ≃ SubIdx d r :=
      { toFun := fun I => ⟨I.1.map σ.toEmbedding, by simp [I.2]⟩
        invFun := fun I => ⟨I.1.map σ.symm.toEmbedding, by simp [I.2]⟩
        left_inv := fun I => by ext x; simp
        right_inv := fun I => by ext x; simp }
    rw [← Equiv.prod_comp eSub (fun I => X - C (∏ i ∈ I.1, μ_raw i))]
    apply Finset.prod_congr rfl; intro I _
    congr 2
    simp only [eSub, Equiv.coe_fn_mk, Finset.prod_map, Equiv.coe_toEmbedding, lam_eig, Function.comp_apply]
  have hlam_norm : ∀ i : Fin d, ‖lam_eig i‖ = eigenvalueModulus A i.val := by
    have hroots : (A.map Complex.ofReal).charpoly.roots = Finset.univ.val.map lam_eig := by
      rw [hlam_char, roots_prod_X_sub_C_univ]
    have hperm : ((A.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·) =
        List.ofFn (fun i : Fin d => ‖lam_eig i‖) := by
      apply list_eq_of_perm_of_pairwise_ge
      · have h1 : (((A.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·) : Multiset ℝ) =
            (A.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖) := Multiset.sort_eq _ _
        rw [← Multiset.coe_eq_coe, h1, hroots, Multiset.map_map]
        have h2 : (List.ofFn (fun i : Fin d => ‖lam_eig i‖) : Multiset ℝ) =
            Finset.univ.val.map (fun i => ‖lam_eig i‖) := by
          rw [List.ofFn_eq_map, ← Multiset.map_coe]
          rfl
        rw [h2]; rfl
      · exact Multiset.pairwise_sort _ _
      · rw [List.pairwise_iff_get]
        intro a b hab
        have hmono : Monotone (fun i : Fin d => OrderDual.toDual ‖lam_eig i‖) :=
          Tuple.monotone_sort (fun i : Fin d => OrderDual.toDual ‖μ_raw i‖)
        have hle : a.val ≤ b.val := le_of_lt hab
        have ha_lt : a.val < d := by simpa using a.isLt
        have hb_lt : b.val < d := by simpa using b.isLt
        have hcomp := hmono (show (⟨a.val, ha_lt⟩ : Fin d) ≤ ⟨b.val, hb_lt⟩ from hle)
        simpa [OrderDual.toDual_le_toDual] using hcomp
    intro i
    simp only [eigenvalueModulus, hperm]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  -- Unique dominant real eigenvalue of A and of compound (k + 1) A
  obtain ⟨μ₁, q₁, hμ₁, hμ₁_abs, hfac₁, hdom₁⟩ :=
    dominant_real_root_of_unique_max A lam_eig ⟨0, by omega⟩ hlam_char
      (by rw [hlam_norm]; exact ha_pos)
      (fun i hi => by
        rw [hlam_norm, hlam_norm]
        have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (fun h => hi (Fin.ext h))
        calc eigenvalueModulus A i.val ≤ eigenvalueModulus A 1 := eigenvalueModulus_antitone A hi1 i.isLt
          _ < 1 := hA_lam1_lt1
          _ < a := ha_gt1)
  have hμ₁_eq_a : |μ₁| = a := by rw [hμ₁_abs, hlam_norm]
  have hI₀_norm : ‖∏ i ∈ I₀.1, lam_eig i‖ = a * eigenvalueModulus A 1 ^ k := by
    rw [norm_prod]
    have h0mem : (⟨0, by omega⟩ : Fin d) ∈ I₀.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_succ k⟩
    rw [← Finset.mul_prod_erase _ _ h0mem, hlam_norm]
    congr 1
    have hall_eq : ∀ i ∈ I₀.1.erase ⟨0, by omega⟩, ‖lam_eig i‖ = eigenvalueModulus A 1 := by
      intro i hi
      rw [hlam_norm]
      have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hlt : i.val < k + 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
      exact hmult2_ge A k (by dsimp only [k]; rw [← hA_mult]) i.val
        (Nat.one_le_iff_ne_zero.mpr (fun h => hne (Fin.ext h))) (by omega)
    rw [Finset.prod_congr rfl hall_eq, Finset.prod_const, Finset.card_erase_of_mem h0mem, hI₀_card]
    simp
  obtain ⟨μ₂, q₂, hμ₂, hμ₂_abs, hfac₂, hdom₂⟩ :=
    dominant_real_root_of_unique_max (compound (k + 1) A) (fun I : SubIdx d (k + 1) => ∏ i ∈ I.1, lam_eig i) I₀
      (hlam_comp (k + 1))
      (by
        rw [hI₀_norm]
        exact mul_pos ha_pos (pow_pos (eigenvalueModulus_pos_of_det_ne_zero A (hSt_det A hA_St) (i := 1) (by omega)) k))
      (fun I hI => by
        rw [norm_prod, hI₀_norm]
        have hlam1_pos : 0 < eigenvalueModulus A 1 :=
          eigenvalueModulus_pos_of_det_ne_zero A (hSt_det A hA_St) (i := 1) (by omega)
        by_cases h0I : (⟨0, by omega⟩ : Fin d) ∈ I.1
        · have hne_set : I.1 ≠ I₀.1 := fun h => hI (Subtype.ext h)
          have hnot_sub : ¬ I.1 ⊆ I₀.1 := fun hsub =>
            hne_set (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, I₀.2]))
          obtain ⟨i_out, hi_out_I, hi_out_not⟩ := Finset.not_subset.mp hnot_sub
          have hi_out_ge : k + 1 ≤ i_out.val := by
            by_contra hlt; push Not at hlt
            exact hi_out_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hi_out_ne0 : i_out ≠ ⟨0, by omega⟩ := fun h => by simp [h] at hi_out_ge
          have hi_out_er : i_out ∈ I.1.erase ⟨0, by omega⟩ := Finset.mem_erase.mpr ⟨hi_out_ne0, hi_out_I⟩
          rw [← Finset.mul_prod_erase _ _ h0I, hlam_norm]
          apply mul_lt_mul_of_pos_left _ ha_pos
          rw [← Finset.mul_prod_erase _ _ hi_out_er]
          have hcard_rem : ((I.1.erase ⟨0, by omega⟩).erase i_out).card = k - 1 := by
            rw [Finset.card_erase_of_mem hi_out_er, Finset.card_erase_of_mem h0I, I.2]; omega
          have hprod_le : ∏ x ∈ (I.1.erase ⟨0, by omega⟩).erase i_out, ‖lam_eig x‖ ≤
              eigenvalueModulus A 1 ^ (k - 1) := by
            calc ∏ x ∈ (I.1.erase ⟨0, by omega⟩).erase i_out, ‖lam_eig x‖
                ≤ ∏ _x ∈ (I.1.erase ⟨0, by omega⟩).erase i_out, eigenvalueModulus A 1 := by
                  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                  intro x hx
                  rw [hlam_norm]
                  have hx0 : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
                  exact eigenvalueModulus_antitone A (Nat.one_le_iff_ne_zero.mpr (fun h => hx0 (Fin.ext h))) x.isLt
              _ = eigenvalueModulus A 1 ^ (k - 1) := by rw [Finset.prod_const, hcard_rem]
          have hlt_out : ‖lam_eig i_out‖ < eigenvalueModulus A 1 := by
            rw [hlam_norm]; exact hA_below i_out.val hi_out_ge i_out.isLt
          calc ‖lam_eig i_out‖ * ∏ x ∈ (I.1.erase ⟨0, by omega⟩).erase i_out, ‖lam_eig x‖
              ≤ ‖lam_eig i_out‖ * eigenvalueModulus A 1 ^ (k - 1) :=
                mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
            _ < eigenvalueModulus A 1 * eigenvalueModulus A 1 ^ (k - 1) :=
                mul_lt_mul_of_pos_right hlt_out (pow_pos hlam1_pos _)
            _ = eigenvalueModulus A 1 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
        · calc ∏ i ∈ I.1, ‖lam_eig i‖
              ≤ ∏ _i ∈ I.1, eigenvalueModulus A 1 := by
                apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                intro i hi
                rw [hlam_norm]
                have hi0 : i ≠ ⟨0, by omega⟩ := fun h => h0I (h ▸ hi)
                exact eigenvalueModulus_antitone A (Nat.one_le_iff_ne_zero.mpr (fun h => hi0 (Fin.ext h))) i.isLt
            _ = eigenvalueModulus A 1 * eigenvalueModulus A 1 ^ k := by
                rw [Finset.prod_const, I.2, pow_succ']
            _ < a * eigenvalueModulus A 1 ^ k :=
                mul_lt_mul_of_pos_right (lt_trans hA_lam1_lt1 ha_gt1) (pow_pos hlam1_pos k))
  have hcomb_pow : ∀ x : ℝ, 0 < x → x * (x ^ (-(1 / t))) ^ k = x ^ (1 - 1 / s) := by
    intro x hx
    calc x * (x ^ (-(1 / t))) ^ k
        = x ^ (1 : ℝ) * x ^ (-(1 / t) * (k : ℝ)) := by
          rw [Real.rpow_one, ← Real.rpow_natCast (x ^ (-(1 / t))), ← Real.rpow_mul hx.le]
      _ = x ^ (1 + -(1 / t) * (k : ℝ)) := (Real.rpow_add hx _ _).symm
      _ = x ^ (1 - 1 / s) := by
          congr 1; dsimp only [s]
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [ht0.ne', hk0]; ring
  have hμ₂_eq : |μ₂| = a ^ (1 - 1 / s) := by
    rw [hμ₂_abs, hI₀_norm, hA_lam1_eq]
    exact hcomb_pow a ha_pos
  have hμ_bal : |μ₁| ^ (1 - s) * |μ₂| ^ s = 1 := by
    rw [hμ₁_eq_a, hμ₂_eq, ← Real.rpow_mul ha_pos.le, ← Real.rpow_add ha_pos]
    have hexp : (1 - s) + (1 - 1 / s) * s = 0 := by field_simp [hs0.ne']; ring
    rw [hexp, Real.rpow_zero]
  -- Rank-1 spectral decompositions of A and compound (k + 1) A
  have hdec₁ := rank_one_spectral_decomp A μ₁ q₁ hμ₁ hfac₁ hdom₁
  have hdec₂ := rank_one_spectral_decomp (compound (k + 1) A) μ₂ q₂ hμ₂ hfac₂ hdom₂
  set P₁ := (q₁.eval μ₁)⁻¹ • Polynomial.aeval A q₁
  set R₁ := A * (1 - P₁)
  set P₂ := (q₂.eval μ₂)⁻¹ • Polynomial.aeval (compound (k + 1) A) q₂
  set R₂ := compound (k + 1) A * (1 - P₂)
  obtain ⟨v₁, u₁, huv₁, hP₁_eq, hAv₁, hAu₁⟩ := hdec₁.2.2.2.2.2.2.2.2.1
  obtain ⟨v₂, u₂, huv₂, hP₂_eq, hAv₂, hAu₂⟩ := hdec₂.2.2.2.2.2.2.2.2.1
  -- Step 5: Lemma 1 — for all W ∈ St, u₁ ⬝ᵥ (W *ᵥ v₁) ≠ 0
  have hcharpoly_eval_det : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (z : ℂ),
      M.charpoly.eval z = (z • (1 : Matrix (Fin d) (Fin d) ℂ) - M).det := by
    intro M z
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    by_cases h : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, h]
  have hR₁_spec_lt1 : ∀ z ∈ (R₁.map Complex.ofReal).charpoly.roots, ‖z‖ < 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hroot : (R₁.map Complex.ofReal).charpoly.eval z = 0 := Polynomial.isRoot_of_mem_roots hz
      have hdet0 : (z • (1 : Matrix (Fin d) (Fin d) ℂ) - R₁.map Complex.ofReal).det = 0 := by
        rw [← hcharpoly_eval_det]; exact hroot
      obtain ⟨w, hw0, hRw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hRw_eq : (R₁.map Complex.ofReal).mulVec w = z • w := by
        have h1 : z • w - (R₁.map Complex.ofReal).mulVec w = 0 := by
          simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hRw
        exact (sub_eq_zero.mp h1).symm
      have hP₁R₁C : P₁.map Complex.ofReal * R₁.map Complex.ofReal = 0 := by
        have h1 : (P₁ * R₁).map Complex.ofReal = P₁.map Complex.ofReal * R₁.map Complex.ofReal := by
          ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
        rw [← h1, hdec₁.2.2.2.2.1]; simp
      have hPw : (P₁.map Complex.ofReal).mulVec w = 0 := by
        have h1 : z • (P₁.map Complex.ofReal).mulVec w = 0 := by
          rw [← Matrix.mulVec_smul, ← hRw_eq, Matrix.mulVec_mulVec, hP₁R₁C, Matrix.zero_mulVec]
        exact (smul_eq_zero.mp h1).resolve_left hz0
      have hAw : (A.map Complex.ofReal).mulVec w = z • w := by
        have hsplitC : A.map Complex.ofReal = (μ₁ : ℂ) • P₁.map Complex.ofReal + R₁.map Complex.ofReal := by
          ext i j
          have := congrFun (congrFun hdec₁.2.2.2.2.2.2.1 i) j
          simpa [Matrix.map_apply] using congrArg Complex.ofReal this
        rw [hsplitC, Matrix.add_mulVec, Matrix.smul_mulVec, hPw, smul_zero, zero_add, hRw_eq]
      have hdetA0 : (z • (1 : Matrix (Fin d) (Fin d) ℂ) - A.map Complex.ofReal).det = 0 := by
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        refine ⟨w, hw0, ?_⟩
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hAw]
      have hzA : z ∈ (A.map Complex.ofReal).charpoly.roots := by
        rw [Polynomial.mem_roots (A.map Complex.ofReal).charpoly_monic.ne_zero, Polynomial.IsRoot.def,
          hcharpoly_eval_det]
        exact hdetA0
      rw [hlam_char, roots_prod_X_sub_C_univ, Multiset.mem_map] at hzA
      obtain ⟨i, _, rfl⟩ := hzA
      have hlt_a : ‖lam_eig i‖ < a := by
        rw [← hμ₁_eq_a]; exact hdec₁.2.2.2.2.2.2.2.2.2.1 (lam_eig i) hz
      have hi_ne0 : i ≠ ⟨0, by omega⟩ := fun h => by
        rw [h, hlam_norm] at hlt_a; exact lt_irrefl _ hlt_a
      rw [hlam_norm]
      exact lt_of_le_of_lt (eigenvalueModulus_antitone A (Nat.one_le_iff_ne_zero.mpr (fun h => hi_ne0 (Fin.ext h))) i.isLt) hA_lam1_lt1
  have hu₁Wv₁_ne : ∀ W ∈ St, dotProduct u₁ (W.mulVec v₁) ≠ 0 := by
    intro W hW hzero
    -- Show every charpoly coeff k < d of (A^n * W) tends to 0
    have hcoeff_zero : ∀ r : ℕ, 1 ≤ r → r ≤ d →
        Tendsto (fun n : ℕ => ((A ^ n * W).map Complex.ofReal).charpoly.coeff (d - r)) atTop (nhds 0) := by
      intro r hr1 hrd
      rcases eq_or_lt_of_le hr1 with rfl | hr2
      · -- r = 1: coeff (d - 1) = - trace (A^n * W) = - trace (R₁^n * W) → 0
        have hR₁_zero := matrix_pow_tendsto_zero (R₁.map Complex.ofReal) hR₁_spec_lt1
        have hrew : ∀ n : ℕ, 1 ≤ n →
            ((A ^ n * W).map Complex.ofReal).charpoly.coeff (d - 1) =
              - ∑ i : Fin d, ∑ j : Fin d, (((R₁.map Complex.ofReal) ^ n) i j) * (W j i : ℂ) := by
          intro n hn
          rw [coeff_charpoly_eq_trace_compound (A ^ n * W) le_rfl (by omega), pow_one]
          have htr_c1 : (compound 1 (A ^ n * W)).trace = (A ^ n * W).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, compound]
            have heq : ∑ I : SubIdx d 1,
                ((A ^ n * W).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2)).det =
                ∑ i : Fin d, (A ^ n * W) i i := by
              refine Finset.sum_bij (fun I _ => I.1.orderEmbOfFin I.2 ⟨0, by omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun I₁ _ I₂ _ h => by
                  apply Subtype.ext; ext x
                  have h1 : I₁.1 = {I₁.1.orderEmbOfFin I₁.2 ⟨0, by omega⟩} := by
                    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp I₁.2
                    have hmem : I₁.1.orderEmbOfFin I₁.2 ⟨0, by omega⟩ ∈ I₁.1 :=
                      Finset.orderEmbOfFin_mem I₁.1 I₁.2 ⟨0, by omega⟩
                    have hma : I₁.1.orderEmbOfFin I₁.2 ⟨0, by omega⟩ = a :=
                      Finset.mem_singleton.mp (ha ▸ hmem)
                    exact ha.trans (congrArg (fun z => ({z} : Finset (Fin d))) hma.symm)
                  have h2 : I₂.1 = {I₂.1.orderEmbOfFin I₂.2 ⟨0, by omega⟩} := by
                    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp I₂.2
                    have hmem : I₂.1.orderEmbOfFin I₂.2 ⟨0, by omega⟩ ∈ I₂.1 :=
                      Finset.orderEmbOfFin_mem I₂.1 I₂.2 ⟨0, by omega⟩
                    have hma : I₂.1.orderEmbOfFin I₂.2 ⟨0, by omega⟩ = a :=
                      Finset.mem_singleton.mp (ha ▸ hmem)
                    exact ha.trans (congrArg (fun z => ({z} : Finset (Fin d))) hma.symm)
                  rw [h1, h2, h])
                (fun i _ => ⟨⟨{i}, Finset.card_singleton i⟩, Finset.mem_univ _, by
                  have hmem := Finset.orderEmbOfFin_mem ({i} : Finset (Fin d)) (Finset.card_singleton i) ⟨0, by omega⟩
                  exact Finset.mem_singleton.mp hmem⟩)
                (fun I _ => by simp)
            exact heq
          rw [htr_c1, hdec₁.2.2.2.2.2.2.2.1 n hn, add_mul, Matrix.smul_mul, Matrix.trace_add,
            Matrix.trace_smul, smul_eq_mul]
          have hP₁W_tr : (P₁ * W).trace = 0 := by
            rw [hP₁_eq]
            have : (Matrix.vecMulVec v₁ u₁ * W).trace = dotProduct u₁ (W.mulVec v₁) := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
                dotProduct, Matrix.mulVec, Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _; ring
            rw [this, hzero]
          rw [hP₁W_tr, mul_zero, zero_add]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum,
            Complex.ofReal_mul, neg_mul, one_mul]
          congr 1
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          have hpow : (R₁ ^ n).map Complex.ofReal = (R₁.map Complex.ofReal) ^ n :=
            Matrix.map_pow R₁ Complex.ofRealHom n
          have hij : ((R₁ ^ n) i j : ℂ) = ((R₁.map Complex.ofReal) ^ n) i j := by rw [← hpow]; rfl
          rw [hij]
        have hlim : Tendsto (fun n : ℕ =>
            - ∑ i : Fin d, ∑ j : Fin d, (((R₁.map Complex.ofReal) ^ n) i j) * (W j i : ℂ))
            atTop (nhds 0) := by
          have h0 : (0 : ℂ) = - ∑ _i : Fin d, ∑ _j : Fin d, (0 : ℂ) * (W _j _i : ℂ) := by simp
          rw [h0]
          exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
            (hR₁_zero i j).mul tendsto_const_nhds).neg
        exact hlim.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hrew n hn).symm)
      · -- 2 ≤ r ≤ d: spectralRad (compound r A) ≤ a * lam_1(A) < 1, so (compound r A)^n → 0!
        have : Nonempty (SubIdx d r) := by
          let s_r : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val < r)
          have hcard : s_r.card = r := by
            have hbij : s_r = Finset.univ.image (fun j : Fin r => (⟨j.val, by omega⟩ : Fin d)) := by
              ext i; simp only [s_r, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
              · rintro ⟨j, rfl⟩; exact j.isLt
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
              Finset.card_fin]
          exact ⟨⟨s_r, hcard⟩⟩
        have hspec_lt1 : ∀ z ∈ ((compound r A).map Complex.ofReal).charpoly.roots, ‖z‖ < 1 := by
          rw [← spectralRad_lt_iff (compound r A), spectralRad_compound A hr1 hrd]
          let j₀ : Fin r := ⟨0, by omega⟩
          let j₁ : Fin r := ⟨1, by omega⟩
          have h0mem : j₀ ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
          have h1mem : j₁ ∈ (Finset.univ : Finset (Fin r)).erase j₀ :=
            Finset.mem_erase.mpr ⟨by intro h; simp [j₀, j₁, Fin.ext_iff] at h, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ h0mem, ← Finset.mul_prod_erase _ _ h1mem]
          have hrest_le1 : ∏ j ∈ ((Finset.univ : Finset (Fin r)).erase j₀).erase j₁,
              eigenvalueModulus A j.val ≤ 1 := by
            calc ∏ j ∈ ((Finset.univ : Finset (Fin r)).erase j₀).erase j₁, eigenvalueModulus A j.val
                ≤ ∏ _j ∈ ((Finset.univ : Finset (Fin r)).erase j₀).erase j₁, (1 : ℝ) := by
                  apply Finset.prod_le_prod (fun j _ =>
                    (eigenvalueModulus_pos_of_det_ne_zero A (hSt_det A hA_St) (by omega)).le)
                  intro j hj
                  have hj0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
                  exact le_trans (eigenvalueModulus_antitone A (Nat.one_le_iff_ne_zero.mpr (fun h => hj0 (Fin.ext h))) (by omega)) hA_lam1_lt1.le
              _ = 1 := by simp
          have h01_lt1 : a * eigenvalueModulus A 1 < 1 := by
            rw [hA_lam1_eq]
            have hmul_a : a * a ^ (-(1 / t)) = a ^ (1 + -(1 / t)) := by
              calc a * a ^ (-(1 / t)) = a ^ (1 : ℝ) * a ^ (-(1 / t)) := by rw [Real.rpow_one]
                _ = a ^ (1 + -(1 / t)) := (Real.rpow_add ha_pos _ _).symm
            rw [hmul_a]
            exact Real.rpow_lt_one_of_one_lt_of_neg ha_gt1 (by
              have : 1 < 1 / t := (one_lt_div ht0).mpr ht1; linarith)
          calc eigenvalueModulus A j₀.val * (eigenvalueModulus A j₁.val *
                ∏ j ∈ ((Finset.univ : Finset (Fin r)).erase j₀).erase j₁, eigenvalueModulus A j.val)
              = (a * eigenvalueModulus A 1) *
                ∏ j ∈ ((Finset.univ : Finset (Fin r)).erase j₀).erase j₁, eigenvalueModulus A j.val := by
                simp only [j₀, j₁, a]; ring
            _ ≤ (a * eigenvalueModulus A 1) * 1 :=
                mul_le_mul_of_nonneg_left hrest_le1 (mul_nonneg ha_pos.le
                  (eigenvalueModulus_pos_of_det_ne_zero A (hSt_det A hA_St) (i := 1) (by omega)).le)
            _ < 1 := by linarith
        have hcomp_zero := matrix_pow_tendsto_zero ((compound r A).map Complex.ofReal) hspec_lt1
        have hrew : ∀ n : ℕ,
            ((A ^ n * W).map Complex.ofReal).charpoly.coeff (d - r) =
              (-1 : ℂ) ^ r * ∑ I : SubIdx d r, ∑ J : SubIdx d r,
                ((((compound r A).map Complex.ofReal) ^ n) I J) * ((compound r W) J I : ℂ) := by
          intro n
          rw [coeff_charpoly_eq_trace_compound (A ^ n * W) hr1 hrd, compound_mul, compound_pow]
          congr 1
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum,
            Complex.ofReal_mul]
          apply Finset.sum_congr rfl; intro I _
          apply Finset.sum_congr rfl; intro J _
          have hpow : ((compound r A) ^ n).map Complex.ofReal = ((compound r A).map Complex.ofReal) ^ n :=
            Matrix.map_pow (compound r A) Complex.ofRealHom n
          have hij : (((compound r A) ^ n) I J : ℂ) = (((compound r A).map Complex.ofReal) ^ n) I J := by
            rw [← hpow]; rfl
          rw [hij]
        simp_rw [hrew]
        have h0 : (0 : ℂ) = (-1 : ℂ) ^ r * ∑ _I : SubIdx d r, ∑ _J : SubIdx d r,
            (0 : ℂ) * ((compound r W) _J _I : ℂ) := by simp
        rw [h0]
        exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ =>
          (hcomp_zero I J).mul tendsto_const_nhds)
    have hsum_zero : Tendsto (fun n : ℕ =>
        ∑ m ∈ Finset.range d, ‖((A ^ n * W).map Complex.ofReal).charpoly.coeff m‖) atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ _m ∈ Finset.range d, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun m hm => ?_
      have hmd : m < d := Finset.mem_range.mp hm
      have heq : d - (d - m) = m := Nat.sub_sub_self hmd.le
      rw [← heq]
      exact tendsto_zero_iff_norm_tendsto_zero.mp (hcoeff_zero (d - m) (by omega) (by omega))
    obtain ⟨n, hn1, hlt1⟩ :=
      ((Filter.eventually_ge_atTop 1).and ((tendsto_order.mp hsum_zero).2 1 zero_lt_one)).exists
    have hAW_St : A ^ n * W ∈ St := hSt_mul _ (hSt_pow A hA_St n hn1) W hW
    have hAW_ge1 : 1 ≤ spectralRad (A ^ n * W) := (hSt_bounds _ hAW_St).1
    obtain ⟨z, hz_mem, hz_norm⟩ := exists_root_norm_eq_spectralRad (A ^ n * W)
    have hz_ge1 : 1 ≤ ‖z‖ := by rw [hz_norm]; exact hAW_ge1
    have hbound := root_norm_le_sum_coeffs (N := d) (A ^ n * W |>.map Complex.ofReal).charpoly_monic
      (by simp [Matrix.charpoly_natDegree_eq_dim]) (Polynomial.isRoot_of_mem_roots hz_mem) hz_ge1
    linarith
  -- Step 6: Compound power law on St: |u₁ ⬝ᵥ (W *ᵥ v₁)|^(1-s) * |u₂ ⬝ᵥ (C_{k+1} W *ᵥ v₂)|^s = 1
  have hcomp_law : ∀ W ∈ St,
      |dotProduct u₁ (W.mulVec v₁)| ^ (1 - s) *
        |dotProduct u₂ ((compound (k + 1) W).mulVec v₂)| ^ s = 1 := by
    intro W hW
    let Y₁ : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => (μ₁ ^ n)⁻¹ • (A ^ n * W)
    let Y₂ : ℕ → Matrix (SubIdx d (k + 1)) (SubIdx d (k + 1)) ℝ :=
      fun n => (μ₂ ^ n)⁻¹ • ((compound (k + 1) A) ^ n * compound (k + 1) W)
    have hY₁_conv : ∀ i j, Tendsto (fun n => Y₁ n i j) atTop
        (nhds (Matrix.vecMulVec v₁ (W.transpose.mulVec u₁) i j)) := by
      intro i j
      have hrew : ∀ n, Y₁ n i j = ∑ m : Fin d, (((μ₁ ^ n)⁻¹ • A ^ n) i m) * W m j := by
        intro n; simp only [Y₁, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _; ring
      have hlim : Matrix.vecMulVec v₁ (W.transpose.mulVec u₁) i j = ∑ m : Fin d, P₁ i m * W m j := by
        simp only [hP₁_eq, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _; ring
      simp_rw [hrew]; rw [hlim]
      exact tendsto_finsetSum _ fun m _ => (hdec₁.2.2.2.2.2.2.2.2.2.2 i m).mul tendsto_const_nhds
    have hY₂_conv : ∀ I J, Tendsto (fun n => Y₂ n I J) atTop
        (nhds (Matrix.vecMulVec v₂ ((compound (k + 1) W).transpose.mulVec u₂) I J)) := by
      intro I J
      have hrew : ∀ n, Y₂ n I J = ∑ K : SubIdx d (k + 1),
          (((μ₂ ^ n)⁻¹ • (compound (k + 1) A) ^ n) I K) * compound (k + 1) W K J := by
        intro n; simp only [Y₂, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro K _; ring
      have hlim : Matrix.vecMulVec v₂ ((compound (k + 1) W).transpose.mulVec u₂) I J =
          ∑ K : SubIdx d (k + 1), P₂ I K * compound (k + 1) W K J := by
        simp only [hP₂_eq, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.mul_sum]
        apply Finset.sum_congr rfl; intro K _; ring
      simp_rw [hrew]; rw [hlim]
      exact tendsto_finsetSum _ fun K _ => (hdec₂.2.2.2.2.2.2.2.2.2.2 I K).mul tendsto_const_nhds
    have hdot₁ : dotProduct (W.transpose.mulVec u₁) v₁ = dotProduct u₁ (W.mulVec v₁) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    have hdot₂ : dotProduct ((compound (k + 1) W).transpose.mulVec u₂) v₂ =
        dotProduct u₂ ((compound (k + 1) W).mulVec v₂) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro I _; apply Finset.sum_congr rfl; intro J _; ring
    have hlim₁ : Tendsto (fun n => spectralRad (Y₁ n)) atTop (nhds |dotProduct u₁ (W.mulVec v₁)|) := by
      simpa [hdot₁] using (vieta_single_dominant_root Y₁ v₁ (W.transpose.mulVec u₁) hY₁_conv).1
    have hlim₂ : Tendsto (fun n => spectralRad (Y₂ n)) atTop
        (nhds |dotProduct u₂ ((compound (k + 1) W).mulVec v₂)|) := by
      simpa [hdot₂] using (vieta_single_dominant_root Y₂ v₂ ((compound (k + 1) W).transpose.mulVec u₂) hY₂_conv).1
    have hlim_prod : Tendsto (fun n => spectralRad (Y₁ n) ^ (1 - s) * spectralRad (Y₂ n) ^ s)
        atTop (nhds (|dotProduct u₁ (W.mulVec v₁)| ^ (1 - s) *
          |dotProduct u₂ ((compound (k + 1) W).mulVec v₂)| ^ s)) :=
      (hlim₁.rpow_const (Or.inr (by linarith))).mul (hlim₂.rpow_const (Or.inr hs0.le))
    -- Show spectralRad (Y₁ n)^(1-s) * spectralRad (Y₂ n)^s = 1 for all large n
    have hgt1_ev : ∀ᶠ n : ℕ in atTop, 1 < eigenvalueModulus (A ^ n * W) 0 := by
      have hpos_lim : 0 < |dotProduct u₁ (W.mulVec v₁)| := abs_pos.mpr (hu₁Wv₁_ne W hW)
      have hinf : Tendsto (fun n : ℕ => a ^ n * spectralRad (Y₁ n)) atTop atTop :=
        Tendsto.atTop_mul_pos hpos_lim (tendsto_pow_atTop_atTop_of_one_lt ha_gt1) hlim₁
      filter_upwards [(tendsto_atTop.mp hinf) 2] with n hn
      have hsr : spectralRad (Y₁ n) = (a ^ n)⁻¹ * eigenvalueModulus (A ^ n * W) 0 := by
        simp only [Y₁, spectralRad_smul, abs_inv, abs_pow, hμ₁_eq_a, eigenvalueModulus_eq_spectralRad]
      rw [hsr, ← mul_assoc, mul_inv_cancel₀ (pow_pos ha_pos n).ne', one_mul] at hn
      linarith
    have hev_eq1 : ∀ᶠ n : ℕ in atTop, spectralRad (Y₁ n) ^ (1 - s) * spectralRad (Y₂ n) ^ s = 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1, hgt1_ev] with n hn1 hgt1
      have hAW_St : A ^ n * W ∈ St := hSt_mul _ (hSt_pow A hA_St n hn1) W hW
      have hk_le_AW : k ≤ mult2 (A ^ n * W) := hk_min (A ^ n * W) hAW_St hgt1
      have hsr2 : spectralRad (compound (k + 1) (A ^ n * W)) =
          eigenvalueModulus (A ^ n * W) 0 ^ (1 - 1 / s) := by
        rw [spectralRad_compound (A ^ n * W) (by omega) hk_le]
        have h0mem : (⟨0, by omega⟩ : Fin (k + 1)) ∈ (Finset.univ : Finset (Fin (k + 1))) := Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ h0mem]
        have hall : ∀ j ∈ (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin (k + 1))),
            eigenvalueModulus (A ^ n * W) j.val = eigenvalueModulus (A ^ n * W) 1 := by
          intro j hj
          have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
          exact hmult2_ge (A ^ n * W) k hk_le_AW j.val (Nat.one_le_iff_ne_zero.mpr (fun h => hj0 (Fin.ext h))) (by omega)
        rw [Finset.prod_congr rfl hall, Finset.prod_const, Finset.card_erase_of_mem h0mem,
          Finset.card_fin]
        simp only [Nat.add_sub_cancel]
        have hpos0 : 0 < eigenvalueModulus (A ^ n * W) 0 := lt_trans zero_lt_one hgt1
        rw [(hSt_bounds _ hAW_St).2.1]
        exact hcomb_pow _ hpos0
      have hY1_sr : spectralRad (Y₁ n) = (|μ₁| ^ n)⁻¹ * eigenvalueModulus (A ^ n * W) 0 := by
        simp only [Y₁, spectralRad_smul, abs_inv, abs_pow, eigenvalueModulus_eq_spectralRad]
      have hY2_sr : spectralRad (Y₂ n) = (|μ₂| ^ n)⁻¹ * spectralRad (compound (k + 1) (A ^ n * W)) := by
        simp only [Y₂, spectralRad_smul, abs_inv, abs_pow, compound_mul, compound_pow]
      rw [hY1_sr, hY2_sr, hsr2,
        Real.mul_rpow (by positivity) (by linarith),
        Real.mul_rpow (by positivity) (by positivity)]
      have hbal_n : ((|μ₁| ^ n)⁻¹) ^ (1 - s) * ((|μ₂| ^ n)⁻¹) ^ s = 1 := by
        rw [Real.inv_rpow (by positivity), Real.inv_rpow (by positivity), ← mul_inv, inv_eq_one,
          ← Real.rpow_natCast |μ₁|, ← Real.rpow_natCast |μ₂|,
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
          mul_comm (n : ℝ), mul_comm (n : ℝ),
          Real.rpow_mul (abs_nonneg _), Real.rpow_mul (abs_nonneg _),
          ← Real.mul_rpow (by positivity) (by positivity), hμ_bal, Real.one_rpow]
      have hAW_bal : eigenvalueModulus (A ^ n * W) 0 ^ (1 - s) *
          (eigenvalueModulus (A ^ n * W) 0 ^ (1 - 1 / s)) ^ s = 1 := by
        have hpos0 : 0 < eigenvalueModulus (A ^ n * W) 0 := lt_trans zero_lt_one hgt1
        rw [← Real.rpow_mul hpos0.le, ← Real.rpow_add hpos0]
        have hexp : (1 - s) + (1 - 1 / s) * s = 0 := by field_simp [hs0.ne']; ring
        rw [hexp, Real.rpow_zero]
      calc ((|μ₁| ^ n)⁻¹) ^ (1 - s) * eigenvalueModulus (A ^ n * W) 0 ^ (1 - s) *
            (((|μ₂| ^ n)⁻¹) ^ s * (eigenvalueModulus (A ^ n * W) 0 ^ (1 - 1 / s)) ^ s)
          = (((|μ₁| ^ n)⁻¹) ^ (1 - s) * ((|μ₂| ^ n)⁻¹) ^ s) *
            (eigenvalueModulus (A ^ n * W) 0 ^ (1 - s) *
              (eigenvalueModulus (A ^ n * W) 0 ^ (1 - 1 / s)) ^ s) := by ring
        _ = 1 * 1 := by rw [hbal_n, hAW_bal]
        _ = 1 := one_mul 1
    exact tendsto_nhds_unique hlim_prod (tendsto_const_nhds.congr' (by filter_upwards [hev_eq1] with n hn; exact hn.symm))
  have hu₂Wv₂_ne : ∀ W ∈ St, dotProduct u₂ ((compound (k + 1) W).mulVec v₂) ≠ 0 := by
    intro W hW h0
    have h1 := hcomp_law W hW
    rw [h0, abs_zero, Real.zero_rpow hs0.ne', mul_zero] at h1
    norm_num at h1
  -- Step 7: Squaring identity on St -> |u₁ ⬝ᵥ (B *ᵥ v₁)| = eigenvalueModulus B 0 for ALL B ∈ St!
  have hsq_all : ∀ B ∈ St,
      dotProduct u₁ ((B ^ 2).mulVec v₁) = (dotProduct u₁ (B.mulVec v₁)) ^ 2 ∧
      dotProduct u₂ (((compound (k + 1) B) ^ 2).mulVec v₂) =
        (dotProduct u₂ ((compound (k + 1) B).mulVec v₂)) ^ 2 := by
    intro B hB
    apply scalar_power_law_forces_squaring A B (compound (k + 1) A) (compound (k + 1) B)
      (hSt_det A hA_St) (hSt_det B hB)
      (det_compound_ne_zero A (hSt_det A hA_St)) (det_compound_ne_zero B (hSt_det B hB))
      μ₁ q₁ hμ₁ hfac₁ hdom₁ μ₂ q₂ hμ₂ hfac₂ hdom₂
      v₁ u₁ huv₁ hP₁_eq hAv₁ hAu₁ v₂ u₂ huv₂ hP₂_eq hAv₂ hAu₂
      s hs0 hs1 hμ_bal (hu₁Wv₁_ne B hB) (hu₂Wv₂_ne B hB)
    intro r m hr hm
    have hW_St : (A ^ r * B) ^ m ∈ St := hSt_pow _ (hSt_mul _ (hSt_pow A hA_St r hr) B hB) m hm
    have hcomp_eq : ((compound (k + 1) A) ^ r * compound (k + 1) B) ^ m =
        compound (k + 1) ((A ^ r * B) ^ m) := by
      rw [compound_pow, compound_mul, compound_pow]
    rw [hcomp_eq]
    exact hcomp_law _ hW_St
  have hdot_eq_lam0 : ∀ B ∈ St, |dotProduct u₁ (B.mulVec v₁)| = eigenvalueModulus B 0 := by
    intro B hB
    have hpow1 : ∀ p : ℕ, dotProduct u₁ ((B ^ (2 ^ p)).mulVec v₁) = (dotProduct u₁ (B.mulVec v₁)) ^ (2 ^ p) := by
      intro p; induction p with
      | zero => simp
      | succ p ih =>
        have hBp : B ^ (2 ^ p) ∈ St := hSt_pow B hB (2 ^ p) (Nat.one_le_two_pow)
        have h2 : B ^ (2 ^ (p + 1)) = (B ^ (2 ^ p)) ^ 2 := by rw [← pow_mul, pow_succ]
        rw [h2, (hsq_all _ hBp).1, ih, ← pow_mul, pow_succ]
    have hpow2 : ∀ p : ℕ,
        dotProduct u₂ (((compound (k + 1) B) ^ (2 ^ p)).mulVec v₂) =
          (dotProduct u₂ ((compound (k + 1) B).mulVec v₂)) ^ (2 ^ p) := by
      intro p; induction p with
      | zero => simp
      | succ p ih =>
        have hBp : B ^ (2 ^ p) ∈ St := hSt_pow B hB (2 ^ p) (Nat.one_le_two_pow)
        have h2 : (compound (k + 1) B) ^ (2 ^ (p + 1)) = (compound (k + 1) (B ^ (2 ^ p))) ^ 2 := by
          rw [compound_pow, ← pow_mul, pow_succ]
        rw [h2, (hsq_all _ hBp).2, compound_pow, ih, ← pow_mul, pow_succ]
    have hle1 : |dotProduct u₁ (B.mulVec v₁)| ≤ eigenvalueModulus B 0 :=
      dot_pow_le_spectralRad B u₁ v₁ _ hpow1
    have hle2 : |dotProduct u₂ ((compound (k + 1) B).mulVec v₂)| ≤
        eigenvalueModulus B 0 ^ (1 - 1 / s) := by
      have h1 := dot_pow_le_spectralRad (compound (k + 1) B) u₂ v₂ _ hpow2
      refine h1.trans ?_
      rw [spectralRad_compound B (by omega) hk_le]
      have h0mem : (⟨0, by omega⟩ : Fin (k + 1)) ∈ (Finset.univ : Finset (Fin (k + 1))) := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ h0mem]
      have hprod_le : ∏ j ∈ (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin (k + 1))),
          eigenvalueModulus B j.val ≤ eigenvalueModulus B 1 ^ k := by
        calc ∏ j ∈ (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin (k + 1))), eigenvalueModulus B j.val
            ≤ ∏ _j ∈ (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin (k + 1))), eigenvalueModulus B 1 := by
              apply Finset.prod_le_prod (fun j _ =>
                (eigenvalueModulus_pos_of_det_ne_zero B (hSt_det B hB) (by omega)).le)
              intro j hj
              have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
              exact eigenvalueModulus_antitone B (Nat.one_le_iff_ne_zero.mpr (fun h => hj0 (Fin.ext h))) (by omega)
          _ = eigenvalueModulus B 1 ^ k := by
              rw [Finset.prod_const, Finset.card_erase_of_mem h0mem, Finset.card_fin]; simp
      have hpos0 := eigenvalueModulus_pos_of_det_ne_zero B (hSt_det B hB) (i := 0) (by omega)
      calc eigenvalueModulus B 0 * ∏ j ∈ (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin (k + 1))),
              eigenvalueModulus B j.val
          ≤ eigenvalueModulus B 0 * eigenvalueModulus B 1 ^ k :=
            mul_le_mul_of_nonneg_left hprod_le hpos0.le
        _ = eigenvalueModulus B 0 ^ (1 - 1 / s) := by
            rw [(hSt_bounds B hB).2.1]
            exact hcomb_pow _ hpos0
    -- Squeeze!
    by_contra hne
    have hlt1 : |dotProduct u₁ (B.mulVec v₁)| < eigenvalueModulus B 0 := lt_of_le_of_ne hle1 hne
    have hpos_d1 : 0 < |dotProduct u₁ (B.mulVec v₁)| := abs_pos.mpr (hu₁Wv₁_ne B hB)
    have hpos_d2 : 0 < |dotProduct u₂ ((compound (k + 1) B).mulVec v₂)| := abs_pos.mpr (hu₂Wv₂_ne B hB)
    have hpos0 := eigenvalueModulus_pos_of_det_ne_zero B (hSt_det B hB) (i := 0) (by omega)
    have hr1 : |dotProduct u₁ (B.mulVec v₁)| ^ (1 - s) < eigenvalueModulus B 0 ^ (1 - s) :=
      Real.rpow_lt_rpow (abs_nonneg _) hlt1 (by linarith)
    have hr2 : |dotProduct u₂ ((compound (k + 1) B).mulVec v₂)| ^ s ≤
        (eigenvalueModulus B 0 ^ (1 - 1 / s)) ^ s :=
      Real.rpow_le_rpow (abs_nonneg _) hle2 hs0.le
    have hbal_B : eigenvalueModulus B 0 ^ (1 - s) * (eigenvalueModulus B 0 ^ (1 - 1 / s)) ^ s = 1 := by
      rw [← Real.rpow_mul hpos0.le, ← Real.rpow_add hpos0]
      have hexp : (1 - s) + (1 - 1 / s) * s = 0 := by field_simp [hs0.ne']; ring
      rw [hexp, Real.rpow_zero]
    have hlt_prod : |dotProduct u₁ (B.mulVec v₁)| ^ (1 - s) *
        |dotProduct u₂ ((compound (k + 1) B).mulVec v₂)| ^ s < 1 := by
      calc |dotProduct u₁ (B.mulVec v₁)| ^ (1 - s) *
            |dotProduct u₂ ((compound (k + 1) B).mulVec v₂)| ^ s
          < eigenvalueModulus B 0 ^ (1 - s) *
            |dotProduct u₂ ((compound (k + 1) B).mulVec v₂)| ^ s :=
            mul_lt_mul_of_pos_right hr1 (Real.rpow_pos_of_pos hpos_d2 s)
        _ ≤ eigenvalueModulus B 0 ^ (1 - s) * (eigenvalueModulus B 0 ^ (1 - 1 / s)) ^ s :=
            mul_le_mul_of_nonneg_left hr2 (Real.rpow_pos_of_pos hpos0 _).le
        _ = 1 := hbal_B
    linarith [hcomp_law B hB]
  -- Step 8: 4-line finish via B * A^n * C vs A^n * (C * B)!
  have hlam0_comm : ∀ X Y : Matrix (Fin d) (Fin d) ℝ,
      eigenvalueModulus (X * Y) 0 = eigenvalueModulus (Y * X) 0 := by
    intro X Y
    simp only [eigenvalueModulus]
    have hch : ((X * Y).map Complex.ofReal).charpoly = ((Y * X).map Complex.ofReal).charpoly := by
      rw [charpoly_map_ofReal, charpoly_map_ofReal, Matrix.charpoly_mul_comm]
    rw [hch]
  intro B hB C hC
  have hlim_L : Tendsto (fun n : ℕ => eigenvalueModulus (B * A ^ n * C) 0 / a ^ n)
      atTop (nhds (eigenvalueModulus B 0 * eigenvalueModulus C 0)) := by
    have hrew : ∀ n : ℕ, 1 ≤ n →
        eigenvalueModulus (B * A ^ n * C) 0 / a ^ n =
          |dotProduct u₁ ((B * ((μ₁ ^ n)⁻¹ • A ^ n) * C).mulVec v₁)| := by
      intro n hn
      have hM : B * A ^ n * C ∈ St := hSt_mul _ (hSt_mul B hB _ (hSt_pow A hA_St n hn)) C hC
      rw [← hdot_eq_lam0 _ hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, abs_mul, abs_inv, abs_pow, hμ₁_eq_a, div_eq_inv_mul]
    have hconv : Tendsto (fun n : ℕ => |dotProduct u₁ ((B * ((μ₁ ^ n)⁻¹ • A ^ n) * C).mulVec v₁)|)
        atTop (nhds |dotProduct u₁ ((B * P₁ * C).mulVec v₁)|) := by
      apply Tendsto.abs
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun j _ => (tendsto_finsetSum _ fun l _ =>
          (tendsto_finsetSum _ fun m _ =>
            tendsto_const_nhds.mul (hdec₁.2.2.2.2.2.2.2.2.2.2 m l)).mul tendsto_const_nhds).mul
          tendsto_const_nhds)
    have hlim_val : |dotProduct u₁ ((B * P₁ * C).mulVec v₁)| =
        eigenvalueModulus B 0 * eigenvalueModulus C 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hPC : P₁.mulVec (C.mulVec v₁) = (dotProduct u₁ (C.mulVec v₁)) • v₁ := by
        ext i; simp only [hP₁_eq, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hPC, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul,
        hdot_eq_lam0 B hB, hdot_eq_lam0 C hC, mul_comm]
    rw [hlim_val] at hconv
    exact hconv.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hrew n hn).symm)
  have hlim_R : Tendsto (fun n : ℕ => eigenvalueModulus (B * A ^ n * C) 0 / a ^ n)
      atTop (nhds (eigenvalueModulus (B * C) 0)) := by
    have hrew : ∀ n : ℕ, 1 ≤ n →
        eigenvalueModulus (B * A ^ n * C) 0 / a ^ n =
          |dotProduct u₁ ((((μ₁ ^ n)⁻¹ • A ^ n) * (C * B)).mulVec v₁)| := by
      intro n hn
      have hM : A ^ n * (C * B) ∈ St := hSt_mul _ (hSt_pow A hA_St n hn) _ (hSt_mul C hC B hB)
      have hcomm : eigenvalueModulus (B * A ^ n * C) 0 = eigenvalueModulus (A ^ n * (C * B)) 0 := by
        rw [Matrix.mul_assoc, hlam0_comm B (A ^ n * C), Matrix.mul_assoc]
      rw [hcomm, ← hdot_eq_lam0 _ hM, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, abs_mul, abs_inv, abs_pow, hμ₁_eq_a, div_eq_inv_mul]
    have hconv : Tendsto (fun n : ℕ => |dotProduct u₁ ((((μ₁ ^ n)⁻¹ • A ^ n) * (C * B)).mulVec v₁)|)
        atTop (nhds |dotProduct u₁ ((P₁ * (C * B)).mulVec v₁)|) := by
      apply Tendsto.abs
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun j _ => (tendsto_finsetSum _ fun l _ =>
          (hdec₁.2.2.2.2.2.2.2.2.2.2 i l).mul tendsto_const_nhds).mul tendsto_const_nhds)
    have hlim_val : |dotProduct u₁ ((P₁ * (C * B)).mulVec v₁)| = eigenvalueModulus (B * C) 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hPCB : P₁.mulVec ((C * B).mulVec v₁) = (dotProduct u₁ ((C * B).mulVec v₁)) • v₁ := by
        ext i; simp only [hP₁_eq, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hPCB, dotProduct_smul, smul_eq_mul, huv₁, mul_one,
        hdot_eq_lam0 (C * B) (hSt_mul C hC B hB), hlam0_comm C B]
    rw [hlim_val] at hconv
    exact hconv.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hrew n hn).symm)
  exact tendsto_nhds_unique hlim_R hlim_L

end Mo244854Proof

theorem OMA.solution : type_of% @OMA.S_mo_244854.main := Mo244854Proof.main_proof
