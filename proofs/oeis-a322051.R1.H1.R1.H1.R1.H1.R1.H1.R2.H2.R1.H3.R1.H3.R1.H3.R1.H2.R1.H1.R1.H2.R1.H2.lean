import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377897
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387420

/-!
# Exact 7-level horizontal frontier occupancy at `3 * 2^m` and `7 * 2^m`

Proves `H2` of `R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1` for all `m >= 4`:
for every `0 < b < 2 * 2^m` and `0 <= 2*a - b <= 6`, establishes the exact 7-level closed-form
occupancy predicate `occ` simultaneously on the downward `3 * 2^m` horizontal frontier
`(4 * 2^m + a, 2 * 2^m - b)` and on both halves `(12 * 2^m + a, 2 * 2^m + b)` and
`(12 * 2^m + a, 2 * 2^m - b)` of the `7 * 2^m` horizontal frontier.
-/

namespace KnightMismatch
open OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1

lemma reverse_step {a c : ℤ × ℤ} (h : c ∈ nbrs a) : a ∈ nbrs c := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub c a]
  rcases (knight_mem _).mp h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma parent_new {t : ℕ} {c a : ℤ × ℤ}
    (hc : c ∈ gen (t+2) \ gen (t+1))
    (ha : a ∈ gen (t+1)) (hn : c ∈ nbrs a) :
    a ∈ gen (t+1) \ gen t := by
  refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
  intro old
  have hca : a ∈ nbrs c := reverse_step hn
  have hu := one_nbr hc
  have he : ((nbrs c).filter (fun d => d ∈ gen t)) =
      ((nbrs c).filter (fun d => d ∈ gen (t+1))) := by
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hu
    have hab : a ∈ ({b} : Finset (ℤ × ℤ)) := by
      rw [← hb]
      exact Finset.mem_filter.mpr ⟨hca, ha⟩
    have e := Finset.mem_singleton.mp hab
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hx1,hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx1, gen_mono t hx2⟩
    · rw [hb, ← e]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hca,old⟩)
  have hv := (Finset.mem_sdiff.mp hc).2
  apply hv
  rw [mem_gen_succ]
  exact Or.inr ⟨⟨a,old,hn⟩, fun h => hv (gen_mono t h), by rw [he]; exact hu⟩


end KnightMismatch

namespace KnightBits

abbrev Cell := Int × Int
def steps : List Cell := [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]


open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

def Box (r : ℤ) (p : Cell) : Prop :=
  -r ≤ p.1 ∧ p.1 ≤ r ∧ -r ≤ p.2 ∧ p.2 ≤ r

lemma widen {a b : ℤ} {p : Cell} (h : Box a p) (le : a ≤ b) : Box b p := by
  unfold Box at *
  omega

lemma offset {p : Cell} {r : ℤ} (h : Box r p) {a : Cell} (ha : a ∈ steps) :
    Box (r+2) (p+a) := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at ha
  unfold Box at *
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

lemma adj (p : Cell) : (steps.map (p + ·)).toFinset = nbrs p := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, nbrs, Finset.mem_image, knight_mem,
    steps, List.mem_cons, List.not_mem_nil, or_false]

lemma birth_iff (t : ℕ) (p : Cell) : p ∈ gen (t+1) ↔ p ∈ gen t ∨
    ((nbrs p).filter (fun c => c ∈ gen t)).card = 1 := by
  rw [mem_gen_succ]
  constructor
  · exact fun h => h.imp_right (fun k => k.2.2)
  · rintro (ho|hc)
    · exact Or.inl ho
    by_cases ho : p ∈ gen t
    · exact Or.inl ho
    refine Or.inr ⟨?_,ho,hc⟩
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    have hx : a ∈ (nbrs p).filter (fun c => c ∈ gen t) := by rw [ha]; simp
    obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hx
    exact ⟨a,hg,KnightMismatch.reverse_step hp⟩

lemma single (x i : ℕ) : (1 <<< x : ℕ).testBit i = true ↔ x = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

lemma extent {t : ℕ} {p : Cell} (hp : p ∈ gen t) : Box (2*(t : ℤ)) p := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    unfold Box
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a,ha,hn⟩,_⟩
    · exact widen (ih hp) (by omega)
    rw [← adj, List.mem_toFinset, List.mem_map] at hn
    obtain ⟨b,hb,rfl⟩ := hn
    exact widen (offset (ih ha) hb) (by omega)


def tip (s : ℕ) : Cell := (2 * (s : ℤ), (s : ℤ))
def front (s : ℕ) := gen s \ gen (s-1)

lemma sum_bound {t : ℕ} {p : Cell} (hp : p ∈ gen t) :
    p.1 + p.2 ≤ 3 * (t : ℤ) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a,ha,hn⟩,_⟩
    · have := ih hp
      omega
    have := ih ha
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

lemma tip_live (t : ℕ) : tip t ∈ gen t := by
  induction t with
  | zero => simp [tip, gen]
  | succ t ih =>
    apply (birth_iff _ _).mpr
    right
    apply Finset.card_eq_one.mpr
    refine ⟨tip t, ?_⟩
    ext p
    rw [Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hp⟩
      have he := extent hp
      have hs := sum_bound hp
      unfold Box at he
      rw [mem_nbrs'] at hn
      dsimp only [tip] at hn ⊢
      rcases hn with h|h|h|h|h|h|h|h <;> apply Prod.ext <;> omega
    · rintro rfl
      refine ⟨?_, ih⟩
      rw [mem_nbrs']
      dsimp only [tip]
      omega

lemma gen_le {u v : ℕ} (h : u ≤ v) : gen u ⊆ gen v := by
  induction v, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ v _ ih => exact Finset.Subset.trans ih (gen_mono v)


end KnightBits

/- Time zero is a genuine birth for the recurrence. The finite difference
   front 0 is empty because subtraction on naturals saturates. -/
namespace KnightBits
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

def Born (t : ℕ) (p : Cell) : Prop := p ∈ gen t ∧ ∀ u < t, p ∉ gen u

lemma born_zero {p : Cell} : Born 0 p ↔ p = (0,0) := by
  simp [Born, gen]

lemma born_front {t : ℕ} {p : Cell} (ht : 0 < t) : Born t p ↔ p ∈ front t := by
  unfold Born front
  rw [Finset.mem_sdiff]
  exact and_congr_right fun _ =>
    ⟨fun h => h _ (by omega), fun h u hu h' => h (gen_le (by omega : u ≤ t-1) h')⟩

lemma exists_born {t : ℕ} {p : Cell} (h : p ∈ gen t) : ∃ u ≤ t, Born u p := by
  induction t with
  | zero => exact ⟨0, le_rfl, h, fun u hu => by omega⟩
  | succ t ih =>
    by_cases h' : p ∈ gen t
    · obtain ⟨u,hu,hb⟩ := ih h'
      exact ⟨u,by omega,hb⟩
    · exact ⟨t+1, le_rfl, h, fun u hu h'' => h' (gen_le (by omega : u ≤ t) h'')⟩

lemma born_parent {t : ℕ} {p q : Cell} (h : Born (t+1) p) (hn : q ∈ nbrs p)
    (hq : q ∈ gen t) : Born t q := by
  cases t with
  | zero => exact ⟨hq,fun u hu => by omega⟩
  | succ t =>
    exact (born_front (by omega)).mpr
      (KnightMismatch.parent_new ((born_front (by omega)).mp h) hq
        (KnightMismatch.reverse_step hn))

lemma born_parity {t : ℕ} {p : Cell} (h : Born t p) :
    (p.1+p.2)%2 = (t:ℤ)%2 := by
  induction t generalizing p with
  | zero =>
    rw [born_zero] at h
    subst p
    decide
  | succ t ih =>
    have one := one_nbr (t := t) ((born_front (by omega)).mp h)
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp one
    have hh : q ∈ (nbrs p).filter (fun a => a ∈ gen t) := by rw [hq]; simp
    obtain ⟨hn,ha⟩ := Finset.mem_filter.mp hh
    have hp := ih (born_parent h hn ha)
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

end KnightBits

/- On the two fastest facets only the two extreme moves can contribute.
   Their exclusive-or rule gives the binary Pascal row. -/
namespace KnightPascal
open KnightBits OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

/-- Every bit of the index `i` also occurs in the time `t`. -/
def Mask (t i : ℕ) : Prop := i &&& t = i

/-- Leading ordinate, measured from the positive extreme of the facet. -/
def Row (t : ℕ) (Y : ℤ) : Prop := ∃ i : ℕ, Mask t i ∧ Y = (t : ℤ) - 2 * i

lemma Mask.le {t i : ℕ} (h : Mask t i) : i ≤ t := by
  unfold Mask at h
  exact h ▸ (Nat.and_le_right (n := i) (m := t))

lemma mask_zero (t : ℕ) : Mask t 0 := by simp [Mask]
lemma mask_self (t : ℕ) : Mask t t := by simp [Mask]

/-- Split both integers at an arbitrary bit. -/
lemma mask_parts (n t i : ℕ) :
    Mask t i ↔ Mask (t % 2^n) (i % 2^n) ∧ Mask (t / 2^n) (i / 2^n) := by
  unfold Mask
  rw [← Nat.and_mod_two_pow, ← Nat.and_div_two_pow]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    have h := Nat.mod_add_div (i &&& t) (2^n)
    rw [h₁, h₂, Nat.mod_add_div] at h
    exact h.symm

lemma mask_choose (t i : ℕ) : Mask t i ↔ t.choose i % 2 = 1 := by
  induction i using Nat.strong_induction_on generalizing t with
  | h i ih =>
    by_cases hi : i = 0
    · simp [hi, mask_zero]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := t) (k := i)
    change t.choose i % 2 = _ at h
    rw [mask_parts 1, pow_one, ih (i / 2) (by omega), h]
    rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;>
      rcases Nat.mod_two_eq_zero_or_one i with hj|hj <;>
      simp [ht, hj, Mask]

lemma row_index (t i : ℕ) : Row t (t - 2 * (i : ℤ)) ↔ Mask t i := by
  constructor
  · rintro ⟨j, hj, he⟩
    rwa [show i = j by omega]
  · exact fun h => ⟨i,h,rfl⟩

lemma row_step (t : ℕ) (Y : ℤ) :
    Row (t+1) Y ↔ ¬ (Row t (Y-1) ↔ Row t (Y+1)) := by
  by_cases h : ∃ i : ℕ, Y = ((t+1 : ℕ) : ℤ) - 2 * i
  · obtain ⟨i, hi⟩ := h
    have hp : Y - 1 = (t : ℤ) - 2 * i := by omega
    rw [hp, row_index]
    cases i with
    | zero =>
      have hq : ¬ Row t (Y+1) := by rintro ⟨j,_,hj⟩; omega
      rw [hi, row_index]
      simp [mask_zero]
      simpa [hi] using hq
    | succ i =>
      have hq : Y + 1 = (t : ℤ) - 2 * i := by omega
      rw [hq, row_index, hi, row_index, mask_choose, mask_choose, mask_choose, Nat.choose_succ_succ, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one (t.choose i) with ha|ha <;>
        rcases Nat.mod_two_eq_zero_or_one (t.choose i.succ) with hb|hb <;>
        simp [ha, hb, Nat.succ_eq_add_one] at *
  · have hs : ¬ Row (t+1) Y := by rintro ⟨i,_,hi⟩; exact h ⟨i,hi⟩
    have hp : ¬ Row t (Y-1) := by rintro ⟨i,_,hi⟩; exact h ⟨i,by omega⟩
    have hq : ¬ Row t (Y+1) := by rintro ⟨i,_,hi⟩; exact h ⟨i+1,by omega⟩
    tauto

private lemma two_slots {p a b : Cell} {t : ℕ} (old : p ∉ gen t)
    (ha : a ∈ nbrs p) (hb : b ∈ nbrs p) (hne : a ≠ b)
    (only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b) :
    p ∈ gen (t+1) ↔ ¬ (a ∈ gen t ↔ b ∈ gen t) := by
  rw [birth_iff, or_iff_right old, Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq⟩ h
    have hmem := (hq q).mpr rfl
    have hab : a ∈ gen t ∧ b ∈ gen t := by
      rcases only q hmem.1 hmem.2 with rfl|rfl
      · exact ⟨hmem.2,h.mp hmem.2⟩
      · exact ⟨h.mpr hmem.2,hmem.2⟩
    exact hne (((hq a).mp ⟨ha,hab.1⟩).trans ((hq b).mp ⟨hb,hab.2⟩).symm)
  · intro h
    by_cases h₁ : a ∈ gen t
    · refine ⟨a, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with ha'|rfl
        · exact ha'
        exact (h (iff_of_true h₁ hq.2)).elim
      · rintro rfl
        exact ⟨ha,h₁⟩
    · have h₂ : b ∈ gen t := by
        by_contra h₂
        exact h (iff_of_false h₁ h₂)
      refine ⟨b, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with rfl|hb'
        · exact (h₁ hq.2).elim
        exact hb'
      · rintro rfl
        exact ⟨hb,h₂⟩

lemma row_zero (Y : ℤ) : Row 0 Y ↔ Y = 0 := by
  constructor
  · rintro ⟨i, hi, he⟩
    have := hi.le
    omega
  · rintro rfl
    exact ⟨0, mask_zero 0, by omega⟩

/-- The whole vertical leading column, with both signs of the ordinate. -/
theorem vertical {t : ℕ} {p : Cell} (h : p.1 = 2 * (t : ℤ)) :
    p ∈ gen t ↔ Row t p.2 := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton, row_zero, Prod.ext_iff]
    omega
  | succ t ih =>
    let a : Cell := (p.1 - 2, p.2 - 1)
    let b : Cell := (p.1 - 2, p.2 + 1)
    have old : p ∉ gen t := by
      intro hp
      have he := extent hp
      unfold Box at he
      omega
    have only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b := by
      intro q hq hg
      have he := extent hg
      unfold Box at he
      rw [mem_nbrs'] at hq
      simp only [Prod.ext_iff, a, b]
      omega
    have ha : a ∈ nbrs p := by rw [mem_nbrs']; dsimp only [a]; omega
    have hb : b ∈ nbrs p := by rw [mem_nbrs']; dsimp only [b]; omega
    have hne : a ≠ b := by
      intro he
      have := congrArg Prod.snd he
      dsimp only [a,b] at this
      omega
    rw [two_slots old ha hb hne only, ih (p := a) (by dsimp only [a]; omega),
      ih (p := b) (by dsimp only [b]; omega), row_step]

/-- The leading diagonal, using the coordinate difference as ordinate. -/
theorem diagonal {t : ℕ} {p : Cell} (h : p.1 + p.2 = 3 * (t : ℤ)) :
    p ∈ gen t ↔ Row t (p.1 - p.2) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton, row_zero, Prod.ext_iff]
    omega
  | succ t ih =>
    let a : Cell := (p.1 - 2, p.2 - 1)
    let b : Cell := (p.1 - 1, p.2 - 2)
    have old : p ∉ gen t := by intro hp; have := sum_bound hp; omega
    have only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b := by
      intro q hq hg
      have := sum_bound hg
      rw [mem_nbrs'] at hq
      simp only [Prod.ext_iff, a, b]
      omega
    have ha : a ∈ nbrs p := by rw [mem_nbrs']; dsimp only [a]; omega
    have hb : b ∈ nbrs p := by rw [mem_nbrs']; dsimp only [b]; omega
    have hne : a ≠ b := by
      intro he
      have := congrArg Prod.snd he
      dsimp only [a,b] at this
      omega
    rw [two_slots old ha hb hne only, ih (p := a) (by dsimp only [a]; omega),
      ih (p := b) (by dsimp only [b]; omega), row_step,
      show a.1 - a.2 = p.1 - p.2 - 1 by dsimp only [a]; omega,
      show b.1 - b.2 = p.1 - p.2 + 1 by dsimp only [b]; omega]

lemma Row.bounds {t : ℕ} {Y : ℤ} (h : Row t Y) : -(t : ℤ) ≤ Y ∧ Y ≤ (t : ℤ) := by
  obtain ⟨i, hi, _⟩ := h
  have := hi.le
  omega

lemma row_neg (t : ℕ) (Y : ℤ) : Row t (-Y) ↔ Row t Y := by
  rw [← vertical (p := (2 * (t : ℤ), -Y)) rfl,
      ← vertical (p := (2 * (t : ℤ), Y)) rfl, gen_ny]

lemma row_one (Y : ℤ) : Row 1 Y ↔ Y = 1 ∨ Y = -1 := by
  rw [row_step, row_zero, row_zero]
  omega

lemma mask_low {n t i : ℕ} (hi : i < 2^n) : Mask t i ↔ Mask (t % 2^n) i := by
  rw [mask_parts n, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, and_iff_left (mask_zero _)]

lemma mask_periodic {n t t' i : ℕ} (hi : i < 2^n) (h : t % 2^n = t' % 2^n) :
    Mask t i ↔ Mask t' i := by
  rw [mask_low hi, h, ← mask_low hi]

lemma mask_block {n b j : ℕ} (hb : b < 2^n) (hj : j < 2^n) (a i : ℕ) :
    Mask (2^n * a + b) (2^n * i + j) ↔ Mask b j ∧ Mask a i := by
  have h : 0 < (2 : ℕ)^n := by positivity
  rw [mask_parts n, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hj, Nat.mul_add_div h, Nat.mul_add_div h, Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hj, add_zero, add_zero]

/-- Factor a Pascal row at an arbitrary binary boundary. -/
lemma row_block {n b : ℕ} (hb : b < 2^n) (a : ℕ) (Y : ℤ) :
    Row (2^n * a + b) Y ↔ ∃ Z : ℤ, Row a Z ∧ Row b (Y - 2^n * Z) := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨i,j,hj,rfl⟩ : ∃ i j : ℕ, j < 2^n ∧ k = 2^n * i + j :=
      ⟨k / 2^n, k % 2^n, Nat.mod_lt _ (by positivity), (Nat.div_add_mod k _).symm⟩
    obtain ⟨hl,hh⟩ := (mask_block hb hj a i).mp hk
    refine ⟨(a : ℤ) - 2 * i, ⟨i,hh,rfl⟩, j,hl,?_⟩
    push_cast
    ring
  · rintro ⟨Z,⟨i,hi,rfl⟩,j,hj,he⟩
    refine ⟨2^n * i + j, (mask_block hb (hj.le.trans_lt hb) a i).mpr ⟨hj,hi⟩,?_⟩
    push_cast
    linear_combination he

theorem row_mul (n t : ℕ) (Y : ℤ) :
    Row (2^n * t) Y ↔ ∃ Z : ℤ, Row t Z ∧ Y = 2^n * Z := by
  simpa only [add_zero, row_zero, sub_eq_zero] using
    row_block (show 0 < (2 : ℕ)^n by positivity) t Y

theorem row_split {n t : ℕ} (ht : t < 2^n) (Y : ℤ) :
    Row (2^n + t) Y ↔ Row t (Y - (2 : ℤ)^n) ∨ Row t (Y + (2 : ℤ)^n) := by
  simpa [row_one, or_and_right, exists_or] using row_block ht 1 Y

theorem row_pow (n : ℕ) (Y : ℤ) :
    Row (2^n) Y ↔ Y = (2 : ℤ)^n ∨ Y = -(2 : ℤ)^n := by
  simpa [row_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    row_split (show 0 < (2 : ℕ)^n by positivity) Y

lemma mask_full (n i : ℕ) : Mask (2^n - 1) i ↔ i < 2^n := by
  constructor
  · intro h
    have := h.le
    have : 0 < (2 : ℕ)^n := by positivity
    omega
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow

theorem row_full (n : ℕ) (Y : ℤ) :
    Row (2^n - 1) Y ↔ -((2 : ℤ)^n - 1) ≤ Y ∧ Y ≤ (2 : ℤ)^n - 1 ∧
      Y % 2 = ((2 : ℤ)^n - 1) % 2 := by
  have hp : 1 ≤ (2 : ℕ)^n := Nat.one_le_two_pow
  have hc : ((2^n - 1 : ℕ) : ℤ) = (2 : ℤ)^n - 1 := by
    rw [Nat.cast_sub hp]
    push_cast
    rfl
  constructor
  · intro h
    have := h.bounds
    obtain ⟨i,_,he⟩ := h
    omega
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(((2 : ℤ)^n - 1 - Y) / 2).toNat, (mask_full _ _).mpr ?_, ?_⟩ <;> omega

/-- At a dyadic multiple the leading points occupy a single lattice of
    spacing twice the period. -/
theorem row_sparse {n t : ℕ} {Y : ℤ} (ht : 2^n ∣ t) (h : Row t Y) :
    ∃ j : ℕ, Y = (t : ℤ) - 2 * (2 : ℤ)^n * j := by
  obtain ⟨a,rfl⟩ := ht
  obtain ⟨Z,⟨j,_,rfl⟩,rfl⟩ := (row_mul n a Y).mp h
  refine ⟨j,?_⟩
  push_cast
  ring


end KnightPascal

namespace KnightStrip
open KnightBits OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1 KnightPascal

def L (c : ℕ) (p : Cell) : ℤ := if c = 1 then p.1 else p.1 + p.2
def Y (c : ℕ) (p : Cell) : ℤ := if c = 1 then p.2 else p.1 - p.2
def gap (c : ℕ) (p : Cell) : ℕ := ((1 + (c : ℤ) + L c p) / c).toNat
def lag (c : ℕ) : ℕ := if c = 1 then 4 else 3
def width (base : Bool) (i : ℕ) : ℕ :=
  if base then 7 else if i < 8 then 2 else if i < 16 then 5 else 7

abbrev Band := List ℕ
def get (b : Band) (d : ℕ) : ℕ := b[d]?.getD 0
def prior (b : Band) (d h : ℕ) : ℕ := if h ≤ d then get b (d-h) else 0
def slide (b : ℕ) (dy : ℤ) : ℕ := if 0 ≤ dy then b >>> dy.toNat else b <<< (-dy).toNat
def tally (c : ℕ) (b : Band) (d : ℕ) : List Cell → ℕ × ℕ
  | [] => (0,0)
  | a::l =>
    let v := slide (prior b d (gap c a)) (Y c a)
    let r := tally c b d l
    (v ||| r.1, (v ||| r.2) ^^^ (v &&& r.1))

def rule (c : ℕ) (old b : Band) (w d : ℕ) : ℕ :=
   prior old d (lag c) ||| (if d ≤ w then (tally c b d steps).2 else 0)

def run (c : ℕ) (base : Bool) (seed : ℕ) : ℕ → Band × Band
  | 0 => ([], [seed])
  | i+1 =>
    let u := run c base seed i
    (u.2, (List.range 8).map (rule c u.1 u.2 (width base i)))

def newborn (c : ℕ) (base : Bool) (seed i d : ℕ) : ℕ :=
  let u := run c base seed i
  (tally c u.2 d steps).2 ^^^ ((tally c u.2 d steps).2 &&& prior u.1 d (lag c))


def spread (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => spread mask k ||| (if mask.testBit k then 1 <<< (64 + 16*k) else 0)

/-- The two fastest directions move by v = 1+c. Only cells of the
    appropriate parity are read from an occupancy band. -/
def Site (c t d : ℕ) (p : Cell) : Prop :=
  L c p = ((1+c : ℕ) : ℤ) * t - (c:ℤ) * d ∧ (p.1+p.2)%2 = (t:ℤ)%2

def Clear (c t : ℕ) : Prop :=
  ∀ ⦃p : Cell⦄, Born t p →
    L c p = ((1+c : ℕ) : ℤ)*t ∨ L c p < ((1+c : ℕ) : ℤ)*t - 7*(c:ℤ)

def Ready (c a : ℕ) (base : Bool) : Prop :=
  (base = true → a = 0) ∧
  (base = false → Clear c a ∧ Clear c (a+8) ∧ Clear c (a+16))

def Reach (c i d : ℕ) (p : Cell) (lo hi : ℤ) : Prop :=
  lo + ((i + c*d : ℕ) : ℤ) ≤ Y c p ∧ Y c p + ((i + c*d : ℕ) : ℤ) ≤ hi

def Seed (a seed : ℕ) (o lo hi : ℤ) : Prop :=
  o ≤ lo ∧ ∀ y : ℤ, lo ≤ y → y ≤ hi →
    ((seed.testBit (y-o).toNat = true) ↔ Row a y)

def Match (c a seed : ℕ) (base : Bool) (o lo hi : ℤ) (i : ℕ) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃p : Cell⦄, d ≤ width base i → Site c (a+i) d p → Reach c i d p lo hi →
    ((get (run c base seed i).2 d).testBit (Y c p-o).toNat = true ↔ p ∈ gen (a+i))

lemma speed {c t : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (hp : p ∈ gen t) :
    L c p ≤ ((1+c : ℕ) : ℤ)*t := by
  rcases hc with rfl|rfl
  · have := extent hp
    unfold Box at this
    simp [L]
    omega
  · simpa [L] using sum_bound hp

lemma clear_site {c t d : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (h : Clear c t)
    (hp : Site c t d p) (hd : 0 < d) (hw : d ≤ 7) : ¬ Born t p := by
  intro hb
  have := h hb
  unfold Site at hp
  rcases hc with rfl|rfl <;> omega

lemma lead {c t : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (h : Site c t 0 p) :
    p ∈ gen t ↔ Row t (Y c p) := by
  rcases hc with rfl|rfl
  · apply vertical
    simpa [L] using h.1
  · apply diagonal
    simpa [L] using h.1

lemma no_old {c t d : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (hp : Site c (t+1) d p)
    (hd : d < lag c) : p ∉ gen t := by
  intro h
  obtain ⟨u,hu,hb⟩ := exists_born h
  have he := born_parity hb
  have hs := speed hc hb.1
  unfold Site at hp
  rcases hc with rfl|rfl <;> simp [lag] at hd <;> omega

lemma born_at_start {c a d : ℕ} {base : Bool} (hc : c = 1 ∨ c = 2)
    (hr : Ready c a base) {p : Cell} (hp : Site c a d p) (hd : d ≤ width base 0)
    (h : p ∈ gen a) : Born a p := by
  cases a with
  | zero => exact ⟨h,by intros; omega⟩
  | succ a =>
    rw [born_front (by omega), front, Finset.mem_sdiff, Nat.add_sub_cancel]
    refine ⟨h,no_old hc hp ?_⟩
    have hb : base = false := by cases base; rfl; have := hr.1 rfl; omega
    rcases hc with rfl|rfl <;> simp [hb,width,lag] at hd ⊢ <;> omega

lemma get_nil (d : ℕ) : get [] d = 0 := by simp [get]

lemma initial_match {c a seed : ℕ} {base : Bool} {o lo hi : ℤ}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hs : Seed a seed o lo hi) :
    Match c a seed base o lo hi 0 := by
  intro d p hd hp hw
  cases d with
  | zero =>
    simp only [run, get, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
    simp only [Reach, mul_zero, add_zero, Nat.cast_zero] at hw
    exact (hs.2 _ hw.1 hw.2).trans (lead hc hp).symm
  | succ d =>
    simp only [run, get, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    intro h
    have hb := born_at_start hc hr hp hd h
    cases base with
    | true =>
      obtain rfl := hr.1 rfl
      rw [born_zero] at hb
      subst p
      unfold Site at hp
      rcases hc with rfl|rfl <;> simp [L] at hp <;> omega
    | false =>
      exact clear_site hc (hr.2 rfl).1 hp (by omega) (by simp [width] at hd; omega) hb

lemma width_bound (base : Bool) (i : ℕ) : width base i ≤ 7 := by
  unfold width
  split_ifs <;> omega

lemma width_mono (base : Bool) (i : ℕ) : width base i ≤ width base (i+1) := by
  unfold width
  split_ifs <;> omega

lemma lag_width (c : ℕ) (base : Bool) (i : ℕ) :
    width base (i+2) ≤ width base i + lag c := by
  unfold width lag
  split_ifs <;> omega

lemma prior_ok {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p : Cell}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hd : d ≤ width base (i+1))
    (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi)
    (ih : ∀ j < i, Match c a seed base o lo hi j) :
    (prior (run c base seed i).1 d (lag c)).testBit (Y c p-o).toNat = true ↔
      p ∈ gen (a+i) := by
  by_cases hl : lag c ≤ d
  · cases i with
    | zero =>
      have hb : base = true := by
        cases base
        · rcases hc with rfl|rfl <;> simp [width, lag] at hd hl <;> omega
        · rfl
      obtain rfl := hr.1 hb
      simp only [run, prior, hl, if_true, get_nil, Nat.zero_testBit,
        Bool.false_eq_true, false_iff, Nat.add_zero]
      intro h
      rw [gen, Finset.mem_singleton] at h
      subst p
      unfold Site at hp
      omega
    | succ j =>
      have hpar : p ∈ gen (a+j+1) ↔ p ∈ gen (a+j) := by
        refine ⟨fun h => ?_, fun h => gen_mono _ h⟩
        by_contra bad
        have hb : Born (a+j+1) p :=
          (born_front (by omega)).mpr (Finset.mem_sdiff.mpr ⟨h,bad⟩)
        have := born_parity hb
        unfold Site at hp
        omega
      have hd' : d-lag c ≤ width base j := by
        change d ≤ width base (j+2) at hd
        have := lag_width c base j
        omega
      have hp' : Site c (a+j) (d-lag c) p := by
        unfold Site at hp ⊢
        rcases hc with rfl|rfl <;> simp [lag] at hl ⊢ <;> omega
      have hw' : Reach c j (d-lag c) p lo hi := by
        unfold Reach at hw ⊢
        rcases hc with rfl|rfl <;> omega
      rw [prior, if_pos hl, run]
      exact (ih j (by omega) hd' hp' hw').trans hpar.symm
  · rw [prior, if_neg hl, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    exact no_old hc hp (by omega)

lemma movement {c : ℕ} (hc : c = 1 ∨ c = 2) {m : Cell} (hm : m ∈ steps) :
    ((1+c : ℕ) : ℤ) + L c m = (c : ℤ)*gap c m ∧
    -1 - (c : ℤ)*gap c m ≤ Y c m ∧ Y c m ≤ 1 + (c : ℤ)*gap c m ∧
    (m.1 + m.2) % 2 = 1 := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hc with rfl|rfl <;>
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma L_add (c : ℕ) (p m : Cell) : L c (p+m) = L c p + L c m := by
  simp only [L, Prod.fst_add, Prod.snd_add]
  split <;> ring

lemma Y_add (c : ℕ) (p m : Cell) : Y c (p+m) = Y c p + Y c m := by
  simp only [Y, Prod.fst_add, Prod.snd_add]
  split <;> ring

lemma slide_bit (b : ℕ) (dy x : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ x+dy) :
    (slide b dy).testBit x.toNat = b.testBit (x+dy).toNat := by
  unfold slide
  split
  · rw [Nat.testBit_shiftRight]
    congr 1
    omega
  · rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : (-dy).toNat ≤ x.toNat),
      Bool.true_and]
    congr 1
    omega

lemma step_slot {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p m : Cell}
    (hc : c = 1 ∨ c = 2) (ho : o ≤ lo) (hd : d ≤ width base i)
    (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi)
    (ih : Match c a seed base o lo hi i) (hm : m ∈ steps) :
    (slide (prior (run c base seed i).2 d (gap c m)) (Y c m)).testBit (Y c p-o).toNat = true ↔
      p + m ∈ gen (a+i) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := movement hc hm
  by_cases h : gap c m ≤ d
  · have hp' : Site c (a+i) (d-gap c m) (p+m) := by
      unfold Site at hp ⊢
      rw [L_add, Prod.fst_add, Prod.snd_add]
      rcases hc with rfl|rfl <;> omega
    have hw' : Reach c i (d-gap c m) (p+m) lo hi := by
      unfold Reach at hw ⊢
      rw [Y_add]
      rcases hc with rfl|rfl <;> omega
    have h0 : 0 ≤ Y c p - o := by unfold Reach at hw; omega
    have h1 : 0 ≤ Y c p - o + Y c m := by
      unfold Reach at hw'
      rw [Y_add] at hw'
      omega
    rw [prior, if_pos h, slide_bit _ _ _ h0 h1,
      show Y c p - o + Y c m = Y c (p+m)-o by rw [Y_add]; ring]
    exact ih (by omega) hp' hw'
  · rw [prior, if_neg h, show slide 0 (Y c m) = 0 by unfold slide; split <;> simp,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    intro hx
    have hs := speed hc hx
    rw [L_add] at hs
    unfold Site at hp
    rcases hc with rfl|rfl <;> omega

lemma tally_ok (c : ℕ) (b : Band) (d i : ℕ) (ls : List Cell) :
    let k := (ls.filter fun m => (slide (prior b d (gap c m)) (Y c m)).testBit i).length
    ((tally c b d ls).1.testBit i = true ↔ 0 < k) ∧
    ((tally c b d ls).2.testBit i = true ↔ k = 1) := by
  induction ls with
  | nil => simp [tally]
  | cons m l ih =>
    simp only [tally, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, List.filter_cons]
    dsimp only at ih
    cases ha : (slide (prior b d (gap c m)) (Y c m)).testBit i
    · simpa using ih
    · simpa using not_congr ih.1

lemma hits_ok {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p : Cell}
    (hc : c = 1 ∨ c = 2) (ho : o ≤ lo) (hd : d ≤ width base i)
    (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi)
    (ih : Match c a seed base o lo hi i) :
    (tally c (run c base seed i).2 d steps).2.testBit (Y c p-o).toNat = true ↔
      ((nbrs p).filter (fun q => q ∈ gen (a+i))).card = 1 := by
  have hn : (steps.map (p + ·)).Nodup :=
    List.Nodup.map (add_right_injective p) (show steps.Nodup by decide)
  have he : ((steps.map (p + ·)).filter fun q => decide (q ∈ gen (a+i))).toFinset =
      (nbrs p).filter (fun q => q ∈ gen (a+i)) := by
    rw [List.toFinset_filter, adj]
    simp
  rw [← he, List.toFinset_card_of_nodup (hn.filter _), List.filter_map, List.length_map,
    (tally_ok _ _ _ _ _).2]
  apply Iff.of_eq
  congr 2
  apply List.filter_congr
  intro m hm
  apply Bool.eq_iff_iff.mpr
  simpa using step_slot hc ho hd hp hw ih hm

lemma access_rule (c seed i d : ℕ) (base : Bool) (hd : d < 8) :
    get (run c base seed (i+1)).2 d =
      rule c (run c base seed i).1 (run c base seed i).2 (width base i) d := by
  simp [get,run,hd]


lemma opening {c a i d : ℕ} {base : Bool} (hr : Ready c a base)
    (hd : d ≤ width base (i+1)) (hx : ¬ d ≤ width base i) :
    Clear c (a+i+1) ∧ 0 < d := by
  cases base
  · obtain ⟨_,h₈,h₁₆⟩ := hr.2 rfl
    simp only [width, Bool.false_eq_true, if_false] at hd hx
    have hi : (i = 7 ∨ i = 15) ∧ 0 < d := by split_ifs at hd hx <;> omega
    rcases hi with ⟨rfl|rfl,hpos⟩
    · exact ⟨h₈,hpos⟩
    · exact ⟨h₁₆,hpos⟩
  · exact (hx hd).elim

/-- Every readable band is the restriction of the actual occupied board.
    A newly admitted depth keeps the old occupants carried from lag two. -/
theorem match_all {c a seed : ℕ} {base : Bool} {o lo hi : ℤ}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hs : Seed a seed o lo hi) (k : ℕ) :
    Match c a seed base o lo hi k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact initial_match hc hr hs
    | succ i =>
      intro d p hd hp hw
      have h7 := hd.trans (width_bound _ _)
      have h0 := prior_ok hc hr hd hp hw
        (fun j hj => ih j (by omega))
      rw [access_rule _ _ _ _ _ (by omega), rule]
      by_cases hx : d ≤ width base i
      · rw [if_pos hx, Nat.testBit_or, Bool.or_eq_true, h0,
          hits_ok hc hs.1 hx hp hw (ih i (by omega))]
        exact (birth_iff _ _).symm
      · rw [if_neg hx, Nat.or_zero, h0]
        refine ⟨fun h => gen_mono _ h, fun h => ?_⟩
        by_contra hn
        obtain ⟨hr',hpos⟩ := opening hr hd hx
        exact clear_site hc hr' hp hpos h7
          ((born_front (by omega)).mpr (Finset.mem_sdiff.mpr ⟨h,hn⟩))

lemma erase_bit (x y : Bool) : (x ^^ (x && y)) = true ↔ x = true ∧ y ≠ true := by
  cases x <;> cases y <;> decide

/-- Pointwise correctness of the birth mask, with the exact local radius. -/
theorem newborn_ok {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p : Cell}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hs : Seed a seed o lo hi)
    (hd : d ≤ width base i) (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi) :
    (newborn c base seed i d).testBit (Y c p-o).toNat = true ↔ Born (a+i+1) p := by
  have h0 := prior_ok hc hr (hd.trans (width_mono _ _)) hp hw
    (fun j _ => match_all hc hr hs j)
  have h1 := hits_ok hc hs.1 hd hp hw (match_all hc hr hs i)
  simp only [newborn, Nat.testBit_xor, Nat.testBit_and, erase_bit, h1, ne_eq, h0,
    born_front (by omega : 0 < a + i + 1), front, Finset.mem_sdiff, Nat.add_sub_cancel]
  rw [birth_iff]
  exact ⟨fun h => ⟨Or.inr h.1,h.2⟩,fun h => ⟨h.1.resolve_left h.2,h.2⟩⟩


lemma ready_zero (c : ℕ) : Ready c 0 true := by simp [Ready]

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => pack f k ||| (if f k then 1 <<< k else 0)

lemma single_ite (b : Bool) (k i : ℕ) :
    (if b then (1 : ℕ) <<< k else 0).testBit i = true ↔ b = true ∧ i = k := by
  cases b
  · simp
  · simp only [if_true, true_and]
    exact (KnightBits.single k i).trans eq_comm

lemma pack_ok (f : ℕ → Bool) (k i : ℕ) :
    (pack f k).testBit i = true ↔ i < k ∧ f i = true := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack, Nat.testBit_or, Bool.or_eq_true, ih]
    rw [single_ite]
    by_cases h : i = k
    · subst i
      simp
    · simp only [h, and_false, or_false, show i < k+1 ↔ i < k by omega]

lemma pack_lt (f : ℕ → Bool) (k : ℕ) : pack f k < 2^k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra h
  have hi' := (pack_ok f k i).mp (by simpa using h)
  omega

lemma spread_ok (m k i : ℕ) :
    (spread m k).testBit i = true ↔
      ∃ j : ℕ, j < k ∧ m.testBit j = true ∧ i = 64 + 16*j := by
  induction k with
  | zero => simp [spread]
  | succ k ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true, ih]
    rw [single_ite]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.lt_or_eq_of_le (by omega : j ≤ k) with h'|rfl
      · exact Or.inl ⟨j,h',h⟩
      · exact Or.inr h

/-- Every interval of diameter at most 79 in a leading row at a multiple of
    eight is represented by five bits. -/
lemma sparse_window {a : ℕ} (ha : 8 ∣ a) {lo hi : ℤ} (h : hi-lo ≤ 79) :
    ∃ (m : Fin 32) (o : ℤ), Seed a (spread m 5) o lo hi := by
  classical
  let z := lo + ((a : ℤ)-lo)%16
  let f (j : ℕ) := decide (Row a (z+16*j))
  refine ⟨⟨pack f 5,pack_lt _ _⟩, z-64, by unfold z; omega, ?_⟩
  intro y hy hy'
  simp only [spread_ok, pack_ok, f, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,⟨_,hr⟩,he⟩
    have hyz : y = z + 16*j := by omega
    rwa [hyz]
  · intro hr
    obtain ⟨i,hi⟩ := row_sparse (n := 3) ha hr
    norm_num at hi
    refine ⟨((y-z) / 16).toNat, ?_, ⟨?_,?_⟩, ?_⟩
    · unfold z
      omega
    · unfold z
      omega
    · have he : z + 16 * (((y-z)/16).toNat : ℤ) = y := by unfold z; omega
      rwa [he]
    · unfold z
      omega


def addMask : ℕ → ℕ × ℕ → ℕ × ℕ
  | v, (r1, r2) => (v ||| r1, (v ||| r2) ^^^ (v &&& r1))

def tallyFast (c : ℕ) (b : Band) (d : ℕ) : ℕ :=
  if c = 1 then
    let b0 := prior b d 0
    let b1 := prior b d 1
    let b3 := prior b d 3
    let b4 := prior b d 4
    (addMask (b3 >>> 2) (addMask (b4 >>> 1) (addMask (b1 >>> 2) (addMask (b0 >>> 1)
      (addMask (b3 <<< 2) (addMask (b4 <<< 1) (addMask (b1 <<< 2)
        (addMask (b0 <<< 1) (0, 0))))))))).2
  else
    let b0 := prior b d 0
    let b1 := prior b d 1
    let b2 := prior b d 2
    let b3 := prior b d 3
    (addMask (b3 <<< 1) (addMask (b3 >>> 1) (addMask (b2 <<< 3) (addMask (b1 <<< 3)
      (addMask (b1 >>> 3) (addMask (b2 >>> 3) (addMask (b0 >>> 1)
        (addMask (b0 <<< 1) (0, 0))))))))).2

lemma tallyFast_eq {c : ℕ} (hc : c = 1 ∨ c = 2) (b : Band) (d : ℕ) :
    tallyFast c b d = (tally c b d steps).2 := by
  rcases hc with rfl | rfl <;> rfl

def stepBand (c w : ℕ) (old cur : Band) : Band :=
  let f d := prior old d (lag c) ||| (if d ≤ w then tallyFast c cur d else 0)
  [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7]

lemma stepBand_eq {c : ℕ} (hc : c = 1 ∨ c = 2) (w : ℕ) (old cur : Band) :
    stepBand c w old cur = (List.range 8).map (rule c old cur w) := by
  simp only [stepBand, tallyFast_eq hc]
  rfl

def runFast (c : ℕ) (base : Bool) (seed : ℕ) : ℕ → Band × Band
  | 0 => ([], [seed])
  | i + 1 =>
    match runFast c base seed i with
    | (old, cur) => (cur, stepBand c (width base i) old cur)

lemma runFast_eq {c : ℕ} (hc : c = 1 ∨ c = 2) (base : Bool) (seed : ℕ) (i : ℕ) :
    runFast c base seed i = run c base seed i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [runFast, run, ih, stepBand_eq hc]

def runTraceAux (c : ℕ) (base : Bool) (seed : ℕ) : ℕ → Band × Band × List Band
  | 0 => ([], [seed], [[seed]])
  | i + 1 =>
    match runTraceAux c base seed i with
    | (old, cur, acc) =>
      let nxt := stepBand c (width base i) old cur
      (cur, nxt, nxt :: acc)

lemma runTraceAux_fst_snd {c : ℕ} (hc : c = 1 ∨ c = 2) (base : Bool) (seed : ℕ) (n : ℕ) :
    (runTraceAux c base seed n).1 = (run c base seed n).1 ∧
    (runTraceAux c base seed n).2.1 = (run c base seed n).2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [runTraceAux, run, ih.1, ih.2, stepBand_eq hc, and_self]

lemma runTraceAux_get {c : ℕ} (hc : c = 1 ∨ c = 2) (base : Bool) (seed : ℕ) (n k : ℕ)
    (hk : k ≤ n) :
    ((runTraceAux c base seed n).2.2[n - k]?.getD []) = (run c base seed k).2 := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    have hfs := runTraceAux_fst_snd hc base seed n
    by_cases hkn : k = n + 1
    · subst hkn
      simp only [Nat.sub_self, runTraceAux, List.getElem?_cons_zero, Option.getD_some,
        run, hfs.1, hfs.2, stepBand_eq hc]
    · have hle : k ≤ n := by omega
      rw [show n + 1 - k = (n - k) + 1 by omega]
      simpa only [runTraceAux, List.getElem?_cons_succ] using ih hle

def newbornFast (c : ℕ) (old cur : Band) (d : ℕ) : ℕ :=
  let t := tallyFast c cur d
  t ^^^ (t &&& prior old d (lag c))

def checkBandZero (c : ℕ) (base : Bool) (seed i : ℕ) : Bool :=
  match runFast c base seed i with
  | (old, cur) => (List.range 7).all fun k => newbornFast c old cur (k + 1) == 0

lemma checkBandZero_ok {c : ℕ} (hc : c = 1 ∨ c = 2) {base : Bool} {seed i : ℕ}
    (h : checkBandZero c base seed i = true) (k : Fin 7) :
    newborn c base seed i (k.val + 1) = 0 := by
  unfold checkBandZero at h
  rw [runFast_eq hc] at h
  have hk := List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt)
  rw [beq_iff_eq] at hk
  simpa only [newborn, newbornFast, tallyFast_eq hc] using hk

private lemma check_v0 : ([0,1,2,3,4,5,6,7] : List ℕ).all (fun m => checkBandZero 1 false (spread m 5) 23) = true := by decide +kernel
private lemma check_v1 : ([8,9,10,11,12,13,14,15] : List ℕ).all (fun m => checkBandZero 1 false (spread m 5) 23) = true := by decide +kernel
private lemma check_v2 : ([16,17,18,19,20,21,22,23] : List ℕ).all (fun m => checkBandZero 1 false (spread m 5) 23) = true := by decide +kernel
private lemma check_v3 : ([24,25,26,27,28,29,30,31] : List ℕ).all (fun m => checkBandZero 1 false (spread m 5) 23) = true := by decide +kernel

private lemma check_v_all : (List.range 32).all (fun m => checkBandZero 1 false (spread m 5) 23) = true := by
  have h : List.range 32 = [0,1,2,3,4,5,6,7] ++ [8,9,10,11,12,13,14,15] ++
      [16,17,18,19,20,21,22,23] ++ [24,25,26,27,28,29,30,31] := by decide
  rw [h]
  simp only [List.all_append, check_v0, check_v1, check_v2, check_v3, Bool.and_self]

theorem check_vertical : ∀ m : Fin 32, ∀ k : Fin 7,
    newborn 1 false (spread m 5) 23 (k.val+1) = 0 := by
  intro m k
  exact checkBandZero_ok (Or.inl rfl)
    (List.all_eq_true.mp check_v_all m.val (List.mem_range.mpr m.isLt)) k

private lemma check_d0 : ([0,1,2,3,4,5,6,7] : List ℕ).all (fun m => checkBandZero 2 false (spread m 5) 23) = true := by decide +kernel
private lemma check_d1 : ([8,9,10,11,12,13,14,15] : List ℕ).all (fun m => checkBandZero 2 false (spread m 5) 23) = true := by decide +kernel
private lemma check_d2 : ([16,17,18,19,20,21,22,23] : List ℕ).all (fun m => checkBandZero 2 false (spread m 5) 23) = true := by decide +kernel
private lemma check_d3 : ([24,25,26,27,28,29,30,31] : List ℕ).all (fun m => checkBandZero 2 false (spread m 5) 23) = true := by decide +kernel

private lemma check_d_all : (List.range 32).all (fun m => checkBandZero 2 false (spread m 5) 23) = true := by
  have h : List.range 32 = [0,1,2,3,4,5,6,7] ++ [8,9,10,11,12,13,14,15] ++
      [16,17,18,19,20,21,22,23] ++ [24,25,26,27,28,29,30,31] := by decide
  rw [h]
  simp only [List.all_append, check_d0, check_d1, check_d2, check_d3, Bool.and_self]

theorem check_diagonal : ∀ m : Fin 32, ∀ k : Fin 7,
    newborn 2 false (spread m 5) 23 (k.val+1) = 0 := by
  intro m k
  exact checkBandZero_ok (Or.inr rfl)
    (List.all_eq_true.mp check_d_all m.val (List.mem_range.mpr m.isLt)) k

private lemma check_z1 : checkBandZero 1 true (1 <<< 128) 7 = true := by decide +kernel
private lemma check_z2 : checkBandZero 2 true (1 <<< 128) 7 = true := by decide +kernel
private lemma check_z3 : checkBandZero 1 true (1 <<< 128) 15 = true := by decide +kernel
private lemma check_z4 : checkBandZero 2 true (1 <<< 128) 15 = true := by decide +kernel

theorem check_zero : ∀ k : Fin 7,
    newborn 1 true (1 <<< 128) 7 (k.val+1) = 0 ∧
    newborn 2 true (1 <<< 128) 7 (k.val+1) = 0 ∧
    newborn 1 true (1 <<< 128) 15 (k.val+1) = 0 ∧
    newborn 2 true (1 <<< 128) 15 (k.val+1) = 0 := fun k =>
  ⟨checkBandZero_ok (Or.inl rfl) check_z1 k,
   checkBandZero_ok (Or.inr rfl) check_z2 k,
   checkBandZero_ok (Or.inl rfl) check_z3 k,
   checkBandZero_ok (Or.inr rfl) check_z4 k⟩


lemma clear_of_sites {c t : ℕ} (hc : c = 1 ∨ c = 2)
    (h : ∀ ⦃p : Cell⦄ (d : ℕ), 0 < d → d ≤ 7 → Site c t d p → ¬ Born t p) :
    Clear c t := by
  intro p hp
  have hs := speed hc hp.1
  have he := born_parity hp
  by_contra bad
  rcases hc with rfl|rfl
  · apply h (p := p) (2 * (t : ℤ) - L 1 p).toNat _ _ _ hp <;> first | omega | unfold Site; omega
  · apply h (p := p) ((3 * (t : ℤ) - L 2 p)/2).toNat _ _ _ hp <;>
      simp only [Site, L, show (2 : ℕ) ≠ 1 by decide, if_false] at hs bad ⊢ <;> omega

lemma origin_seed (hi : ℤ) : Seed 0 (1 <<< 128) (-128) (-128) hi := by
  refine ⟨le_rfl,?_⟩
  intro y hy hy'
  rw [single, row_zero]
  omega

lemma clear_base {c i : ℕ} (hc : c = 1 ∨ c = 2) (hi : i = 7 ∨ i = 15) :
    Clear c (i+1) := by
  apply clear_of_sites hc
  intro p d hd hd' hp hb
  have hw : Reach c (i+1) d p (-128) 128 := by
    have he := extent hb.1
    unfold Box at he
    unfold Reach
    rcases hc with rfl|rfl <;> simp [Y] <;> omega
  have ht : Site c (0+i+1) d p := by simpa using hp
  have hbit := (newborn_ok hc (ready_zero c) (origin_seed 128) hd' ht hw).mpr
    (by simpa using hb)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d-1, by omega⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := check_zero ⟨k,by omega⟩
  rcases hc with rfl|rfl <;> rcases hi with rfl|rfl <;>
    simp only [h₁,h₂,h₃,h₄,Nat.zero_testBit,Bool.false_eq_true] at hbit

lemma clear_step {c a : ℕ} (hc : c = 1 ∨ c = 2) (ha : 8 ∣ a)
    (hr : Ready c a false) : Clear c (a+24) := by
  apply clear_of_sites hc
  intro p d hd hd' hp hb
  obtain ⟨m,o,hs⟩ := sparse_window ha
    (lo := Y c p - 38) (hi := Y c p + 38) (by omega)
  have hw : Reach c (23+1) d p (Y c p - 38) (Y c p + 38) := by
    unfold Reach
    rcases hc with rfl|rfl <;> omega
  have hbit := (newborn_ok (i := 23) hc hr hs hd' hp hw).mpr hb
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d-1,by omega⟩
  have h0 : newborn c false (spread m 5) 23 (k+1) = 0 := by
    rcases hc with rfl|rfl
    · exact check_vertical m ⟨k,by omega⟩
    · exact check_diagonal m ⟨k,by omega⟩
  rw [h0, Nat.zero_testBit] at hbit
  contradiction

/-- All positive depths through seven are empty of births at every
    multiple of eight. There is no assumption of a full-board reset. -/
theorem clear {c t : ℕ} (hc : c = 1 ∨ c = 2) (ht : 8 ∣ t) : Clear c t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t = 0
    · subst t
      intro p hp
      rw [born_zero] at hp
      subst p
      left
      simp [L]
    by_cases h8 : t = 8
    · subst t
      exact clear_base (i := 7) hc (Or.inl rfl)
    by_cases h16 : t = 16
    · subst t
      exact clear_base (i := 15) hc (Or.inr rfl)
    obtain ⟨a,rfl⟩ : ∃ a, t = a+24 := ⟨t-24,by omega⟩
    apply clear_step hc (by omega)
    refine ⟨by simp, fun _ => ?_⟩
    exact ⟨ih a (by omega) (by omega), ih (a+8) (by omega) (by omega),
      ih (a+16) (by omega) (by omega)⟩

theorem ready {c a : ℕ} (hc : c = 1 ∨ c = 2) (ha : 8 ∣ a) : Ready c a false :=
  ⟨by simp, fun _ => ⟨clear hc ha,clear hc (by omega),clear hc (by omega)⟩⟩

end KnightStrip

/- The old diagonal blocks the interior of the next three layers.
   The two extremal births then give a lower bound on the distance
   from the diagonal throughout the interval before collision. -/
namespace KnightGap
open KnightBits OMA.R_oeis_a322051_R1_H1_R1 KnightPascal OMA.S_oeis_a322051

private lemma scale {n : ℕ} (hn : 5 ≤ n) : 32 ≤ (2:ℕ)^n :=
  Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn

private lemma on_facet {n : ℕ} (hn : 5 ≤ n) (p : Cell)
    (h : p.1+p.2 = 3*((2^n:ℕ):ℤ) - 3)
    (hd : |p.1-p.2| ≤ ((2^n:ℕ):ℤ)-1) :
    p ∈ gen (2^n-1) := by
  have hs := scale hn
  rw [diagonal (by omega), row_full]
  rw [abs_le] at hd
  have he : ((2^n:ℕ):ℤ) = (2:ℤ)^n := by push_cast; rfl
  omega

private lemma old_neighbor {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    {p q : Cell} (hp : p ∈ front (s+t))
    (hq : q ∈ gen (s-1)) (ha : q ∈ nbrs p) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
  have hb : Born (s+k+1) p := (born_front (by omega)).mpr hp
  have hc := born_parent hb ha (gen_le (by omega) hq)
  exact hc.2 _ (by omega) hq

theorem no_low {n : ℕ} (hn : 5 ≤ n) (t : ℕ) (ht : 0 < t)
    (p : Cell) (hp : p ∈ front (2^n+t))
    (h₁ : 3*((2^n:ℕ):ℤ)-4 ≤ p.1+p.2) (h₂ : p.1+p.2 ≤ 3*((2^n:ℕ):ℤ)-2)
    (hd : |p.1-p.2| ≤ ((2^n:ℕ):ℤ)-1) : False := by
  have hs := scale hn
  by_cases h : p.1+p.2 = 3*((2^n:ℕ):ℤ) - 3
  · exact ((born_front (by omega)).mpr hp).2 _ (by omega) (on_facet hn p h hd)
  rw [abs_le] at hd
  have ex : ∃ q ∈ nbrs p, q.1+q.2 = 3*((2^n:ℕ):ℤ) - 3 ∧
      |q.1-q.2| ≤ ((2^n:ℕ):ℤ)-1 := by
    by_cases h' : p.1+p.2 = 3*((2^n:ℕ):ℤ) - 4
    · by_cases hxy : p.1 ≤ p.2
      · refine ⟨(p.1+2,p.2-1), ?_⟩
        rw [mem_nbrs', abs_le]; dsimp only; omega
      · refine ⟨(p.1-1,p.2+2), ?_⟩
        rw [mem_nbrs', abs_le]; dsimp only; omega
    · by_cases hxy : p.1 ≤ p.2
      · refine ⟨(p.1+1,p.2-2), ?_⟩
        rw [mem_nbrs', abs_le]; dsimp only; omega
      · refine ⟨(p.1-2,p.2+1), ?_⟩
        rw [mem_nbrs', abs_le]; dsimp only; omega
  obtain ⟨q,hq,he,hb⟩ := ex
  exact old_neighbor (by omega) ht hp (on_facet hn q he hb) hq


end KnightGap

/- The inner region grows backwards by almost one knight move per turn. -/
namespace KnightCopy
open KnightBits OMA.R_oeis_a322051_R1_H1_R1 OMA.S_oeis_a322051

def Agree (s t : ℕ) (p : Cell) : Prop :=
  p ∈ gen t ↔ p + tip s ∈ gen (s+t)

def Zone (s t : ℕ) (p : Cell) : Prop :=
  0 ≤ p.1+2*p.2 ∧ p.2 ≤ 2*p.1 ∧ 2*(t:ℤ)-3*(s:ℤ)+10 < p.2 ∧
    (3*(t:ℤ)-4*(s:ℤ) < p.1-p.2 ∨ p.1+p.2 < 3*(s:ℤ)-1)

end KnightCopy

/- A cell and its translate can be compared only at times with the
   correct parity. An occupied cell or an older neighbor then fixes
   its state at all later times. -/
namespace KnightSettle
open KnightBits KnightCopy OMA.S_oeis_a322051

def Locked (t : ℕ) (p : Cell) : Prop :=
  p ∈ gen t ∨ ∃ q ∈ nbrs p, q ∈ gen (t-1)

lemma stable {τ t : ℕ} {p : Cell} (hτ : 0 < τ) (ht : τ ≤ t)
    (h : Locked τ p) : p ∈ gen t ↔ p ∈ gen τ := by
  refine ⟨fun hp => ?_, fun hp => gen_le ht hp⟩
  rcases h with h | ⟨q, hn, hq⟩
  · exact h
  obtain ⟨u, _, hb⟩ := exists_born hp
  by_cases old : u ≤ τ
  · exact gen_le old hb.1
  obtain ⟨v, rfl⟩ : ∃ v, u = v+1 := ⟨u-1, by omega⟩
  have hq' := born_parent hb hn (gen_le (by omega) hq)
  exact (hq'.2 _ (by omega) hq).elim

lemma before {s τ t : ℕ} {p : Cell} (hs : s%2 = 0)
    (pre : ∀ u < s, p+tip s ∉ gen u)
    (matchBits : ∀ i ≤ τ, (p.1+p.2)%2 = (i:ℤ)%2 → Agree s i p)
    (ht : t ≤ τ) : Agree s t p := by
  constructor
  · intro hp
    obtain ⟨u, hu, hb⟩ := exists_born hp
    have he := matchBits u (by omega) (born_parity hb)
    exact gen_le (by omega : s+u ≤ s+t) (he.mp hb.1)
  · intro hp
    obtain ⟨u, hu, hb⟩ := exists_born hp
    have hstart : s ≤ u := le_of_not_gt fun hl => pre u hl hb.1
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hstart
    have hpar := born_parity hb
    simp only [tip, Prod.fst_add, Prod.snd_add] at hpar
    have he := matchBits i (by omega) (by omega)
    exact gen_le (by omega : i ≤ t) (he.mpr hb.1)

theorem settle {s τ t : ℕ} {p : Cell} (hs : s%2 = 0) (hτ : 0 < τ)
    (pre : ∀ u < s, p+tip s ∉ gen u)
    (matchBits : ∀ i ≤ τ, (p.1+p.2)%2 = (i:ℤ)%2 → Agree s i p)
    (last : t ≤ τ ∨ (Locked τ p ∧ Locked (s+τ) (p+tip s))) : Agree s t p := by
  by_cases ht : t ≤ τ
  · exact before hs pre matchBits ht
  obtain ⟨ha,hb⟩ := last.resolve_left ht
  unfold Agree
  rw [stable hτ (by omega : τ ≤ t) ha,
    stable (by omega) (by omega : s+τ ≤ s+t) hb]
  exact before hs pre matchBits le_rfl

end KnightSettle



namespace KnightCopy
open KnightBits OMA.R_oeis_a322051_R1_H1_R1 KnightStrip OMA.S_oeis_a322051

def wall (c : ℕ) (p : Cell) : ℤ :=
  if c = 1 then p.1 + 2*p.2 else 2*p.1 - p.2

def Edge (c s : ℕ) (p q : Cell) : Prop :=
  0 ≤ p.1+2*p.2 ∧ p.2 ≤ 2*p.1 ∧
  0 < L c p ∧ L c p ≤ ((1+c : ℕ):ℤ)*s ∧
  (L c p ≠ ((1+c : ℕ):ℤ)*s ∨ wall c p ≠ 0) ∧
  q ∈ nbrs p ∧ wall c q < 0

def Inner (c s : ℕ) (p : Cell) : Prop :=
  L c p < ((1+c : ℕ):ℤ)*s - (if c = 1 then 8 else 1)

def Gates (s : ℕ) : Prop :=
  ∀ c : ℕ, c = 1 ∨ c = 2 → ∀ p q : Cell, Edge c s p q →
    ∀ t : ℕ, t+1 ≤ s ∨ Inner c s p → Agree s (t+1) p ∨ Agree s t q

lemma shift_nbr (p q a : Cell) : q+a ∈ nbrs (p+a) ↔ q ∈ nbrs p := by
  simp only [mem_nbrs, add_sub_add_right_eq_sub]

lemma together {s t : ℕ} {p : Cell} (h : Agree s t p)
    (adjacent : ∀ q ∈ nbrs p, Agree s t q) : Agree s (t+1) p := by
  unfold Agree at *
  rw [← Nat.add_assoc, birth_iff, birth_iff, h]
  apply or_congr_right
  have he : ((nbrs p).filter (fun q => q ∈ gen t)).card =
      ((nbrs (p+tip s)).filter (fun q => q ∈ gen (s+t))).card := by
    apply Finset.card_bij' (fun q _ => q + tip s) (fun q _ => q - tip s)
    · intro q hq
      obtain ⟨hn,hl⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(shift_nbr _ _ _).mpr hn, (adjacent q hn).mp hl⟩
    · intro q hq
      obtain ⟨hn,hl⟩ := Finset.mem_filter.mp hq
      have hq' : q - tip s ∈ nbrs p := (shift_nbr _ _ (tip s)).mp (by simpa using hn)
      exact Finset.mem_filter.mpr ⟨hq', (adjacent _ hq').mpr (by simpa using hl)⟩
    · intros; simp
    · intros; simp
  rw [he]

lemma outside {s t : ℕ} {p : Cell}
    (hs : 2*(t:ℤ) < p.1 ∨ 3*(t:ℤ) < p.1+p.2) : Agree s t p := by
  have off : ∀ (u : ℕ) (q : Cell), 2*(u:ℤ) < q.1 ∨ 3*(u:ℤ) < q.1+q.2 → q ∉ gen u := by
    intro u q h hq
    have hv := (extent hq).2.1
    have hd := sum_bound hq
    omega
  exact iff_of_false (off _ _ hs) (off _ _ (by simp [tip]; omega))

lemma center (s t : ℕ) : Agree s t (0,0) := by
  have h : (0,0) ∈ gen 0 := by simp [gen]
  have hp : (0,0) + tip s = tip s := by simp [tip]
  exact iff_of_true (gen_le (Nat.zero_le _) h)
    (by rw [hp]; exact gen_le (Nat.le_add_right _ _) (tip_live s))

lemma fixed {n t : ℕ} (hn : 5 ≤ n) (ht : 2^n ≤ t) {p : Cell}
    (h₁ : 3*((2^n:ℕ):ℤ)-4 ≤ p.1+p.2) (h₂ : p.1+p.2 ≤ 3*((2^n:ℕ):ℤ)-2)
    (hd : |p.1-p.2| ≤ ((2^n:ℕ):ℤ)-1) : p ∈ gen (t+1) ↔ p ∈ gen t := by
  refine ⟨fun hp => ?_, fun hp => gen_mono _ hp⟩
  by_contra h
  have hb : p ∈ front (2^n+(t+1-2^n)) := by
    rw [show 2^n+(t+1-2^n) = t+1 by omega, front, Nat.add_sub_cancel]
    exact Finset.mem_sdiff.mpr ⟨hp,h⟩
  exact KnightGap.no_low hn _ (by omega) p hb h₁ h₂ hd

lemma barrier {n t : ℕ} (hn : 5 ≤ n) (ht : 2^n ≤ t) {p : Cell}
    (h₁ : 3*((2^n:ℕ):ℤ)-4 ≤ p.1+p.2) (h₂ : p.1+p.2 ≤ 3*((2^n:ℕ):ℤ)-2)
    (hd : |p.1-p.2| ≤ ((2^n:ℕ):ℤ)-1) (agree : Agree (2^n) t p) :
    Agree (2^n) (t+1) p := by
  have ht' : 2^(n+1) ≤ 2^n+t := by rw [pow_succ]; omega
  have hn' : 5 ≤ n+1 := by omega
  unfold Agree at *
  rw [fixed hn ht h₁ h₂ hd, ← Nat.add_assoc, agree,
    fixed hn' ht' (p:=p+tip (2^n)) _ _ _]
  all_goals simp only [tip,Prod.fst_add,Prod.snd_add,pow_succ,Nat.cast_mul,Nat.cast_ofNat,
    abs_le] at *; omega


lemma deltas {p q : Cell} (hq : q ∈ nbrs p) :
    p.2 ≤ q.2 + 2 ∧ p.1 + 2*p.2 ≤ q.1 + 2*q.2 + 5 ∧
    2*p.1 - p.2 ≤ 2*q.1 - q.2 + 5 ∧
    p.1-p.2 ≤ q.1-q.2+3 ∧ q.1+q.2 ≤ p.1+p.2+3 := by
  have := (mem_nbrs' _ _).mp hq
  omega

lemma angular {s t : ℕ} {p q : Cell} (_hs : 32 ≤ s) (g : Gates s)
    (hp : Zone s (t+1) p) (nz : p.1 ≠ 0 ∨ p.2 ≠ 0)
    (hx : p.1 ≤ 2*((t+1:ℕ):ℤ)) (hl : p.1+p.2 ≤ 3*((t+1:ℕ):ℤ))
    (hq : q ∈ nbrs p) (ho : q.1+2*q.2 < 0 ∨ 2*q.1 < q.2) :
    Agree s (t+1) p ∨ Agree s t q := by
  obtain ⟨hv,hd,hy,h⟩ := hp
  obtain ⟨_,hv',hd',_,_⟩ := deltas hq
  rcases ho with ho|ho
  · apply g 1 (Or.inl rfl) p q _ t
    · simp [Inner,L]; omega
    · refine ⟨hv,hd,?_,?_,?_,hq,ho⟩ <;> simp [L,wall] <;> omega
  · apply g 2 (Or.inr rfl) p q _ t
    · simp [Inner,L]; omega
    · refine ⟨hv,hd,?_,?_,?_,hq,by simp [wall]; omega⟩ <;> simp [L,wall] <;> omega

lemma copy {n : ℕ} (hn : 5 ≤ n) (g : Gates (2^n)) (t : ℕ)
    (ht : 3*t ≤ 4*2^n+2) (p : Cell) (hp : Zone (2^n) t p) :
    Agree (2^n) t p := by
  have hs : 32 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hn
  induction t generalizing p with
  | zero =>
    by_cases hnz : p = (0,0)
    · subst p; exact center _ _
    · apply outside
      obtain ⟨x,y⟩ := p
      simp only [Zone, Prod.mk.injEq] at hp hnz ⊢
      omega
  | succ t ih =>
    by_cases hnz : p = (0,0)
    · subst p; exact center _ _
    have hnz' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! h
      exact hnz (Prod.ext h.1 h.2)
    by_cases hx : p.1 ≤ 2*((t+1:ℕ):ℤ)
    case neg => exact outside (Or.inl (by omega))
    by_cases hl : p.1+p.2 ≤ 3*((t+1:ℕ):ℤ)
    case neg => exact outside (Or.inr (by omega))
    have prev : Agree (2^n) t p := ih (by omega) p (by unfold Zone at *; omega)
    by_contra bad
    apply bad
    apply together prev
    intro q hq
    by_cases h : q.1+2*q.2 < 0 ∨ 2*q.1 < q.2
    · exact (angular hs g hp hnz' hx hl hq h).resolve_left bad
    by_cases hat : Zone (2^n) t q
    · exact ih (by omega) q hat
    have hd := deltas hq
    unfold Zone at hp hat
    by_cases he : 2^n ≤ t
    · exfalso
      apply bad
      apply barrier hn he _ _ _ prev
      · omega
      · omega
      · rw [abs_le]; omega
    · exact outside (Or.inr (by omega))

end KnightCopy

/- A finite gate test for the two outer rays of the moving region. -/
namespace KnightGate
open KnightBits KnightStrip KnightCopy

def ray (c : ℕ) (e : ℕ) : Cell :=
  if c = 1 then (2*(e:ℤ),-(e:ℤ)) else ((e:ℤ),2*(e:ℤ))

def readAt (c E seed : ℕ) (z : Cell) (i : ℤ) : Bool :=
  let num := ((1+c:ℕ):ℤ)*i - L c z
  if 0 ≤ (E:ℤ)+i ∧ 0 ≤ num then
    (get (run c (decide (E < 24)) seed ((E:ℤ)+i).toNat).2
      (num / (c:ℤ)).toNat).testBit (Y c z + 72).toNat
  else false

def lastAt (z : Cell) (b : ℤ) : ℤ := b - ((b - (z.1+z.2)) % 2)

def lockedBit (c E seed : ℕ) (z : Cell) (b : ℤ) : Bool :=
  readAt c E seed z (lastAt z b) ||
    steps.any (fun d => readAt c E seed (z+d) (lastAt (z+d) (b-1)))

def limit (c R : ℕ) (z : Cell) : ℤ :=
  min (R : ℤ) ((L c z + 7*(c : ℤ)) / ((1+c : ℕ):ℤ))

def same (c E u v : ℕ) (z : Cell) (b : ℤ) : Bool :=
  (List.range 15).all fun k =>
    let i := (k:ℤ)-1
    if i ≤ b ∧ (z.1+z.2)%2 = i%2 then
      readAt c E u z i == readAt c 24 v z i
    else true

def passedAt (c E R u v : ℕ) (z : Cell) (perm : Bool) : Bool :=
  let b := limit c R z
  same c E u v z b &&
    ((!perm && decide (b = (R:ℤ))) ||
       (lockedBit c E u z b && lockedBit c 24 v z b))

def checkEdge (c : ℕ) (m : ℕ × ℕ × ℕ × ℕ) (p d : Cell) : Bool :=
  let (E,R,u,v) := m
  let h := ((1+c:ℕ):ℤ)*(R:ℤ)
  let z := ray c E + p
  if wall c (p+d) < 0 ∧ L c p ≤ h ∧ (L c p ≠ h ∨ wall c p ≠ 0) ∧
      (E ≠ 0 ∨ (0 < L c p ∧ 0 ≤ z.1+2*z.2 ∧ z.2 ≤ 2*z.1)) then
    let perm := decide (L c p < h - (if c = 1 then 8 else 1))
    passedAt c E R u v p perm || passedAt c E R u v (p+d) perm
  else true

end KnightGate

/- Leading rows in the two processes on a window about a cone ray. -/
namespace KnightSeeds
open KnightBits OMA.R_oeis_a322051_R1_H1_R1 KnightPascal KnightStrip OMA.S_oeis_a322051

/-- Elapsed time capped at 24, remaining time capped at 32, and the
    two 137-bit masks in the respective leading coordinates. -/
def casesList : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 32, 4722366482869645213696, 281479271677952),
   (8, 24, 1208925819614629174706176, 18446744078004518912),
   (8, 32, 1208925819614629174706176, 18446744078004518913),
   (16, 16, 309485009821345068724781056, 1208944266640182155935744),
   (16, 32, 309485009821345068724781056, 1208944266640182156001281),
   (24, 0, 5192376086697341892868089873170432, 5192376086697341893149569144848384),
   (24, 8, 79228162514264337593543950336, 79228162514264337597838917632),
   (24, 16, 340287559297025160805267475521641381888, 340287559297025160805267475521641447425),
   (24, 24, 340282367000166625977638945025312161792, 340282367000166625977638945025312161793),
   (24, 32, 79228162514264337593543950336, 79228162514264337593543950336),
   (24, 32, 5192376086697341892868089873170432, 5192376086697341892868089873170432),
   (24, 32, 340282367000166625977638945025312161792, 340282367000166625977638945025312161792),
   (24, 32, 340287559297025160805267475521641381888, 340287559297025160805267475521641381888)]

/-- A bit at distance z from a tip has index z/2 in the Pascal row. -/
private def hit (r : ℕ) (z : ℤ) : Bool :=
  decide (0 ≤ z ∧ z%2 = 0 ∧ ((z/2).toNat &&& r) = (z/2).toNat)

private lemma hit_iff {t k : ℕ} {y : ℤ} (h : (t:ℤ) - y < 2*((2^k:ℕ):ℤ)) :
    hit (t%2^k) ((t:ℤ) - y) = true ↔ Row t y := by
  rw [hit, decide_eq_true_eq]
  constructor
  · rintro ⟨ha,hb,hc⟩
    refine ⟨(((t:ℤ)-y)/2).toNat,(mask_low (n := k) ?_).mpr hc,?_⟩ <;> omega
  · rintro ⟨i,hi,he⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [show (((t:ℤ)-y)/2).toNat = i by omega]
    exact (mask_low (n := k) (by omega)).mp hi

private def earlyA (e : ℕ) : ℕ := 1 <<< (e+72)
private def earlyB (e r : ℕ) : ℕ := pack (fun i => hit r (48 + 2*(e:ℤ) - i)) 137
private def lateA (r : ℕ) : ℕ := pack (fun i => hit r ((i:ℤ)-96)) 137
private def lateB (r d : ℕ) : ℕ :=
  pack (fun i => hit r ((i:ℤ)-96) || hit r (48 - 2*(d:ℤ) - i)) 137


private lemma early_table0 : ∀ b : Bool,
    let u := 0
    let s := if b then 32 else 64
    (u, min (s-u) 32, earlyA u, earlyB u ((s+u-24)%64)) ∈ casesList := by decide +kernel

private lemma early_table1 : ∀ b : Bool,
    let u := 8
    let s := if b then 32 else 64
    (u, min (s-u) 32, earlyA u, earlyB u ((s+u-24)%64)) ∈ casesList := by decide +kernel

private lemma early_table2 : ∀ b : Bool,
    let u := 16
    let s := if b then 32 else 64
    (u, min (s-u) 32, earlyA u, earlyB u ((s+u-24)%64)) ∈ casesList := by decide +kernel

private lemma early_table : ∀ j : Fin 3, ∀ b : Bool,
    let u := 8*j.val
    let s := if b then 32 else 64
    (u,min (s-u) 32,earlyA u,earlyB u ((s+u-24)%64)) ∈ casesList := by
  intro j b
  fin_cases j
  · exact early_table0 b
  · exact early_table1 b
  · exact early_table2 b

private lemma late_table0 : ∀ k : Fin 5,
    let d := 8*k.val
    d = 32 ∨ (0+24+d)%32 = 0 →
    (24,d,lateA 0,lateB 0 d) ∈ casesList := by decide +kernel

private lemma late_table1 : ∀ k : Fin 5,
    let d := 8*k.val
    d = 32 ∨ (8+24+d)%32 = 0 →
    (24,d,lateA 8,lateB 8 d) ∈ casesList := by decide +kernel

private lemma late_table2 : ∀ k : Fin 5,
    let d := 8*k.val
    d = 32 ∨ (16+24+d)%32 = 0 →
    (24,d,lateA 16,lateB 16 d) ∈ casesList := by decide +kernel

private lemma late_table3 : ∀ k : Fin 5,
    let d := 8*k.val
    d = 32 ∨ (24+24+d)%32 = 0 →
    (24,d,lateA 24,lateB 24 d) ∈ casesList := by decide +kernel

private lemma late_table : ∀ j : Fin 4, ∀ k : Fin 5,
    let r := 8*j.val
    let d := 8*k.val
    d = 32 ∨ (r+24+d)%32 = 0 →
    (24,d,lateA r,lateB r d) ∈ casesList := by
  intro j k
  fin_cases j
  · exact late_table0 k
  · exact late_table1 k
  · exact late_table2 k
  · exact late_table3 k


private lemma early_mem {n e : ℕ} (hn : 5 ≤ n) (he : 8 ∣ e) (h : e < 24) :
    (min e 24, min (2^n-e) 32, earlyA e, earlyB e ((2^n+e-24)%64)) ∈ casesList := by
  have he' : e%8 = 0 := Nat.mod_eq_zero_of_dvd he
  have h₁ : (2:ℕ)^n = 32 ∨ 64 ≤ (2:ℕ)^n ∧ ((2:ℕ)^n)%64 = 0 := by
    by_cases h5 : n = 5
    · left; subst n; decide
    · right
      have h6 : 6 ≤ n := by omega
      exact ⟨Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h6,
        Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h6)⟩
  let j : Fin 3 := ⟨e/8, by omega⟩
  have hj : 8*j.val = e := by dsimp only [j]; omega
  rw [min_eq_left h.le]
  rcases h₁ with h₁|⟨h₁,h₂⟩
  · rw [h₁]
    simpa only [hj, if_true] using early_table j true
  · rw [show min (2^n-e) 32 = min (64-e) 32 by omega,
        show (2^n+e-24)%64 = (64+e-24)%64 by omega]
    simpa only [hj, Bool.false_eq_true, if_false] using early_table j false

private lemma late_mem {n e : ℕ} (hn : 5 ≤ n) (he : 8 ∣ e) (h : e ≤ 2^n) (ha : 24 ≤ e) :
    let r := (e-24)%32
    let d := min (2^n-e) 32
    (min e 24, d, lateA r, lateB r d) ∈ casesList := by
  have hs : ((2:ℕ)^n)%32 = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hn)
  have he' : e%8 = 0 := Nat.mod_eq_zero_of_dvd he
  let j : Fin 4 := ⟨(e-24)%32/8, by omega⟩
  let k : Fin 5 := ⟨min (2^n-e) 32/8, by omega⟩
  have hj : 8*j.val = (e-24)%32 := by dsimp only [j]; omega
  have hk : 8*k.val = min (2^n-e) 32 := by dsimp only [k]; omega
  have htab := late_table j k
  dsimp only at htab ⊢
  rw [hj,hk] at htab
  rw [min_eq_right ha]
  exact htab (by omega)

private lemma early_a {e : ℕ} (h : e < 24) :
    Seed (e-24) (earlyA e) (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64) := by
  refine ⟨le_rfl, ?_⟩
  intro y hy hy'
  rw [show e-24 = 0 by omega, row_zero, earlyA, KnightBits.single]
  omega

private lemma early_b {s e : ℕ} (hs : 32 ≤ s) (h : e < 24) :
    Seed (s+e-24) (earlyB e ((s+e-24)%64))
      ((s:ℤ)-e-72) ((s:ℤ)-e-72) ((s:ℤ)-e+64) := by
  refine ⟨le_rfl, ?_⟩
  intro y hy hy'
  rw [earlyB, pack_ok, and_iff_right (by omega)]
  rw [show 48+2*(e:ℤ)-((y-((s:ℤ)-e-72)).toNat:ℤ) = ((s+e-24:ℕ):ℤ)-y by omega]
  exact hit_iff (k := 6) (by omega)

private lemma late_a {e : ℕ} (ha : 24 ≤ e) :
    Seed (e-24) (lateA ((e-24)%32)) (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64) := by
  refine ⟨le_rfl, ?_⟩
  intro y hy hy'
  rw [lateA, pack_ok, and_iff_right (by omega)]
  rw [show ((y-(-(e:ℤ)-72)).toNat:ℤ)-96 = ((e-24:ℕ):ℤ)-(-y) by omega,
      ← row_neg _ y]
  exact hit_iff (k := 5) (by omega)

private lemma hit_negative {r : ℕ} {z : ℤ} (h : z < 0) : hit r z = false := by
  simp [hit,not_le.mpr h]

/-- After the first three blocks the translated row splits into the
    ordinary row and a second copy. The second copy is out of range
    when the remaining time reaches 32. -/
private lemma late_b {n e : ℕ} (h : e ≤ 2^n) (ha : 24 ≤ e) :
    Seed (2^n+e-24) (lateB ((e-24)%32) (min (2^n-e) 32))
      (((2^n:ℕ):ℤ)-e-72) (((2^n:ℕ):ℤ)-e-72) (((2^n:ℕ):ℤ)-e+64) := by
  refine ⟨le_rfl, ?_⟩
  intro y hy hy'
  have hs : ((2^n:ℕ):ℤ) = (2:ℤ)^n := by push_cast; rfl
  let i := (y-(((2^n:ℕ):ℤ)-e-72)).toNat
  have hi : (i:ℤ) = y-(((2^n:ℕ):ℤ)-e-72) := by dsimp only [i]; omega
  have h₁ : (i:ℤ)-96 = ((e-24:ℕ):ℤ) - (-(y - (2:ℤ)^n)) := by omega
  have h₂ : hit ((e-24)%32) (48-2*((min (2^n-e) 32:ℕ):ℤ)-i) =
      hit ((e-24)%32) (((e-24:ℕ):ℤ) - (y + (2:ℤ)^n)) := by
    by_cases h' : 2^n-e ≤ 32
    · rw [min_eq_left h']
      congr 1
      omega
    · rw [hit_negative (by omega),hit_negative (by omega)]
  rw [lateB, pack_ok, and_iff_right (by omega), Bool.or_eq_true,
      show (2^n+e-24:ℕ) = 2^n+(e-24) by omega, row_split (n := n) (by omega),
      h₁, h₂, ← row_neg _ (y-(2:ℤ)^n)]
  exact or_congr (hit_iff (k := 5) (by omega)) (hit_iff (k := 5) (by omega))

/-- The two seed windows on the negative ray reduce to thirteen
    possibilities, including the early window that starts at zero. -/
theorem masks {n e : ℕ} (hn : 5 ≤ n) (he : 8 ∣ e) (h : e ≤ 2^n) :
    ∃ u v : ℕ, (min e 24, min (2^n-e) 32, u,v) ∈ casesList ∧
      Seed (e-24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64) ∧
      Seed (2^n+e-24) v (((2^n:ℕ):ℤ)-(e:ℤ)-72)
        (((2^n:ℕ):ℤ)-(e:ℤ)-72) (((2^n:ℕ):ℤ)-(e:ℤ)+64) := by
  have hs : 32 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  rcases lt_or_ge e 24 with ha|ha
  · exact ⟨_, _, early_mem hn he ha, early_a ha, early_b hs ha⟩
  · exact ⟨_, _, late_mem hn he h ha, late_a ha, late_b h ha⟩


def stripCases : List (ℕ × ℕ × ℕ) :=
  [(0, 16, 4722366482869645213696),
   (8, 8, 1208925819614629174706176),
   (16, 0, 309485009821345068724781056)] ++
  casesList.map (fun x => (x.1, x.2.1, x.2.2.1))

private lemma strip_m4 : ∀ j : Fin 3,
    let e := 8 * j.val
    (min e 24, min (16 - e) 32, earlyA e) ∈ stripCases := by decide +kernel

theorem strip_masks {m e : ℕ} (hm : 4 ≤ m) (he : 8 ∣ e) (h : e ≤ 2^m) :
    ∃ u : ℕ, (min e 24, min (2^m - e) 32, u) ∈ stripCases ∧
      Seed (e - 24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64) := by
  by_cases hm5 : 5 ≤ m
  · obtain ⟨u, v, hmem, hu, _⟩ := masks hm5 he h
    refine ⟨u, List.mem_append_right _ ?_, hu⟩
    exact List.mem_map.mpr ⟨(min e 24, min (2^m - e) 32, u, v), hmem, rfl⟩
  · have hm4 : m = 4 := by omega
    subst hm4
    have he16 : e ≤ 16 := by simpa using h
    have he8 : e % 8 = 0 := Nat.mod_eq_zero_of_dvd he
    let j : Fin 3 := ⟨e / 8, by omega⟩
    have hj : 8 * j.val = e := by dsimp only [j]; omega
    refine ⟨earlyA e, ?_, early_a (by omega)⟩
    have htab := strip_m4 j
    dsimp only at htab
    rwa [hj] at htab

end KnightSeeds

/- Read the finite band at a specified time relative to the ray origin. -/
namespace KnightGate
open KnightBits KnightStrip OMA.S_oeis_a322051

lemma ray_L {c : ℕ} (hc : c = 1 ∨ c = 2) (e w : ℕ) (z : Cell) :
    L c (ray c e + z + tip w) = ((1+c:ℕ):ℤ)*((w:ℤ)+e) + L c z := by
  rcases hc with rfl|rfl <;> simp [ray, L, tip] <;> omega

lemma ray_Y {c : ℕ} (hc : c = 1 ∨ c = 2) (e w : ℕ) (z : Cell) :
    Y c (ray c e + z + tip w) = (w:ℤ)-e + Y c z := by
  rcases hc with rfl|rfl <;> simp [ray, Y, tip] <;> omega

lemma ray_parity {c : ℕ} (hc : c = 1 ∨ c = 2) (e w : ℕ) (z : Cell) :
    ((ray c e + z + tip w).1 + (ray c e + z + tip w).2)%2 =
      ((w:ℤ)+e+(z.1+z.2))%2 := by
  rcases hc with rfl|rfl <;> simp [ray, tip] <;> omega

private lemma band_ready {c e w E : ℕ} (hc : c = 1 ∨ c = 2)
    (he : 8 ∣ e) (hw : 8 ∣ w) (hE : E = min (w+e) 24) :
    Ready c (w+e-24) (decide (E < 24)) := by
  by_cases h : E < 24
  · rw [decide_eq_true h, show w+e-24 = 0 by omega]
    exact ready_zero c
  · rw [decide_eq_false h]
    exact ready hc (by omega)

private lemma run_depth {c : ℕ} {z : Cell} {i : ℤ} (hc : c = 1 ∨ c = 2)
    (hpar : (z.1+z.2)%2 = i%2) (hlo : 0 ≤ ((1+c:ℕ):ℤ)*i - L c z)
    (hd : ((1+c:ℕ):ℤ)*i - L c z ≤ 7*(c:ℤ)) :
    let d := ((((1+c:ℕ):ℤ)*i - L c z) / (c:ℤ)).toNat
    d ≤ 7 ∧ (c:ℤ)*d = ((1+c:ℕ):ℤ)*i - L c z := by
  rcases hc with rfl|rfl <;> norm_num [L] at hlo hd ⊢ <;> omega

theorem readAt_ok {c e w E seed : ℕ} {z : Cell} {i : ℤ}
    (hc : c = 1 ∨ c = 2) (he : 8 ∣ e) (hw : 8 ∣ w) (hE : E = min (w+e) 24)
    (hs : Seed (w+e-24) seed ((w:ℤ)-e-72) ((w:ℤ)-e-72) ((w:ℤ)-e+64))
    (hlo : -2 ≤ i) (hhi : i ≤ 13) (hy : -21 ≤ Y c z) (hy' : Y c z ≤ 13)
    (hd : ((1+c:ℕ):ℤ)*i - L c z ≤ 7*(c:ℤ)) (hpar : (z.1+z.2)%2 = i%2) :
    readAt c E seed z i = true ↔
      ∃ t : ℕ, (t:ℤ) = (w:ℤ)+e+i ∧ ray c e + z + tip w ∈ gen t := by
  let k := ((E:ℤ)+i).toNat
  let d := ((((1+c:ℕ):ℤ)*i - L c z) / (c:ℤ)).toNat
  have hl := ray_L hc e w z
  have hx := ray_Y hc e w z
  dsimp only [readAt]
  split
  · rename_i test
    have hk : (k:ℤ) = (E:ℤ)+i := Int.toNat_of_nonneg test.1
    have ht : ((w+e-24+k:ℕ):ℤ) = (w:ℤ)+e+i := by omega
    have hd' : d ≤ 7 ∧ (c:ℤ)*d = ((1+c:ℕ):ℤ)*i - L c z :=
      run_depth hc hpar test.2 hd
    have hwidth : d ≤ width (decide (E < 24)) k := by
      unfold width
      split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega
    have hsite : Site c (w+e-24+k) d (ray c e + z + tip w) := by
      constructor
      · rcases hc with rfl|rfl <;> omega
      · rw [ray_parity hc]
        omega
    have hreach : Reach c k d (ray c e + z + tip w) ((w:ℤ)-e-72) ((w:ℤ)-e+64) := by
      unfold Reach
      rcases hc with rfl|rfl <;> omega
    have hm := match_all hc (band_ready hc he hw hE) hs k hwidth hsite hreach
    rw [show Y c (ray c e + z + tip w) - ((w:ℤ)-e-72) = Y c z + 72 by omega] at hm
    exact hm.trans ⟨fun h => ⟨_, ht, h⟩, fun ⟨t,h,hp⟩ => by rwa [show w+e-24+k = t by omega]⟩
  · rename_i test
    refine iff_of_false (by decide) ?_
    rintro ⟨t, ht, hp⟩
    have hm := speed hc hp
    rcases hc with rfl|rfl <;> omega

end KnightGate



namespace KnightGate
open KnightBits KnightStrip KnightCopy

/-- The two endpoints of a crossing lie within this range of the ray.
    The last inequality rules out earlier occupancy of the shifted endpoint. -/
def Near (c e : ℕ) (z : Cell) : Prop :=
  -((1+c:ℕ):ℤ) ≤ L c z ∧ L c z < 9*((1+c:ℕ):ℤ) ∧
  -13 ≤ Y c z ∧ Y c z ≤ 5 ∧ -((1+c:ℕ):ℤ) < ((1+c:ℕ):ℤ)*e + L c z

def Sound : Prop :=
  ∀ {c s e u v : ℕ} {z : Cell} {perm : Bool} {t : ℕ},
  (c = 1 ∨ c = 2) → 32 ≤ s → 8 ∣ s → 8 ∣ e → e ≤ s →
  Seed (e-24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64) →
  Seed (s+e-24) v ((s:ℤ)-e-72) ((s:ℤ)-e-72) ((s:ℤ)-e+64) →
  Near c e z → (t ≤ s ∨ perm = true) →
  passedAt c (min e 24) (min (s-e) 32) u v z perm = true →
  Agree s t (ray c e + z)

end KnightGate

namespace KnightEval
open KnightCopy KnightStrip KnightBits KnightGate KnightSeeds

/-- The inverse coordinates of a crossing point. Here `i` is the leading
    coordinate divided by the speed and `w` is the distance form for the ray. -/
def origin (c i w : ℕ) : Cell :=
  if c = 1 then (2*(i:ℤ)+(w:ℤ)%2, (w:ℤ)/2-i)
  else
    let x := (i:ℤ) + ((w:ℤ)+2)/3
    (x,2*x-w)

def origins (c : ℕ) : List Cell :=
  (List.range 8).flatMap fun i => (List.range 5).map (origin c i)

lemma origins_complete {c : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell}
    (hl : 0 ≤ L c p) (hh : L c p < 8*((1+c:ℕ):ℤ))
    (hw : 0 ≤ wall c p) (hw' : wall c p ≤ 4) : p ∈ origins c := by
  refine List.mem_flatMap.mpr ⟨(L c p).toNat / (1+c), List.mem_range.mpr ?_,
    List.mem_map.mpr ⟨(wall c p).toNat, List.mem_range.mpr (by omega), ?_⟩⟩
  · rcases hc with rfl|rfl <;> omega
  · rcases hc with rfl|rfl <;> apply Prod.ext <;>
      simp [origin,L,wall] at * <;> omega

/-- Check all 640 (ray, crossing point, knight step) triples for a seed
    case. The geometric precondition in `checkEdge` selects actual edges. -/
def checkCase (m : ℕ×ℕ×ℕ×ℕ) : Bool :=
  [1,2].all fun c => (origins c).all fun p => steps.all fun d => checkEdge c m p d



def readAtTr (c E seed : ℕ) (tr : List Band) (z : Cell) (i : ℤ) : Bool :=
  let num := ((1+c:ℕ):ℤ)*i - L c z
  if 0 ≤ (E:ℤ)+i ∧ 0 ≤ num then
    let k := ((E:ℤ)+i).toNat
    let band := if k ≤ 37 then tr[37 - k]?.getD [] else (run c (decide (E < 24)) seed k).2
    (get band (num / (c:ℤ)).toNat).testBit (Y c z + 72).toNat
  else false

lemma readAtTr_eq {c : ℕ} (hc : c = 1 ∨ c = 2) (E seed : ℕ) (z : Cell) (i : ℤ) :
    readAtTr c E seed (runTraceAux c (decide (E < 24)) seed 37).2.2 z i =
      readAt c E seed z i := by
  unfold readAtTr readAt
  dsimp only
  by_cases h1 : 0 ≤ (E:ℤ)+i ∧ 0 ≤ ((1+c:ℕ):ℤ)*i - L c z
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : ((E:ℤ)+i).toNat ≤ 37
    · rw [if_pos h2, runTraceAux_get hc _ _ 37 _ h2]
    · rw [if_neg h2]
  · rw [if_neg h1, if_neg h1]

def lockedBitTr (c E seed : ℕ) (tr : List Band) (z : Cell) (b : ℤ) : Bool :=
  readAtTr c E seed tr z (lastAt z b) ||
    steps.any (fun d => readAtTr c E seed tr (z+d) (lastAt (z+d) (b-1)))

def sameTr (c E u v : ℕ) (trU trV : List Band) (z : Cell) (b : ℤ) : Bool :=
  (List.range 15).all fun k =>
    let i := (k:ℤ)-1
    if i ≤ b ∧ (z.1+z.2)%2 = i%2 then
      readAtTr c E u trU z i == readAtTr c 24 v trV z i
    else true

def passedAtTr (c E R u v : ℕ) (trU trV : List Band) (z : Cell) (perm : Bool) : Bool :=
  let b := limit c R z
  sameTr c E u v trU trV z b &&
    ((!perm && decide (b = (R:ℤ))) ||
       (lockedBitTr c E u trU z b && lockedBitTr c 24 v trV z b))

def checkEdgeTr (c : ℕ) (m : ℕ × ℕ × ℕ × ℕ) (trU trV : List Band) (p d : Cell) : Bool :=
  let (E,R,u,v) := m
  let h := ((1+c:ℕ):ℤ)*(R:ℤ)
  let z := ray c E + p
  if wall c (p+d) < 0 ∧ L c p ≤ h ∧ (L c p ≠ h ∨ wall c p ≠ 0) ∧
      (E ≠ 0 ∨ (0 < L c p ∧ 0 ≤ z.1+2*z.2 ∧ z.2 ≤ 2*z.1)) then
    let perm := decide (L c p < h - (if c = 1 then 8 else 1))
    passedAtTr c E R u v trU trV p perm || passedAtTr c E R u v trU trV (p+d) perm
  else true

def checkCaseC (c : ℕ) (m : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (E, _, u, v) := m
  match runTraceAux c (decide (E < 24)) u 37, runTraceAux c false v 37 with
  | (_, _, trU), (_, _, trV) =>
    (origins c).all fun p => steps.all fun d => checkEdgeTr c m trU trV p d

lemma checkCaseC_eq {c : ℕ} (hc : c = 1 ∨ c = 2) (m : ℕ × ℕ × ℕ × ℕ) :
    checkCaseC c m = ((origins c).all fun p => steps.all fun d => checkEdge c m p d) := by
  rcases m with ⟨E, R, u, v⟩
  have hU : ∀ z i, readAtTr c E u (runTraceAux c (decide (E < 24)) u 37).2.2 z i = readAt c E u z i :=
    readAtTr_eq hc E u
  have hV : ∀ z i, readAtTr c 24 v (runTraceAux c false v 37).2.2 z i = readAt c 24 v z i :=
    readAtTr_eq hc 24 v
  simp only [checkCaseC, checkEdgeTr, checkEdge, passedAtTr, passedAt, sameTr, same,
    lockedBitTr, lockedBit, hU, hV]

def checkCaseFast (m : ℕ × ℕ × ℕ × ℕ) : Bool :=
  checkCaseC 1 m && checkCaseC 2 m

lemma checkCaseFast_eq (m : ℕ × ℕ × ℕ × ℕ) : checkCaseFast m = checkCase m := by
  simp only [checkCaseFast, checkCase, List.all_cons, List.all_nil, Bool.and_true,
    checkCaseC_eq (Or.inl rfl), checkCaseC_eq (Or.inr rfl)]

private theorem eval_0_1 : checkCaseC 1 (casesList.getD 0 (0,0,0,0)) = true := by decide +kernel
private theorem eval_0_2 : checkCaseC 2 (casesList.getD 0 (0,0,0,0)) = true := by decide +kernel
private theorem eval_1_1 : checkCaseC 1 (casesList.getD 1 (0,0,0,0)) = true := by decide +kernel
private theorem eval_1_2 : checkCaseC 2 (casesList.getD 1 (0,0,0,0)) = true := by decide +kernel
private theorem eval_2_1 : checkCaseC 1 (casesList.getD 2 (0,0,0,0)) = true := by decide +kernel
private theorem eval_2_2 : checkCaseC 2 (casesList.getD 2 (0,0,0,0)) = true := by decide +kernel
private theorem eval_3_1 : checkCaseC 1 (casesList.getD 3 (0,0,0,0)) = true := by decide +kernel
private theorem eval_3_2 : checkCaseC 2 (casesList.getD 3 (0,0,0,0)) = true := by decide +kernel
private theorem eval_4_1 : checkCaseC 1 (casesList.getD 4 (0,0,0,0)) = true := by decide +kernel
private theorem eval_4_2 : checkCaseC 2 (casesList.getD 4 (0,0,0,0)) = true := by decide +kernel
private theorem eval_5_1 : checkCaseC 1 (casesList.getD 5 (0,0,0,0)) = true := by decide +kernel
private theorem eval_5_2 : checkCaseC 2 (casesList.getD 5 (0,0,0,0)) = true := by decide +kernel
private theorem eval_6_1 : checkCaseC 1 (casesList.getD 6 (0,0,0,0)) = true := by decide +kernel
private theorem eval_6_2 : checkCaseC 2 (casesList.getD 6 (0,0,0,0)) = true := by decide +kernel
private theorem eval_7_1 : checkCaseC 1 (casesList.getD 7 (0,0,0,0)) = true := by decide +kernel
private theorem eval_7_2 : checkCaseC 2 (casesList.getD 7 (0,0,0,0)) = true := by decide +kernel
private theorem eval_8_1 : checkCaseC 1 (casesList.getD 8 (0,0,0,0)) = true := by decide +kernel
private theorem eval_8_2 : checkCaseC 2 (casesList.getD 8 (0,0,0,0)) = true := by decide +kernel
private theorem eval_9_1 : checkCaseC 1 (casesList.getD 9 (0,0,0,0)) = true := by decide +kernel
private theorem eval_9_2 : checkCaseC 2 (casesList.getD 9 (0,0,0,0)) = true := by decide +kernel
private theorem eval_10_1 : checkCaseC 1 (casesList.getD 10 (0,0,0,0)) = true := by decide +kernel
private theorem eval_10_2 : checkCaseC 2 (casesList.getD 10 (0,0,0,0)) = true := by decide +kernel
private theorem eval_11_1 : checkCaseC 1 (casesList.getD 11 (0,0,0,0)) = true := by decide +kernel
private theorem eval_11_2 : checkCaseC 2 (casesList.getD 11 (0,0,0,0)) = true := by decide +kernel
private theorem eval_12_1 : checkCaseC 1 (casesList.getD 12 (0,0,0,0)) = true := by decide +kernel
private theorem eval_12_2 : checkCaseC 2 (casesList.getD 12 (0,0,0,0)) = true := by decide +kernel

theorem all_pass : casesList.all checkCase = true := by
  have h : casesList = (List.range 13).map (fun i => casesList.getD i (0,0,0,0)) := by rfl
  rw [h]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    ← checkCaseFast_eq, checkCaseFast, eval_0_1, eval_0_2, eval_1_1, eval_1_2, eval_2_1, eval_2_2, eval_3_1, eval_3_2, eval_4_1, eval_4_2, eval_5_1, eval_5_2, eval_6_1, eval_6_2, eval_7_1, eval_7_2, eval_8_1, eval_8_2, eval_9_1, eval_9_2, eval_10_1, eval_10_2, eval_11_1, eval_11_2, eval_12_1, eval_12_2, Bool.and_self]

theorem passed {c : ℕ} (hc : c = 1 ∨ c = 2) {m : ℕ×ℕ×ℕ×ℕ} (hm : m ∈ casesList)
    {p d : Cell} (hp : p ∈ origins c) (hd : d ∈ steps) : checkEdge c m p d = true := by
  have h := all_pass
  simp only [checkCase, List.all_eq_true] at h
  exact h m hm c (by simpa using hc) p hp d hd

end KnightEval


namespace KnightGate
open KnightBits OMA.R_oeis_a322051_R1_H1_R1 KnightStrip KnightCopy KnightSeeds KnightEval OMA.S_oeis_a322051

lemma split_ray {c s : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell}
    (h₁ : 0 < L c p) (h₂ : L c p ≤ ((1+c:ℕ):ℤ)*s) :
    ∃ (e : ℕ) (x : Cell), 8 ∣ e ∧ e ≤ s ∧ p = ray c e + x ∧
      0 ≤ L c x ∧ L c x < 8*((1+c:ℕ):ℤ) := by
  let e := 8*((L c p).toNat / (8*(1+c)))
  refine ⟨e,p-ray c e,dvd_mul_right _ _,?_,by simp,?_⟩
  all_goals rcases hc with rfl|rfl <;>
    simp [e,ray,L] at h₁ h₂ ⊢ <;> omega

private lemma shift_wall (c e : ℕ) (p : Cell) :
    wall c (ray c e + p) = wall c p := by
  unfold wall ray
  split <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega

private lemma endpoints {c e : ℕ} (hc : c = 1 ∨ c = 2) {x z : Cell}
    (hl : 0 ≤ L c x) (hh : L c x < 8*((1+c:ℕ):ℤ))
    (hw : 0 ≤ wall c x) (hx : 0 < L c (ray c e + x))
    (hz : z ∈ nbrs x) (hout : wall c z < 0) :
    wall c x ≤ 4 ∧ Near c e x ∧ Near c e z := by
  rw [mem_nbrs'] at hz
  rcases hc with rfl|rfl <;>
    simp [Near,L,Y,wall,ray] at hl hh hw hx hout ⊢ <;>
    rcases hz with h|h|h|h|h|h|h|h <;> omega

/-- The finite test caps the elapsed and remaining times independently.
    The latter cap still exceeds all normalized leading coordinates. -/
private lemma active {c s e : ℕ} (hc : c = 1 ∨ c = 2) (hes : e ≤ s)
    {x d : Cell} (hh : L c x < 8*((1+c:ℕ):ℤ))
    (ed : Edge c s (ray c e+x) (ray c e+(x+d))) :
    let E := min e 24
    let R := min (s-e) 32
    let h := ((1+c:ℕ):ℤ)*(R:ℤ)
    let z := ray c E + x
    (wall c (x+d) < 0 ∧ L c x ≤ h ∧ (L c x ≠ h ∨ wall c x ≠ 0) ∧
      (E ≠ 0 ∨ (0 < L c x ∧ 0 ≤ z.1+2*z.2 ∧ z.2 ≤ 2*z.1))) ∧
      (KnightCopy.Inner c s (ray c e+x) → L c x < h - (if c = 1 then 8 else 1)) := by
  obtain ⟨ha,hb,hl,hu,he,_,hw⟩ := ed
  rw [shift_wall] at hw he
  rcases hc with rfl|rfl <;>
    simp [KnightCopy.Inner,L,ray] at ha hb hl hu he hh hw ⊢ <;> omega

/-- Each crossing of either angular boundary settles one endpoint. -/
theorem gates {n : ℕ} (hn : 5 ≤ n) (sound : Sound) : Gates (2^n) := by
  have hs : 32 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  have hs' : 8 ∣ (2:ℕ)^n := pow_dvd_pow 2 (show 3 ≤ n by omega)
  intro c hc p q hed t ht
  obtain ⟨e,x,he,hes,rfl,hl,hh⟩ := split_ray hc hed.2.2.1 hed.2.2.2.1
  have hq := hed.2.2.2.2.2.1
  rw [← adj,List.mem_toFinset,List.mem_map] at hq
  obtain ⟨d,hd,rfl⟩ := hq
  rw [add_assoc] at hed ⊢
  obtain ⟨ok,hin⟩ := active hc hes hh hed
  have hw : 0 ≤ wall c x := by
    rw [← shift_wall c e]
    rcases hc with rfl|rfl
    · exact hed.1
    · simpa [wall] using sub_nonneg.mpr hed.2.1
  have hxd : x+d ∈ nbrs x := by
    rw [← adj,List.mem_toFinset,List.mem_map]
    exact ⟨d,hd,rfl⟩
  obtain ⟨hw',nx,nz⟩ := endpoints hc hl hh hw hed.2.2.1 hxd ok.1
  obtain ⟨u,v,hm,sa,sb⟩ := masks hn he hes
  have test := KnightEval.passed hc hm (origins_complete hc hl hh hw hw') hd
  dsimp only [checkEdge] at test
  rw [if_pos ok,Bool.or_eq_true] at test
  let perm := decide (L c x < ((1+c:ℕ):ℤ)*((min (2^n-e) 32:ℕ):ℤ) -
    (if c = 1 then 8 else 1))
  have ht' : t+1 ≤ 2^n ∨ perm = true :=
    ht.imp_right (fun h => decide_eq_true (hin h))
  rcases test with ha|hb
  · exact Or.inl (sound hc hs hs' he hes sa sb nx ht' ha)
  · exact Or.inr (sound hc hs hs' he hes sa sb nz (ht'.imp_left (by omega)) hb)

end KnightGate


namespace KnightGate
open KnightBits KnightStrip KnightCopy KnightSettle OMA.S_oeis_a322051

lemma limits {c s e : ℕ} {z : Cell} (hc : c = 1 ∨ c = 2) (hs : 32 ≤ s)
    (hes : e ≤ s) (hn : Near c e z) :
    let b := limit c (min (s-e) 32) z
    0 ≤ b ∧ b ≤ 13 ∧ 0 < (e:ℤ)+b ∧ ((1+c:ℕ):ℤ)*b - L c z ≤ 7*(c:ℤ) := by
  obtain ⟨hl,hh,_,_,_⟩ := hn
  rcases hc with rfl|rfl <;> simp [limit] at hl hh ⊢ <;> omega

lemma center_L (c e : ℕ) (hc : c = 1 ∨ c = 2) :
    L c (ray c e) = ((1+c:ℕ):ℤ)*e := by
  rcases hc with rfl|rfl <;> simp [ray,L]
  omega

lemma center_parity (c e : ℕ) (he : 8 ∣ e) (z : Cell) :
    ((ray c e + z).1 + (ray c e + z).2)%2 = (z.1+z.2)%2 := by
  by_cases hc : c = 1 <;> simp [ray,hc] <;> omega

lemma early {c e s i : ℕ} {z : Cell} (hc : c = 1 ∨ c = 2)
    (hp : ray c e + z + tip s ∈ gen i) :
    ((1+c:ℕ):ℤ)*e + L c z + ((1+c:ℕ):ℤ)*s ≤ ((1+c:ℕ):ℤ)*i := by
  have h := speed hc hp
  rw [L_add,L_add,center_L _ _ hc] at h
  have hv : L c (tip s) = ((1+c:ℕ):ℤ)*s := by
    rcases hc with rfl|rfl <;> simp [L,tip]
    omega
  rwa [hv] at h

lemma no_prior {c e s : ℕ} {z : Cell} (hc : c = 1 ∨ c = 2)
    (hn : Near c e z) : ∀ u < s, ray c e + z + tip s ∉ gen u := by
  intro u hu hp
  have h := early hc hp
  have hv := hn.2.2.2.2
  rcases hc with rfl|rfl <;> simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h hv <;> omega

lemma too_early {c e s i : ℕ} {z : Cell} (hc : c = 1 ∨ c = 2) (hn : Near c e z)
    (hi : (i:ℤ) - e < -1) : Agree s i (ray c e + z) := by
  have hl := hn.1
  apply iff_of_false
  · intro hp
    have h := speed hc hp
    rw [L_add,center_L _ _ hc] at h
    rcases hc with rfl|rfl <;> simp at h hl <;> omega
  · intro hp
    have h := early hc hp
    rcases hc with rfl|rfl <;> simp at h hl <;> omega

lemma at_last (p : Cell) (b : ℤ) :
    b - 1 ≤ lastAt p b ∧ lastAt p b ≤ b ∧ (p.1+p.2)%2 = lastAt p b % 2 := by
  unfold lastAt
  omega

lemma bounds_step {c : ℕ} (hc : c = 1 ∨ c = 2) {d : Cell} (hd : d ∈ steps) :
    -3 ≤ Y c d ∧ Y c d ≤ 3 ∧ -((1+c:ℕ):ℤ) ≤ L c d := by
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide


lemma lock_ok {c e w E u : ℕ} {z : Cell} {b : ℤ} {τ : ℕ}
    (hc : c = 1 ∨ c = 2) (he : 8 ∣ e) (hw : 8 ∣ w) (hE : E = min (w+e) 24)
    (hs : Seed (w+e-24) u ((w:ℤ)-e-72) ((w:ℤ)-e-72) ((w:ℤ)-e+64))
    (hz : Near c e z) (hb : 0 ≤ b) (hb' : b ≤ 13) (hd : ((1+c:ℕ):ℤ)*b - L c z ≤ 7*(c:ℤ))
    (ht : (τ:ℤ) = (w:ℤ)+e+b) (test : lockedBit c E u z b = true) :
    Locked τ (ray c e + z + tip w) := by
  have hy := hz.2.2.1
  have hy' := hz.2.2.2.1
  rw [lockedBit, Bool.or_eq_true] at test
  rcases test with test|test
  · have ha := at_last z b
    have hk : ((1+c:ℕ):ℤ) * lastAt z b - L c z ≤ 7*(c:ℤ) := by
      rcases hc with rfl|rfl <;> omega
    have hh := readAt_ok (z:=z) (i:=lastAt z b) hc he hw hE hs (by omega)
      (by omega) (by omega) (by omega) hk ha.2.2
    obtain ⟨t,ht',hp⟩ := hh.mp test
    exact Or.inl (gen_le (by omega : t ≤ τ) hp)
  · obtain ⟨d,hmem,test⟩ := List.any_eq_true.mp test
    have hd' := bounds_step hc hmem
    have ha := at_last (z+d) (b-1)
    have hk : ((1+c:ℕ):ℤ) * lastAt (z+d) (b-1) - L c (z+d) ≤ 7*(c:ℤ) := by
      rw [L_add]
      rcases hc with rfl|rfl <;> omega
    have hh := readAt_ok (z:=z+d) (i:=lastAt (z+d) (b-1)) hc he hw hE hs (by omega)
      (by omega) (by rw [Y_add]; omega) (by rw [Y_add]; omega) hk ha.2.2
    obtain ⟨t,ht',hp⟩ := hh.mp test
    refine Or.inr ⟨_,?_,gen_le (by omega : t ≤ τ-1) hp⟩
    rw [← add_assoc,shift_nbr,← adj]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hmem,rfl⟩)

lemma read_live {c e w E u : ℕ} {z : Cell} {i : ℤ} {t : ℕ}
    (hc : c = 1 ∨ c = 2) (he : 8 ∣ e) (hw : 8 ∣ w) (hE : E = min (w+e) 24)
    (hs : Seed (w+e-24) u ((w:ℤ)-e-72) ((w:ℤ)-e-72) ((w:ℤ)-e+64))
    (hz : Near c e z) (hi : -1 ≤ i) (hi' : i ≤ 13) (hd : ((1+c:ℕ):ℤ)*i - L c z ≤ 7*(c:ℤ))
    (ht : (t:ℤ) = (e:ℤ)+i) (hp : (z.1+z.2)%2 = i%2) :
    readAt c E u z i = true ↔ ray c e + z + tip w ∈ gen (w+t) := by
  rw [readAt_ok hc he hw hE hs (by omega) hi' (by have := hz.2.2.1; omega)
    (by have := hz.2.2.2.1; omega) hd hp]
  constructor
  · rintro ⟨r,hr,h⟩
    rwa [show w+t = r by omega]
  · intro h
    exact ⟨_,by omega,h⟩

lemma left_seed {e u : ℕ} (hs : Seed (e-24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64)) :
    Seed (0+e-24) u ((0:ℕ)-(e:ℤ)-72) ((0:ℕ)-(e:ℤ)-72) ((0:ℕ)-(e:ℤ)+64) := by
  simpa using hs

lemma plus_zero (p : Cell) : p + tip 0 = p := by
  ext <;> simp [tip]


lemma matched {c e s u v : ℕ} {z : Cell} {b : ℤ} {τ : ℕ}
    (hc : c = 1 ∨ c = 2) (he : 8 ∣ e) (hs : 8 ∣ s) (hs' : 32 ≤ s)
    (hA : Seed (e-24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64))
    (hB : Seed (s+e-24) v ((s:ℤ)-e-72) ((s:ℤ)-e-72) ((s:ℤ)-e+64))
    (hz : Near c e z) (hb : b ≤ 13) (hd : ((1+c:ℕ):ℤ)*b - L c z ≤ 7*(c:ℤ))
    (ht : (τ:ℤ) = (e:ℤ)+b) (test : same c (min e 24) u v z b = true) :
    ∀ t ≤ τ, ((ray c e + z).1+(ray c e + z).2)%2 = (t:ℤ)%2 → Agree s t (ray c e + z) := by
  intro t ht' hpar
  rw [center_parity _ _ he] at hpar
  by_cases low : (t:ℤ) - e < -1
  · exact too_early hc hz low
  let i := (t:ℤ) - e
  have hi : -1 ≤ i := by omega
  have hi' : i ≤ 13 := by omega
  have hip : (z.1+z.2)%2 = i%2 := by omega
  have hk : ((1+c:ℕ):ℤ)*i - L c z ≤ 7*(c:ℤ) := by
    rcases hc with rfl|rfl <;> omega
  have ra := read_live (w:=0) (i:=i) (t:=t) (E:=min e 24) hc he (by decide)
    (by omega) (left_seed hA) hz hi hi' hk (by omega) hip
  rw [plus_zero,zero_add] at ra
  have rb := read_live (i:=i) (t:=t) (E:=24) hc he hs (by omega) hB hz hi hi'
    hk (by omega) hip
  unfold same at test
  have hab := List.all_eq_true.mp test (i+1).toNat (List.mem_range.mpr (by omega))
  dsimp only at hab
  rw [show ((i+1).toNat:ℤ)-1 = i by omega, if_pos ⟨by omega,hip⟩, beq_iff_eq] at hab
  unfold Agree
  rw [← ra, ← rb, hab]

theorem sound : Sound := by
  intro c s e u v z perm t hc hs hs8 he hes hu hv hz ht hg
  let b := limit c (min (s-e) 32) z
  obtain ⟨hb,hb',hb₀,hd⟩ := limits hc hs hes hz
  let τ := ((e:ℤ)+b).toNat
  have hτ : (τ:ℤ) = (e:ℤ)+b := Int.toNat_of_nonneg (by exact le_of_lt hb₀)
  unfold passedAt at hg
  dsimp only at hg
  obtain ⟨hmatch,hrest⟩ := (Bool.and_eq_true _ _).mp hg
  apply settle (τ:=τ) (by omega) (by change 0 < ((e:ℤ)+b).toNat; omega)
    (no_prior hc hz) (matched hc he hs8 hs hu hv hz hb' hd hτ hmatch)
  rcases (Bool.or_eq_true _ _).mp hrest with time|perm'
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at time
    left
    have hcap : b = ((min (s-e) 32 : ℕ):ℤ) := time.2
    have hshort : b ≤ 13 := hb'
    have hsmall : t ≤ s := ht.resolve_right (by intro h; have := time.1; simp [h] at this)
    omega
  · right
    obtain ⟨ha,hb''⟩ := (Bool.and_eq_true _ _).mp perm'
    have A := lock_ok (w:=0) (τ:=τ) hc he (by decide) (by omega) (left_seed hu)
      hz hb hb' hd (by omega) ha
    rw [plus_zero] at A
    exact ⟨A,lock_ok hc he hs8 (by omega) hv hz hb hb' hd (by omega) hb''⟩

end KnightGate

namespace KnightUnguarded
open KnightBits KnightStrip KnightCopy OMA.R_oeis_a322051_R1_H1_R1 OMA.S_oeis_a322051

lemma angular_step {s t : ℕ} {p q : Cell} (ht : t + 1 ≤ s) (g : Gates s)
    (hp1 : 0 ≤ p.1 + 2*p.2) (hp2 : p.2 ≤ 2*p.1) (hnz : p.1 ≠ 0 ∨ p.2 ≠ 0)
    (hx : p.1 ≤ 2*((t+1:ℕ):ℤ)) (hl : p.1 + p.2 ≤ 3*((t+1:ℕ):ℤ))
    (hapex1 : p.1 ≠ 2*(s:ℤ) ∨ p.1 + 2*p.2 ≠ 0)
    (hapex2 : p.1 + p.2 ≠ 3*(s:ℤ) ∨ 2*p.1 - p.2 ≠ 0)
    (hq : q ∈ nbrs p) (ho : q.1 + 2*q.2 < 0 ∨ 2*q.1 < q.2) :
    Agree s (t + 1) p ∨ Agree s t q := by
  rcases ho with ho | ho
  · apply g 1 (Or.inl rfl) p q _ t (Or.inl ht)
    refine ⟨hp1, hp2, ?_, ?_, ?_, hq, ?_⟩ <;>
      simp only [L, wall, ↓reduceIte] <;> push_cast <;> omega
  · apply g 2 (Or.inr rfl) p q _ t (Or.inl ht)
    refine ⟨hp1, hp2, ?_, ?_, ?_, hq, ?_⟩ <;>
      simp only [L, wall, show (2:ℕ) ≠ 1 by decide, ↓reduceIte] <;> push_cast <;> omega

lemma copy_lt {n : ℕ} (_hn : 5 ≤ n) (g : Gates (2^n)) (t : ℕ) (ht : t < 2^n)
    (p : Cell) (hp1 : 0 ≤ p.1 + 2*p.2) (hp2 : p.2 ≤ 2*p.1) :
    Agree (2^n) t p := by
  induction t generalizing p with
  | zero =>
    by_cases hnz : p = (0, 0)
    · subst p; exact center _ _
    · apply outside
      obtain ⟨x, y⟩ := p
      simp only [Prod.mk.injEq] at hnz hp1 hp2 ⊢
      omega
  | succ t ih =>
    by_cases hnz : p = (0, 0)
    · subst p; exact center _ _
    have hnz' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! h
      exact hnz (Prod.ext h.1 h.2)
    by_cases hx : p.1 ≤ 2*((t+1:ℕ):ℤ)
    case neg => exact outside (Or.inl (by omega))
    by_cases hl : p.1 + p.2 ≤ 3*((t+1:ℕ):ℤ)
    case neg => exact outside (Or.inr (by omega))
    have prev : Agree (2^n) t p := ih (by omega) p hp1 hp2
    by_contra bad
    apply bad
    apply together prev
    intro q hq
    by_cases ho : q.1 + 2*q.2 < 0 ∨ 2*q.1 < q.2
    · exact (angular_step (by omega) g hp1 hp2 hnz' hx hl
        (Or.inl (by omega)) (Or.inl (by omega)) hq ho).resolve_left bad
    · exact ih (by omega) q (by omega) (by omega)

theorem copy_unguarded {n : ℕ} (hn : 5 ≤ n) (g : Gates (2^n)) (t : ℕ) (ht : t ≤ 2^n)
    (p : Cell) (hp1 : 0 ≤ p.1 + 2*p.2) (hp2 : p.2 ≤ 2*p.1)
    (hapex : t < 2^n ∨ (p ≠ (2*(2:ℤ)^n, -(2:ℤ)^n) ∧ p ≠ ((2:ℤ)^n, 2*(2:ℤ)^n))) :
    Agree (2^n) t p := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact copy_lt hn g t hlt p hp1 hp2
  have hap := hapex.resolve_left (lt_irrefl _)
  have hpos : 0 < (2:ℕ)^n := by positivity
  obtain ⟨t0, ht0⟩ : ∃ t0, 2^n = t0 + 1 := ⟨2^n - 1, by omega⟩
  have ht0_lt : t0 < 2^n := by omega
  rw [ht0]
  by_cases hnz : p = (0, 0)
  · subst p; exact center _ _
  have hnz' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! h
    exact hnz (Prod.ext h.1 h.2)
  by_cases hx : p.1 ≤ 2*((t0+1:ℕ):ℤ)
  case neg => exact outside (Or.inl (by omega))
  by_cases hl : p.1 + p.2 ≤ 3*((t0+1:ℕ):ℤ)
  case neg => exact outside (Or.inr (by omega))
  have prev : Agree (t0 + 1) t0 p := by
    rw [← ht0]
    exact copy_lt hn g t0 ht0_lt p hp1 hp2
  by_contra bad
  apply bad
  apply together prev
  intro q hq
  have hcast : ((t0 + 1 : ℕ) : ℤ) = (2:ℤ)^n := by
    have : ((2^n : ℕ) : ℤ) = (2:ℤ)^n := by push_cast; rfl
    rw [← ht0]; exact this
  by_cases ho : q.1 + 2*q.2 < 0 ∨ 2*q.1 < q.2
  · have hg : Gates (t0 + 1) := ht0 ▸ g
    have hap1 : p.1 ≠ 2*((t0+1:ℕ):ℤ) ∨ p.1 + 2*p.2 ≠ 0 := by
      rw [hcast]
      by_contra! h
      exact hap.1 (Prod.ext (by omega) (by omega))
    have hap2 : p.1 + p.2 ≠ 3*((t0+1:ℕ):ℤ) ∨ 2*p.1 - p.2 ≠ 0 := by
      rw [hcast]
      by_contra! h
      exact hap.2 (Prod.ext (by omega) (by omega))
    exact (angular_step le_rfl hg hp1 hp2 hnz' hx hl hap1 hap2 hq ho).resolve_left bad
  · rw [← ht0]
    exact copy_lt hn g t0 ht0_lt q (by omega) (by omega)

end KnightUnguarded

namespace KnightStripOcc
open KnightBits KnightStrip KnightCopy KnightSettle KnightSeeds KnightGate KnightEval
open OMA.R_oeis_a322051_R1_H1_R1 OMA.S_oeis_a322051

def stripOrigins : List Cell :=
  (List.range 8).flatMap fun i => (List.range 7).map (KnightEval.origin 2 i)

lemma stripOrigins_complete {p : Cell}
    (hl : 0 ≤ L 2 p) (hh : L 2 p < 24)
    (hw : 0 ≤ wall 2 p) (hw' : wall 2 p ≤ 6) : p ∈ stripOrigins := by
  refine List.mem_flatMap.mpr ⟨(L 2 p).toNat / 3, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨(wall 2 p).toNat, List.mem_range.mpr (by omega), ?_⟩⟩
  apply Prod.ext <;> simp [KnightEval.origin, L, wall] at * <;> omega

def stripOccBool (R : ℕ) (z : Cell) : Bool :=
  let d := 2 * z.1 - z.2
  let a := z.1
  decide (
    d = 0 ∨
    (d = 1 ∧ a % 4 = 2) ∨
    (d = 2 ∧ a % 4 = 3) ∨
    (d = 3 ∧ a % 2 = 0) ∨
    (d = 4 ∧ a % 2 = 1 ∧ a ≤ (R : ℤ)) ∨
    (d = 5 ∧ a % 2 = 0) ∨
    (d = 6 ∧ (a % 4 = 0 ∨ a % 4 = 1 ∨ a % 8 = 7)))

def checkQuietStep (E R u : ℕ) (z d : Cell) : Bool :=
  let b := limit 2 R z
  let i0 := lastAt z b + 1
  let zd := z + d
  let bq := limit 2 R zd
  decide (0 ≤ bq ∧ bq ≤ 13 ∧ bq ≤ i0 + 1 ∧ 0 < (E : ℤ) + bq ∧ 3 * bq - L 2 zd ≤ 14) &&
    lockedBit 2 E u zd bq &&
    !readAt 2 E u zd (lastAt zd bq) &&
    (if bq = i0 + 1 then
       decide (3 * i0 - L 2 zd ≤ 14) && !readAt 2 E u zd i0
     else true)

def checkStripCell (E R u : ℕ) (z : Cell) : Bool :=
  if decide (L 2 z ≤ 3 * (R : ℤ) ∧ (E ≠ 0 ∨ 0 < z.2) ∧ (R ≠ 0 ∨ z.2 < 0)) then
    let b := limit 2 R z
    let stableOk :=
      decide (b = (R : ℤ)) ||
      lockedBit 2 E u z b ||
      steps.all (checkQuietStep E R u z)
    stableOk && (readAt 2 E u z (lastAt z b) == stripOccBool R z)
  else true

def checkStripCase (m : ℕ × ℕ × ℕ) : Bool :=
  let (E, R, u) := m
  stripOrigins.all (checkStripCell E R u)

def checkQuietStepTr (E R u : ℕ) (tr : List Band) (z d : Cell) : Bool :=
  let b := limit 2 R z
  let i0 := lastAt z b + 1
  let zd := z + d
  let bq := limit 2 R zd
  decide (0 ≤ bq ∧ bq ≤ 13 ∧ bq ≤ i0 + 1 ∧ 0 < (E : ℤ) + bq ∧ 3 * bq - L 2 zd ≤ 14) &&
    lockedBitTr 2 E u tr zd bq &&
    !readAtTr 2 E u tr zd (lastAt zd bq) &&
    (if bq = i0 + 1 then
       decide (3 * i0 - L 2 zd ≤ 14) && !readAtTr 2 E u tr zd i0
     else true)

def checkStripCellTr (E R u : ℕ) (tr : List Band) (z : Cell) : Bool :=
  if decide (L 2 z ≤ 3 * (R : ℤ) ∧ (E ≠ 0 ∨ 0 < z.2) ∧ (R ≠ 0 ∨ z.2 < 0)) then
    let b := limit 2 R z
    let stableOk :=
      decide (b = (R : ℤ)) ||
      lockedBitTr 2 E u tr z b ||
      steps.all (checkQuietStepTr E R u tr z)
    stableOk && (readAtTr 2 E u tr z (lastAt z b) == stripOccBool R z)
  else true

def checkStripCaseFast (m : ℕ × ℕ × ℕ) : Bool :=
  let (E, R, u) := m
  match runTraceAux 2 (decide (E < 24)) u 37 with
  | (_, _, tr) => stripOrigins.all (checkStripCellTr E R u tr)

lemma checkStripCaseFast_eq (m : ℕ × ℕ × ℕ) : checkStripCaseFast m = checkStripCase m := by
  rcases m with ⟨E, R, u⟩
  have hU : ∀ z i, readAtTr 2 E u (runTraceAux 2 (decide (E < 24)) u 37).2.2 z i = readAt 2 E u z i :=
    readAtTr_eq (Or.inr rfl) E u
  have hQ : checkQuietStepTr E R u (runTraceAux 2 (decide (E < 24)) u 37).2.2 = checkQuietStep E R u := by
    funext z d
    simp only [checkQuietStepTr, checkQuietStep, lockedBitTr, lockedBit, hU]
  have hC : checkStripCellTr E R u (runTraceAux 2 (decide (E < 24)) u 37).2.2 = checkStripCell E R u := by
    funext z
    simp only [checkStripCellTr, checkStripCell, lockedBitTr, lockedBit, hU, hQ]
  simp only [checkStripCaseFast, checkStripCase, hC]

private theorem eval_s0 : checkStripCaseFast (stripCases.getD 0 (0,0,0)) = true := by decide +kernel
private theorem eval_s1 : checkStripCaseFast (stripCases.getD 1 (0,0,0)) = true := by decide +kernel
private theorem eval_s2 : checkStripCaseFast (stripCases.getD 2 (0,0,0)) = true := by decide +kernel
private theorem eval_s3 : checkStripCaseFast (stripCases.getD 3 (0,0,0)) = true := by decide +kernel
private theorem eval_s4 : checkStripCaseFast (stripCases.getD 4 (0,0,0)) = true := by decide +kernel
private theorem eval_s5 : checkStripCaseFast (stripCases.getD 5 (0,0,0)) = true := by decide +kernel
private theorem eval_s6 : checkStripCaseFast (stripCases.getD 6 (0,0,0)) = true := by decide +kernel
private theorem eval_s7 : checkStripCaseFast (stripCases.getD 7 (0,0,0)) = true := by decide +kernel
private theorem eval_s8 : checkStripCaseFast (stripCases.getD 8 (0,0,0)) = true := by decide +kernel
private theorem eval_s9 : checkStripCaseFast (stripCases.getD 9 (0,0,0)) = true := by decide +kernel
private theorem eval_s10 : checkStripCaseFast (stripCases.getD 10 (0,0,0)) = true := by decide +kernel
private theorem eval_s11 : checkStripCaseFast (stripCases.getD 11 (0,0,0)) = true := by decide +kernel
private theorem eval_s12 : checkStripCaseFast (stripCases.getD 12 (0,0,0)) = true := by decide +kernel
private theorem eval_s13 : checkStripCaseFast (stripCases.getD 13 (0,0,0)) = true := by decide +kernel
private theorem eval_s14 : checkStripCaseFast (stripCases.getD 14 (0,0,0)) = true := by decide +kernel
private theorem eval_s15 : checkStripCaseFast (stripCases.getD 15 (0,0,0)) = true := by decide +kernel

theorem all_strip_pass : stripCases.all checkStripCase = true := by
  have h : stripCases = (List.range 16).map (fun i => stripCases.getD i (0,0,0)) := by rfl
  rw [h]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    ← checkStripCaseFast_eq, eval_s0, eval_s1, eval_s2, eval_s3, eval_s4, eval_s5, eval_s6,
    eval_s7, eval_s8, eval_s9, eval_s10, eval_s11, eval_s12, eval_s13, eval_s14, eval_s15,
    Bool.and_self]

lemma strip_passed {m : ℕ × ℕ × ℕ} (hm : m ∈ stripCases) {z : Cell} (hz : z ∈ stripOrigins) :
    checkStripCell m.1 m.2.1 m.2.2 z = true := by
  have h := all_strip_pass
  simp only [checkStripCase, List.all_eq_true] at h
  exact h m hm z hz

lemma read_zero2 {e E u : ℕ} {z : Cell} {i : ℤ} {t : ℕ}
    (he : 8 ∣ e) (hE : E = min e 24)
    (hs : Seed (e - 24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64))
    (hlo : -2 ≤ i) (hhi : i ≤ 13) (hy : -21 ≤ Y 2 z) (hy' : Y 2 z ≤ 13)
    (hd : 3 * i - L 2 z ≤ 14) (ht : (t : ℤ) = (e : ℤ) + i) (hp : (z.1 + z.2) % 2 = i % 2) :
    readAt 2 E u z i = true ↔ ray 2 e + z ∈ gen t := by
  have h := readAt_ok (c := 2) (e := e) (w := 0) (E := E) (seed := u) (z := z) (i := i)
    (Or.inr rfl) he (by decide) (by omega) (left_seed hs) hlo hhi hy hy' (by simpa using hd) hp
  rw [plus_zero] at h
  exact h.trans ⟨fun ⟨r, hr, hmem⟩ => by rwa [show t = r by omega],
    fun hmem => ⟨t, by omega, hmem⟩⟩

lemma gen_at_last2 {e : ℕ} {z : Cell} {b : ℤ} {τ : ℕ}
    (he : 8 ∣ e) (hb0 : 0 < (e : ℤ) + b) (ht : (τ : ℤ) = (e : ℤ) + b) :
    let τL := ((e : ℤ) + lastAt z b).toNat
    (τL : ℤ) = (e : ℤ) + lastAt z b ∧
      (ray 2 e + z ∈ gen τ ↔ ray 2 e + z ∈ gen τL) := by
  have ha := at_last z b
  let τL := ((e : ℤ) + lastAt z b).toNat
  have hτL : (τL : ℤ) = (e : ℤ) + lastAt z b := Int.toNat_of_nonneg (by omega)
  refine ⟨hτL, ?_⟩
  rcases eq_or_lt_of_le ha.2.1 with heq | hlt
  · have hsame : τ = τL := by omega
    rw [hsame]
  · have hstep : τ = τL + 1 := by omega
    rw [hstep]
    refine ⟨fun hp => ?_, fun hp => gen_mono _ hp⟩
    by_contra hn
    have hb : Born (τL + 1) (ray 2 e + z) :=
      (born_front (by omega)).mpr (Finset.mem_sdiff.mpr ⟨hp, hn⟩)
    have hpar := born_parity hb
    rw [center_parity 2 e he z] at hpar
    omega

lemma read_last2 {e E u : ℕ} {z : Cell} {b : ℤ} {τ : ℕ}
    (he : 8 ∣ e) (hE : E = min e 24)
    (hs : Seed (e - 24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64))
    (hb : 0 ≤ b) (hb' : b ≤ 13) (hb0 : 0 < (e : ℤ) + b)
    (hy : -21 ≤ Y 2 z) (hy' : Y 2 z ≤ 13)
    (hd : 3 * b - L 2 z ≤ 14) (ht : (τ : ℤ) = (e : ℤ) + b) :
    readAt 2 E u z (lastAt z b) = true ↔ ray 2 e + z ∈ gen τ := by
  have ha := at_last z b
  obtain ⟨hτL, heq⟩ := gen_at_last2 (z := z) he hb0 ht
  have hr := read_zero2 he hE hs (by omega) (by omega) hy hy' (by omega) hτL ha.2.2
  exact hr.trans heq.symm

lemma lock_zero2 {e E u : ℕ} {z : Cell} {b : ℤ} {τ : ℕ}
    (he : 8 ∣ e) (hE : E = min e 24)
    (hs : Seed (e - 24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64))
    (hb : 0 ≤ b) (hb' : b ≤ 13) (hb0 : 0 < (e : ℤ) + b)
    (hy : -18 ≤ Y 2 z) (hy' : Y 2 z ≤ 10)
    (hd : 3 * b - L 2 z ≤ 14) (ht : (τ : ℤ) = (e : ℤ) + b)
    (test : lockedBit 2 E u z b = true) :
    Locked τ (ray 2 e + z) := by
  rw [lockedBit, Bool.or_eq_true] at test
  rcases test with test | test
  · exact Or.inl ((read_last2 he hE hs hb hb' hb0 (by omega) (by omega) hd ht).mp test)
  · obtain ⟨d, hmem, test⟩ := List.any_eq_true.mp test
    have hd' := bounds_step (Or.inr rfl) hmem
    have ha := at_last (z + d) (b - 1)
    have hk : 3 * lastAt (z + d) (b - 1) - L 2 (z + d) ≤ 14 := by
      rw [L_add]; simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hd'; omega
    have hh := readAt_ok (c := 2) (e := e) (w := 0) (E := E) (seed := u)
      (z := z + d) (i := lastAt (z + d) (b - 1))
      (Or.inr rfl) he (by decide) (by omega) (left_seed hs) (by omega) (by omega)
      (by rw [Y_add]; omega) (by rw [Y_add]; omega) (by simpa using hk) ha.2.2
    rw [plus_zero] at hh
    obtain ⟨t, ht', hp⟩ := hh.mp test
    refine Or.inr ⟨_, ?_, gen_le (by omega : t ≤ τ - 1) hp⟩
    rw [← add_assoc, ← adj]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hmem, rfl⟩)

lemma quiet_step_sound {e E R u : ℕ} {z d : Cell}
    (he : 8 ∣ e) (hE : E = min e 24)
    (hs : Seed (e - 24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64))
    (hd_mem : d ∈ steps) (_hb : 0 ≤ limit 2 R z) (_hb' : limit 2 R z ≤ 12)
    (hy : -7 ≤ Y 2 z) (hy' : Y 2 z ≤ 4)
    (htest : checkQuietStep E R u z d = true) :
    ∀ v : ℕ, (e : ℤ) + (lastAt z (limit 2 R z) + 1) ≤ (v : ℤ) →
      ray 2 e + (z + d) ∉ gen v := by
  have ha := at_last z (limit 2 R z)
  have hd_b := bounds_step (Or.inr rfl) hd_mem
  have hmov := movement (Or.inr rfl) hd_mem
  have hy_zd1 : -18 ≤ Y 2 (z + d) := by rw [Y_add]; omega
  have hy_zd2 : Y 2 (z + d) ≤ 10 := by rw [Y_add]; omega
  unfold checkQuietStep at htest
  dsimp only at htest
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at htest
  obtain ⟨⟨⟨⟨hbq0, hbq13, hbq_hi, hEbq, hdbq⟩, hlock⟩, hnread⟩, hif⟩ := htest
  have hebq : 0 < (e : ℤ) + limit 2 R (z + d) := by omega
  let τq := ((e : ℤ) + limit 2 R (z + d)).toNat
  have hτq : (τq : ℤ) = (e : ℤ) + limit 2 R (z + d) := Int.toNat_of_nonneg (by omega)
  have hL : Locked τq (ray 2 e + (z + d)) :=
    lock_zero2 he hE hs hbq0 (by omega) hebq hy_zd1 hy_zd2 hdbq hτq hlock
  have hE_τq : ray 2 e + (z + d) ∉ gen τq := by
    intro hmem
    have hr := (read_last2 he hE hs hbq0 (by omega) hebq (by omega) (by omega) hdbq hτq).mpr hmem
    rw [hnread] at hr
    exact Bool.noConfusion hr
  intro v hv
  by_cases hle : τq ≤ v
  · intro hmem
    exact hE_τq ((KnightSettle.stable (by omega : 0 < τq) hle hL).mp hmem)
  · have hbq_eq : limit 2 R (z + d) = (lastAt z (limit 2 R z) + 1) + 1 := by omega
    rw [if_pos hbq_eq] at hif
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hif
    obtain ⟨hdi0, hnread0⟩ := hif
    have hv_eq : (v : ℤ) = (e : ℤ) + (lastAt z (limit 2 R z) + 1) := by omega
    have hpar_zd : ((z + d).1 + (z + d).2) % 2 = (lastAt z (limit 2 R z) + 1) % 2 := by
      have : (z + d).1 + (z + d).2 = (z.1 + z.2) + (d.1 + d.2) := by
        simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [this]
      omega
    intro hmem
    have hr0 := (read_zero2 he hE hs (by omega) (by omega) (by omega) (by omega)
      hdi0 hv_eq hpar_zd).mpr hmem
    rw [hnread0] at hr0
    exact Bool.noConfusion hr0

theorem strip_point {m : ℕ} (hm : 4 ≤ m) {a b : ℤ}
    (hb0 : 0 < b) (hblt : b < 2 * (2:ℤ)^m)
    (hw0 : 0 ≤ 2*a - b) (hw6 : 2*a - b ≤ 6)
    (hsum : a + b ≤ 3 * (2:ℤ)^m) :
    (a, b) ∈ gen (2^m) ↔
      (2*a - b = 0 ∨
       (2*a - b = 1 ∧ a % 4 = 2) ∨
       (2*a - b = 2 ∧ a % 4 = 3) ∨
       (2*a - b = 3 ∧ a % 2 = 0) ∨
       (2*a - b = 4 ∧ a % 2 = 1 ∧ a ≤ (2:ℤ)^m) ∨
       (2*a - b = 5 ∧ a % 2 = 0) ∨
       (2*a - b = 6 ∧ (a % 4 = 0 ∨ a % 4 = 1 ∨ a % 8 = 7))) := by
  let s : ℕ := 2^m
  have hs16 : 16 ≤ s := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hs8 : 8 ∣ s := pow_dvd_pow 2 (by omega : 3 ≤ m)
  have hscast : ((s : ℕ) : ℤ) = (2:ℤ)^m := by dsimp only [s]; push_cast; rfl
  have hLpos : 0 < L 2 (a, b) := by simp [L]; omega
  have hLle : L 2 (a, b) ≤ ((1 + 2 : ℕ) : ℤ) * s := by simp [L, hscast]; omega
  obtain ⟨e, z, he, hes, hab, hl, hh⟩ := split_ray (c := 2) (s := s) (Or.inr rfl) hLpos hLle
  have ha_eq : a = (e : ℤ) + z.1 := by
    have := congrArg Prod.fst hab; simp [ray] at this; omega
  have hb_eq : b = 2 * (e : ℤ) + z.2 := by
    have := congrArg Prod.snd hab; simp [ray] at this; omega
  have hwz0 : 0 ≤ wall 2 z := by simp [wall]; omega
  have hwz6 : wall 2 z ≤ 6 := by simp [wall]; omega
  have hz_mem : z ∈ stripOrigins := stripOrigins_complete hl hh hwz0 hwz6
  obtain ⟨u, hcase, hseed⟩ := strip_masks hm he hes
  let E := min e 24
  let R := min (s - e) 32
  have hcell := strip_passed hcase hz_mem
  dsimp only at hcell
  have hcond : L 2 z ≤ 3 * (R : ℤ) ∧ (E ≠ 0 ∨ 0 < z.2) ∧ (R ≠ 0 ∨ z.2 < 0) := by
    simp only [L] at hl hh ⊢
    dsimp only [E, R]
    refine ⟨by omega, by omega, by omega⟩
  unfold checkStripCell at hcell
  rw [if_pos (decide_eq_true hcond), Bool.and_eq_true, beq_iff_eq] at hcell
  obtain ⟨hstab, hval⟩ := hcell
  let b_lim := limit 2 R z
  have hb_lo : 0 ≤ b_lim := by simp [b_lim, limit, L] at hl hh ⊢; omega
  have hb_hi : b_lim ≤ 12 := by simp [b_lim, limit, L] at hl hh ⊢; omega
  have hb_pos : 0 < (e : ℤ) + b_lim := by
    dsimp only [b_lim, limit, E, R] at hcond ⊢
    simp [L] at hl hh hcond ⊢
    omega
  have hd_lim : 3 * b_lim - L 2 z ≤ 14 := by simp [b_lim, limit, L] at hl hh ⊢; omega
  have hy_lo : -7 ≤ Y 2 z := by simp [L, Y, wall] at hl hh hwz0 hwz6 ⊢; omega
  have hy_hi : Y 2 z ≤ 4 := by simp [L, Y, wall] at hl hh hwz0 hwz6 ⊢; omega
  let τ := ((e : ℤ) + b_lim).toNat
  have hτ : (τ : ℤ) = (e : ℤ) + b_lim := Int.toNat_of_nonneg (by omega)
  have hτ_pos : 0 < τ := by omega
  have hτ_le : τ ≤ s := by
    dsimp only [b_lim, limit, R] at hτ
    omega
  have hread : (readAt 2 E u z (lastAt z b_lim) = true) ↔ ray 2 e + z ∈ gen τ :=
    read_last2 he rfl hseed hb_lo (by omega) hb_pos (by omega) (by omega) hd_lim hτ
  have hgen_eq : ray 2 e + z ∈ gen s ↔ ray 2 e + z ∈ gen τ := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hstab
    rcases hstab with (hbR | hlock) | hquiet
    · have hs_eq : s = τ := by
        dsimp only [b_lim, limit, R] at hbR hτ
        simp [L] at hl hh hbR hτ
        omega
      rw [hs_eq]
    · have hL : Locked τ (ray 2 e + z) :=
        lock_zero2 he rfl hseed hb_lo (by omega) hb_pos (by omega) (by omega) hd_lim hτ hlock
      exact KnightSettle.stable hτ_pos hτ_le hL
    · refine ⟨fun hp => ?_, fun hp => gen_le hτ_le hp⟩
      obtain ⟨ub, _, hborn⟩ := exists_born hp
      have ha_last := at_last z b_lim
      by_cases hub_le : (ub : ℤ) ≤ (e : ℤ) + lastAt z b_lim
      · exact gen_le (by omega : ub ≤ τ) hborn.1
      · have hpar := born_parity hborn
        rw [center_parity 2 e he z] at hpar
        have hub_ge : (e : ℤ) + (lastAt z b_lim + 1) + 1 ≤ (ub : ℤ) := by omega
        obtain ⟨v, rfl⟩ : ∃ v, ub = v + 1 := ⟨ub - 1, by omega⟩
        have hv_ge : (e : ℤ) + (lastAt z b_lim + 1) ≤ (v : ℤ) := by omega
        have hone := one_nbr ((born_front (by omega)).mp hborn)
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hone
        have hq_mem : q ∈ (nbrs (ray 2 e + z)).filter (· ∈ gen v) := by rw [hq]; simp
        obtain ⟨hq_nbr, hq_gen⟩ := Finset.mem_filter.mp hq_mem
        rw [← adj, List.mem_toFinset, List.mem_map] at hq_nbr
        obtain ⟨d, hd_mem, rfl⟩ := hq_nbr
        rw [add_assoc] at hq_gen
        have hq_test := List.all_eq_true.mp hquiet d hd_mem
        exact (quiet_step_sound he rfl hseed hd_mem hb_lo hb_hi hy_lo hy_hi hq_test v hv_ge hq_gen).elim
  rw [hab, hgen_eq, ← hread, hval]
  unfold stripOccBool
  rw [decide_eq_true_eq]
  have he8 : (e : ℤ) % 8 = 0 := by
    obtain ⟨k, rfl⟩ := he; push_cast; omega
  have h2ab : 2 * a - b = 2 * z.1 - z.2 := by omega
  have hmod2 : a % 2 = z.1 % 2 := by omega
  have hmod4 : a % 4 = z.1 % 4 := by omega
  have hmod8 : a % 8 = z.1 % 8 := by omega
  have ha_le : 2 * z.1 - z.2 = 4 → (a ≤ (2:ℤ)^m ↔ z.1 ≤ (R : ℤ)) := by
    intro hd4
    rw [← hscast, ha_eq]
    dsimp only [R]
    simp only [L] at hl hh
    omega
  rw [h2ab, hmod2, hmod4, hmod8]
  by_cases hd4 : 2 * z.1 - z.2 = 4
  · simp only [hd4, ha_le hd4]; rfl
  · simp only [hd4, false_and]

end KnightStripOcc

namespace KnightDiamond
open Finset KnightBits KnightPascal KnightStrip KnightCopy
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

lemma no_diag_lag1 {t : ℕ} {p : Cell} (hsum : p.1 + p.2 = 3 * (t : ℤ) - 1) :
    p ∉ gen t := by
  intro hmem
  obtain ⟨u, hu_le, hb⟩ := exists_born hmem
  have hs := sum_bound hb.1
  have hu_eq : u = t := by omega
  subst hu_eq
  have hpar := born_parity hb
  omega

lemma on_diag_prev {n : ℕ} (hn : 5 ≤ n) (p : Cell)
    (hsum : p.1 + p.2 = 3 * (2 : ℤ)^n - 3)
    (hd : -(2 : ℤ)^n + 1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (2 : ℤ)^n - 1) :
    p ∈ gen (2^n - 1) := by
  have hpos : 32 ≤ (2 : ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hcast : ((2^n - 1 : ℕ) : ℤ) = (2 : ℤ)^n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have heven : (2 : ℤ)^n % 2 = 0 := by
    have hdvd : (2 : ℤ)^1 ∣ (2 : ℤ)^n := pow_dvd_pow 2 (by omega : 1 ≤ n)
    rw [pow_one] at hdvd
    exact Int.emod_eq_zero_of_dvd hdvd
  rw [diagonal (by rw [hcast]; omega), row_full n]
  exact ⟨by omega, by omega, by omega⟩

theorem d2_empty {m : ℕ} (hm : 4 ≤ m) (j : ℕ) (a b : ℤ)
    (hab : -1 ≤ a + b ∨ a + b = -2 ∨ a + b = -4)
    (hlo : 3 * (j : ℤ) < b - a)
    (hhi : b - a < 4 * (2 : ℤ)^m - 3 * (j : ℤ)) :
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∉ gen (2^(m + 1) + j) := by
  let s : ℤ := (2 : ℤ)^m
  have hs16 : 16 ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * s := by dsimp only [s]; rw [pow_succ]; ring
  have hpowN : 32 ≤ (2 : ℕ)^(m + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ m + 1)
  have hcast2 : ((2^(m + 1) : ℕ) : ℤ) = 2 * s := by push_cast; exact hpowZ
  change (4 * s + a, 2 * s + b) ∉ gen (2^(m + 1) + j)
  induction j generalizing a b with
  | zero =>
    rw [Nat.add_zero]
    push_cast at hlo hhi
    by_cases hgt : 1 ≤ a + b
    · intro hmem
      have hsb := sum_bound hmem
      rw [hcast2] at hsb
      dsimp only at hsb
      omega
    by_cases hzero : a + b = 0
    · intro hmem
      have hdiag := (diagonal (p := (4 * s + a, 2 * s + b))
        (by rw [hcast2]; dsimp only; omega)).mp hmem
      rw [row_pow (m + 1), hpowZ] at hdiag
      dsimp only at hdiag
      omega
    by_cases hm1 : a + b = -1
    · exact no_diag_lag1 (by rw [hcast2]; dsimp only; omega)
    have h24 : a + b = -2 ∨ a + b = -4 := by omega
    intro hmem
    have hnot_prev : (4 * s + a, 2 * s + b) ∉ gen (2^(m + 1) - 1) := by
      have hcast1 : ((2^(m + 1) - 1 : ℕ) : ℤ) = 2 * s - 1 := by
        rw [Nat.cast_sub (by omega), hcast2]; rfl
      rcases h24 with h2 | h4
      · intro hp
        have hsb := sum_bound hp
        rw [hcast1] at hsb
        dsimp only at hsb
        omega
      · exact no_diag_lag1 (by rw [hcast1]; dsimp only; omega)
    have hborn : Born (2^(m + 1)) (4 * s + a, 2 * s + b) :=
      (born_front (by omega)).mpr (mem_sdiff.mpr ⟨hmem, hnot_prev⟩)
    have hcl := KnightStrip.clear (c := 2) (t := 2^(m + 1)) (Or.inr rfl)
      (pow_dvd_pow 2 (by omega : 3 ≤ m + 1)) hborn
    simp only [L, show (2 : ℕ) ≠ 1 by decide, if_false, hcast2, Nat.cast_ofNat] at hcl
    omega
  | succ j ih =>
    push_cast at hlo hhi
    have hnot_old : (4 * s + a, 2 * s + b) ∉ gen (2^(m + 1) + j) :=
      ih a b hab (by omega) (by omega)
    by_cases h24 : a + b = -2 ∨ a + b = -4
    · rw [← Nat.add_assoc]
      intro hmem
      have hfix := (KnightCopy.fixed (n := m + 1) (t := 2^(m + 1) + j)
        (by omega : 5 ≤ m + 1) (Nat.le_add_right _ _)
        (p := (4 * s + a, 2 * s + b))
        (by rw [hcast2]; dsimp only; omega)
        (by rw [hcast2]; dsimp only; omega)
        (by rw [hcast2, abs_le]; dsimp only; omega)).mp hmem
      exact hnot_old hfix
    have hge1 : -1 ≤ a + b := by omega
    rw [← Nat.add_assoc]
    intro hmem
    have hcard : ((nbrs (4 * s + a, 2 * s + b)).filter (· ∈ gen (2^(m + 1) + j))).card = 1 :=
      ((birth_iff _ _).mp hmem).resolve_left hnot_old
    by_cases hzero : a + b = 0
    · let q1 : Cell := (4 * s + a - 1, 2 * s + b - 2)
      let q2 : Cell := (4 * s + a - 2, 2 * s + b - 1)
      have hq1_nbr : q1 ∈ nbrs (4 * s + a, 2 * s + b) := by
        rw [mem_nbrs']; dsimp only [q1]; omega
      have hq2_nbr : q2 ∈ nbrs (4 * s + a, 2 * s + b) := by
        rw [mem_nbrs']; dsimp only [q2]; omega
      have hq1_gen : q1 ∈ gen (2^(m + 1) + j) :=
        gen_le (by omega : 2^(m + 1) - 1 ≤ 2^(m + 1) + j)
          (on_diag_prev (n := m + 1) (by omega) q1
            (by rw [hpowZ]; dsimp only [q1]; omega)
            (by rw [hpowZ]; dsimp only [q1]; omega))
      have hq2_gen : q2 ∈ gen (2^(m + 1) + j) :=
        gen_le (by omega : 2^(m + 1) - 1 ≤ 2^(m + 1) + j)
          (on_diag_prev (n := m + 1) (by omega) q2
            (by rw [hpowZ]; dsimp only [q2]; omega)
            (by rw [hpowZ]; dsimp only [q2]; omega))
      obtain ⟨u, hu⟩ := card_eq_one.mp hcard
      have e1 : q1 = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨hq1_nbr, hq1_gen⟩)
      have e2 : q2 = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨hq2_nbr, hq2_gen⟩)
      have hfst := congrArg Prod.fst (e1.trans e2.symm)
      dsimp only [q1, q2] at hfst
      omega
    · obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 <
        ((nbrs (4 * s + a, 2 * s + b)).filter (· ∈ gen (2^(m + 1) + j))).card)
      obtain ⟨hq_nbr, hq_gen⟩ := mem_filter.mp hq
      let aq : ℤ := q.1 - 4 * s
      let bq : ℤ := q.2 - 2 * s
      have hq_eq : (4 * s + aq, 2 * s + bq) = q := by
        ext <;> dsimp only [aq, bq] <;> ring
      have hstep := (mem_nbrs' _ _).mp hq_nbr
      have hab_q : -1 ≤ aq + bq ∨ aq + bq = -2 ∨ aq + bq = -4 := by
        dsimp only [aq, bq]
        rcases hstep with h | h | h | h | h | h | h | h <;> omega
      have hlo_q : 3 * (j : ℤ) < bq - aq := by
        dsimp only [aq, bq]
        rcases hstep with h | h | h | h | h | h | h | h <;> omega
      have hhi_q : bq - aq < 4 * s - 3 * (j : ℤ) := by
        dsimp only [aq, bq]
        rcases hstep with h | h | h | h | h | h | h | h <;> omega
      exact ih aq bq hab_q hlo_q hhi_q (hq_eq.symm ▸ hq_gen)

end KnightDiamond


namespace KnightPacked
open Finset OMA.S_oeis_a322051

def sqBit (x y : ℤ) : ℕ := (1049600 + 1024*x + y).toNat

def uniqueEight (a b c d e f g h : ℕ) : ℕ :=
  (a ||| b ||| c ||| d ||| e ||| f ||| g ||| h) ^^^
    ((a &&& b) ||| (c &&& d) ||| (e &&& f) ||| (g &&& h) |||
      ((a ||| b) &&& (c ||| d)) ||| ((e ||| f) &&& (g ||| h)) |||
      ((a ||| b ||| c ||| d) &&& (e ||| f ||| g ||| h)))

def nextPacked (u : ℕ) : ℕ :=
  u ||| uniqueEight (u >>> 1026) (u >>> 2049) (u <<< 1022) (u <<< 2047)
    (u >>> 1022) (u >>> 2047) (u <<< 1026) (u <<< 2049)

def packed : ℕ → ℕ
  | 0 => 1 <<< 1049600
  | n+1 => nextPacked (packed n)

lemma singleBit (a b c d e f g h i : ℕ) :
    (uniqueEight a b c d e f g h).testBit i = true ↔
      (a.testBit i).toNat +
      (b.testBit i).toNat +
      (c.testBit i).toNat +
      (d.testBit i).toNat +
      (e.testBit i).toNat +
      (f.testBit i).toNat +
      (g.testBit i).toNat +
      (h.testBit i).toNat = 1 := by
  have hh : ∀ a b c d e f g h : Bool,
      ((a || b || c || d || e || f || g || h) ^^
    ((a && b) || (c && d) || (e && f) || (g && h) ||
      ((a || b) && (c || d)) || ((e || f) && (g || h)) ||
      ((a || b || c || d) && (e || f || g || h)))) = true ↔
        a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat = 1 := by
    decide +kernel
  simp only [uniqueEight, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  exact hh _ _ _ _ _ _ _ _

def alive (n : ℕ) (p : ℤ × ℤ) := decide (p ∈ gen n)

lemma nbCount (n : ℕ) (x y : ℤ) :
    ((nbrs (x, y)).filter (· ∈ gen n)).card =
    (alive n (x + 1, y + 2)).toNat +
    (alive n (x + 2, y + 1)).toNat +
    (alive n (x - 1, y + 2)).toNat +
    (alive n (x - 2, y + 1)).toNat +
    (alive n (x + 1, y - 2)).toNat +
    (alive n (x + 2, y - 1)).toNat +
    (alive n (x - 1, y - 2)).toNat +
    (alive n (x - 2, y - 1)).toNat := by
  rw [card_filter, nbrs, sum_image (by intro a _ b _ h; exact add_left_cancel h)]
  unfold knight
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  have ha (p : ℤ × ℤ) : (alive n p).toNat = if p ∈ gen n then 1 else 0 := by
    by_cases h : p ∈ gen n <;> simp [alive, h]
  simp only [ha, Prod.mk_add_mk, sub_eq_add_neg, add_assoc]

lemma ruleStep (n : ℕ) (x y : ℤ) :
    (x, y) ∈ gen (n + 1) ↔ (x, y) ∈ gen n ∨
      ((nbrs (x, y)).filter (· ∈ gen n)).card = 1 := by
  rw [gen, mem_union, mem_filter]
  constructor
  · exact fun h => h.imp_right fun g => g.2.2
  rintro (h | h)
  · exact Or.inl h
  by_cases old : (x, y) ∈ gen n
  · exact Or.inl old
  have pos := card_pos.mp (show 0 < ((nbrs (x, y)).filter (· ∈ gen n)).card by omega)
  obtain ⟨a, ha⟩ := pos
  obtain ⟨hn, hm⟩ := mem_filter.mp ha
  refine Or.inr ⟨mem_biUnion.mpr ⟨a, hm, ?_⟩, old, h⟩
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hn
  have sym : ∀ d ∈ knight, -d ∈ knight := by decide
  exact mem_image.mpr ⟨-d, sym d hd, by simp⟩

lemma bit_one (k i : ℕ) : ((1 : ℕ) <<< k).testBit i = true ↔ k = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

set_option maxHeartbeats 1600000 in
lemma readPacked (n : ℕ) (x y : ℤ) (hx : x + 2*n ≤ 800 ∧ -x + 2*n ≤ 800)
    (hy : y + 2*n ≤ 800 ∧ -y + 2*n ≤ 800) :
    (packed n).testBit (sqBit x y) = alive n (x, y) := by
  induction n generalizing x y with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    simp only [packed, bit_one, alive, gen, mem_singleton, Prod.mk.injEq, sqBit, decide_eq_true_iff]
    omega
  | succ n ih =>
    apply Bool.eq_iff_iff.mpr
    rw [packed, nextPacked, Nat.testBit_or, Bool.or_eq_true, singleBit]
    rw [ih x y (by omega) (by omega)]
    have w0 : (packed n >>> 1026).testBit (sqBit x y) = alive n (x + 1, y + 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w0]
    have w1 : (packed n >>> 2049).testBit (sqBit x y) = alive n (x + 2, y + 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w1]
    have w2 : (packed n <<< 1022).testBit (sqBit x y) = alive n (x - 1, y + 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w2]
    have w3 : (packed n <<< 2047).testBit (sqBit x y) = alive n (x - 2, y + 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w3]
    have w4 : (packed n >>> 1022).testBit (sqBit x y) = alive n (x + 1, y - 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w4]
    have w5 : (packed n >>> 2047).testBit (sqBit x y) = alive n (x + 2, y - 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w5]
    have w6 : (packed n <<< 1026).testBit (sqBit x y) = alive n (x - 1, y - 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w6]
    have w7 : (packed n <<< 2049).testBit (sqBit x y) = alive n (x - 2, y - 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w7]
    rw [show alive (n + 1) (x, y) = true ↔ (x, y) ∈ gen (n + 1) by simp [alive],
      ruleStep, nbCount]
    simp [alive]

end KnightPacked


namespace KnightSectorAnalytic

open Finset KnightBits KnightPascal KnightStrip KnightCopy KnightGate KnightSettle
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

lemma diagonal_dark (t : ℕ) (x : ℤ) (hx : x ≠ 0) : (x, x) ∉ gen t := by
  induction t with
  | zero => simp [gen, hx]
  | succ t ih =>
    intro hmem
    exact (off_lines (Finset.mem_sdiff.mpr ⟨hmem, ih⟩)).2.2 rfl

lemma two_slots {p a b : Cell} {t : ℕ} (old : p ∉ gen t)
    (ha : a ∈ nbrs p) (hb : b ∈ nbrs p) (hne : a ≠ b)
    (only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b) :
    p ∈ gen (t + 1) ↔ ¬ (a ∈ gen t ↔ b ∈ gen t) := by
  rw [KnightBits.birth_iff, or_iff_right old, Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq⟩ h
    have hmem := (hq q).mpr rfl
    have hab : a ∈ gen t ∧ b ∈ gen t := by
      rcases only q hmem.1 hmem.2 with rfl | rfl
      · exact ⟨hmem.2, h.mp hmem.2⟩
      · exact ⟨h.mpr hmem.2, hmem.2⟩
    exact hne (((hq a).mp ⟨ha, hab.1⟩).trans ((hq b).mp ⟨hb, hab.2⟩).symm)
  · intro h
    by_cases h₁ : a ∈ gen t
    · refine ⟨a, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with ha' | rfl
        · exact ha'
        exact (h (iff_of_true h₁ hq.2)).elim
      · rintro rfl
        exact ⟨ha, h₁⟩
    · have h₂ : b ∈ gen t := by
        by_contra h₂
        exact h (iff_of_false h₁ h₂)
      refine ⟨b, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with rfl | hb'
        · exact (h₁ hq.2).elim
        exact hb'
      · rintro rfl
        exact ⟨hb, h₂⟩

theorem upper_speed2 {k : ℕ} (hk : 5 ≤ k) (w : ℕ) (x y : ℤ)
    (hab : 3 * (2 : ℤ)^k - 1 ≤ x + y ∨ x + y = 3 * (2 : ℤ)^k - 2 ∨ x + y = 3 * (2 : ℤ)^k - 4)
    (hx : (2 : ℤ)^k + 2 * (w : ℤ) < x)
    (hy : (2 : ℤ)^k + 2 * (w : ℤ) < y) :
    (x, y) ∉ gen (2^k + w) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 4 ≤ m := by omega
  let s : ℤ := (2 : ℤ)^m
  have hs16 : 16 ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * s := by dsimp only [s]; rw [pow_succ]; ring
  have hcast : ((2^(m + 1) : ℕ) : ℤ) = 2 * s := by push_cast; exact hpowZ
  induction w generalizing x y with
  | zero =>
    rw [Nat.add_zero]
    rw [hpowZ] at hab hx hy
    push_cast at hx hy
    let a := x - 4 * s
    let b := y - 2 * s
    have hxy : (4 * s + a, 2 * s + b) = (x, y) := by
      ext <;> dsimp only [a, b] <;> ring
    by_cases hle : y - x + 2 * s ≤ 0
    · intro hmem
      have hsb := KnightBits.sum_bound hmem
      rw [hcast] at hsb
      dsimp only at hsb
      clear hmem
      omega
    by_cases hhi : 4 * s ≤ y - x + 2 * s
    · intro hmem
      have hext := (KnightBits.extent hmem).2.2.2
      rw [hcast] at hext
      dsimp only at hext
      clear hmem
      omega
    · rw [← hxy]
      exact KnightDiamond.d2_empty hm 0 a b
        (by dsimp only [a, b]; omega)
        (by dsimp only [a, b]; push_cast; omega)
        (by dsimp only [a, b]; push_cast; omega)
  | succ w ih =>
    have hnot_old : (x, y) ∉ gen (2^(m + 1) + w) :=
      ih x y hab (by push_cast at hx ⊢; omega) (by push_cast at hy ⊢; omega)
    rw [hpowZ] at hab hx hy
    push_cast at hx hy
    by_cases hhi : 2 * s ≤ y - x
    · intro hmem
      have hext := (KnightBits.extent hmem).2.2.2
      push_cast [hcast] at hext
      clear hmem hnot_old
      omega
    by_cases h24 : x + y = 3 * (2 * s) - 2 ∨ x + y = 3 * (2 * s) - 4
    · rw [← Nat.add_assoc]
      intro hmem
      have hfix := (KnightCopy.fixed (n := m + 1) (t := 2^(m + 1) + w) hk
        (Nat.le_add_right _ _) (p := (x, y))
        (by clear hmem hnot_old; rw [hcast]; dsimp only; omega)
        (by clear hmem hnot_old; rw [hcast]; dsimp only; omega)
        (by clear hmem hnot_old; rw [hcast, abs_le]; dsimp only; omega)).mp hmem
      exact hnot_old hfix
    rw [← Nat.add_assoc]
    intro hmem
    have hcard : ((nbrs (x, y)).filter (· ∈ gen (2^(m + 1) + w))).card = 1 :=
      ((KnightBits.birth_iff _ _).mp hmem).resolve_left hnot_old
    by_cases hzero : x + y = 3 * (2 * s)
    · let q1 : Cell := (x - 1, y - 2)
      let q2 : Cell := (x - 2, y - 1)
      have hq1_nbr : q1 ∈ nbrs (x, y) := by
        clear hcard hmem hnot_old; rw [mem_nbrs']; dsimp only [q1]; omega
      have hq2_nbr : q2 ∈ nbrs (x, y) := by
        clear hcard hmem hnot_old; rw [mem_nbrs']; dsimp only [q2]; omega
      have hpowN : 32 ≤ (2 : ℕ)^(m + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      have hq1_gen : q1 ∈ gen (2^(m + 1) + w) :=
        KnightBits.gen_le (by clear hcard hmem hnot_old; omega : 2^(m + 1) - 1 ≤ 2^(m + 1) + w)
          (KnightDiamond.on_diag_prev hk q1
            (by clear hcard hmem hnot_old; rw [hpowZ]; dsimp only [q1]; omega)
            (by clear hcard hmem hnot_old; rw [hpowZ]; dsimp only [q1]; omega))
      have hq2_gen : q2 ∈ gen (2^(m + 1) + w) :=
        KnightBits.gen_le (by clear hcard hmem hnot_old; omega : 2^(m + 1) - 1 ≤ 2^(m + 1) + w)
          (KnightDiamond.on_diag_prev hk q2
            (by clear hcard hmem hnot_old; rw [hpowZ]; dsimp only [q2]; omega)
            (by clear hcard hmem hnot_old; rw [hpowZ]; dsimp only [q2]; omega))
      have hm1 : q1 ∈ (nbrs (x, y)).filter (· ∈ gen (2^(m + 1) + w)) :=
        Finset.mem_filter.mpr ⟨hq1_nbr, hq1_gen⟩
      have hm2 : q2 ∈ (nbrs (x, y)).filter (· ∈ gen (2^(m + 1) + w)) :=
        Finset.mem_filter.mpr ⟨hq2_nbr, hq2_gen⟩
      have heq : q1 = q2 :=
        Finset.card_le_one.mp (Nat.le_of_eq hcard) q1 hm1 q2 hm2
      have hfst := congrArg Prod.fst heq
      dsimp only [q1, q2] at hfst
      clear hcard hm1 hm2 hq1_gen hq2_gen hnot_old hmem
      omega
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
      obtain ⟨hq_nbr, hq_gen⟩ := Finset.mem_filter.mp hq
      have hstep := (mem_nbrs' _ _).mp hq_nbr
      dsimp only at hstep
      clear hcard hq hnot_old hmem
      exact ih q.1 q.2
        (by clear hq_gen; rw [hpowZ]; rcases hstep with h | h | h | h | h | h | h | h <;> omega)
        (by clear hq_gen; rw [hpowZ]; rcases hstep with h | h | h | h | h | h | h | h <;> omega)
        (by clear hq_gen; rw [hpowZ]; rcases hstep with h | h | h | h | h | h | h | h <;> omega)
        hq_gen

lemma upper_2s {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (a b : ℤ)
    (hab : -1 ≤ a + b ∨ a + b = -2 ∨ a + b = -4)
    (hb : 2 * (u : ℤ) < b) (ha : 2 * (u : ℤ) < 2 * (2 : ℤ)^m + a) :
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∉ gen (2 * 2^m + u) := by
  have hk : 5 ≤ m + 1 := by omega
  have hpowN : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * (2 : ℤ)^m := by rw [pow_succ]; ring
  rw [hpowN]
  apply upper_speed2 hk u
  · rw [hpowZ]; omega
  · rw [hpowZ]; omega
  · rw [hpowZ]; omega

lemma upper_6s {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (a b : ℤ)
    (hab : -6 * (2 : ℤ)^m - 1 ≤ a + b)
    (hb : 2 * (u : ℤ) < b) (ha : 2 * (u : ℤ) < 2 * (2 : ℤ)^m + a) :
    (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∉ gen (6 * 2^m + u) := by
  have hk : 5 ≤ m + 2 := by omega
  have hpowN : 6 * 2^m + u = 2^(m + 2) + (2 * 2^m + u) := by rw [pow_succ, pow_succ]; omega
  have hpowZ : (2 : ℤ)^(m + 2) = 4 * (2 : ℤ)^m := by rw [pow_succ, pow_succ]; ring
  have hcast : ((2 * 2^m + u : ℕ) : ℤ) = 2 * (2 : ℤ)^m + (u : ℤ) := by push_cast; ring
  rw [hpowN]
  apply upper_speed2 hk (2 * 2^m + u)
  · rw [hpowZ]; left; omega
  · rw [hpowZ, hcast]; omega
  · rw [hpowZ, hcast]; omega

lemma no_diag_lag24_even {t : ℕ} (htpos : 0 < t) (ht8 : 8 ∣ t) {p : Cell}
    (hsum : p.1 + p.2 = 3 * (t : ℤ) - 2 ∨ p.1 + p.2 = 3 * (t : ℤ) - 4) : p ∉ gen t := by
  intro hmem
  have hnot_prev : p ∉ gen (t - 1) := by
    have hc : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by rw [Nat.cast_sub htpos]; rfl
    rcases hsum with h2 | h4
    · intro hp
      have hsb := KnightBits.sum_bound hp
      clear hmem hp
      omega
    · exact KnightDiamond.no_diag_lag1 (by clear hmem; rw [hc]; omega)
  have hborn : KnightBits.Born t p :=
    (KnightBits.born_front htpos).mpr (Finset.mem_sdiff.mpr ⟨hmem, hnot_prev⟩)
  have hcl := KnightStrip.clear (c := 2) (t := t) (Or.inr rfl) ht8 hborn
  simp only [KnightStrip.L, show (2 : ℕ) ≠ 1 by decide, if_false, Nat.cast_ofNat] at hcl
  clear hmem hnot_prev hborn
  omega

lemma zero_6s_live {m : ℕ} :
    (10 * (2 : ℤ)^m, 8 * (2 : ℤ)^m) ∈ gen (6 * 2^m) := by
  have hcast : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; ring
  rw [KnightPascal.diagonal (p := (10 * (2 : ℤ)^m, 8 * (2 : ℤ)^m)) (by rw [hcast]; dsimp only; ring)]
  rw [show 6 * 2^m = 2^(m + 1) * 3 by rw [pow_succ]; ring]
  rw [KnightPascal.row_mul (m + 1) 3]
  refine ⟨1, ?_, ?_⟩
  · exact ⟨1, rfl, by omega⟩
  · dsimp only
    rw [pow_succ]
    ring

lemma zero_2s_sum0 {m : ℕ} (a b : ℤ) (hab : a + b = 0)
    (_hlo : -2 * (2 : ℤ)^m < b - a) (hhi : b - a < 4 * (2 : ℤ)^m) :
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m) ↔ a = 0 ∧ b = 0 := by
  have hcast : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; ring
  have hpowN : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * (2 : ℤ)^m := by rw [pow_succ]; ring
  have hpos : 0 < (2 : ℤ)^m := by positivity
  rw [KnightPascal.diagonal (p := (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b))
    (by rw [hcast]; dsimp only; omega)]
  rw [hpowN, KnightPascal.row_pow (m + 1), hpowZ]
  dsimp only
  omega

lemma zero_6s_sum0 {m : ℕ} (a b : ℤ) (hab : a + b = 0)
    (hlo : -2 * (2 : ℤ)^m < b - a) (hhi : b - a < 4 * (2 : ℤ)^m) :
    (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m) ↔ a = 0 ∧ b = 0 := by
  have hcast : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; ring
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * (2 : ℤ)^m := by rw [pow_succ]; ring
  have hpos : 0 < (2 : ℤ)^m := by positivity
  constructor
  · intro hmem
    rw [KnightPascal.diagonal (p := (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b))
      (by clear hmem; rw [hcast]; dsimp only; omega)] at hmem
    rw [show 6 * 2^m = 2^(m + 1) * 3 by rw [pow_succ]; ring,
      KnightPascal.row_mul (m + 1) 3] at hmem
    obtain ⟨Z, ⟨i, hi, rfl⟩, hZ⟩ := hmem
    dsimp only at hZ
    rw [hpowZ] at hZ
    have hile := hi.le
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      push_cast at hZ <;> omega
  · rintro ⟨rfl, rfl⟩
    simpa using zero_6s_live (m := m)

lemma row_b2u_of_shift {s : ℤ} {t0 : ℕ} {vx vy : ℤ}
    (_hs16 : 16 ≤ s)
    (hzero : ∀ a : ℤ, 0 ≤ a → ((vx + a, vy) ∈ gen t0 ↔ a = 0))
    (hupper : ∀ u : ℕ, ∀ a b : ℤ, (-1 ≤ a + b ∨ a + b = -2 ∨ a + b = -4) →
      2 * (u : ℤ) < b → 2 * (u : ℤ) < 2 * s + a → (vx + a, vy + b) ∉ gen (t0 + u))
    (hd2 : ∀ u : ℕ, ∀ a : ℤ, -(u : ℤ) - 2 ≤ a → a < -(u : ℤ) →
      2 * (u : ℤ) < 2 * s + a → (vx + a, vy + 2 * (u : ℤ)) ∉ gen (t0 + u))
    (u : ℕ) (a : ℤ) (ha_lo : -(u : ℤ) ≤ a) (ha_hi : 2 * (u : ℤ) < 2 * s + a) :
    (vx + a, vy + 2 * (u : ℤ)) ∈ gen (t0 + u) ↔ KnightPascal.Row u a := by
  induction u generalizing a with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, KnightPascal.row_zero]
    exact hzero a (by omega)
  | succ u ih =>
    rw [Nat.cast_add, Nat.cast_one] at ha_lo ha_hi ⊢
    rw [show vy + 2 * ((u : ℤ) + 1) = vy + (2 * (u : ℤ) + 2) by ring, ← Nat.add_assoc]
    have hold : (vx + a, vy + (2 * (u : ℤ) + 2)) ∉ gen (t0 + u) :=
      hupper u a (2 * (u : ℤ) + 2) (by omega) (by omega) (by omega)
    let q1 : Cell := (vx + (a - 1), vy + 2 * (u : ℤ))
    let q2 : Cell := (vx + (a + 1), vy + 2 * (u : ℤ))
    have hq1_n : q1 ∈ nbrs (vx + a, vy + (2 * (u : ℤ) + 2)) := by
      clear hold; rw [mem_nbrs']; dsimp only [q1]; omega
    have hq2_n : q2 ∈ nbrs (vx + a, vy + (2 * (u : ℤ) + 2)) := by
      clear hold; rw [mem_nbrs']; dsimp only [q2]; omega
    have hne : q1 ≠ q2 := by
      intro he
      have := congrArg Prod.fst he
      dsimp only [q1, q2] at this
      clear hold hq1_n hq2_n
      omega
    have honly : ∀ q ∈ nbrs (vx + a, vy + (2 * (u : ℤ) + 2)), q ∈ gen (t0 + u) → q = q1 ∨ q = q2 := by
      rintro ⟨qx, qy⟩ hqn hqg
      have hstep := (mem_nbrs' _ _).mp hqn
      dsimp only at hstep
      have hkill : 2 * (u : ℤ) < qy - vy → False := by
        intro hby
        have heq : (vx + (qx - vx), vy + (qy - vy)) = (qx, qy) :=
          Prod.ext (by dsimp only; ring) (by dsimp only; ring)
        exact hupper u (qx - vx) (qy - vy)
          (by clear hold hqg hqn; rcases hstep with h | h | h | h | h | h | h | h <;> omega)
          hby
          (by clear hold hqg hqn; rcases hstep with h | h | h | h | h | h | h | h <;> omega)
          (by rwa [heq])
      clear hold hqg hqn
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hkill (by omega)).elim
      · exact (hkill (by omega)).elim
      · exact (hkill (by omega)).elim
      · exact (hkill (by omega)).elim
      · right; exact Prod.ext (by dsimp only [q2]; omega) (by dsimp only [q2]; omega)
      · exact (hkill (by omega)).elim
      · left; exact Prod.ext (by dsimp only [q1]; omega) (by dsimp only [q1]; omega)
      · exact (hkill (by omega)).elim
    rw [two_slots hold hq1_n hq2_n hne honly, KnightPascal.row_step]
    have hq2_iff : q2 ∈ gen (t0 + u) ↔ KnightPascal.Row u (a + 1) :=
      ih (a + 1) (by clear hold honly; omega) (by clear hold honly; omega)
    have hq1_iff : q1 ∈ gen (t0 + u) ↔ KnightPascal.Row u (a - 1) := by
      by_cases hlo1 : -(u : ℤ) ≤ a - 1
      · exact ih (a - 1) hlo1 (by clear hold honly hq2_iff; omega)
      · have hnr : ¬ KnightPascal.Row u (a - 1) := by
          intro hr
          have hb := hr.bounds
          clear hold honly hq2_iff
          omega
        exact iff_of_false (hd2 u (a - 1)
          (by clear hold honly hq2_iff; omega)
          (by clear hold honly hq2_iff; omega)
          (by clear hold honly hq2_iff; omega)) hnr
    rw [hq1_iff, hq2_iff]

lemma row_b2u_2s {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (a : ℤ)
    (ha_lo : -(u : ℤ) ≤ a) (ha_hi : 2 * (u : ℤ) < 2 * (2 : ℤ)^m + a) :
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + 2 * (u : ℤ)) ∈ gen (2 * 2^m + u) ↔
      KnightPascal.Row u a := by
  have hs16 : (16 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hpowN : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
  have hcast : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; ring
  apply row_b2u_of_shift hs16
  · intro a0 ha0
    by_cases h0 : a0 = 0
    · subst h0
      simp only [add_zero, iff_true]
      have htip := KnightBits.tip_live (2 * 2^m)
      unfold KnightBits.tip at htip
      rw [hcast] at htip
      have heq : (4 * (2 : ℤ)^m, 2 * (2 : ℤ)^m) = (2 * (2 * (2 : ℤ)^m), 2 * (2 : ℤ)^m) :=
        Prod.ext (by ring) rfl
      rwa [heq]
    · refine iff_of_false ?_ h0
      intro hmem
      have hsb := KnightBits.sum_bound hmem
      rw [hcast] at hsb
      dsimp only at hsb
      clear hmem
      omega
  · exact upper_2s hm
  · intro u0 a0 hlo0 hhi0 hba0
    rw [hpowN]
    exact KnightDiamond.d2_empty hm u0 a0 (2 * (u0 : ℤ))
      (by omega) (by omega) (by omega)
  · exact ha_lo
  · exact ha_hi


end KnightSectorAnalytic


namespace KnightSectorData

open KnightBits KnightStrip KnightPacked KnightSectorAnalytic

def dLo (mv : ℕ) : ℤ := -54 + 5 * (mv : ℤ)

def tbl1Row : ℕ → ℕ → ℕ
  | 0, td => match td with
    | 0 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 1 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 2 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 3 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 4 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 5 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 6 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | _ => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
  | 1, td => match td with
    | 0 => 2646874032253112522757508802709313832800894085533568153415081535379258479508647065100990585706927420794626381071093410181714572627859568342747055535116083447563242330841000262597689654937436789802041203592741590814790409850941736031596806803050881677478802028591817673268510896323847111650003946590387956717227876087472641663694053542891069077335438492976249708811859029244510208
    | 1 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | 2 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | 3 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | 4 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | 5 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | 6 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | _ => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
  | 2, td => match td with
    | 0 => 20167798831927211178869209396674590017198540321642325402840529178503349133771883443614392435892736339639127082404739634368002729630900223085936212469040048033029648068266606971912218110393220008815223718579895878356937131953011318458450728386335919904330804462725222978986393153868607682532941356533931398593392956670004468068398759177373030042852318312799890152668852616568263680
    | 1 => 21481542557937935416355890193137932497959154780852395922357725606947042037605998401025088979444425696974596997818593130791694339234166411465199068502590208639538535291081797613859851381676793752862102979476643880013506534198544238698981213850696682457107071678251415729138904681798073696534019519473277287920986960224685113315924888738127263684069941514483293119114574239078040576
    | 2 => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
    | 3 => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
    | 4 => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
    | 5 => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
    | 6 => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
    | _ => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
  | 3, td => match td with
    | 0 => 158851820926282161086273943731320239405276303655501307314571053498778812732986174209762593404759725799588986443500449126200221991234829997517755145578865286848054297931734440879521778438734407708949138618338126004788886690524376752107358900488311862902605935703797118890370096274926617408166331427560727920421831335006674408698521787840943562009775988432263112941657932801014628352
    | 1 => 168776992716743674103882713299472905440106305277149856674355369602489514531665267487216520553167019721718431578797385116413195837300651545849018545685060869631340056524549479926443963512295301413620684796513442750966534439582956174290815806596451678074805919975653727419041641390219873224130188281237612969429949266209369145240086372851545934096537553628423947236286864090128711680
    | 2 => 169397514741670209357918223389101798886023578465825713571822205881463826140627197910370134687142158745222919120073726639894666195977624731156127903030377004443201704481112436343507667524481752333354349915894513367361031366796319928867117592423140191951104378024473438901066999679654020865614588485610370701334668374839163291812998005981586220477570618596147041544726188644861214720
    | 3 => 169358580657445248923634925123596260697274693685962141013723273667170046538119456065528593585707516102867053432348005881342864270849150748009509787252398105581233666036806023586859172466512230917491681006357235425576575696485546210235920194283129169643572099202607889247553997958512478089524552594390313291873485015674049360153257685961936381978506210318807482087249855331860217856
    | 4 => 169358580657445248923634925123596260697274693685962141013723273667170046538119456065528593585707516102867053432348005881342864270849150748009509787252398105581233666036806023586859172466512230917491681006357235425576575696485546210235920194283129169643572099202607889247553997958512478089524552594390313291873485015674049360153257685961936381978506210318807482087249855331860217856
    | 5 => 169358580657445248923634925123596260697274693685962141013723273667170046538119456065528593585707516102867053432348005881342864270849150748009509787252398105581233666036806023586859172466512230917491681006357235425576575696485546210235920194283129169643572099202607889247553997958512478089524552594390313291873485015674049360153257685961936381978506210318807482087249855331860217856
    | 6 => 169358580657445248923634925123596260697274693685962141013723273667170046538119456065528593585707516102867053432348005881342864270849150748009509787252398105581233666036806023586859172466512230917491681006357235425576575696485546210235920194283129169643572099202607889247553997958512478089524552594390313291873485015674049360153257685961936381978506210318807482087249855331860217856
    | _ => 169358580657445248923634925123596260697274693685962141013723273667170046538119456065528593585707516102867053432348005881342864270849150748009509787252398105581233666036806023586859172466512230917491681006357235425576575696485546210235920194283129169643572099202607889247553997958512478089524552594390313291873485015674049360153257685961936381978506210318807482087249855331860217856
  | 4, td => match td with
    | 0 => 1290682177159284183609246054794398644642128192497900567956309866567537035627487309097821857337003413556098139071552614581276628214315629603821060124493374001222226275122054830963298601349189792052638133481408845996918857599384750575152179123087684778244936025055054223102188588713263286821566034421157766057922460635435800837991058287406804536967257215433311149720246977692633661440
    | 1 => 1370088398132655123374580929455988957861589665163144468139327835168445098105664201141447386232351638876415058599893231138265227840162025209083872141289495290242148168067128025036750166177726932358039545785685781121245244639553619568874547946877809441321231174870578657484143980905421241528931984871335867394443890921264676432743237317617728879769795593466582468862775036199178338304
    | 2 => 1375049848094222963709385722768811473084259880771470797160678816850113922887882458686021457944128116159797987132097782862766083585806767701180571655853139613411664100653643038853456428819857773613394898681348830643753517809805467143567914549033613798110353663481255592769255873347450843372542359888113336531889134897694323612216754478252648565979922722700071704420445418271633571840
    | 3 => 1375049772365393951440011298127603570169099609817001751105761091079013431997801402606186345585600664132289569501819988796383311643047864177413238099742620812567994322151151036448400337362011057118718092227970051007005529668297269462410111357229679340057127816015279351860327578120187955042674829740993962164329182524858348250930719793086447282094422346712677590193832107107608952832
    | 4 => 1375051059755487160019376517028137919726824216042975534097641627999395528301050256065985401244516552615305069571017976032565737812114252821431336350542971392912694540957205146998185070609369793375637641300150708944790854450210099310422004032535447670993428005263552319296907522534848205868429614568095734267071396425879942503620373220785853720866837158499529438421334073532777234432
    | 5 => 1375051059755487160019376517028137919726824216042975534097641627999395528301050256065985401244516552615305069571017976032565737812114252821431336350542971392912694540957205146998185070609369793375637641300150708944790854450210099310422004032535447670993428005263552319296907522534848205868429614568095734267071396425879942503620373220785853720866837158499529438421334073532777234432
    | 6 => 1375051059755487160019376517028137919726824216042975534097641627999395528301050256065985401244516552615305069571017976032565737812114252821431336350542971392912694540957205146998185070609369793375637641300150708944790854450210099310422004032535447670993428005263552319296907522534848205868429614568095734267071396425879942503620373220785853720866837158499529438421334073532777234432
    | _ => 1375051059755487160019376517028137919726824216042975534097641627999395528301050256065985401244516552615305069571017976032565737812114252821431336350542971392912694540957205146998185070609369793375637641300150708944790854450210099310422004032535447670993428005263552319296907522534848205868429614568095734267071396425879942503620373220785853720866837158499529438421334073532777234432
  | 5, td => match td with
    | 0 => 10166642552053534725760574870405870693254106000972758351522633377073283497635326428136666422828335791214810154371877643183907216035942021757358206265670276266756949656816318506641442898540821529331074253373761934009289197299975238339885211216481765402501319643796006778511437955615721616937044620283859695333588283180527169409445040493679704425519959252625049362922159706294005530624
    | 1 => 10801737832973852609745409114896247039988492886031923903077194580682945460706251695598663280462055179250103966085452120366193702301417587402429595245299789560795775165473278056586346655733319840273062956801171771642282509545939865543553402292184062459250453666280277688147996003335846887909027909106933409191285116346524689054723654306179171789086451211513433762716071631035922644992
    | 2 => 10841479110796715582671476190347464267716726033588841912546626226471590607863616556538224626125564485448825965348823894489181346687757151469786219859320914611742804435640511395726477297489394772206213567113228484724653875272614467191895216841523734619190979526305714425005317955697229051204110018409035464532353800358696366785702431806010145162135068838177670426858054194066029019136
    | 3 => 10841440943466893398906766171210753574504975473248816659014712953133550466016403084574105708307351880606113055795383427965422492512609914393642554681594648378983868223820939998492400598192027671353401277702880987734257987941763352377024157684270249737490929328068678947069934839823886791140523978646865402948798003569176974790678883670457236983461093636746028096141529330695968653312
    | 4 => 10841440337636261300751770774081090351183693305613064290547945641641605950108991859337765813939460041838452904982909487078111481062505670470957695335266579769455451296758761145268720801747885582961008472290454342794775732501630372095124655961195552735320567626117426069286875278700577744738104492364957874914702396040038107335556410918427785255380581267229114746395068595927714365440
    | 5 => 10841440337636261300751770774081090351183693305613064290547838115444536441342992096184821389120089964868283431105453346793942901527964048825071648800745052166225362314553050154590309216296093269728731864172385533775876542674193230968849041640756069801552423310938639957027331615884800279728199014182226636473628188053168663190434657872849268968543390233265184947499802767329601781760
    | 6 => 10841440337636261300751770774081090351183693305613064290547838115444536441342992096184821389120089964868283431105453346793942901527964048825071648800745052166225362314553050154590309216296093269728731864172385533775876542674193230968849041640756069801552423310938639957027331615884800279728199014182226636473628188053168663190434657872849268968543390233265184947499802767329601781760
    | _ => 10841440337636261300751770774081090351183693305613064290547838115444536441342992096184821389120089964868283431105453346793942901527964048825071648800745052166225362314553050154590309216296093269728731864172385533775876542674193230968849041640756069801552423310938639957027331615884800279728199014182226636473628188053168663190434657872849268968543390233265184947499802767329601781760
  | 6, td => match td with
    | 0 => 82584025579360339918124515451480940335868929167311720102425600441019471333314931352378999109582920647369806677237473894220625964924693285678624001168876024077033697064024885078075743651301370041459215376110632093634158902872337085770415601780138179972117441759180520025358710657428214772238589076872421978204894398714735664704573838552606642677204385864576317261400174083092026228736
    | 1 => 87666096723946814615790292679492252860106541110076815170072911473224194192800285692848310242577092231663920470406862695958894709289954128517917041458536739519942718473471107090106389524342275862682252943361271164626254139309072866398106562200417253682773688314608032203844458758488638959306562744974248675771039511765370812772061116789351363157650022111865170692881743902065979031552
    | 2 => 87982403320287789731507115665183809805708723746922991377876099888178493166291611073119324287902598111534351282465353779618652843327472781124566296752884272230471926429315505835465657832472853758738155969014663934186958486902856575908848979464417777948834186753143323488043236539103074635791427174036875784884263292965513464563559588669353726810239682845998658111055915500514259763200
    | 3 => 88002254572618994077010296495016778930620908418433646145130591196935007054620761992463009680332747826860625001754311968394474393764420121970541750540589759606502170999895710527219823075457503695936518753803373882514529998611062163658112382026750133837916032134202091950944557951993223492635817548788142188577860863958284791527712691753457315421431615091444292706359798234702359298048
    | 4 => 88002254572618994077010296495016778670638516573833600888992715488057360805175201730398059111455651162857174662246218536285162249566791777495028142427249557680994914105283761389956338225577530351313896955413653292285008706942871348388595084554996844304350143385143046350867536872207356801833847047192746337844180369479125550610020174819072993545584920331425296793677876170635018764288
    | 5 => 88002259419264050862250259672054084518381101407766689308760107908775199811698303391668218787011817269161632751707119985583891892654343240476211290353411788988097190778663456987900620884973383615370318727599244120816924145116823284546607572193207462051207605084138416523485131359374731976348955716262123313698716614161042638352284640571010691628692541297445960196673895451454307565568
    | 6 => 88002254572618994077010296495012769680983945348288681774037933621545197280485711594191505505880443369542409979665641912370111130603831551047905138251893845938385270195791877503802412912602028089753636770294825027726055138372095637132186703329710846446019445605202901057481381570245153594497576727990459592002792803762719775659508738142114105541909316196341259286469345475933455253504
    | _ => 88002254572618994077010296495012769680983945348288681774037933621545197280485711594191505505880443369542409979665641912370111130603831551047905138251893845938385270195791877503802412912602028089753636770294825027726055138372095637132186703329710846446019445605202901057481381570245153594497576727990459592002792803762719775659508738142114105541909316196341259286469345475933455253504
  | 7, td => match td with
    | 0 => 650505726871128182870556610416552807737795147714717396463118558149302654747963967294495746107459055580304534449511376492098638717689731235858808713087089327814250554685430952736811667056529766058098303293363888098911853197481334333468586083614087843624878415179264765592031298243982293699410010565634206383787357200210300318936877548229029565876862121376101476718919768073420247400448
    | 1 => 691162332374736770498177577580852092505086208998336981787063690672779492706031977450254080853273488115171144457105593564765232223538641190027112727264614607258809384825685181127593810907361958069511187294399852103355941051383549240357729917981408210686594322214842011231444322209717711794125368488928946047589867942808306313085340838557524041605058809288142954247519411074726579142656
    | 2 => 693702711075132490044572945296874824759422881041687971910119376487286412580905115787987914967971973692530495548858540958572727357704692318255862593213074129959695968361355158994521870334208013093102627748352319671249957103432760666868812766042386871105746470257918706217080989236374370137127782723266449476527741756210847991333910835403571034531231925439528883583380183435609211142144
    | 3 => 693862143887634945308857647856199831978909137742896003783208134972943855307027367130676140815275365804144053422862733499097017761930793790678405771139133006457673772773593219630397808170980967747129716593872162998819796272039648802935287118492313398512457633101532410685283290577811753636929616197689436647971518959644059799495892688228633263142968823372648271752023228566315332534272
    | 4 => 693861523517067676798142361195424691297916198083885578473134778051499327981241794528261249021739207197884802250111622015475297277818958859929643206978290933494353113993178856541331732188578236992899868588600860459186994158725720544604675248461721386040491190873850407295191128621500428541177051848731025913085884527618685049878582992874059716847000746059065630170684815629498200358912
    | 5 => 693861523517067676798142361195424691297916198083885578473135182856005942602478499540384859000078652730152831792526855169475109052184288153809093493706141703068146531437139280655878698018109591054190793947155374573102320290336909620592791066690336076132304307059233327129814830813730955114753599326245292575641752290201643158838204238529873735530245031162927098246621049509671969226752
    | 6 => 693861523517067676798142361195424691297916198083885578473135182856005942602478499540384859000078652730152831792526855169475109052184288153809093493706141703068146531437139280655878698018109591054190793947155374573102320290336909620592791066690336076132304307059233327129814830813730955114753599326245292575641752290201643158838204238529873735530245031162927098246621049509671969226752
    | _ => 693861523517067676798142361195424691297916198083885578473134778051499327981241794549691421165464553616853374414781825221008188162838567666643910802616018272295788073893049476294653975402394595025446295891357585396678246802619439718138804928137560116407997838775878440489042997961529102963790918929214772317331304094328090948837040536501541967233180065815975338045337192671780202872832
  | 8, td => match td with
    | 0 => 5286628304213669766267930501782288781970250075650016647346508188919680488416179274888032705048262362087995336402218655927170323490904261796204777970672343061142611967990097176679490808532552428746995540363179000837785462093276182181040260618322924693881143039242032033468862821994480222076616886639534041389645318274441583169545596727449559564491093320179207066939889465304775078707200
    | 1 => 5611881148185742712164143302319335134001435850651685227291782318434140437373624677787435489415063909888537866580975231324128939650988912666910286960674034563016818337195859337038291560670083362337052965411080192626947331585648387934524367852702412316203818385941231909259225403024038690865337147292650319234469685694746475679363231831388740600362245989873378303778121866167536087728128
    | 2 => 5632209145600017720600116475590693447207664640797075105669350736860546878296707764031618738610756891540841124897292436859083322231002632465459596520560502958764201668420004087927702486736728944278355198403535391861582510138837971064393046150164861016988977398811849969650057995157648971918557286179560284338448295325622661633397340377658471569108695371345594187708790115797096785248256
    | 3 => 5632209145600017720600116475590693384567201288121676835615973816459485857593748360145003229644213257430743914125581984173110368083922946115719021911539063925804983510863489294555923032688333741007649491679786021564409187617193139275769517901124192464048537789407249462979005142873309369404885960606177035271020030690237774591297512223612507583924356009884038775230573742881940984299520
    | 4 => 5632209145600017720600116475590693384567201288121676835616751041112185930368221942276403872103283554965838210996761024906154558841564676260293148072336223857329965606828753290214211219230063890991074200124257164204347254406578440221130897045193188495754078858909227035878721431603570906055181011020013704587706169249202096350655050328581948424588338369980845327422401009430031832711168
    | 5 => 5632209145600017720600116475590693384567201288121676835616815809833244269766094740787353925641539413093762736474635233340723336550116461380251631544095715612927637889990607469531705991986211742894799420289404217230046147869265528856820070656364248572919777949772117524728644184204543596741960526340195244994222422333377322962427701319586106788730347271066916735643579302600805724454912
    | 6 => 5632209140753446616621028537070921089954560056678287401590799936259297034050251906830825337010177485488414505749802183357508302932825137808129339209723611307752896457314987612846018775416835285900438439209905360364142724336425894368103657315676143680659240842655511549755857002241681511580751675329280567204457880567445941607752284394651204645306439958636126076100666651328674764161024
    | _ => 5632209140753446616621028537070921089954560056678287401590799936259297034050251906830825337010177485488414505749802183357508302932825137808129339209723611307752896457314987612846018775416835285900438439209905360364142724336425894368103657315676143680659240842655511549755857002241681511580751675329280567204457880567445941607752284394651204645306439958636126076100666651328674764161024
  | _, _ => 0

def tbl1Bit (td um : ℕ) (d : ℤ) (mv : ℕ) : Bool :=
  if decide (mv ≤ 8) && decide (d ≤ 3 * (mv : ℤ)) && decide (dLo mv ≤ d) then
    (tbl1Row mv td).testBit ((um % 16) * 80 + (d + 54).toNat)
  else false

lemma tbl1Row_ge7 (mv td : ℕ) (htd : 7 ≤ td) : tbl1Row mv td = tbl1Row mv 11 := by
  rcases mv with _ | _ | _ | _ | _ | _ | _ | _ | _ | mv <;>
    (rcases td with _ | _ | _ | _ | _ | _ | _ | td <;> try omega) <;> rfl

lemma tbl1Bit_ge7 (td um : ℕ) (d : ℤ) (mv : ℕ) (htd : 7 ≤ td) :
    tbl1Bit td um d mv = tbl1Bit 11 um d mv := by
  unfold tbl1Bit
  rw [tbl1Row_ge7 mv td htd]

lemma tbl1Bit_um_mod (td um : ℕ) (d : ℤ) (mv : ℕ) :
    tbl1Bit td (um % 16) d mv = tbl1Bit td um d mv := by
  unfold tbl1Bit
  rw [Nat.mod_mod]

def tbl1NbVal (td up mv : ℕ) (d dx dy : ℤ) : Bool :=
  let rem : ℤ := (td : ℤ) - (dy - dx)
  if decide (td < 11) && decide (rem = -1) then false
  else if decide (td < 11) && decide (rem < -1) then
    let tdq := min 11 (-2 - rem).toNat
    let dq := d + 1 + (td : ℤ) - dx - 2 * dy
    let mq : ℤ := (mv : ℤ) - 3 - (td : ℤ) - dx
    if 0 ≤ mq then tbl1Bit tdq up dq mq.toNat else false
  else
    let tdq := if td == 11 then 11 else min 11 rem.toNat
    let dq := d - (2 * dx + dy)
    let mq : ℤ := (mv : ℤ) - 2 - dy
    if 0 ≤ mq then tbl1Bit tdq up dq mq.toNat else false

def checkTbl1Point (td um mv : ℕ) (d : ℤ) : Bool :=
  let got := tbl1Bit td um d mv
  if mv == 0 then
    let exp := decide (d ≤ 0 ∧ (-d) % 4 = 0) && (((-d) / 4).toNat &&& (um % 16) == ((-d) / 4).toNat)
    got == exp
  else if decide (((mv : ℤ) - d) % 2 ≠ 0) then
    got == false
  else
    let up := (um + 15) % 16
    if decide ((((mv : ℤ) + d) / 2) % 2 ≠ 0) then
      got == (if 2 ≤ mv then tbl1Bit td up d (mv - 2) else false)
    else if decide (2 ≤ mv) && tbl1Bit td up d (mv - 2) then
      got == true
    else
      let cnt :=
        (tbl1NbVal td up mv d 1 2).toNat +
        (tbl1NbVal td up mv d 2 1).toNat +
        (tbl1NbVal td up mv d (-1) 2).toNat +
        (tbl1NbVal td up mv d (-2) 1).toNat +
        (tbl1NbVal td up mv d 1 (-2)).toNat +
        (tbl1NbVal td up mv d 2 (-1)).toNat +
        (tbl1NbVal td up mv d (-1) (-2)).toNat +
        (tbl1NbVal td up mv d (-2) (-1)).toNat
      got == (cnt == 1)

def checkTbl1All : Bool :=
  (List.range 12).all fun td =>
    (List.range 16).all fun um =>
      (List.range 9).all fun mv =>
        let len := (3 * (mv : ℤ) + 1 - dLo mv).toNat
        (List.range len).all fun off =>
          checkTbl1Point td um mv (dLo mv + (off : ℤ))

theorem checkTbl1All_ok : checkTbl1All = true := by decide +kernel

def checkTbl1Gen04 : Bool :=
  (List.range 5).all fun u =>
    let pk := KnightPacked.packed u
    (List.range 9).all fun mv =>
      if 2 * u < mv then true
      else
        let b : ℤ := 2 * (u : ℤ) - (mv : ℤ)
        let len := (3 * (mv : ℤ) + 1 - dLo mv).toNat
        (List.range len).all fun off =>
          let d := dLo mv + (off : ℤ)
          if (-b - d) % 2 != 0 then true
          else
            let a := (-b - d) / 2
            pk.testBit (KnightPacked.sqBit a b) == tbl1Bit 11 (u % 16) d mv

theorem checkTbl1Gen04_ok : checkTbl1Gen04 = true := by decide +kernel

end KnightSectorData


namespace KnightSectorProofs

open Finset KnightBits KnightPascal KnightStrip KnightCopy KnightGate KnightSettle
open KnightPacked KnightDiamond KnightSectorAnalytic KnightSectorData
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

/-! ## Section 1: List/Bool Extractors, CA Step Helpers, and Grid Wrappers -/

lemma all_range_of {n : ℕ} {f : ℕ → Bool} (h : (List.range n).all f = true)
    {i : ℕ} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

lemma any_range_of {n : ℕ} {f : ℕ → Bool} (h : (List.range n).any f = true) :
    ∃ i < n, f i = true := by
  obtain ⟨i, hi, hf⟩ := List.any_eq_true.mp h
  exact ⟨i, List.mem_range.mp hi, hf⟩

lemma gen_diff_le_3u (u : ℕ) (a b : ℤ) (h : (a, b) ∈ gen u) :
    b - a ≤ 3 * (u : ℤ) := by
  induction u generalizing a b with
  | zero =>
    simp only [gen, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  | succ u ih =>
    rw [mem_gen_succ] at h
    rcases h with hold | ⟨⟨q, hqg, hqn⟩, _⟩
    · have := ih a b hold; push_cast; omega
    · have hq := ih q.1 q.2 hqg
      have hstep := (mem_nbrs' (a, b) q).mp hqn
      dsimp only at hstep
      clear hqg hqn
      push_cast
      rcases hstep with hs | hs | hs | hs | hs | hs | hs | hs <;> omega

lemma mem_succ_iff_of_wrong_par {t : ℕ} {x y : ℤ}
    (hpar : (x + y) % 2 ≠ ((t + 1 : ℕ) : ℤ) % 2) :
    (x, y) ∈ gen (t + 1) ↔ (x, y) ∈ gen t := by
  refine ⟨fun hmem => ?_, fun hold => KnightBits.gen_le (Nat.le_succ _) hold⟩
  by_contra hold
  have hborn : KnightBits.Born (t + 1) (x, y) :=
    (KnightBits.born_front (by omega)).mpr (Finset.mem_sdiff.mpr ⟨hmem, hold⟩)
  have hp := KnightBits.born_parity hborn
  dsimp only at hp
  exact hpar hp

lemma step_dead_of_prev_nb {t : ℕ} (ht : 1 ≤ t) {x y : ℤ} (hold : (x, y) ∉ gen t)
    {qx qy : ℤ} (hnbr : (qx, qy) ∈ nbrs (x, y)) (hprev : (qx, qy) ∈ gen (t - 1)) :
    (x, y) ∉ gen (t + 1) := by
  have hlock : KnightSettle.Locked t (x, y) := Or.inr ⟨(qx, qy), hnbr, hprev⟩
  rw [KnightSettle.stable (by omega : 0 < t) (Nat.le_succ _) hlock]
  exact hold

lemma bool_le_alive {t : ℕ} {p : ℤ × ℤ} {b : Bool} (h : b = true → p ∈ gen t) :
    b.toNat ≤ (KnightPacked.alive t p).toNat := by
  cases b with
  | false => simp
  | true =>
    have hm := h rfl
    simp [KnightPacked.alive, hm]

lemma step_dead_of_nb_ge2 {t : ℕ} {x y : ℤ} (hold : (x, y) ∉ gen t)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Bool}
    (h0 : b0 = true → (x + 1, y + 2) ∈ gen t)
    (h1 : b1 = true → (x + 2, y + 1) ∈ gen t)
    (h2 : b2 = true → (x - 1, y + 2) ∈ gen t)
    (h3 : b3 = true → (x - 2, y + 1) ∈ gen t)
    (h4 : b4 = true → (x + 1, y - 2) ∈ gen t)
    (h5 : b5 = true → (x + 2, y - 1) ∈ gen t)
    (h6 : b6 = true → (x - 1, y - 2) ∈ gen t)
    (h7 : b7 = true → (x - 2, y - 1) ∈ gen t)
    (hcnt : 2 ≤ b0.toNat + b1.toNat + b2.toNat + b3.toNat +
                b4.toNat + b5.toNat + b6.toNat + b7.toNat) :
    (x, y) ∉ gen (t + 1) := by
  have l0 := bool_le_alive h0
  have l1 := bool_le_alive h1
  have l2 := bool_le_alive h2
  have l3 := bool_le_alive h3
  have l4 := bool_le_alive h4
  have l5 := bool_le_alive h5
  have l6 := bool_le_alive h6
  have l7 := bool_le_alive h7
  have hcard : 2 ≤ ((nbrs (x, y)).filter (· ∈ gen t)).card := by
    rw [KnightPacked.nbCount]
    omega
  rw [KnightBits.birth_iff]
  rintro (h | h)
  · exact hold h
  · omega

lemma step_iff_of_nb_eq {t : ℕ} {x y : ℤ} (hold : (x, y) ∉ gen t)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Bool}
    (h0 : (x + 1, y + 2) ∈ gen t ↔ b0 = true)
    (h1 : (x + 2, y + 1) ∈ gen t ↔ b1 = true)
    (h2 : (x - 1, y + 2) ∈ gen t ↔ b2 = true)
    (h3 : (x - 2, y + 1) ∈ gen t ↔ b3 = true)
    (h4 : (x + 1, y - 2) ∈ gen t ↔ b4 = true)
    (h5 : (x + 2, y - 1) ∈ gen t ↔ b5 = true)
    (h6 : (x - 1, y - 2) ∈ gen t ↔ b6 = true)
    (h7 : (x - 2, y - 1) ∈ gen t ↔ b7 = true) :
    ((x, y) ∈ gen (t + 1)) ↔
      (b0.toNat + b1.toNat + b2.toNat + b3.toNat +
       b4.toNat + b5.toNat + b6.toNat + b7.toNat == 1) = true := by
  have e0 : KnightPacked.alive t (x + 1, y + 2) = b0 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h0)
  have e1 : KnightPacked.alive t (x + 2, y + 1) = b1 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h1)
  have e2 : KnightPacked.alive t (x - 1, y + 2) = b2 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h2)
  have e3 : KnightPacked.alive t (x - 2, y + 1) = b3 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h3)
  have e4 : KnightPacked.alive t (x + 1, y - 2) = b4 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h4)
  have e5 : KnightPacked.alive t (x + 2, y - 1) = b5 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h5)
  have e6 : KnightPacked.alive t (x - 1, y - 2) = b6 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h6)
  have e7 : KnightPacked.alive t (x - 2, y - 1) = b7 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h7)
  rw [KnightBits.birth_iff, or_iff_right hold, KnightPacked.nbCount,
      e0, e1, e2, e3, e4, e5, e6, e7, beq_iff_eq]


lemma checkTbl1Point_of {td um mv : ℕ} {d : ℤ}
    (htd : td ≤ 11) (hum : um < 16) (hmv : mv ≤ 8)
    (hdlo : dLo mv ≤ d) (hdhi : d ≤ 3 * (mv : ℤ)) :
    checkTbl1Point td um mv d = true := by
  have h1 := all_range_of checkTbl1All_ok (by omega : td < 12)
  have h2 := all_range_of h1 hum
  have h3 := all_range_of h2 (by omega : mv < 9)
  have h4 := all_range_of h3 (i := (d - dLo mv).toNat) (by omega)
  rwa [show dLo mv + ((d - dLo mv).toNat : ℤ) = d by omega] at h4

lemma row_m0_iff (u : ℕ) (a : ℤ) (hdlo : dLo 0 ≤ -2 * a - 2 * (u : ℤ)) :
    KnightPascal.Row u a ↔
      (decide (-2 * a - 2 * (u : ℤ) ≤ 0 ∧ (-(-2 * a - 2 * (u : ℤ))) % 4 = 0) &&
       (((-(-2 * a - 2 * (u : ℤ))) / 4).toNat &&& (u % 16) ==
        ((-(-2 * a - 2 * (u : ℤ))) / 4).toNat)) = true := by
  set d : ℤ := -2 * a - 2 * (u : ℤ)
  rw [← KnightPascal.row_neg u a]
  simp only [dLo, Nat.cast_zero, mul_zero, add_zero] at hdlo
  by_cases hcond : d ≤ 0 ∧ (-d) % 4 = 0
  · rw [decide_eq_true hcond, Bool.true_and, beq_iff_eq]
    let j : ℕ := ((-d) / 4).toNat
    have hj_lt : j < 2^4 := by dsimp only [j]; omega
    have hna : -a = (u : ℤ) - 2 * (j : ℤ) := by dsimp only [j, d] at *; omega
    rw [hna, KnightPascal.row_index, KnightPascal.mask_low hj_lt]
    rfl
  · rw [decide_eq_false hcond, Bool.false_and]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨j, hj, hna⟩
    have hle := hj.le
    exact hcond ⟨by dsimp only [d]; omega, by dsimp only [d]; omega⟩

lemma tbl1Bit_out_hi (td um : ℕ) (d : ℤ) (mv : ℕ) (h : 3 * (mv : ℤ) < d) :
    tbl1Bit td um d mv = false := by
  unfold tbl1Bit
  have hf : decide (d ≤ 3 * (mv : ℤ)) = false := decide_eq_false (by omega)
  rw [hf]
  simp


lemma dLo_step_unrefl {mv : ℕ} {d dx dy : ℤ}
    (hmv8 : mv ≤ 8) (hdlo : dLo mv ≤ d) (hst : (dx, dy) ∈ steps)
    (hmq0 : 0 ≤ (mv : ℤ) - 2 - dy) :
    dLo ((mv : ℤ) - 2 - dy).toNat ≤ d - (2 * dx + dy) ∧
      ((mv : ℤ) - 2 - dy).toNat ≤ 8 := by
  unfold dLo at hdlo ⊢
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hst
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega


lemma checkTbl1Gen04_point {u mv : ℕ} {d : ℤ}
    (hu : u ≤ 4) (hmv : mv ≤ 8) (hbmv : mv ≤ 2 * u)
    (hdlo : dLo mv ≤ d) (hdhi : d ≤ 3 * (mv : ℤ))
    (hev : (-(2 * (u : ℤ) - (mv : ℤ)) - d) % 2 = 0) :
    let b : ℤ := 2 * (u : ℤ) - (mv : ℤ)
    let a : ℤ := (-b - d) / 2
    (KnightPacked.packed u).testBit (KnightPacked.sqBit a b) = tbl1Bit 11 (u % 16) d mv := by
  have h0 := checkTbl1Gen04_ok
  unfold checkTbl1Gen04 at h0
  have h1 := all_range_of h0 (by omega : u < 5)
  have h2 := all_range_of h1 (by omega : mv < 9)
  rw [if_neg (by omega : ¬(2 * u < mv))] at h2
  have h3 := all_range_of h2 (i := (d - dLo mv).toNat) (by omega)
  rw [show dLo mv + ((d - dLo mv).toNat : ℤ) = d by omega] at h3
  have hp : ((-(2 * (u : ℤ) - (mv : ℤ)) - d) % 2 != 0) = false := by rw [hev]; decide
  rw [if_neg (by rw [hp]; decide)] at h3
  exact beq_iff_eq.mp h3

theorem tbl1_sound_gen (u : ℕ) (a b : ℤ)
    (hb0 : 0 ≤ b) (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : dLo (2 * (u : ℤ) - b).toNat ≤ -2 * a - b) :
    let mv := (2 * (u : ℤ) - b).toNat
    ((a, b) ∈ gen u) ↔ tbl1Bit 11 (u % 16) (-2 * a - b) mv = true := by
  induction u generalizing a b with
  | zero =>
    intro mv
    have hb_eq : b = 0 := by omega
    have hmv_eq : mv = 0 := by dsimp only [mv]; omega
    by_cases hdhi : 3 * (mv : ℤ) < -2 * a - b
    · rw [tbl1Bit_out_hi _ _ _ _ hdhi]
      simp only [Bool.false_eq_true, iff_false]
      intro hmem
      have := gen_diff_le_3u 0 a b hmem
      dsimp only [mv] at hmv_eq hdhi
      omega
    · have hgu := checkTbl1Gen04_point (u := 0) (mv := mv) (d := -2 * a - b)
        (by decide) (by omega) (by omega) hdlo (by omega) (by omega)
      dsimp only at hgu
      have hba_eq : (-(2 * ((0 : ℕ) : ℤ) - (mv : ℤ)) - (-2 * a - b)) / 2 = a ∧
          2 * ((0 : ℕ) : ℤ) - (mv : ℤ) = b := by dsimp only [mv] at hmv_eq; omega
      rw [hba_eq.1, hba_eq.2] at hgu
      unfold dLo at hdlo
      rw [KnightPacked.readPacked 0 a b (by omega) (by omega)] at hgu
      rw [← hgu]
      simp [KnightPacked.alive]
  | succ v ih =>
    intro mv
    have hv1Z : ((v + 1 : ℕ) : ℤ) = (v : ℤ) + 1 := by push_cast; ring
    set u := v + 1
    have huZ : (u : ℤ) = (v : ℤ) + 1 := hv1Z
    set d : ℤ := -2 * a - b
    have hd_def : d = -2 * a - b := rfl
    have hmv_def : mv = (2 * (u : ℤ) - b).toNat := rfl
    have hmvZ : (mv : ℤ) = 2 * (u : ℤ) - b := Int.toNat_of_nonneg (by omega)
    rw [← hmv_def] at hdlo
    have hdlo_val : -54 + 5 * (mv : ℤ) ≤ -2 * a - b := hdlo
    by_cases hdhi : 3 * (mv : ℤ) < d
    · rw [tbl1Bit_out_hi _ _ _ _ hdhi]
      simp only [Bool.false_eq_true, iff_false]
      intro hmem
      have := gen_diff_le_3u u a b hmem
      omega
    by_cases hu4 : u ≤ 4
    · have hgu := checkTbl1Gen04_point (u := u) (mv := mv) (d := d)
        hu4 (by omega) (by omega) hdlo (by omega) (by omega)
      dsimp only at hgu
      have hba_eq : (-(2 * (u : ℤ) - (mv : ℤ)) - d) / 2 = a ∧
          2 * (u : ℤ) - (mv : ℤ) = b := by omega
      rw [hba_eq.1, hba_eq.2] at hgu
      unfold dLo at hdlo
      rw [KnightPacked.readPacked u a b (by omega) (by omega)] at hgu
      rw [← hgu]
      simp [KnightPacked.alive]
    -- Now u >= 5, so b = 2*u - mv >= 10 - 8 = 2!
    have hb2 : 2 ≤ b := by omega
    have hpt := checkTbl1Point_of (td := 11) (um := u % 16) (mv := mv) (d := d)
      le_rfl (Nat.mod_lt _ (by decide)) (by omega) hdlo (by omega)
    by_cases hmv0_case : mv = 0
    · unfold checkTbl1Point at hpt
      rw [show (mv == 0) = true by rw [hmv0_case]; rfl, if_pos rfl, beq_iff_eq,
          Nat.mod_mod] at hpt
      have hb2u : b = 2 * (u : ℤ) := by omega
      have hdlo0 : dLo 0 ≤ -2 * a - 2 * (u : ℤ) := by rw [hmv0_case] at hdlo; omega
      have hrm := row_m0_iff u a hdlo0
      have hd2u : d = -2 * a - 2 * (u : ℤ) := by omega
      rw [hpt, hb2u, ← gen_sw u a (2 * (u : ℤ)),
          KnightPascal.vertical (t := u) (p := (2 * (u : ℤ), a)) rfl, hrm, hd2u]
    unfold checkTbl1Point at hpt
    rw [show (mv == 0) = false by exact beq_eq_false_iff_ne.mpr hmv0_case, if_neg (by decide),
        if_neg (by rw [decide_eq_true_eq]; omega)] at hpt
    dsimp only at hpt
    have hup_eq : ((u % 16) + 15) % 16 = v % 16 := by dsimp only [u]; omega
    rw [hup_eq] at hpt
    have hold_iff : ((a, b) ∈ gen v) ↔
        (if 2 ≤ mv then tbl1Bit 11 (v % 16) d (mv - 2) else false) = true := by
      by_cases hmv2 : 2 ≤ mv
      · rw [if_pos hmv2]
        have hmv2_eq : (2 * (v : ℤ) - b).toNat = mv - 2 := by omega
        have hih := ih a b hb0 (by omega) (by omega)
          (by rw [hmv2_eq]; unfold dLo at hdlo ⊢; omega)
        dsimp only at hih
        rwa [hmv2_eq] at hih
      · rw [if_neg hmv2]
        simp only [Bool.false_eq_true, iff_false]
        intro hmem
        have hext := (KnightBits.extent hmem).2.2.2
        dsimp only at hext
        omega
    by_cases hpar_wrong : (((mv : ℤ) + d) / 2) % 2 ≠ 0
    · rw [if_pos (decide_eq_true hpar_wrong), beq_iff_eq] at hpt
      have hu_succZ : (((v + 1 : ℕ) : ℤ)) = (u : ℤ) := rfl
      rw [hpt, show u = v + 1 from rfl,
          mem_succ_iff_of_wrong_par (by rw [hu_succZ]; omega)]
      exact hold_iff
    rw [if_neg (by rw [decide_eq_true_eq]; omega)] at hpt
    by_cases halready : (decide (2 ≤ mv) && tbl1Bit 11 (v % 16) d (mv - 2)) = true
    · rw [if_pos halready, beq_iff_eq] at hpt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at halready
      have hlive_v : (a, b) ∈ gen v := by
        rw [hold_iff, if_pos halready.1]; exact halready.2
      exact iff_of_true (KnightBits.gen_le (Nat.le_succ _) hlive_v) hpt
    rw [if_neg halready, beq_iff_eq] at hpt
    have hdead_v : (a, b) ∉ gen v := by
      rw [hold_iff]
      by_cases h2 : 2 ≤ mv
      · rw [if_pos h2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at halready
        exact halready h2
      · rw [if_neg h2]; decide
    have hnb : ∀ dx dy : ℤ, (dx, dy) ∈ steps →
        (((a + dx, b + dy) ∈ gen v) ↔ tbl1NbVal 11 (v % 16) mv d dx dy = true) := by
      intro dx dy hst
      have hst' : (dx = 1 ∧ dy = 2) ∨ (dx = 2 ∧ dy = 1) ∨ (dx = -1 ∧ dy = 2) ∨ (dx = -2 ∧ dy = 1) ∨
                  (dx = 1 ∧ dy = -2) ∨ (dx = 2 ∧ dy = -1) ∨ (dx = -1 ∧ dy = -2) ∨ (dx = -2 ∧ dy = -1) := by
        simpa [steps] using hst
      unfold tbl1NbVal
      simp only [show decide (11 < 11) = false by decide, Bool.false_and, Bool.false_eq_true,
        if_false, beq_self_eq_true, if_true]
      let aq := a + dx
      let bq := b + dy
      have hbq0 : 0 ≤ bq := by dsimp only [bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega
      set mq : ℤ := (mv : ℤ) - 2 - dy
      have hmq_eq : mq = 2 * (v : ℤ) - bq := by dsimp only [mq, bq]; omega
      have hdq_eq : d - (2 * dx + dy) = -2 * aq - bq := by dsimp only [d, aq, bq]; ring
      by_cases hmq0 : 0 ≤ mq
      · rw [if_pos hmq0, hdq_eq]
        have hmq_nat : mq.toNat = (2 * (v : ℤ) - bq).toNat := by rw [hmq_eq]
        have hdlo_q := (dLo_step_unrefl (by omega) hdlo hst hmq0).1
        change dLo mq.toNat ≤ _ at hdlo_q
        rw [hdq_eq, hmq_nat] at hdlo_q
        have hih := ih aq bq hbq0 (by omega)
          (by have := (dLo_step_unrefl (by omega) hdlo hst hmq0).2; omega) hdlo_q
        dsimp only at hih
        rwa [hmq_nat]
      · rw [if_neg hmq0]
        simp only [Bool.false_eq_true, iff_false]
        intro hmem
        have hext := (KnightBits.extent hmem).2.2.2
        dsimp only [bq] at hmq_eq hext
        omega
    rw [hpt]
    exact step_iff_of_nb_eq hdead_v
      (hnb 1 2 (by decide)) (hnb 2 1 (by decide)) (hnb (-1) 2 (by decide)) (hnb (-2) 1 (by decide))
      (hnb 1 (-2) (by decide)) (hnb 2 (-1) (by decide)) (hnb (-1) (-2) (by decide)) (hnb (-2) (-1) (by decide))


lemma row_two_pow_sub_24 {m : ℕ} (hm : 5 ≤ m) (y : ℤ) :
    KnightPascal.Row (2 * 2^m - 24) y ↔
      -(2 * (2 : ℤ)^m - 24) ≤ y ∧ y ≤ 2 * (2 : ℤ)^m - 24 ∧
        (y % 64 = 24 ∨ y % 64 = 40) := by
  have hpos : 2 ≤ (2 : ℕ)^(m - 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m - 4)
  have hpowN : 2 * 2^m = 32 * 2^(m - 4) := by
    calc 2 * 2^m = 2 * 2^((m - 4) + 4) := by rw [Nat.sub_add_cancel (by omega : 4 ≤ m)]
      _ = 32 * 2^(m - 4) := by rw [pow_add]; ring
  have hpowZ : 2 * (2 : ℤ)^m = 32 * (2 : ℤ)^(m - 4) := by
    calc 2 * (2 : ℤ)^m = 2 * (2 : ℤ)^((m - 4) + 4) := by rw [Nat.sub_add_cancel (by omega : 4 ≤ m)]
      _ = 32 * (2 : ℤ)^(m - 4) := by rw [pow_add]; ring
  have heven : (2 : ℤ)^(m - 4) % 2 = 0 := by
    have hd : (2 : ℤ)^1 ∣ (2 : ℤ)^(m - 4) := pow_dvd_pow 2 (by omega : 1 ≤ m - 4)
    rw [pow_one] at hd
    exact Int.emod_eq_zero_of_dvd hd
  have hfac : 2 * 2^m - 24 = 2^5 * (2^(m - 4) - 1) + 8 := by rw [hpowN]; norm_num; omega
  rw [hfac, KnightPascal.row_block (n := 5) (b := 8) (by decide : 8 < 2^5) (2^(m - 4) - 1) y]
  simp only [KnightPascal.row_full (m - 4), show (8 : ℕ) = 2^3 by decide, KnightPascal.row_pow 3]
  norm_num
  rw [hpowZ]
  constructor
  · rintro ⟨Z, ⟨hz1, hz2, hzpar⟩, h8 | h8⟩ <;> omega
  · rintro ⟨hy1, hy2, h24 | h40⟩
    · refine ⟨(y + 8) / 32, ⟨by omega, by omega, by omega⟩, Or.inr (by omega)⟩
    · refine ⟨(y - 8) / 32, ⟨by omega, by omega, by omega⟩, Or.inl (by omega)⟩

def c1RowBool (s z : ℤ) (j : ℕ) : Bool :=
  let yj := z + 16 * (j : ℤ)
  decide (-(2 * s - 24) ≤ yj ∧ yj ≤ 2 * s - 24 ∧ (yj % 64 = 24 ∨ yj % 64 = 40))

lemma c1_seed_ok {m : ℕ} (hm : 5 ≤ m) (Y : ℤ)
    (hYlo : -3 ≤ Y) (hYhi : Y ≤ 2 * (2 : ℤ)^m - 1) :
    let s := (2 : ℤ)^m
    let q := (Y - 32) / 16
    let z := 16 * q + 8
    let msk := KnightStrip.pack (c1RowBool s z) 5
    Seed (2 * 2^m - 24) (KnightStrip.spread msk 5) (16 * q - 56) (16 * q - 7) (16 * q + 87) ∧
      (msk ∈ ([6, 19, 25, 12, 3] : List ℕ)) ∧
      (msk = 3 → q = (2 * s - 48) / 16) := by
  intro s q z msk
  have hs_split : 2 * s = 64 * (2 : ℤ)^(m - 5) := by
    dsimp only [s]
    calc 2 * (2 : ℤ)^m = 2 * (2 : ℤ)^((m - 5) + 5) := by rw [Nat.sub_add_cancel hm]
      _ = 64 * (2 : ℤ)^(m - 5) := by rw [pow_add]; ring
  have hK1 : 1 ≤ (2 : ℤ)^(m - 5) := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  set K := (2 : ℤ)^(m - 5)
  have hseed : Seed (2 * 2^m - 24) (KnightStrip.spread msk 5) (16 * q - 56) (16 * q - 7) (16 * q + 87) := by
    refine ⟨by omega, fun y hlo hhi => ?_⟩
    rw [KnightStrip.spread_ok, row_two_pow_sub_24 hm]
    simp only [msk, KnightStrip.pack_ok, c1RowBool, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, ⟨_, hb1, hb2, hb3⟩, hidx⟩
      have hy_eq : y = z + 16 * (j : ℤ) := by dsimp only [z] at *; omega
      rw [hy_eq]; exact ⟨hb1, hb2, hb3⟩
    · rintro ⟨hb1, hb2, hb3⟩
      let j : ℕ := ((y - z) / 16).toNat
      have hj_lt : j < 5 := by dsimp only [j, z] at *; omega
      have hy_eq : y = z + 16 * (j : ℤ) := by dsimp only [j, z] at *; omega
      refine ⟨j, hj_lt, ⟨hj_lt, by rwa [← hy_eq], by rwa [← hy_eq], by rwa [← hy_eq]⟩, ?_⟩
      dsimp only [z] at hy_eq ⊢; omega
  have hq_bounds : -3 ≤ q ∧ q ≤ 4 * K - 3 := by dsimp only [q] at *; omega
  by_cases htop : q = 4 * K - 3
  · have hf0 : c1RowBool s z 0 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
    have hf1 : c1RowBool s z 1 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
    have hf2 : c1RowBool s z 2 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
    have hf3 : c1RowBool s z 3 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
    have hf4 : c1RowBool s z 4 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
    have hmsk3 : msk = 3 := by
      dsimp only [msk]
      simp only [KnightStrip.pack, hf0, hf1, hf2, hf3, hf4]
      decide
    refine ⟨hseed, by rw [hmsk3]; decide, fun _ => by omega⟩
  · have hq_le4 : q ≤ 4 * K - 4 := by omega
    rcases (by omega : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3) with h0 | h1 | h2 | h3
    · have hf0 : c1RowBool s z 0 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf1 : c1RowBool s z 1 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf2 : c1RowBool s z 2 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf3 : c1RowBool s z 3 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf4 : c1RowBool s z 4 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hm_eq : msk = 6 := by dsimp only [msk]; simp only [KnightStrip.pack, hf0, hf1, hf2, hf3, hf4]; decide
      exact ⟨hseed, by rw [hm_eq]; decide, by rw [hm_eq]; intro h; omega⟩
    · have hf0 : c1RowBool s z 0 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf1 : c1RowBool s z 1 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf2 : c1RowBool s z 2 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf3 : c1RowBool s z 3 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf4 : c1RowBool s z 4 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hm_eq : msk = 19 := by dsimp only [msk]; simp only [KnightStrip.pack, hf0, hf1, hf2, hf3, hf4]; decide
      exact ⟨hseed, by rw [hm_eq]; decide, by rw [hm_eq]; intro h; omega⟩
    · have hf0 : c1RowBool s z 0 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf1 : c1RowBool s z 1 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf2 : c1RowBool s z 2 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf3 : c1RowBool s z 3 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf4 : c1RowBool s z 4 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hm_eq : msk = 25 := by dsimp only [msk]; simp only [KnightStrip.pack, hf0, hf1, hf2, hf3, hf4]; decide
      exact ⟨hseed, by rw [hm_eq]; decide, by rw [hm_eq]; intro h; omega⟩
    · have hf0 : c1RowBool s z 0 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf1 : c1RowBool s z 1 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf2 : c1RowBool s z 2 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf3 : c1RowBool s z 3 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf4 : c1RowBool s z 4 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hm_eq : msk = 12 := by dsimp only [msk]; simp only [KnightStrip.pack, hf0, hf1, hf2, hf3, hf4]; decide
      exact ⟨hseed, by rw [hm_eq]; decide, by rw [hm_eq]; intro h; omega⟩


end KnightSectorProofs


namespace KnightHorizBox

open Finset KnightBits KnightPascal KnightStrip KnightCopy KnightGate KnightSettle
open KnightUnguarded KnightPacked KnightDiamond KnightSectorAnalytic KnightSectorData KnightSectorProofs
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

/-! ## Section 1: Linear-Time `packedWin` Cache, Axis Darkness, Central Pascal Row, and `Locked` Symmetry -/

def buildPackedAux : ℕ → ℕ → List ℕ
  | 0, cur => [cur]
  | rem + 1, cur => cur :: buildPackedAux rem (KnightPacked.nextPacked cur)

lemma buildPackedAux_getD (rem k i : ℕ) (hi : i ≤ rem) :
    (buildPackedAux rem (KnightPacked.packed k)).getD i 0 = KnightPacked.packed (k + i) := by
  induction rem generalizing k i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ rem ih =>
    cases i with
    | zero => simp [buildPackedAux, List.getD]
    | succ i =>
      simp only [buildPackedAux, List.getD, List.getElem?_cons_succ]
      change (buildPackedAux rem (KnightPacked.packed (k + 1))).getD i 0 = _
      rw [ih (k + 1) i (by omega)]
      congr 1; omega

def packedWin : List ℕ := buildPackedAux 87 (KnightPacked.packed 0)

lemma packedWin_get (t : ℕ) (ht : t ≤ 87) :
    packedWin.getD t 0 = KnightPacked.packed t := by
  unfold packedWin
  simpa using buildPackedAux_getD 87 0 t ht

def pwBit (pw : List ℕ) (t : ℕ) (x y : ℤ) : Bool :=
  (pw.getD t 0).testBit (KnightPacked.sqBit x y)

lemma pwBit_packedWin (t : ℕ) (ht : t ≤ 87) (x y : ℤ)
    (hx : x + 2 * (t : ℤ) ≤ 800 ∧ -x + 2 * (t : ℤ) ≤ 800)
    (hy : y + 2 * (t : ℤ) ≤ 800 ∧ -y + 2 * (t : ℤ) ≤ 800) :
    pwBit packedWin t x y = KnightPacked.alive t (x, y) := by
  unfold pwBit
  rw [packedWin_get t ht]
  exact KnightPacked.readPacked t x y hx hy

lemma pwBit_packedWin_iff (t : ℕ) (ht : t ≤ 87) (x y : ℤ)
    (hx : x + 2 * (t : ℤ) ≤ 800 ∧ -x + 2 * (t : ℤ) ≤ 800)
    (hy : y + 2 * (t : ℤ) ≤ 800 ∧ -y + 2 * (t : ℤ) ≤ 800) :
    pwBit packedWin t x y = true ↔ (x, y) ∈ gen t := by
  rw [pwBit_packedWin t ht x y hx hy]
  simp [KnightPacked.alive]

private lemma locked_of_pwBit (t : ℕ) (ht : t ≤ 85) (x y : ℤ)
    (hx : x + 2 * (t : ℤ) ≤ 790 ∧ -x + 2 * (t : ℤ) ≤ 790)
    (hy : y + 2 * (t : ℤ) ≤ 790 ∧ -y + 2 * (t : ℤ) ≤ 790)
    (h : pwBit packedWin t x y = true ∨
      ∃ st ∈ steps, pwBit packedWin (t - 1) (x + st.1) (y + st.2) = true) :
    Locked t (x, y) := by
  rcases h with hlive | ⟨st, hst_mem, hst_ok⟩
  · rw [pwBit_packedWin t (by omega) x y (by omega) (by omega),
        KnightPacked.alive, decide_eq_true_eq] at hlive
    exact Or.inl hlive
  · have hst_b : -2 ≤ st.1 ∧ st.1 ≤ 2 ∧ -2 ≤ st.2 ∧ st.2 ≤ 2 := by
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
      rcases hst_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [pwBit_packedWin (t - 1) (by omega) (x + st.1) (y + st.2) (by omega) (by omega),
        KnightPacked.alive, decide_eq_true_eq] at hst_ok
    refine Or.inr ⟨(x, y) + st, ?_, hst_ok⟩
    rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]
    exact ⟨st, hst_mem, rfl⟩

lemma axis_y_dark (t : ℕ) (x : ℤ) (hx : x ≠ 0) : (x, (0 : ℤ)) ∉ gen t := by
  induction t with
  | zero => simp [gen, hx]
  | succ t ih =>
    intro hmem
    exact (off_lines (Finset.mem_sdiff.mpr ⟨hmem, ih⟩)).1 rfl

lemma axis_x_dark (t : ℕ) (y : ℤ) (hy : y ≠ 0) : ((0 : ℤ), y) ∉ gen t := by
  induction t with
  | zero => simp [gen, hy]
  | succ t ih =>
    intro hmem
    exact (off_lines (Finset.mem_sdiff.mpr ⟨hmem, ih⟩)).2.1 rfl

private lemma and_two_mul_ne_self : ∀ i : ℕ, 0 < i → i &&& (2 * i) ≠ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hpos heq
    by_cases hodd : i % 2 = 1
    · have hbit0 : i.testBit 0 = true := by
        rw [Nat.testBit_zero]; exact decide_eq_true hodd
      have h2 : (2 * i).testBit 0 = false := by
        rw [Nat.testBit_zero]; apply decide_eq_false; omega
      have hand : (i &&& (2 * i)).testBit 0 = false := by
        rw [Nat.testBit_and, hbit0, h2]; rfl
      rw [heq, hbit0] at hand
      exact Bool.noConfusion hand
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
      have hj_pos : 0 < j := by omega
      apply ih j (by omega) hj_pos
      apply Nat.eq_of_testBit_eq
      intro k
      have hk1 := congrArg (fun n => n.testBit (k + 1)) heq
      have hsh : ∀ m : ℕ, (2 * m).testBit (k + 1) = m.testBit k := by
        intro m
        rw [show 2 * m = m <<< 1 by omega, Nat.testBit_shiftLeft,
            decide_eq_true (by omega : 1 ≤ k + 1), Bool.true_and,
            show k + 1 - 1 = k by omega]
      rw [Nat.testBit_and, hsh (2 * j), hsh j] at hk1
      rw [Nat.testBit_and]
      exact hk1

lemma not_row_zero_of_pos {u : ℕ} (hu : 1 ≤ u) : ¬ KnightPascal.Row u 0 := by
  rintro ⟨i, hmask, heq⟩
  have hi_pos : 0 < i := by omega
  have hu_eq : u = 2 * i := by omega
  unfold KnightPascal.Mask at hmask
  rw [hu_eq] at hmask
  exact and_two_mul_ne_self i hi_pos hmask

lemma locked_ny_iff (t : ℕ) (x y : ℤ) :
    Locked t (x, -y) ↔ Locked t (x, y) := by
  have h1 : ∀ a b : ℤ, Locked t (a, b) → Locked t (a, -b) := by
    rintro a b (hlive | ⟨⟨qx, qy⟩, hnbr, hprev⟩)
    · exact Or.inl ((gen_ny t a b).mpr hlive)
    · refine Or.inr ⟨(qx, -qy), ?_, (gen_ny (t - 1) qx qy).mpr hprev⟩
      rw [mem_nbrs'] at hnbr ⊢
      dsimp only at hnbr ⊢
      rcases hnbr with h|h|h|h|h|h|h|h <;> omega
  exact ⟨fun h => by simpa using h1 x (-y) h, h1 x y⟩

/-! ## Section 2: Unified 5-Mask `c = 1` Firewall (`fw_4col`, `perm_dead_2s`, `lower_2s_empty`, `diamond_2s_empty`) -/

def c1StripReadEven (tr : List KnightStrip.Band) (dt a : ℤ) (yIdx : ℕ) : Bool × Bool :=
  if 2 * dt < a then (true, false)
  else if -8 ≤ dt ∧ dt ≤ 0 ∧ 0 ≤ 2 * dt - a ∧ 2 * dt - a ≤ 7 then
    let i := (24 + dt).toNat
    let d := (2 * dt - a).toNat
    (true, (KnightStrip.get (tr[24 - i]?.getD []) d).testBit yIdx)
  else (false, false)

def c1StripRead (tr : List KnightStrip.Band) (dt a : ℤ) (yIdx : ℕ) : Bool × Bool :=
  if (a + (yIdx : ℤ) - dt) % 2 == 0 then
    c1StripReadEven tr dt a yIdx
  else
    c1StripReadEven tr (dt - 1) a yIdx

def isPermDead (a r4 : ℤ) : Bool :=
  decide ((a, r4) ∈ ([(-10,0),(-10,2),(-9,1),(-9,3),(-8,2),(-7,1),(-7,3),(-6,0),
    (-5,0),(-5,1),(-5,3),(-4,0),(-3,0),(-3,1),(-3,3),(-1,1),(-1,3),(0,0),(0,2)] : List (ℤ × ℤ)))

def isNeed (a r4 : ℤ) : Bool :=
  decide ((a, r4) ∈ ([(-8,1),(-8,3),(-7,0),(-6,2),(-4,1),(-4,3),(-3,2),
    (-2,0),(-2,2),(-1,0),(-1,2),(0,1),(0,3)] : List (ℤ × ℤ)))

def needOff (a : ℤ) : ℤ :=
  if -3 ≤ a then 0 else if a = -4 then 1 else if -6 ≤ a then 2 else if a = -7 then 3 else 4

def c1HasLiveNbBefore (tr : List KnightStrip.Band) (dtLim a : ℤ) (yIdx : ℕ) : Bool :=
  (List.range 8).any fun k =>
    let dtNb : ℤ := -8 + (k : ℤ)
    decide (dtNb < dtLim) &&
    steps.any fun st =>
      let r := c1StripRead tr dtNb (a + st.1) ((yIdx : ℤ) + st.2).toNat
      r.1 && r.2

def c1LockedDeadBy0 (tr : List KnightStrip.Band) (a : ℤ) (yIdx : ℕ) : Bool :=
  (List.range 7).any fun k =>
    let dtLk : ℤ := -6 + (k : ℤ)
    let r := c1StripRead tr dtLk a yIdx
    r.1 && (!r.2) && c1HasLiveNbBefore tr dtLk a yIdx

def c1DeadAt0 (tr : List KnightStrip.Band) (a : ℤ) (yIdx : ℕ) : Bool :=
  let r0 := c1StripRead tr 0 a yIdx
  (r0.1 && (!r0.2)) || c1LockedDeadBy0 tr a yIdx

def checkC1Firewall5 : Bool :=
  ([6, 19, 25, 12, 3] : List ℕ).all fun msk =>
    let tr := (KnightStrip.runTraceAux 1 false (KnightStrip.spread msk 5) 24).2.2
    (List.range 16).all fun off =>
      let rz := 32 + off
      let yIdx := 56 + rz
      let r4 : ℤ := (rz : ℤ) % 4
      let okFw :=
        ([-10, -9, -8, -7] : List ℤ).all fun a =>
          if (a + (rz : ℤ)) % 2 != 0 then true
          else
            let liveSome := (List.range 8).any fun k =>
              let r := c1StripRead tr (-7 + (k : ℤ)) a yIdx
              r.1 && r.2
            liveSome || c1HasLiveNbBefore tr 0 a yIdx
      let okPerm :=
        (List.range 11).all fun ia =>
          let a : ℤ := -10 + (ia : ℤ)
          if isPermDead a r4 then c1LockedDeadBy0 tr a yIdx else true
      let okNeed :=
        (List.range 9).all fun ia =>
          let a : ℤ := -8 + (ia : ℤ)
          if isNeed a r4 && (!decide (msk = 3 ∧ 47 - needOff a < (rz : ℤ))) then
            c1DeadAt0 tr a yIdx
          else true
      okFw && okPerm && okNeed

theorem checkC1Firewall5_ok : checkC1Firewall5 = true := by decide +kernel

private lemma c1StripReadEven_sound {m : ℕ} (hm : 5 ≤ m) {q : ℤ} {msk : ℕ}
    (hseed : Seed (2 * 2^m - 24) (KnightStrip.spread msk 5) (16 * q - 56) (16 * q - 7) (16 * q + 87))
    (dt a : ℤ) (yIdx : ℕ) (hdt1 : -9 ≤ dt) (hdt2 : dt ≤ 0)
    (hyIdx : 86 ≤ yIdx ∧ yIdx ≤ 105)
    (hpar : (a + (yIdx : ℤ) - dt) % 2 = 0) :
    let s := (2 : ℤ)^m
    let tr := (KnightStrip.runTraceAux 1 false (KnightStrip.spread msk 5) 24).2.2
    let Y' := 16 * q + (yIdx : ℤ) - 56
    let t := ((2 * (2 : ℤ)^m) + dt).toNat
    let r := c1StripReadEven tr dt a yIdx
    r.1 = true → (((4 * s + a, Y') ∈ gen t) ↔ r.2 = true) := by
  intro s tr Y' t r hr1
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h64N : 64 ≤ 2 * 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by push_cast; rfl
  have htZ : (t : ℤ) = 2 * s + dt := by dsimp only [t, s]; omega
  dsimp only [r, c1StripReadEven] at hr1 ⊢
  by_cases hgt : 2 * dt < a
  · rw [if_pos hgt]
    simp only [Bool.false_eq_true, iff_false]
    intro hmem
    have hext := (KnightBits.extent hmem).2.1
    rw [htZ] at hext; dsimp only at hext; omega
  · rw [if_neg hgt] at hr1 ⊢
    by_cases hcond : -8 ≤ dt ∧ dt ≤ 0 ∧ 0 ≤ 2 * dt - a ∧ 2 * dt - a ≤ 7
    · rw [if_pos hcond]
      dsimp only
      let i : ℕ := (24 + dt).toNat
      let d : ℕ := (2 * dt - a).toNat
      have hi_le : i ≤ 24 := by dsimp only [i]; omega
      have hi_ge : 16 ≤ i := by dsimp only [i]; omega
      have ha8 : 8 ∣ (2 * 2^m - 24) := by
        have : 8 ∣ 2 * 2^m := dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3 ≤ m)) 2
        omega
      have hready : KnightStrip.Ready 1 (2 * 2^m - 24) false := KnightStrip.ready (Or.inl rfl) ha8
      have htime : (2 * 2^m - 24) + i = t := by dsimp only [i, t, s] at *; omega
      have hwidth : d ≤ KnightStrip.width false i := by
        unfold KnightStrip.width; split_ifs <;> dsimp only [d] <;> omega
      have hsite : KnightStrip.Site 1 ((2 * 2^m - 24) + i) d (4 * s + a, Y') := by
        rw [htime]
        unfold KnightStrip.Site KnightStrip.L
        simp only [if_true, htZ]
        dsimp only [d, Y']
        exact ⟨by omega, by omega⟩
      have hreach : KnightStrip.Reach 1 i d (4 * s + a, Y') (16 * q - 7) (16 * q + 87) := by
        unfold KnightStrip.Reach KnightStrip.Y
        simp only [if_true]
        dsimp only [Y', i, d]; omega
      have hm_all := KnightStrip.match_all (Or.inl rfl) hready hseed i hwidth hsite hreach
      simp only [KnightStrip.Y, if_true] at hm_all
      have hy_sub : (Y' - (16 * q - 56)).toNat = yIdx := by dsimp only [Y']; omega
      rw [htime, hy_sub] at hm_all
      have htr_get := KnightStrip.runTraceAux_get (Or.inl rfl) false (KnightStrip.spread msk 5) 24 i hi_le
      dsimp only [tr]
      rw [htr_get]
      exact hm_all.symm
    · rw [if_neg hcond] at hr1
      exact Bool.noConfusion hr1

private lemma c1StripRead_sound {m : ℕ} (hm : 5 ≤ m) {q : ℤ} {msk : ℕ}
    (hseed : Seed (2 * 2^m - 24) (KnightStrip.spread msk 5) (16 * q - 56) (16 * q - 7) (16 * q + 87))
    (dt a : ℤ) (yIdx : ℕ) (hdt1 : -8 ≤ dt) (hdt2 : dt ≤ 0)
    (hyIdx : 86 ≤ yIdx ∧ yIdx ≤ 105) :
    let s := (2 : ℤ)^m
    let tr := (KnightStrip.runTraceAux 1 false (KnightStrip.spread msk 5) 24).2.2
    let Y' := 16 * q + (yIdx : ℤ) - 56
    let t := ((2 * (2 : ℤ)^m) + dt).toNat
    let r := c1StripRead tr dt a yIdx
    r.1 = true → (((4 * s + a, Y') ∈ gen t) ↔ r.2 = true) := by
  intro s tr Y' t r hr1
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  dsimp only [r, c1StripRead] at hr1 ⊢
  by_cases hpar : (a + (yIdx : ℤ) - dt) % 2 = 0
  · rw [if_pos (beq_iff_eq.mpr hpar)] at hr1 ⊢
    exact c1StripReadEven_sound hm hseed dt a yIdx (by omega) hdt2 hyIdx hpar hr1
  · rw [if_neg (by rw [beq_iff_eq]; exact hpar)] at hr1 ⊢
    let t1 := ((2 * (2 : ℤ)^m) + (dt - 1)).toNat
    have ht_succ : t = t1 + 1 := by dsimp only [t, t1, s] at *; omega
    have ht1Z : ((t1 + 1 : ℕ) : ℤ) = 2 * s + dt := by
      rw [← ht_succ]; dsimp only [t, s] at *; omega
    rw [ht_succ, mem_succ_iff_of_wrong_par (by rw [ht1Z]; dsimp only [Y']; omega)]
    exact c1StripReadEven_sound hm hseed (dt - 1) a yIdx (by omega) (by omega) hyIdx (by omega) hr1

private lemma c1HasLiveNbBefore_sound {m : ℕ} (hm : 5 ≤ m) {q : ℤ} {msk : ℕ}
    (hseed : Seed (2 * 2^m - 24) (KnightStrip.spread msk 5) (16 * q - 56) (16 * q - 7) (16 * q + 87))
    (dtLim a : ℤ) (yIdx : ℕ) (hdt1 : -7 ≤ dtLim) (hdt2 : dtLim ≤ 0)
    (hyIdx : 88 ≤ yIdx ∧ yIdx ≤ 103)
    (hok : c1HasLiveNbBefore (KnightStrip.runTraceAux 1 false (KnightStrip.spread msk 5) 24).2.2 dtLim a yIdx = true) :
    let s := (2 : ℤ)^m
    let Y := 16 * q + (yIdx : ℤ) - 56
    let tLim := ((2 * (2 : ℤ)^m) + dtLim).toNat
    ∃ z ∈ nbrs (4 * s + a, Y), z ∈ gen (tLim - 1) := by
  intro s Y tLim
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  unfold c1HasLiveNbBefore at hok
  obtain ⟨k, hk8, hrest⟩ := any_range_of hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
  obtain ⟨hdt_lt, hst_any⟩ := hrest
  obtain ⟨st, hst_mem, hr_ok⟩ := List.any_eq_true.mp hst_any
  simp only [Bool.and_eq_true] at hr_ok
  set dtNb : ℤ := -8 + (k : ℤ)
  have hst_b : -2 ≤ st.1 ∧ st.1 ≤ 2 ∧ -2 ≤ st.2 ∧ st.2 ≤ 2 := by
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
    rcases hst_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  let yIdx' : ℕ := ((yIdx : ℤ) + st.2).toNat
  have hyIdx' : 86 ≤ yIdx' ∧ yIdx' ≤ 105 := by dsimp only [yIdx']; omega
  have hread := c1StripRead_sound hm hseed dtNb (a + st.1) yIdx'
    (by dsimp only [dtNb]; omega) (by omega) hyIdx' hr_ok.1
  have hlive : (4 * s + (a + st.1), 16 * q + (yIdx' : ℤ) - 56) ∈ gen ((2 * (2 : ℤ)^m + dtNb).toNat) :=
    hread.mpr hr_ok.2
  have hpt_eq : (4 * s + (a + st.1), 16 * q + (yIdx' : ℤ) - 56) = (4 * s + a, Y) + st := by
    dsimp only [Y, yIdx']; ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega
  rw [hpt_eq] at hlive
  refine ⟨(4 * s + a, Y) + st, ?_, KnightBits.gen_le (by dsimp only [tLim, s, dtNb] at *; omega) hlive⟩
  rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]
  exact ⟨st, hst_mem, rfl⟩

private lemma c1LockedDeadBy0_sound {m : ℕ} (hm : 5 ≤ m) {q : ℤ} {msk : ℕ}
    (hseed : Seed (2 * 2^m - 24) (KnightStrip.spread msk 5) (16 * q - 56) (16 * q - 7) (16 * q + 87))
    (a : ℤ) (yIdx : ℕ) (hyIdx : 88 ≤ yIdx ∧ yIdx ≤ 103)
    (hok : c1LockedDeadBy0 (KnightStrip.runTraceAux 1 false (KnightStrip.spread msk 5) 24).2.2 a yIdx = true) :
    let s := (2 : ℤ)^m
    let Y := 16 * q + (yIdx : ℤ) - 56
    (4 * s + a, Y) ∉ gen (2 * 2^m) ∧ Locked (2 * 2^m) (4 * s + a, Y) := by
  intro s Y
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h64N : 64 ≤ 2 * 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  unfold c1LockedDeadBy0 at hok
  obtain ⟨k, hk7, hrest⟩ := any_range_of hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrest
  obtain ⟨⟨hr1, hr2⟩, hnb⟩ := hrest
  set dtLk : ℤ := -6 + (k : ℤ)
  let tLk := ((2 * (2 : ℤ)^m) + dtLk).toNat
  have htLk_le : tLk ≤ 2 * 2^m := by
    have : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by push_cast; rfl
    dsimp only [tLk, s, dtLk] at *; omega
  have htLk_pos : 0 < tLk := by dsimp only [tLk, s, dtLk] at *; omega
  have hread := c1StripRead_sound hm hseed dtLk a yIdx (by dsimp only [dtLk]; omega)
    (by dsimp only [dtLk]; omega) ⟨by omega, by omega⟩ hr1
  have hdead_lk : (4 * s + a, Y) ∉ gen tLk := by
    intro hm0; rw [hread, hr2] at hm0; exact Bool.noConfusion hm0
  obtain ⟨z, hzn, hzg⟩ := c1HasLiveNbBefore_sound hm hseed dtLk a yIdx
    (by dsimp only [dtLk]; omega) (by dsimp only [dtLk]; omega) hyIdx hnb
  have hlock_lk : Locked tLk (4 * s + a, Y) := Or.inr ⟨z, hzn, hzg⟩
  have hdead_0 : (4 * s + a, Y) ∉ gen (2 * 2^m) := by
    rw [KnightSettle.stable htLk_pos htLk_le hlock_lk]; exact hdead_lk
  have hlock_0 : Locked (2 * 2^m) (4 * s + a, Y) :=
    Or.inr ⟨z, hzn, KnightBits.gen_le (by omega) hzg⟩
  exact ⟨hdead_0, hlock_0⟩

private def checkFw4Col_m4Aux (pw : List ℕ) : Bool :=
  ([-10, -9, -8, -7] : List ℤ).all fun a =>
    (List.range 32).all fun y =>
      if (a + (y : ℤ)) % 2 != 0 then true
      else
        pwBit pw 32 (64 + a) (y : ℤ) ||
        steps.any fun st =>
          pwBit pw 31 (64 + a + st.1) ((y : ℤ) + st.2)

private theorem checkFw4Col_m4_ok : checkFw4Col_m4Aux packedWin = true := by decide +kernel

private lemma extract_fw4col_m4 (pw : List ℕ) (hok : checkFw4Col_m4Aux pw = true)
    (a Y : ℤ) (ha : a = -10 ∨ a = -9 ∨ a = -8 ∨ a = -7)
    (hY0 : 0 ≤ Y) (hYhi : Y ≤ 31) (hpar : (a + Y) % 2 = 0) :
    pwBit pw 32 (64 + a) Y = true ∨
      ∃ st ∈ steps, pwBit pw 31 (64 + a + st.1) (Y + st.2) = true := by
  unfold checkFw4Col_m4Aux at hok
  have ha_mem : a ∈ ([-10, -9, -8, -7] : List ℤ) := by
    rcases ha with rfl|rfl|rfl|rfl <;> decide
  have h1 := List.all_eq_true.mp hok a ha_mem
  let yn : ℕ := Y.toNat
  have hyn_Z : (yn : ℤ) = Y := Int.toNat_of_nonneg hY0
  have h2 := all_range_of h1 (by dsimp only [yn]; omega : yn < 32)
  have hpar_f : ((a + (yn : ℤ)) % 2 != 0) = false := by rw [hyn_Z, hpar]; decide
  rw [if_neg (by rw [hpar_f]; decide), hyn_Z, Bool.or_eq_true] at h2
  rcases h2 with hlive | hnb
  · exact Or.inl hlive
  · obtain ⟨st, hst_mem, hst_ok⟩ := List.any_eq_true.mp hnb
    exact Or.inr ⟨st, hst_mem, hst_ok⟩

theorem fw_4col {n : ℕ} (hn : 5 ≤ n) (a Y : ℤ)
    (ha : a = -10 ∨ a = -9 ∨ a = -8 ∨ a = -7)
    (hY : |Y| ≤ (2 : ℤ)^n - 1) (hpar : (a + Y) % 2 = 0) :
    Locked (2^n) (2 * (2 : ℤ)^n + a, Y) := by
  wlog hY0 : 0 ≤ Y generalizing Y
  · have hneg : 0 ≤ -Y := by omega
    have hl := this (-Y) (by rwa [abs_neg]) (by omega) hneg
    rwa [locked_ny_iff] at hl
  have hYhi : Y ≤ (2 : ℤ)^n - 1 := by rw [abs_of_nonneg hY0] at hY; exact hY
  by_cases hn5 : n = 5
  · subst hn5
    rw [show (2 : ℕ)^5 = 32 by decide, show 2 * (2 : ℤ)^5 = 64 by norm_num]
    rw [show (2 : ℤ)^5 - 1 = 31 by norm_num] at hYhi
    exact locked_of_pwBit 32 (by decide) (64 + a) Y (by omega) (by omega)
      (extract_fw4col_m4 packedWin checkFw4Col_m4_ok a Y ha hY0 hYhi hpar)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 5 ≤ m := by omega
    have hpowN : 2^(m + 1) = 2 * 2^m := by rw [pow_succ]; ring
    have hpowZ : (2 : ℤ)^(m + 1) = 2 * (2 : ℤ)^m := by rw [pow_succ]; ring
    rw [hpowZ] at hYhi ⊢
    rw [hpowN, show 2 * (2 * (2 : ℤ)^m) + a = 4 * (2 : ℤ)^m + a by ring]
    obtain ⟨hseed, hmem_msk, _⟩ := c1_seed_ok hm Y (by omega) hYhi
    set q := (Y - 32) / 16
    set msk := KnightStrip.pack (c1RowBool ((2 : ℤ)^m) (16 * q + 8)) 5
    let off : ℕ := (Y - 32 - 16 * q).toNat
    have hoff_lt : off < 16 := by dsimp only [off, q]; omega
    let rz : ℕ := 32 + off
    let yIdx : ℕ := 56 + rz
    have hY_eq : 16 * q + (yIdx : ℤ) - 56 = Y := by dsimp only [yIdx, rz, off, q]; omega
    have hcf := List.all_eq_true.mp checkC1Firewall5_ok msk hmem_msk
    have hcf_off := all_range_of hcf hoff_lt
    have hcf_fw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcf_off).1).1
    have ha_mem : a ∈ ([-10, -9, -8, -7] : List ℤ) := by
      rcases ha with rfl|rfl|rfl|rfl <;> decide
    have hfw := List.all_eq_true.mp hcf_fw a ha_mem
    have hpar_rz : ((a + (rz : ℤ)) % 2 != 0) = false := by
      have : (a + (rz : ℤ)) % 2 = 0 := by dsimp only [rz, off, q] at *; omega
      rw [this]; decide
    rw [if_neg (by rw [hpar_rz]; decide), Bool.or_eq_true] at hfw
    rcases hfw with hlive | hnb
    · obtain ⟨k, hk8, hr_ok⟩ := any_range_of hlive
      simp only [Bool.and_eq_true] at hr_ok
      set dt : ℤ := -7 + (k : ℤ)
      have hread := c1StripRead_sound hm hseed dt a yIdx (by dsimp only [dt]; omega)
        (by dsimp only [dt]; omega) (by dsimp only [yIdx, rz]; omega) hr_ok.1
      rw [hY_eq] at hread
      have hm_dt := hread.mpr hr_ok.2
      have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
      have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; rfl
      exact Or.inl (KnightBits.gen_le (by dsimp only [dt] at *; omega) hm_dt)
    · obtain ⟨z, hzn, hzg⟩ := c1HasLiveNbBefore_sound hm hseed 0 a yIdx (by decide) (by decide)
        (by dsimp only [yIdx, rz]; omega) hnb
      rw [hY_eq] at hzn
      have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; rfl
      have ht0_eq : ((2 * (2 : ℤ)^m + 0).toNat) = 2 * 2^m := by omega
      rw [ht0_eq] at hzg
      exact Or.inr ⟨z, hzn, hzg⟩

private lemma isPermDead_neg (a Y : ℤ) :
    isPermDead a ((-Y) % 4) = isPermDead a (Y % 4) := by
  have h : ∀ r : Fin 4, ∀ ia : Fin 11,
      isPermDead (-10 + (ia.val : ℤ)) ((-(r.val : ℤ)) % 4) =
        isPermDead (-10 + (ia.val : ℤ)) ((r.val : ℤ) % 4) := by decide +kernel
  by_cases ha : -10 ≤ a ∧ a ≤ 0
  · let ia : Fin 11 := ⟨(a + 10).toNat, by omega⟩
    let r : Fin 4 := ⟨(Y % 4).toNat, by omega⟩
    have ha_eq : -10 + (ia.val : ℤ) = a := by dsimp only [ia]; omega
    have hr1 : ((r.val : ℤ) % 4) = Y % 4 := by dsimp only [r]; omega
    have hr2 : ((-(r.val : ℤ)) % 4) = (-Y) % 4 := by dsimp only [r]; omega
    have hinst := h r ia
    rwa [ha_eq, hr1, hr2] at hinst
  · have hf1 : isPermDead a ((-Y) % 4) = false := by
      unfold isPermDead; apply decide_eq_false; simp; omega
    have hf2 : isPermDead a (Y % 4) = false := by
      unfold isPermDead; apply decide_eq_false; simp; omega
    rw [hf1, hf2]

private lemma isNeed_neg (a Y : ℤ) :
    isNeed a ((-Y) % 4) = isNeed a (Y % 4) := by
  have h : ∀ r : Fin 4, ∀ ia : Fin 9,
      isNeed (-8 + (ia.val : ℤ)) ((-(r.val : ℤ)) % 4) =
        isNeed (-8 + (ia.val : ℤ)) ((r.val : ℤ) % 4) := by decide +kernel
  by_cases ha : -8 ≤ a ∧ a ≤ 0
  · let ia : Fin 9 := ⟨(a + 8).toNat, by omega⟩
    let r : Fin 4 := ⟨(Y % 4).toNat, by omega⟩
    have ha_eq : -8 + (ia.val : ℤ) = a := by dsimp only [ia]; omega
    have hr1 : ((r.val : ℤ) % 4) = Y % 4 := by dsimp only [r]; omega
    have hr2 : ((-(r.val : ℤ)) % 4) = (-Y) % 4 := by dsimp only [r]; omega
    have hinst := h r ia
    rwa [ha_eq, hr1, hr2] at hinst
  · have hf1 : isNeed a ((-Y) % 4) = false := by
      unfold isNeed; apply decide_eq_false; simp; omega
    have hf2 : isNeed a (Y % 4) = false := by
      unfold isNeed; apply decide_eq_false; simp; omega
    rw [hf1, hf2]

private lemma isPermDead_0_even (Y : ℤ) (h : Y % 2 = 0) : isPermDead 0 (Y % 4) = true := by
  rcases (by omega : Y % 4 = 0 ∨ Y % 4 = 2) with h0 | h2 <;> [rw [h0]; rw [h2]] <;> decide

private lemma isPermDead_m1_odd (Y : ℤ) (h : Y % 2 ≠ 0) : isPermDead (-1) (Y % 4) = true := by
  rcases (by omega : Y % 4 = 1 ∨ Y % 4 = 3) with h1 | h3 <;> [rw [h1]; rw [h3]] <;> decide

private lemma isNeed_0_odd (Y : ℤ) (h : Y % 2 ≠ 0) : isNeed 0 (Y % 4) = true := by
  rcases (by omega : Y % 4 = 1 ∨ Y % 4 = 3) with h1 | h3 <;> [rw [h1]; rw [h3]] <;> decide

private lemma isNeed_m1_even (Y : ℤ) (h : Y % 2 = 0) : isNeed (-1) (Y % 4) = true := by
  rcases (by omega : Y % 4 = 0 ∨ Y % 4 = 2) with h0 | h2 <;> [rw [h0]; rw [h2]] <;> decide

lemma perm_dead_2s {m : ℕ} (hm : 5 ≤ m) (a Y : ℤ)
    (hY : |Y| ≤ 2 * (2 : ℤ)^m - 1) (hp : isPermDead a (Y % 4) = true) :
    (4 * (2 : ℤ)^m + a, Y) ∉ gen (2 * 2^m) ∧
      Locked (2 * 2^m) (4 * (2 : ℤ)^m + a, Y) := by
  wlog hY0 : 0 ≤ Y generalizing Y
  · have hneg : 0 ≤ -Y := by omega
    have h1 := this (-Y) (by rwa [abs_neg]) (by rwa [isPermDead_neg]) hneg
    rw [gen_ny (2 * 2^m) (4 * (2 : ℤ)^m + a) Y, locked_ny_iff] at h1
    exact h1
  have hYhi : Y ≤ 2 * (2 : ℤ)^m - 1 := by rw [abs_of_nonneg hY0] at hY; exact hY
  have ha_b : -10 ≤ a ∧ a ≤ 0 := by
    unfold isPermDead at hp; rw [decide_eq_true_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  obtain ⟨hseed, hmem_msk, _⟩ := c1_seed_ok hm Y (by omega) hYhi
  set q := (Y - 32) / 16
  set msk := KnightStrip.pack (c1RowBool ((2 : ℤ)^m) (16 * q + 8)) 5
  let off : ℕ := (Y - 32 - 16 * q).toNat
  have hoff_lt : off < 16 := by dsimp only [off, q]; omega
  let rz : ℕ := 32 + off
  let yIdx : ℕ := 56 + rz
  have hY_eq : 16 * q + (yIdx : ℤ) - 56 = Y := by dsimp only [yIdx, rz, off, q]; omega
  have hcf := List.all_eq_true.mp checkC1Firewall5_ok msk hmem_msk
  have hcf_off := all_range_of hcf hoff_lt
  have hcf_perm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcf_off).1).2
  let ia : ℕ := (a + 10).toNat
  have hperm := all_range_of hcf_perm (by dsimp only [ia]; omega : ia < 11)
  have ha_eq : -10 + (ia : ℤ) = a := by dsimp only [ia]; omega
  have hr4_eq : ((32 + off : ℕ) : ℤ) % 4 = Y % 4 := by dsimp only [off, q]; omega
  rw [ha_eq, hr4_eq, if_pos hp] at hperm
  have hres := c1LockedDeadBy0_sound hm hseed a yIdx (by dsimp only [yIdx, rz]; omega) hperm
  rwa [hY_eq] at hres

private lemma need_dead_at_0 {m : ℕ} (hm : 5 ≤ m) (a Y : ℤ)
    (hY : |Y| < 2 * (2 : ℤ)^m - needOff a) (hn : isNeed a (Y % 4) = true) :
    (4 * (2 : ℤ)^m + a, Y) ∉ gen (2 * 2^m) := by
  wlog hY0 : 0 ≤ Y generalizing Y
  · have hneg : 0 ≤ -Y := by omega
    have h1 := this (-Y) (by rwa [abs_neg]) (by rwa [isNeed_neg]) hneg
    rwa [gen_ny (2 * 2^m) (4 * (2 : ℤ)^m + a) Y] at h1
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hno : 0 ≤ needOff a ∧ needOff a ≤ 4 := by unfold needOff; split_ifs <;> omega
  have hYhi_lt : Y < 2 * (2 : ℤ)^m - needOff a := by rw [abs_of_nonneg hY0] at hY; exact hY
  have ha_b : -8 ≤ a ∧ a ≤ 0 := by
    unfold isNeed at hn; rw [decide_eq_true_eq] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hn
    rcases hn with h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  obtain ⟨hseed, hmem_msk, hmsk3⟩ := c1_seed_ok hm Y (by omega) (by omega)
  set q := (Y - 32) / 16
  set msk := KnightStrip.pack (c1RowBool ((2 : ℤ)^m) (16 * q + 8)) 5
  let off : ℕ := (Y - 32 - 16 * q).toNat
  have hoff_lt : off < 16 := by dsimp only [off, q]; omega
  let rz : ℕ := 32 + off
  let yIdx : ℕ := 56 + rz
  have hY_eq : 16 * q + (yIdx : ℤ) - 56 = Y := by dsimp only [yIdx, rz, off, q]; omega
  have hcf := List.all_eq_true.mp checkC1Firewall5_ok msk hmem_msk
  have hcf_off := all_range_of hcf hoff_lt
  have hcf_need := (Bool.and_eq_true_iff.mp hcf_off).2
  let ia : ℕ := (a + 8).toNat
  have hnd := all_range_of hcf_need (by dsimp only [ia]; omega : ia < 9)
  have ha_eq : -8 + (ia : ℤ) = a := by dsimp only [ia]; omega
  have hr4_eq : ((32 + off : ℕ) : ℤ) % 4 = Y % 4 := by dsimp only [off, q]; omega
  have hnot_top : ¬ (msk = 3 ∧ 47 - needOff a < ((32 + off : ℕ) : ℤ)) := by
    rintro ⟨hm3, hgt⟩
    have hq3 := hmsk3 hm3
    dsimp only [off, q] at hgt hq3
    have hs16 : (2 * (2 : ℤ)^m) % 16 = 0 := by
      have : (2 : ℤ)^4 ∣ (2 : ℤ)^m := pow_dvd_pow 2 (by omega : 4 ≤ m)
      norm_num at this; omega
    omega
  have hcond : (isNeed a (((32 + off : ℕ) : ℤ) % 4) && !decide (msk = 3 ∧ 47 - needOff a < ((32 + off : ℕ) : ℤ))) = true := by
    rw [hr4_eq, hn, decide_eq_false hnot_top]; rfl
  rw [ha_eq, if_pos hcond] at hnd
  unfold c1DeadAt0 at hnd
  rw [Bool.or_eq_true] at hnd
  rcases hnd with hr0 | hlk
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr0
    have hread := c1StripRead_sound hm hseed 0 a yIdx (by decide) (by decide)
      (by dsimp only [yIdx, rz]; omega) hr0.1
    have ht0 : ((2 * (2 : ℤ)^m + 0).toNat) = 2 * 2^m := by
      have : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; rfl
      omega
    rw [hY_eq, ht0, hr0.2] at hread
    intro hmem; exact Bool.noConfusion (hread.mp hmem)
  · have hres := c1LockedDeadBy0_sound hm hseed a yIdx (by dsimp only [yIdx, rz]; omega) hlk
    rw [hY_eq] at hres
    exact hres.1

private def checkLower2sStep : Bool :=
  (List.range 10).all fun ia =>
    let a : ℤ := -8 + (ia : ℤ)
    (List.range 4).all fun r4n =>
      let r4 : ℤ := (r4n : ℤ)
      if decide (1 ≤ a) || isNeed a r4 then
        let offA : ℤ := if 1 ≤ a then 0 else needOff a
        let slack : ℤ := if offA % 2 == r4 % 2 then 2 else 1
        steps.all fun st =>
          let aq := a + st.1
          let rq := (r4 + st.2) % 4
          if 1 ≤ aq then decide (|st.2| ≤ offA + 1 + slack)
          else if isPermDead aq rq then true
          else isNeed aq rq && decide (needOff aq + |st.2| ≤ offA + 1 + slack)
      else true

private theorem checkLower2sStep_ok : checkLower2sStep = true := by decide +kernel

private lemma lower_2s_inv_m5 {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 2^m) (a Y : ℤ)
    (hinv : (1 ≤ a ∧ |Y| < 2 * (2 : ℤ)^m - 2 * (u : ℤ)) ∨
            (isNeed a (Y % 4) = true ∧ |Y| < 2 * (2 : ℤ)^m - 2 * (u : ℤ) - needOff a)) :
    (4 * (2 : ℤ)^m + a, Y) ∉ gen (2 * 2^m + u) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h64N : 64 ≤ 2 * 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; rfl
  have hs_ev : (2 * (2 : ℤ)^m) % 2 = 0 := by omega
  induction u generalizing a Y with
  | zero =>
    rw [Nat.add_zero]
    rcases hinv with ⟨ha1, _⟩ | ⟨hnd, hYb⟩
    · intro hmem
      have hext := (KnightBits.extent hmem).2.1
      rw [hcast2] at hext; omega
    · exact need_dead_at_0 hm a Y (by push_cast at hYb; simpa using hYb) hnd
  | succ v ih =>
    have hv_le : v ≤ 2^m := by omega
    have hno : 0 ≤ needOff a ∧ needOff a ≤ 4 := by unfold needOff; split_ifs <;> omega
    have hold : (4 * (2 : ℤ)^m + a, Y) ∉ gen (2 * 2^m + v) := by
      apply ih hv_le a Y
      rcases hinv with ⟨ha1, hYb⟩ | ⟨hnd, hYb⟩
      · exact Or.inl ⟨ha1, by push_cast at hYb ⊢; omega⟩
      · exact Or.inr ⟨hnd, by push_cast at hYb ⊢; omega⟩
    rw [show 2 * 2^m + (v + 1) = (2 * 2^m + v) + 1 by omega, KnightBits.birth_iff]
    rintro (h1 | hcard)
    · exact hold h1
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
      obtain ⟨hq_nbr, hq_gen⟩ := Finset.mem_filter.mp hq
      rw [← KnightBits.adj, List.mem_toFinset, List.mem_map] at hq_nbr
      obtain ⟨st, hst_mem, rfl⟩ := hq_nbr
      have hst_b : -2 ≤ st.1 ∧ st.1 ≤ 2 ∧ -2 ≤ st.2 ∧ st.2 ≤ 2 ∧ |st.2| ≤ 2 := by
        simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
        rcases hst_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      let aq := a + st.1
      let Yq := Y + st.2
      have hpt_eq : (4 * (2 : ℤ)^m + a, Y) + st = (4 * (2 : ℤ)^m + aq, Yq) :=
        Prod.ext (by dsimp only [aq, Prod.fst_add]; ring) (by dsimp only [Yq, Prod.snd_add])
      rw [hpt_eq] at hq_gen
      have htri : |Yq| ≤ |Y| + |st.2| := abs_add_le Y st.2
      by_cases ha3 : 3 ≤ a
      · have haq1 : 1 ≤ aq := by dsimp only [aq]; omega
        have hYb : |Y| < 2 * (2 : ℤ)^m - 2 * ((v + 1 : ℕ) : ℤ) := by
          rcases hinv with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega
        exact ih hv_le aq Yq (Or.inl ⟨haq1, by push_cast at hYb; omega⟩) hq_gen
      · by_cases ha2 : a = 2
        · have haq0 : 0 ≤ aq := by dsimp only [aq]; omega
          have hYb : |Y| < 2 * (2 : ℤ)^m - 2 * ((v + 1 : ℕ) : ℤ) := by
            rcases hinv with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega
          by_cases haq1 : 1 ≤ aq
          · exact ih hv_le aq Yq (Or.inl ⟨haq1, by push_cast at hYb; omega⟩) hq_gen
          · have haq_zero : aq = 0 := by omega
            rw [haq_zero] at hq_gen
            by_cases hYev : Yq % 2 = 0
            · have hp0 := isPermDead_0_even Yq hYev
              have hpd := perm_dead_2s hm 0 Yq (by push_cast at hYb; omega) hp0
              rw [KnightSettle.stable (by omega : 0 < 2 * 2^m) (Nat.le_add_right _ _) hpd.2] at hq_gen
              exact hpd.1 hq_gen
            · have hnd0 := isNeed_0_odd Yq hYev
              exact ih hv_le 0 Yq (Or.inr ⟨hnd0, by
                unfold needOff; simp only [show (-3 : ℤ) ≤ 0 by decide, if_true]
                push_cast at hYb; omega⟩) hq_gen
        · have ha_le1 : a ≤ 1 := by omega
          have ha_lo : -8 ≤ a := by
            rcases hinv with ⟨ha1, _⟩ | ⟨hnd, _⟩
            · omega
            · unfold isNeed at hnd; rw [decide_eq_true_eq] at hnd
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hnd
              rcases hnd with h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
          let ia : ℕ := (a + 8).toNat
          let r4n : ℕ := (Y % 4).toNat
          have hcs := all_range_of (all_range_of checkLower2sStep_ok (by dsimp only [ia]; omega : ia < 10))
            (by dsimp only [r4n]; omega : r4n < 4)
          have ha_eq : -8 + (ia : ℤ) = a := by dsimp only [ia]; omega
          have hr4_eq : (r4n : ℤ) = Y % 4 := Int.toNat_of_nonneg (Int.emod_nonneg Y (by decide))
          rw [ha_eq, hr4_eq] at hcs
          have hguard : (decide (1 ≤ a) || isNeed a (Y % 4)) = true := by
            rcases hinv with ⟨ha1, _⟩ | ⟨hnd, _⟩
            · rw [decide_eq_true ha1]; rfl
            · rw [hnd, Bool.or_true]
          rw [if_pos hguard] at hcs
          have hst_ok := List.all_eq_true.mp hcs st hst_mem
          change (if 1 ≤ aq then decide (|st.2| ≤ (if 1 ≤ a then 0 else needOff a) + 1 +
              (if (if 1 ≤ a then 0 else needOff a) % 2 == (Y % 4) % 2 then 2 else 1))
            else if isPermDead aq ((Y % 4 + st.2) % 4) then true
            else isNeed aq ((Y % 4 + st.2) % 4) &&
              decide (needOff aq + |st.2| ≤ (if 1 ≤ a then 0 else needOff a) + 1 +
                (if (if 1 ≤ a then 0 else needOff a) % 2 == (Y % 4) % 2 then 2 else 1))) = true at hst_ok
          have hrq_eq : (Y % 4 + st.2) % 4 = Yq % 4 := by dsimp only [Yq]; omega
          rw [hrq_eq] at hst_ok
          set offA : ℤ := if 1 ≤ a then 0 else needOff a
          set slack : ℤ := if offA % 2 == (Y % 4) % 2 then 2 else 1
          have hY_off : |Y| < 2 * (2 : ℤ)^m - 2 * ((v + 1 : ℕ) : ℤ) - offA := by
            rcases hinv with ⟨ha1, hb⟩ | ⟨_, hb⟩
            · dsimp only [offA]; rw [if_pos ha1]; omega
            · dsimp only [offA]; by_cases h1a : 1 ≤ a
              · rw [if_pos h1a]; omega
              · rw [if_neg h1a]; exact hb
          have habs_par : |Y| % 2 = Y % 2 := by rw [abs_eq_max_neg]; omega
          have hY_slack : |Y| ≤ 2 * (2 : ℤ)^m - 2 * (v : ℤ) - 2 - offA - slack := by
            push_cast at hY_off
            dsimp only [slack]
            by_cases hsp : (offA % 2 == (Y % 4) % 2) = true
            · rw [if_pos hsp]; rw [beq_iff_eq] at hsp; omega
            · rw [if_neg hsp]; omega
          by_cases h1 : 1 ≤ aq
          · rw [if_pos h1, decide_eq_true_eq] at hst_ok
            exact ih hv_le aq Yq (Or.inl ⟨h1, by omega⟩) hq_gen
          rw [if_neg h1] at hst_ok
          by_cases h2 : isPermDead aq (Yq % 4) = true
          · have hpd := perm_dead_2s hm aq Yq (by omega) h2
            rw [KnightSettle.stable (by omega : 0 < 2 * 2^m) (Nat.le_add_right _ _) hpd.2] at hq_gen
            exact hpd.1 hq_gen
          rw [if_neg h2] at hst_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_ok
          exact ih hv_le aq Yq (Or.inr ⟨hst_ok.1, by omega⟩) hq_gen

private def checkLower2s_m4Aux (pw : List ℕ) : Bool :=
  (List.range 17).all fun u =>
    (List.range 34).all fun ia =>
      let a : ℤ := -1 + (ia : ℤ)
      (List.range 33).all fun b =>
        if 2 * u < b then
          !pwBit pw (32 + u) (64 + a) (32 - (b : ℤ))
        else true

private theorem checkLower2s_m4_ok : checkLower2s_m4Aux packedWin = true := by decide +kernel

private lemma extract_lower2s_m4 (pw : List ℕ) (hok : checkLower2s_m4Aux pw = true)
    (u : ℕ) (hu : u ≤ 16) (a b : ℤ) (ha1 : -1 ≤ a) (ha2 : a ≤ 32)
    (hb1 : 2 * (u : ℤ) < b) (hb2 : b ≤ 32) :
    pwBit pw (32 + u) (64 + a) (32 - b) = false := by
  let ia : ℕ := (a + 1).toNat
  let bn : ℕ := b.toNat
  have h0 := all_range_of (all_range_of (all_range_of hok (by omega : u < 17))
    (by dsimp only [ia]; omega : ia < 34)) (by dsimp only [bn]; omega : bn < 33)
  rw [if_pos (by dsimp only [bn]; omega : 2 * u < bn)] at h0
  have ha_eq : -1 + (ia : ℤ) = a := by dsimp only [ia]; omega
  have hb_eq : (bn : ℤ) = b := Int.toNat_of_nonneg (by omega)
  rw [ha_eq, hb_eq, Bool.not_eq_true'] at h0
  exact h0

theorem lower_2s_empty {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (hu : u ≤ 2^m) (a b : ℤ)
    (ha : -1 ≤ a) (hb1 : 2 * (u : ℤ) < b) (hb2 : b ≤ 2 * (2 : ℤ)^m) :
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (2 * 2^m + u) := by
  by_cases hm4 : m = 4
  · subst hm4
    norm_num at hu hb2 ⊢
    by_cases ha_hi : 32 < a
    · intro hmem
      have hext := (KnightBits.extent hmem).2.1
      omega
    · have h0 := extract_lower2s_m4 packedWin checkLower2s_m4_ok u hu a b ha (by omega) hb1 hb2
      rw [pwBit_packedWin (32 + u) (by omega) (64 + a) (32 - b) (by omega) (by omega)] at h0
      intro hmem
      rw [KnightPacked.alive, decide_eq_true hmem] at h0
      exact Bool.noConfusion h0
  · have hm5 : 5 ≤ m := by omega
    by_cases hb_top : b = 2 * (2 : ℤ)^m
    · rw [hb_top, sub_self]
      have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
      exact axis_y_dark _ _ (by omega)
    · set Y := 2 * (2 : ℤ)^m - b
      have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
      have h64N : 64 ≤ 2 * 2^m := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hm5; omega
      have hY_abs : |Y| < 2 * (2 : ℤ)^m - 2 * (u : ℤ) := by
        dsimp only [Y]; rw [abs_of_nonneg (by omega)]; omega
      by_cases ha1 : 1 ≤ a
      · exact lower_2s_inv_m5 hm5 u hu a Y (Or.inl ⟨ha1, hY_abs⟩)
      · rcases (by omega : a = -1 ∨ a = 0) with rfl | rfl
        · by_cases hYev : Y % 2 = 0
          · exact lower_2s_inv_m5 hm5 u hu (-1) Y (Or.inr ⟨isNeed_m1_even Y hYev, by
              unfold needOff; simp only [show (-3 : ℤ) ≤ -1 by decide, if_true, sub_zero]; exact hY_abs⟩)
          · have hp := perm_dead_2s hm5 (-1) Y (by omega) (isPermDead_m1_odd Y hYev)
            rw [KnightSettle.stable (by omega : 0 < 2 * 2^m) (Nat.le_add_right _ _) hp.2]
            exact hp.1
        · by_cases hYev : Y % 2 = 0
          · have hp := perm_dead_2s hm5 0 Y (by omega) (isPermDead_0_even Y hYev)
            rw [KnightSettle.stable (by omega : 0 < 2 * 2^m) (Nat.le_add_right _ _) hp.2]
            exact hp.1
          · exact lower_2s_inv_m5 hm5 u hu 0 Y (Or.inr ⟨isNeed_0_odd Y hYev, by
              unfold needOff; simp only [show (-3 : ℤ) ≤ 0 by decide, if_true, sub_zero]; exact hY_abs⟩)

theorem diamond_2s_empty {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (a Y : ℤ)
    (ha : -1 ≤ a) (hdiam : 2 * (2 : ℤ)^m + 3 * (u : ℤ) < 4 * (2 : ℤ)^m + a - |Y|) :
    (4 * (2 : ℤ)^m + a, Y) ∉ gen (2 * 2^m + u) := by
  have hs16 : (16 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; rfl
  induction u generalizing a Y with
  | zero =>
    rw [Nat.add_zero]
    wlog hY0 : 0 ≤ Y generalizing Y
    · rw [← gen_ny (2 * 2^m) (4 * (2 : ℤ)^m + a) Y]
      exact this (-Y) (by rwa [abs_neg]) (by omega)
    rw [abs_of_nonneg hY0] at hdiam
    by_cases ha1 : 1 ≤ a
    · intro hmem
      have hext := (KnightBits.extent hmem).2.1
      rw [hcast2] at hext; omega
    · have heqY : Y = 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - Y) := by ring
      rw [heqY]
      exact lower_2s_empty hm 0 (Nat.zero_le _) a (2 * (2 : ℤ)^m - Y) ha
        (by push_cast; omega) (by omega)
  | succ v ih =>
    wlog hY0 : 0 ≤ Y generalizing Y
    · rw [← gen_ny (2 * 2^m + (v + 1)) (4 * (2 : ℤ)^m + a) Y]
      exact this (-Y) (by rwa [abs_neg]) (by omega)
    have hold : (4 * (2 : ℤ)^m + a, Y) ∉ gen (2 * 2^m + v) :=
      ih a Y ha (by push_cast at hdiam ⊢; omega)
    by_cases ha1 : 1 ≤ a
    · rw [show 2 * 2^m + (v + 1) = (2 * 2^m + v) + 1 by omega, KnightBits.birth_iff]
      rintro (h1 | hcard)
      · exact hold h1
      · obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
        obtain ⟨hq_nbr, hq_gen⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (4 * (2 : ℤ)^m + a, Y)).mp hq_nbr
        dsimp only at hstep
        let aq := q.1 - 4 * (2 : ℤ)^m
        have hq_eq : (4 * (2 : ℤ)^m + aq, q.2) = q := Prod.ext (by dsimp only [aq]; ring) rfl
        rw [← hq_eq] at hq_gen
        have haq : -1 ≤ aq := by dsimp only [aq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega
        have hdiam_q : 2 * (2 : ℤ)^m + 3 * (v : ℤ) < 4 * (2 : ℤ)^m + aq - |q.2| := by
          dsimp only [aq]
          push_cast at hdiam
          rw [abs_eq_max_neg] at hdiam ⊢
          rcases hstep with h|h|h|h|h|h|h|h <;> omega
        exact ih aq q.2 haq hdiam_q hq_gen
    · rw [abs_of_nonneg hY0] at hdiam
      have hv1_le : v + 1 ≤ 2^m := by
        by_contra hgt
        have : (2 : ℤ)^m < ((v + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.lt_of_not_ge hgt
        omega
      have heqY : Y = 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - Y) := by ring
      rw [heqY]
      exact lower_2s_empty hm (v + 1) hv1_le a (2 * (2 : ℤ)^m - Y) ha
        (by push_cast at hdiam ⊢; omega) (by omega)

/-! ## Section 3: Self-Closing `Box4_m5` on `2*s + u` (`m ≥ 5`, `u ≤ 23`) -/

def Box4_m5 (u : ℕ) (a yo : ℤ) : Prop :=
  -128 + 5 * (u : ℤ) ≤ a + 2 * yo ∧
  -96 + 5 * (u : ℤ) ≤ 2 * a - yo ∧
  -63 + 2 * (u : ℤ) ≤ yo ∧
  (-31 + 2 * (u : ℤ) < a ∨ yo < 31 - 2 * (u : ℤ))

private lemma box4_m5_zero {m : ℕ} (hm : 5 ≤ m) (a yo : ℤ) (hbox : Box4_m5 0 a yo) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + yo) ∈ gen (2 * 2^m)) ↔
      ((128 + a, 64 + yo) ∈ gen 64) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = 5 + d := ⟨m - 5, by omega⟩
  clear hm
  induction d with
  | zero => norm_num
  | succ d ih =>
    set k := 5 + d
    have hk : 5 ≤ k := by omega
    have hsk : (32 : ℤ) ≤ (2 : ℤ)^k := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hk
    have hg : Gates (2^(k + 1)) := KnightGate.gates (by omega) KnightGate.sound
    have hpowN : 2 * 2^k = 2^(k + 1) := by rw [pow_succ]; ring
    have hpowZ : (2 : ℤ)^(k + 1) = 2 * (2 : ℤ)^k := by rw [pow_succ]; ring
    unfold Box4_m5 at hbox
    push_cast at hbox
    let p : Cell := (4 * (2 : ℤ)^k + a, 2 * (2 : ℤ)^k + yo)
    have hcopy := KnightUnguarded.copy_unguarded (n := k + 1) (by omega) hg (2^(k + 1)) le_rfl p
      (by dsimp only [p]; omega)
      (by dsimp only [p]; omega)
      (Or.inr ⟨fun he => by have := congrArg Prod.snd he; dsimp only [p] at this; rw [hpowZ] at this; omega,
               fun he => by
                 have h1 := congrArg Prod.fst he
                 have h2 := congrArg Prod.snd he
                 dsimp only [p] at h1 h2; rw [hpowZ] at h1 h2; omega⟩)
    unfold Agree at hcopy
    have htip_eq : p + tip (2^(k + 1)) = (4 * (2 : ℤ)^(5 + (d + 1)) + a, 2 * (2 : ℤ)^(5 + (d + 1)) + yo) := by
      unfold tip
      have hc : ((2^(k + 1) : ℕ) : ℤ) = 2 * (2 : ℤ)^k := by push_cast; exact hpowZ
      rw [hc, show 5 + (d + 1) = k + 1 by dsimp only [k]; omega, hpowZ]
      dsimp only [p]
      exact Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
    have htime_eq : 2^(k + 1) + 2^(k + 1) = 2 * 2^(5 + (d + 1)) := by
      rw [show 5 + (d + 1) = k + 1 by dsimp only [k]; omega]; ring
    rw [htip_eq, htime_eq, ← hpowN] at hcopy
    exact hcopy.symm.trans ih

theorem box4_m5_sound {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (a yo : ℤ) (hbox : Box4_m5 u a yo) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + yo) ∈ gen (2 * 2^m + u)) ↔
      ((128 + a, 64 + yo) ∈ gen (64 + u)) := by
  induction u generalizing a yo with
  | zero => exact box4_m5_zero hm a yo hbox
  | succ u ih =>
    have hold := ih a yo (by unfold Box4_m5 at hbox ⊢; push_cast at hbox ⊢; omega)
    rw [show 2 * 2^m + (u + 1) = (2 * 2^m + u) + 1 by omega,
        show 64 + (u + 1) = (64 + u) + 1 by omega,
        KnightBits.birth_iff, KnightBits.birth_iff, hold]
    apply or_congr_right
    have hbij : ((nbrs (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + yo)).filter (· ∈ gen (2 * 2^m + u))).card =
        ((nbrs (128 + a, 64 + yo)).filter (· ∈ gen (64 + u))).card := by
      let sh : Cell := (128 - 4 * (2 : ℤ)^m, 64 - 2 * (2 : ℤ)^m)
      apply Finset.card_bij' (fun q _ => q + sh) (fun q _ => q - sh)
      · intro q hq
        obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + yo)).mp hqn
        let aq := q.1 - 4 * (2 : ℤ)^m
        let yq := q.2 - 2 * (2 : ℤ)^m
        have hq1 : q = (4 * (2 : ℤ)^m + aq, 2 * (2 : ℤ)^m + yq) :=
          Prod.ext (by dsimp only [aq]; ring) (by dsimp only [yq]; ring)
        have hq2 : q + sh = (128 + aq, 64 + yq) :=
          Prod.ext (by dsimp only [aq, sh, Prod.fst_add]; ring) (by dsimp only [yq, sh, Prod.snd_add]; ring)
        have hbox_q : Box4_m5 u aq yq := by
          unfold Box4_m5 at hbox ⊢; dsimp only [aq, yq] at *; push_cast at hbox
          rcases hstep with h|h|h|h|h|h|h|h <;> omega
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · have := (KnightCopy.shift_nbr (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + yo) q sh).mpr hqn
          convert this using 2
          ext <;> dsimp only [sh, Prod.fst_add, Prod.snd_add] <;> ring
        · rw [hq2]; exact (ih aq yq hbox_q).mp (hq1 ▸ hqg)
      · intro q hq
        obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (128 + a, 64 + yo)).mp hqn
        let aq := q.1 - 128
        let yq := q.2 - 64
        have hq1 : q = (128 + aq, 64 + yq) :=
          Prod.ext (by dsimp only [aq]; ring) (by dsimp only [yq]; ring)
        have hq2 : q - sh = (4 * (2 : ℤ)^m + aq, 2 * (2 : ℤ)^m + yq) :=
          Prod.ext (by dsimp only [aq, sh]; change q.1 - (128 - 4 * (2 : ℤ)^m) = _; ring)
                   (by dsimp only [yq, sh]; change q.2 - (64 - 2 * (2 : ℤ)^m) = _; ring)
        have hbox_q : Box4_m5 u aq yq := by
          unfold Box4_m5 at hbox ⊢; dsimp only [aq, yq] at *; push_cast at hbox
          rcases hstep with h|h|h|h|h|h|h|h <;> omega
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [hq2, mem_nbrs']
          dsimp only [aq, yq]
          rcases hstep with h|h|h|h|h|h|h|h <;> omega
        · rw [hq2]; exact (ih aq yq hbox_q).mpr (hq1 ▸ hqg)
      · intros; simp
      · intros; simp
    rw [hbij]

/-! ## Section 4: `row_b2u_down2`, `wave_up2`, `wave_down2`, `tbl1_up2`, and `tbl1_down2` -/

lemma row_b2u_down2 {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu1 : 1 ≤ u) (hu2 : u ≤ 2^m)
    (a : ℤ) (ha0 : 0 ≤ a) (hapex : u = 2^m → a ≠ (2 : ℤ)^m) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * (u : ℤ)) ∈ gen (2 * 2^m + u)) ↔
      KnightPascal.Row u a := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h64N : 64 ≤ 2 * 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; rfl
  by_cases hutop : u = 2^m
  · subst hutop
    have hsub : 2 * (2 : ℤ)^m - 2 * ((2^m : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [hsub]
    refine iff_of_false (axis_y_dark _ _ (by omega)) ?_
    rw [KnightPascal.row_pow m]
    have hne := hapex rfl
    omega
  have hu_lt : u < 2^m := by omega
  obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
  clear hu1 hu2 hutop hapex
  induction k generalizing a with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, mul_one]
    by_cases ha_z : a = 0
    · subst ha_z
      refine iff_of_false ?_ (not_row_zero_of_pos (by decide))
      have hpd := perm_dead_2s hm 0 (2 * (2 : ℤ)^m - 2) (by rw [abs_of_nonneg (by omega)]; omega)
        (isPermDead_0_even _ (by omega))
      rw [KnightSettle.stable (by omega : 0 < 2 * 2^m) (Nat.le_add_right _ _) hpd.2]
      exact hpd.1
    · have ha1 : 1 ≤ a := by omega
      have hold : (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2) ∉ gen (2 * 2^m) := by
        intro hmem; have hext := (KnightBits.extent hmem).2.1
        rw [hcast2] at hext; omega
      rw [KnightBits.birth_iff, or_iff_right hold]
      by_cases ha_eq1 : a = 1
      · subst ha_eq1
        have hrow1 : KnightPascal.Row 1 1 := by
          rw [show (1 : ℕ) = 2^0 by decide, KnightPascal.row_pow 0]; norm_num
        refine iff_of_true ?_ hrow1
        rw [Finset.card_eq_one]
        refine ⟨(4 * (2 : ℤ)^m, 2 * (2 : ℤ)^m), ?_⟩
        ext q
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hqn, hqg⟩
          have hstep := (mem_nbrs' q (4 * (2 : ℤ)^m + 1, 2 * (2 : ℤ)^m - 2)).mp hqn
          dsimp only at hstep
          rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso; have := (KnightBits.extent hqg).2.1; rw [hcast2] at this; omega
          · exfalso; have := (KnightBits.extent hqg).2.1; rw [hcast2] at this; omega
          · exact Prod.ext (by omega) (by omega)
          · exfalso
            have hq_eq : q = (4 * (2 : ℤ)^m + (-1), 2 * (2 : ℤ)^m - 1) := Prod.ext (by omega) (by omega)
            rw [hq_eq] at hqg
            exact lower_2s_empty (m := m) (by omega) 0 (Nat.zero_le _) (-1) 1 (by decide) (by norm_num) (by omega) hqg
          · exfalso; have := (KnightBits.extent hqg).2.1; rw [hcast2] at this; omega
          · exfalso; have := (KnightBits.extent hqg).2.1; rw [hcast2] at this; omega
          · exfalso
            have hq_eq : q = (4 * (2 : ℤ)^m + 0, 2 * (2 : ℤ)^m - 4) := Prod.ext (by omega) (by omega)
            rw [hq_eq] at hqg
            exact lower_2s_empty (m := m) (by omega) 0 (Nat.zero_le _) 0 4 (by decide) (by norm_num) (by omega) hqg
          · exfalso
            have hq_eq : q = (4 * (2 : ℤ)^m + (-1), 2 * (2 : ℤ)^m - 3) := Prod.ext (by omega) (by omega)
            rw [hq_eq] at hqg
            exact lower_2s_empty (m := m) (by omega) 0 (Nat.zero_le _) (-1) 3 (by decide) (by norm_num) (by omega) hqg
        · rintro rfl
          refine ⟨by rw [mem_nbrs']; dsimp only; omega, ?_⟩
          have htip := KnightBits.tip_live (2 * 2^m)
          unfold KnightBits.tip at htip
          rw [hcast2] at htip
          have hpt_eq : (2 * (2 * (2 : ℤ)^m), 2 * (2 : ℤ)^m) = (4 * (2 : ℤ)^m, 2 * (2 : ℤ)^m) :=
            Prod.ext (by ring) rfl
          rwa [hpt_eq] at htip
      · have ha2 : 2 ≤ a := by omega
        have hnr : ¬ KnightPascal.Row 1 a := by
          rw [show (1 : ℕ) = 2^0 by decide, KnightPascal.row_pow 0]; norm_num; omega
        refine iff_of_false ?_ hnr
        intro hcard
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
        obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2)).mp hqn
        dsimp only at hstep
        by_cases hqx_gt : 4 * (2 : ℤ)^m < q.1
        · have := (KnightBits.extent hqg).2.1; rw [hcast2] at this; omega
        · have hqx_eq : q.1 = 4 * (2 : ℤ)^m ∧ (q.2 = 2 * (2 : ℤ)^m - 1 ∨ q.2 = 2 * (2 : ℤ)^m - 3) := by
            rcases hstep with h|h|h|h|h|h|h|h <;> omega
          have hq_eq : q = (4 * (2 : ℤ)^m + 0, 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - q.2)) :=
            Prod.ext (by omega) (by ring)
          rw [hq_eq] at hqg
          exact lower_2s_empty (m := m) (by omega) 0 (Nat.zero_le _) 0 (2 * (2 : ℤ)^m - q.2) (by decide)
            (by push_cast; omega) (by omega) hqg
  | succ k ih =>
    have hv_lt_Z : (((k + 1) + 1 : ℕ) : ℤ) < (2 : ℤ)^m := by exact_mod_cast hu_lt
    by_cases ha_z : a = 0
    · subst ha_z
      refine iff_of_false ?_ (not_row_zero_of_pos (by omega))
      have hpd := perm_dead_2s hm 0 (2 * (2 : ℤ)^m - 2 * (((k + 1) + 1 : ℕ) : ℤ))
        (by rw [abs_of_nonneg (by omega)]; omega)
        (isPermDead_0_even _ (by omega))
      rw [KnightSettle.stable (by omega : 0 < 2 * 2^m) (Nat.le_add_right _ _) hpd.2]
      exact hpd.1
    · have ha1 : 1 ≤ a := by omega
      have hold : (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * (((k + 1) + 1 : ℕ) : ℤ)) ∉ gen (2 * 2^m + (k + 1)) :=
        lower_2s_empty (m := m) (by omega) (k + 1) (by omega) a (2 * (((k + 1) + 1 : ℕ) : ℤ)) (by omega)
          (by push_cast; omega) (by omega)
      let q1 : Cell := (4 * (2 : ℤ)^m + (a - 1), 2 * (2 : ℤ)^m - 2 * ((k + 1 : ℕ) : ℤ))
      let q2 : Cell := (4 * (2 : ℤ)^m + (a + 1), 2 * (2 : ℤ)^m - 2 * ((k + 1 : ℕ) : ℤ))
      have hq1_n : q1 ∈ nbrs (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * (((k + 1) + 1 : ℕ) : ℤ)) := by
        rw [mem_nbrs']; dsimp only [q1]; push_cast; omega
      have hq2_n : q2 ∈ nbrs (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * (((k + 1) + 1 : ℕ) : ℤ)) := by
        rw [mem_nbrs']; dsimp only [q2]; push_cast; omega
      have hne : q1 ≠ q2 := by
        intro he; have := congrArg Prod.fst he; dsimp only [q1, q2] at this; omega
      have honly : ∀ q ∈ nbrs (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * (((k + 1) + 1 : ℕ) : ℤ)),
          q ∈ gen (2 * 2^m + (k + 1)) → q = q1 ∨ q = q2 := by
        rintro ⟨qx, qy⟩ hqn hqg
        have hstep := (mem_nbrs' (qx, qy) (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * (((k + 1) + 1 : ℕ) : ℤ))).mp hqn
        dsimp only at hstep
        push_cast at hstep hv_lt_Z
        have hkill : 2 * ((k + 1 : ℕ) : ℤ) < 2 * (2 : ℤ)^m - qy → False := by
          intro hby
          have heq : (4 * (2 : ℤ)^m + (qx - 4 * (2 : ℤ)^m), 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - qy)) = (qx, qy) :=
            Prod.ext (by ring) (by ring)
          exact lower_2s_empty (m := m) (by omega) (k + 1) (by omega) (qx - 4 * (2 : ℤ)^m) (2 * (2 : ℤ)^m - qy)
            (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
            hby
            (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
            (by rwa [heq])
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact Prod.ext (by dsimp only [q2]; omega) (by dsimp only [q2]; push_cast; omega)
        · exact (hkill (by push_cast; omega)).elim
        · left; exact Prod.ext (by dsimp only [q1]; omega) (by dsimp only [q1]; push_cast; omega)
        · exact (hkill (by push_cast; omega)).elim
        · exact (hkill (by push_cast; omega)).elim
        · exact (hkill (by push_cast; omega)).elim
        · exact (hkill (by push_cast; omega)).elim
        · exact (hkill (by push_cast; omega)).elim
      rw [show 2 * 2^m + ((k + 1) + 1) = (2 * 2^m + (k + 1)) + 1 by omega,
          KnightSectorAnalytic.two_slots hold hq1_n hq2_n hne honly,
          KnightPascal.row_step]
      have h1_iff : q1 ∈ gen (2 * 2^m + (k + 1)) ↔ KnightPascal.Row (k + 1) (a - 1) :=
        ih (a - 1) (by omega) (by omega)
      have h2_iff : q2 ∈ gen (2 * 2^m + (k + 1)) ↔ KnightPascal.Row (k + 1) (a + 1) :=
        ih (a + 1) (by omega) (by omega)
      rw [h1_iff, h2_iff]

private def checkWaveBase25_26Aux (pw : List ℕ) : Bool :=
  ([25, 26] : List ℕ).all fun b =>
    (List.range 9).all fun mv =>
      if (b + mv) % 2 != 0 then true
      else
        let u := (b + mv) / 2
        let dLoC : ℤ := -24 + 3 * (mv : ℤ)
        let len := (3 * (mv : ℤ) + 1 - dLoC).toNat
        (List.range len).all fun off =>
          let d := dLoC + (off : ℤ)
          if ((b : ℤ) + d) % 2 != 0 then true
          else
            let a := ((b : ℤ) + d) / 2
            let g0 := pwBit pw u a (b : ℤ)
            let gUp := pwBit pw (64 + u) (128 + a) (64 + (b : ℤ))
            let gDn := pwBit pw (64 + u) (128 + a) (64 - (b : ℤ))
            (gUp == g0) && (gDn == g0)

private theorem checkWaveBase25_26_ok : checkWaveBase25_26Aux packedWin = true := by decide +kernel

private lemma extract_wave_base25_26 (pw : List ℕ) (hok : checkWaveBase25_26Aux pw = true)
    {u : ℕ} {a b : ℤ}
    (hb : b = 25 ∨ b = 26) (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : -24 + 3 * (2 * (u : ℤ) - b) ≤ 2 * a - b) (hdhi : 2 * a - b ≤ 3 * (2 * (u : ℤ) - b)) :
    pwBit pw (64 + u) (128 + a) (64 + b) = pwBit pw u a b ∧
    pwBit pw (64 + u) (128 + a) (64 - b) = pwBit pw u a b := by
  let bn : ℕ := b.toNat
  have hbnZ : (bn : ℤ) = b := Int.toNat_of_nonneg (by omega)
  let mv : ℕ := (2 * (u : ℤ) - b).toNat
  have hmvZ : (mv : ℤ) = 2 * (u : ℤ) - b := Int.toNat_of_nonneg (by omega)
  have hbn_mem : bn ∈ ([25, 26] : List ℕ) := by rcases hb with rfl | rfl <;> decide
  have h1 := List.all_eq_true.mp hok bn hbn_mem
  have h2 := all_range_of h1 (by omega : mv < 9)
  have hpar1 : ((bn + mv) % 2 != 0) = false := by
    have : (bn + mv) % 2 = 0 := by omega
    rw [this]; decide
  rw [if_neg (by rw [hpar1]; decide)] at h2
  have hu_eq : (bn + mv) / 2 = u := by omega
  set d := 2 * a - b
  let off : ℕ := (d - (-24 + 3 * (mv : ℤ))).toNat
  have h3 := all_range_of h2 (by dsimp only [off]; omega : off < (3 * (mv : ℤ) + 1 - (-24 + 3 * (mv : ℤ))).toNat)
  have hd_eq : -24 + 3 * (mv : ℤ) + (off : ℤ) = d := by dsimp only [off]; omega
  rw [hu_eq, hd_eq, hbnZ] at h3
  have hpar2 : ((b + d) % 2 != 0) = false := by
    have : (b + d) % 2 = 0 := by dsimp only [d]; omega
    rw [this]; decide
  rw [if_neg (by rw [hpar2]; decide)] at h3
  have ha_eq : (b + d) / 2 = a := by dsimp only [d]; omega
  rw [ha_eq] at h3
  simpa only [Bool.and_eq_true, beq_iff_eq] using h3

private lemma wave_base25_26_sound {u : ℕ} {a b : ℤ}
    (hb : b = 25 ∨ b = 26) (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : -24 + 3 * (2 * (u : ℤ) - b) ≤ 2 * a - b) (hdhi : 2 * a - b ≤ 3 * (2 * (u : ℤ) - b)) :
    (((128 + a, 64 + b) ∈ gen (64 + u)) ↔ ((a, b) ∈ gen u)) ∧
    (((128 + a, 64 - b) ∈ gen (64 + u)) ↔ ((a, b) ∈ gen u)) := by
  have h3 := extract_wave_base25_26 packedWin checkWaveBase25_26_ok hb hmv0 hmv8 hdlo hdhi
  have hu17 : u ≤ 17 := by omega
  have ha_bounds : 0 ≤ a ∧ a ≤ 26 := by omega
  rw [pwBit_packedWin (64 + u) (by omega) (128 + a) (64 + b) (by omega) (by omega),
      pwBit_packedWin (64 + u) (by omega) (128 + a) (64 - b) (by omega) (by omega),
      pwBit_packedWin u (by omega) a b (by omega) (by omega)] at h3
  exact ⟨by simpa [KnightPacked.alive] using Bool.eq_iff_iff.mp h3.1,
         by simpa [KnightPacked.alive] using Bool.eq_iff_iff.mp h3.2⟩

theorem wave_up2 {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 2^m) (a b : ℤ)
    (hb25 : 25 ≤ b) (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : -24 + 3 * (2 * (u : ℤ) - b) ≤ 2 * a - b) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m + u)) ↔
      ((a, b) ∈ gen u) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; rfl
  induction u generalizing a b with
  | zero => omega
  | succ v ih =>
    have hv1Z : ((v + 1 : ℕ) : ℤ) = (v : ℤ) + 1 := by push_cast; ring
    have hu_Z_le : ((v + 1 : ℕ) : ℤ) ≤ (2 : ℤ)^m := by exact_mod_cast hu
    by_cases hdhi : 3 * (2 * ((v + 1 : ℕ) : ℤ) - b) < 2 * a - b
    · refine iff_of_false ?_ ?_
      · intro hmem; have hsb := KnightBits.sum_bound hmem
        push_cast [hcast2] at hsb; omega
      · intro hmem; have hsb := KnightBits.sum_bound hmem; omega
    by_cases hbase : b ≤ 26
    · have hbox : Box4_m5 (v + 1) a b := by unfold Box4_m5; omega
      exact (box4_m5_sound hm (v + 1) a b hbox).trans
        (wave_base25_26_sound (by omega) hmv0 hmv8 hdlo (by omega)).1
    have hb27 : 27 ≤ b := by omega
    have ha2 : 2 ≤ a := by omega
    by_cases hb2u : b = 2 * ((v + 1 : ℕ) : ℤ)
    · rw [hb2u, row_b2u_2s (by omega : 4 ≤ m) (v + 1) a (by omega) (by omega),
          ← gen_sw (v + 1) a (2 * ((v + 1 : ℕ) : ℤ)),
          KnightPascal.vertical (t := v + 1) (p := (2 * ((v + 1 : ℕ) : ℤ), a)) rfl]
    have hbv : b ≤ 2 * (v : ℤ) + 1 := by omega
    have hold : ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m + v)) ↔ ((a, b) ∈ gen v) := by
      by_cases hle : b ≤ 2 * (v : ℤ)
      · exact ih (by omega) a b hb25 hle (by omega) (by omega)
      · refine iff_of_false (upper_2s (by omega) v a b (by omega) (by omega) (by omega)) ?_
        intro hmem; have := (KnightBits.extent hmem).2.2.2; omega
    rw [show 2 * 2^m + (v + 1) = (2 * 2^m + v) + 1 by omega,
        KnightBits.birth_iff, KnightBits.birth_iff, hold]
    apply or_congr_right
    have hbij : ((nbrs (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b)).filter (· ∈ gen (2 * 2^m + v))).card =
        ((nbrs (a, b)).filter (· ∈ gen v)).card := by
      let sh : Cell := (4 * (2 : ℤ)^m, 2 * (2 : ℤ)^m)
      apply Finset.card_bij' (fun q _ => q - sh) (fun q _ => q + sh)
      · intro q hq
        obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b)).mp hqn
        let aq := q.1 - 4 * (2 : ℤ)^m
        let bq := q.2 - 2 * (2 : ℤ)^m
        have hq1 : q = (4 * (2 : ℤ)^m + aq, 2 * (2 : ℤ)^m + bq) :=
          Prod.ext (by dsimp only [aq]; ring) (by dsimp only [bq]; ring)
        have hq2 : q - sh = (aq, bq) :=
          Prod.ext (by dsimp only [aq, sh]; change q.1 - 4 * (2 : ℤ)^m = _; rfl)
                   (by dsimp only [bq, sh]; change q.2 - 2 * (2 : ℤ)^m = _; rfl)
        have hnb_eq : ((4 * (2 : ℤ)^m + aq, 2 * (2 : ℤ)^m + bq) ∈ gen (2 * 2^m + v)) ↔ ((aq, bq) ∈ gen v) := by
          by_cases hle : bq ≤ 2 * (v : ℤ)
          · exact ih (by omega) aq bq
              (by dsimp only [bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega) hle
              (by dsimp only [bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (by dsimp only [aq, bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
          · refine iff_of_false (upper_2s (by omega) v aq bq
              (by dsimp only [aq, bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (by omega)
              (by dsimp only [aq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)) ?_
            intro hmem; have := (KnightBits.extent hmem).2.2.2; omega
        refine Finset.mem_filter.mpr ⟨?_, by rw [hq2]; exact hnb_eq.mp (hq1 ▸ hqg)⟩
        rw [hq2, mem_nbrs']; dsimp only [aq, bq]
        rcases hstep with h|h|h|h|h|h|h|h <;> omega
      · intro q hq
        obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (a, b)).mp hqn
        have hq2 : q + sh = (4 * (2 : ℤ)^m + q.1, 2 * (2 : ℤ)^m + q.2) :=
          Prod.ext (by dsimp only [sh, Prod.fst_add]; ring) (by dsimp only [sh, Prod.snd_add]; ring)
        have hnb_eq : ((4 * (2 : ℤ)^m + q.1, 2 * (2 : ℤ)^m + q.2) ∈ gen (2 * 2^m + v)) ↔ (q ∈ gen v) := by
          by_cases hle : q.2 ≤ 2 * (v : ℤ)
          · exact ih (by omega) q.1 q.2
              (by rcases hstep with h|h|h|h|h|h|h|h <;> omega) hle
              (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
          · refine iff_of_false (upper_2s (by omega) v q.1 q.2
              (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (by omega)
              (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)) ?_
            intro hmem; have := (KnightBits.extent hmem).2.2.2; omega
        refine Finset.mem_filter.mpr ⟨?_, by rw [hq2]; exact hnb_eq.mpr hqg⟩
        rw [hq2, mem_nbrs']
        rcases hstep with h|h|h|h|h|h|h|h <;> omega
      · intros; simp
      · intros; simp
    rw [hbij]

theorem wave_down2 {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 2^m) (a b : ℤ)
    (hb25 : 25 ≤ b) (hb2s : b ≤ 2 * (2 : ℤ)^m)
    (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : -24 + 3 * (2 * (u : ℤ) - b) ≤ 2 * a - b)
    (hapex : u = 2^m → b = 2 * (2 : ℤ)^m → a ≠ (2 : ℤ)^m) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (2 * 2^m + u)) ↔
      ((a, b) ∈ gen u) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  induction u generalizing a b with
  | zero => omega
  | succ v ih =>
    have hv1Z : ((v + 1 : ℕ) : ℤ) = (v : ℤ) + 1 := by push_cast; ring
    have hu_Z_le : ((v + 1 : ℕ) : ℤ) ≤ (2 : ℤ)^m := by exact_mod_cast hu
    have hv_Z_lt : (v : ℤ) < (2 : ℤ)^m := by omega
    have ha1 : 1 ≤ a := by omega
    by_cases hb_top : b = 2 * (2 : ℤ)^m
    · have hu_topZ : ((v + 1 : ℕ) : ℤ) = (2 : ℤ)^m := by omega
      have hu_top : v + 1 = 2^m := by exact_mod_cast hu_topZ
      have hne := hapex hu_top hb_top
      rw [hb_top, sub_self]
      refine iff_of_false (axis_y_dark _ _ (by omega)) ?_
      rw [← gen_sw (v + 1) a (2 * (2 : ℤ)^m), hu_top]
      have hvert : (2 * (2 : ℤ)^m, a) ∈ gen (2^m) ↔ KnightPascal.Row (2^m) a :=
        KnightPascal.vertical (t := 2^m) (p := (2 * (2 : ℤ)^m, a)) (by push_cast; rfl)
      rw [hvert, KnightPascal.row_pow m]
      omega
    by_cases hdhi : 3 * (2 * ((v + 1 : ℕ) : ℤ) - b) < 2 * a - b
    · refine iff_of_false ?_ ?_
      · exact diamond_2s_empty (m := m) (by omega) (v + 1) a (2 * (2 : ℤ)^m - b) (by omega)
          (by rw [abs_of_nonneg (by omega)]; omega)
      · intro hmem; have hsb := KnightBits.sum_bound hmem; omega
    by_cases hbase : b ≤ 26
    · have hbox : Box4_m5 (v + 1) a (-b) := by unfold Box4_m5; omega
      have h1 := box4_m5_sound hm (v + 1) a (-b) hbox
      rw [show 2 * (2 : ℤ)^m + -b = 2 * (2 : ℤ)^m - b by ring,
          show 64 + -b = 64 - b by ring] at h1
      exact h1.trans (wave_base25_26_sound (by omega) hmv0 hmv8 hdlo (by omega)).2
    have hb27 : 27 ≤ b := by omega
    have ha2 : 2 ≤ a := by omega
    by_cases hb2u : b = 2 * ((v + 1 : ℕ) : ℤ)
    · rw [hb2u, row_b2u_down2 hm (v + 1) (by omega) hu a (by omega)
        (fun hut => by exfalso; apply hb_top; rw [hb2u, hut]; push_cast; rfl),
        ← gen_sw (v + 1) a (2 * ((v + 1 : ℕ) : ℤ)),
        KnightPascal.vertical (t := v + 1) (p := (2 * ((v + 1 : ℕ) : ℤ), a)) rfl]
    have hbv : b ≤ 2 * (v : ℤ) + 1 := by omega
    have hold : ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (2 * 2^m + v)) ↔ ((a, b) ∈ gen v) := by
      by_cases hle : b ≤ 2 * (v : ℤ)
      · exact ih (by omega) a b hb25 hb2s hle (by omega) (by omega)
          (fun hvt _ => by omega)
      · refine iff_of_false (lower_2s_empty (m := m) (by omega) v (by omega) a b (by omega) (by omega) hb2s) ?_
        intro hmem; have := (KnightBits.extent hmem).2.2.2; omega
    rw [show 2 * 2^m + (v + 1) = (2 * 2^m + v) + 1 by omega,
        KnightBits.birth_iff, KnightBits.birth_iff, hold]
    apply or_congr_right
    have hbij : ((nbrs (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)).filter (· ∈ gen (2 * 2^m + v))).card =
        ((nbrs (a, b)).filter (· ∈ gen v)).card := by
      apply Finset.card_bij'
        (fun q _ => (q.1 - 4 * (2 : ℤ)^m, 2 * (2 : ℤ)^m - q.2))
        (fun q _ => (4 * (2 : ℤ)^m + q.1, 2 * (2 : ℤ)^m - q.2))
      · intro q hq
        obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)).mp hqn
        let aq := q.1 - 4 * (2 : ℤ)^m
        let bq := 2 * (2 : ℤ)^m - q.2
        have hq1 : q = (4 * (2 : ℤ)^m + aq, 2 * (2 : ℤ)^m - bq) :=
          Prod.ext (by dsimp only [aq]; ring) (by dsimp only [bq]; ring)
        have hnb_eq : ((4 * (2 : ℤ)^m + aq, 2 * (2 : ℤ)^m - bq) ∈ gen (2 * 2^m + v)) ↔ ((aq, bq) ∈ gen v) := by
          by_cases hle : bq ≤ 2 * (v : ℤ)
          · exact ih (by omega) aq bq
              (by dsimp only [bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (by omega) hle
              (by dsimp only [bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (by dsimp only [aq, bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (fun hvt _ => by omega)
          · refine iff_of_false ?_ (fun hmem => by
              have := (KnightBits.extent hmem).2.2.2; omega)
            by_cases hbq_le : bq ≤ 2 * (2 : ℤ)^m
            · exact lower_2s_empty (m := m) (by omega) v (by omega) aq bq
                (by dsimp only [aq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
                (by omega) hbq_le
            · have hbq_top1 : bq = 2 * (2 : ℤ)^m + 1 := by
                dsimp only [bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega
              rw [hbq_top1, show 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m + 1) = -1 by ring, gen_ny,
                  show (1 : ℤ) = 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - 1) by ring]
              exact lower_2s_empty (m := m) (by omega) v (by omega) aq (2 * (2 : ℤ)^m - 1)
                (by dsimp only [aq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
                (by omega) (by omega)
        refine Finset.mem_filter.mpr ⟨?_, hnb_eq.mp (hq1 ▸ hqg)⟩
        rw [mem_nbrs']; dsimp only [aq, bq]
        rcases hstep with h|h|h|h|h|h|h|h <;> omega
      · intro q hq
        obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (a, b)).mp hqn
        have hnb_eq : ((4 * (2 : ℤ)^m + q.1, 2 * (2 : ℤ)^m - q.2) ∈ gen (2 * 2^m + v)) ↔ (q ∈ gen v) := by
          by_cases hle : q.2 ≤ 2 * (v : ℤ)
          · exact ih (by omega) q.1 q.2
              (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (by omega) hle
              (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (fun hvt _ => by omega)
          · have := (KnightBits.extent hqg).2.2.2; omega
        refine Finset.mem_filter.mpr ⟨?_, hnb_eq.mpr hqg⟩
        rw [mem_nbrs']
        rcases hstep with h|h|h|h|h|h|h|h <;> omega
      · intro q _; ext <;> dsimp only <;> ring
      · intro q _; ext <;> dsimp only <;> ring
    rw [hbij]

theorem tbl1_up2 {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 2^m) (a b : ℤ)
    (hb25 : 25 ≤ b) (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : -24 + 3 * (2 * (u : ℤ) - b) ≤ 2 * a - b) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m + u)) ↔
      tbl1Bit 11 (u % 16) (2 * a - b) (2 * (u : ℤ) - b).toNat = true := by
  rw [wave_up2 hm u hu a b hb25 hmv0 hmv8 hdlo, ← gen_nx u a b]
  have hdlo' : dLo (2 * (u : ℤ) - b).toNat ≤ -2 * (-a) - b := by
    unfold dLo; omega
  simpa [show -2 * (-a) - b = 2 * a - b by ring] using
    tbl1_sound_gen u (-a) b (by omega) hmv0 hmv8 hdlo'

theorem tbl1_down2 {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 2^m) (a b : ℤ)
    (hb25 : 25 ≤ b) (hb2s : b ≤ 2 * (2 : ℤ)^m)
    (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : -24 + 3 * (2 * (u : ℤ) - b) ≤ 2 * a - b)
    (hapex : u = 2^m → b = 2 * (2 : ℤ)^m → a ≠ (2 : ℤ)^m) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (2 * 2^m + u)) ↔
      tbl1Bit 11 (u % 16) (2 * a - b) (2 * (u : ℤ) - b).toNat = true := by
  rw [wave_down2 hm u hu a b hb25 hb2s hmv0 hmv8 hdlo hapex, ← gen_nx u a b]
  have hdlo' : dLo (2 * (u : ℤ) - b).toNat ≤ -2 * (-a) - b := by
    unfold dLo; omega
  simpa [show -2 * (-a) - b = 2 * a - b by ring] using
    tbl1_sound_gen u (-a) b (by omega) hmv0 hmv8 hdlo'


/-! ## Section 5: Proofs of Leaf 2 (`czm_horiz_h2_h2_r1.H1`), Leaf 3 (`czm_horiz_h2_h2_r1.H2`), and `horiz_3s_occ` -/

def Leaf2Prop : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s : ℤ := 2^m
    let D := fun p : ℤ × ℤ => 2*(p.1-4*s) - |p.2-2*s|
    let V := fun p : ℤ × ℤ => 0 < p.2 ∧ p.2 < 4*s ∧ 1 ≤ D p ∧ D p ≤ 2
    let R := fun p : ℤ × ℤ => (p.1-4*s-D p-1)%4
    let B := fun p : ℤ × ℤ => if R p = 2 then 3*s else
      2*s+(p.1-4*s)+1-D p+(if R p = 3 ∧ D p = 2 then 2 else 0)
    ∀ p, V p → ∀ q ∈ nbrs p, q ∈ gen (B p-1).toNat → V q

def Leaf3Prop : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s : ℤ := 2^m
    let D := fun p : ℤ × ℤ => 2*(p.1-4*s) - |p.2-2*s|
    let V := fun p : ℤ × ℤ => 0 < p.2 ∧ p.2 < 4*s ∧ 1 ≤ D p ∧ D p ≤ 2
    let R := fun p : ℤ × ℤ => (p.1-4*s-D p-1)%4
    let B := fun p : ℤ × ℤ => if R p = 2 then 3*s else
      2*s+(p.1-4*s)+1-D p+(if R p = 3 ∧ D p = 2 then 2 else 0)
    ∀ p, V p → R p ≠ 2 →
      let ext := fun q => q ∈ nbrs p ∧ q ∈ gen (B p).toNat ∧ ¬ V q
      ∃ q, ext q ∧ (R p = 0 → ∀ z, ext z → z = q) ∧
        (R p = 3 ∧ D p = 1 → ∃ z, ext z ∧ z ≠ q)

def stripOccProp (m : ℕ) (a b : ℤ) : Prop :=
  a + b ≤ 3 * (2 : ℤ)^m ∧
  (2*a - b = 0 ∨
   (2*a - b = 1 ∧ a % 4 = 2) ∨
   (2*a - b = 2 ∧ a % 4 = 3) ∨
   (2*a - b = 3 ∧ a % 2 = 0) ∨
   (2*a - b = 4 ∧ a % 2 = 1 ∧ a ≤ (2 : ℤ)^m) ∨
   (2*a - b = 5 ∧ a % 2 = 0) ∨
   (2*a - b = 6 ∧ (a % 4 = 0 ∨ a % 4 = 1 ∨ a % 8 = 7)))

def checkStepWitnesses (R D : ℤ) (f : Cell → Bool) : Bool :=
  steps.any fun st1 =>
    f st1 &&
    (if R == 0 then steps.all (fun st2 => (!f st2) || (st2 == st1)) else true) &&
    (if (R == 3) && (D == 1) then steps.any (fun st2 => f st2 && (st2 != st1)) else true)

private lemma leaf3_of_step_fn {p : Cell} {t : ℕ} {V : Cell → Prop} {R D : ℤ}
    {f : Cell → Bool}
    (hf : ∀ st ∈ steps, (f st = true ↔ (p + st ∈ gen t ∧ ¬ V (p + st))))
    (hok : checkStepWitnesses R D f = true) :
    let ext := fun q => q ∈ nbrs p ∧ q ∈ gen t ∧ ¬ V q
    ∃ q, ext q ∧ (R = 0 → ∀ z, ext z → z = q) ∧
      (R = 3 ∧ D = 1 → ∃ z, ext z ∧ z ≠ q) := by
  intro ext
  unfold checkStepWitnesses at hok
  obtain ⟨st1, hst1_mem, h1⟩ := List.any_eq_true.mp hok
  obtain ⟨h1a, hR3⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hf1, hR0⟩ := Bool.and_eq_true_iff.mp h1a
  have hst1_nbr : p + st1 ∈ nbrs p := by
    rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]
    exact ⟨st1, hst1_mem, rfl⟩
  have hext1 : ext (p + st1) := ⟨hst1_nbr, ((hf st1 hst1_mem).mp hf1).1, ((hf st1 hst1_mem).mp hf1).2⟩
  refine ⟨p + st1, hext1, ?_, ?_⟩
  · intro hr0 z ⟨hzn, hzg, hzv⟩
    rw [if_pos (beq_iff_eq.mpr hr0)] at hR0
    rw [← KnightBits.adj, List.mem_toFinset, List.mem_map] at hzn
    obtain ⟨st2, hst2_mem, rfl⟩ := hzn
    have hf2 : f st2 = true := (hf st2 hst2_mem).mpr ⟨hzg, hzv⟩
    have hall2 := List.all_eq_true.mp hR0 st2 hst2_mem
    rw [hf2, Bool.not_true, Bool.false_or, beq_iff_eq] at hall2
    rw [hall2]
  · rintro ⟨hr3, hd1⟩
    have hcond31 : ((R == 3) && (D == 1)) = true := by
      rw [beq_iff_eq.mpr hr3, beq_iff_eq.mpr hd1]; rfl
    rw [if_pos hcond31] at hR3
    obtain ⟨st2, hst2_mem, h2⟩ := List.any_eq_true.mp hR3
    obtain ⟨hf2, hne2⟩ := Bool.and_eq_true_iff.mp h2
    have hst2_nbr : p + st2 ∈ nbrs p := by
      rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]
      exact ⟨st2, hst2_mem, rfl⟩
    refine ⟨p + st2, ⟨hst2_nbr, ((hf st2 hst2_mem).mp hf2).1, ((hf st2 hst2_mem).mp hf2).2⟩, ?_⟩
    intro heq
    have hst_eq : st2 = st1 := add_left_cancel heq
    rw [hst_eq, bne_self_eq_false] at hne2
    exact Bool.noConfusion hne2

/-! ### `m = 4` (`s = 16`) Packed Kernel Checks via `pwBit` -/

private def vBool4 (p : Cell) : Bool :=
  let d := 2 * (p.1 - 64) - |p.2 - 32|
  decide (0 < p.2 ∧ p.2 < 64 ∧ 1 ≤ d ∧ d ≤ 2)

private def checkL2L3_m4Aux (pw : List ℕ) : Bool :=
  (List.range 63).all fun iy =>
    let py : ℤ := 1 + (iy : ℤ)
    (List.range 16).all fun ix =>
      let px : ℤ := 65 + (ix : ℤ)
      let p : Cell := (px, py)
      if !vBool4 p then true
      else
        let d := 2 * (px - 64) - |py - 32|
        let r := (px - 64 - d - 1) % 4
        let bTime : ℤ := if r = 2 then 48 else 32 + (px - 64) + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
        let tPrev := (bTime - 1).toNat
        let okL2 := steps.all fun st =>
          let q := p + st
          (!pwBit pw tPrev q.1 q.2) || vBool4 q
        let okL3 :=
          if r == 2 then true
          else
            let tCur := bTime.toNat
            checkStepWitnesses r d fun st =>
              let q := p + st
              (!vBool4 q) && pwBit pw tCur q.1 q.2
        okL2 && okL3

private theorem checkL2L3_m4_ok : checkL2L3_m4Aux packedWin = true := by decide +kernel

private lemma extract_L2L3_m4 (pw : List ℕ) (hok : checkL2L3_m4Aux pw = true)
    (p : Cell) (hpy : 1 ≤ p.2 ∧ p.2 ≤ 63) (hpx : 65 ≤ p.1 ∧ p.1 ≤ 80)
    (hv : vBool4 p = true) :
    let d := 2 * (p.1 - 64) - |p.2 - 32|
    let r := (p.1 - 64 - d - 1) % 4
    let bTime : ℤ := if r = 2 then 48 else 32 + (p.1 - 64) + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
    (∀ st ∈ steps, (!pwBit pw (bTime - 1).toNat (p + st).1 (p + st).2 || vBool4 (p + st)) = true) ∧
    (r ≠ 2 → checkStepWitnesses r d (fun st => (!vBool4 (p + st)) && pwBit pw bTime.toNat (p + st).1 (p + st).2) = true) := by
  let iy : ℕ := (p.2 - 1).toNat
  let ix : ℕ := (p.1 - 65).toNat
  have hpx_eq : 65 + (ix : ℤ) = p.1 := by dsimp only [ix]; omega
  have hpy_eq : 1 + (iy : ℤ) = p.2 := by dsimp only [iy]; omega
  have hrow := all_range_of (all_range_of hok (by dsimp only [iy]; omega : iy < 63))
    (by dsimp only [ix]; omega : ix < 16)
  dsimp only at hrow
  rw [hpx_eq, hpy_eq, Prod.mk.eta, hv, Bool.not_true, if_neg (by decide)] at hrow
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hrow
  refine ⟨fun st hst => List.all_eq_true.mp h1 st hst, fun hne => ?_⟩
  rwa [if_neg (by rw [beq_iff_eq]; exact hne)] at h2

private def occBoolMod (s a b : ℤ) : Bool :=
  let d := 2 * a - b
  decide (a + b ≤ 3 * s ∧
    (d = 0 ∨
     (d = 1 ∧ a % 4 = 2) ∨
     (d = 2 ∧ a % 4 = 3) ∨
     (d = 3 ∧ a % 2 = 0) ∨
     (d = 4 ∧ a % 2 = 1 ∧ a ≤ s) ∨
     (d = 5 ∧ a % 2 = 0) ∨
     (d = 6 ∧ (a % 4 = 0 ∨ a % 4 = 1 ∨ a % 8 = 7))))

private def checkHoriz3s_m4Aux (pw : List ℕ) : Bool :=
  (List.range 31).all fun ib =>
    let b : ℤ := 1 + (ib : ℤ)
    (List.range 7).all fun id =>
      let d : ℤ := (id : ℤ)
      if (b + d) % 2 != 0 then true
      else
        let a := (b + d) / 2
        let exp := occBoolMod 16 a b
        let gUp := pwBit pw 48 (64 + a) (32 + b)
        let gDn := pwBit pw 48 (64 + a) (32 - b)
        (gUp == exp) && (gDn == exp)

private theorem checkHoriz3s_m4_ok : checkHoriz3s_m4Aux packedWin = true := by decide +kernel

private lemma extract_horiz3s_m4 (pw : List ℕ) (hok : checkHoriz3s_m4Aux pw = true)
    (a b : ℤ) (hb0 : 0 < b) (hb32 : b < 32) (hw0 : 0 ≤ 2 * a - b) (hw6 : 2 * a - b ≤ 6) :
    pwBit pw 48 (64 + a) (32 - b) = occBoolMod 16 a b := by
  let ib : ℕ := (b - 1).toNat
  let id : ℕ := (2 * a - b).toNat
  have hrow := all_range_of (all_range_of hok (by dsimp only [ib]; omega : ib < 31))
    (by dsimp only [id]; omega : id < 7)
  dsimp only at hrow
  have hb_eq : 1 + (ib : ℤ) = b := by dsimp only [ib]; omega
  have hd_eq : (id : ℤ) = 2 * a - b := Int.toNat_of_nonneg hw0
  rw [hb_eq, hd_eq] at hrow
  have hpar : ((b + (2 * a - b)) % 2 != 0) = false := by
    have : (b + (2 * a - b)) % 2 = 0 := by omega
    rw [this]; decide
  rw [if_neg (by rw [hpar]; decide), show (b + (2 * a - b)) / 2 = a by omega] at hrow
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hrow).2

/-! ### `m ≥ 5`, Regime A (`|yo| ≤ 28`) via `Box4_m5` and `pwBit` -/

private def box4Bool (u : ℕ) (a yo : ℤ) : Bool :=
  decide (-128 + 5 * (u : ℤ) ≤ a + 2 * yo ∧
          -96 + 5 * (u : ℤ) ≤ 2 * a - yo ∧
          -63 + 2 * (u : ℤ) ≤ yo ∧
          (-31 + 2 * (u : ℤ) < a ∨ yo < 31 - 2 * (u : ℤ)))

private def inVLocal (a yo : ℤ) : Bool :=
  let d := 2 * a - |yo|
  decide (1 ≤ d ∧ d ≤ 2)

private def checkBox28_AllAux (pw : List ℕ) : Bool :=
  let okL2L3 :=
    (List.range 57).all fun iyo =>
      let yo : ℤ := -28 + (iyo : ℤ)
      ([1, 2] : List ℤ).all fun d =>
        if (|yo| + d) % 2 != 0 then true
        else
          let a := (|yo| + d) / 2
          let r := (a - d - 1) % 4
          if r != 2 then
            let uB := (a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)).toNat
            let okDom := steps.all fun st =>
              let aq := a + st.1
              let yq := yo + st.2
              if inVLocal aq yq then true
              else
                box4Bool (uB - 1) aq yq &&
                (!pwBit pw (64 + (uB - 1)) (128 + aq) (64 + yq)) &&
                box4Bool uB aq yq
            let okW := checkStepWitnesses r d fun st =>
              let aq := a + st.1
              let yq := yo + st.2
              (!inVLocal aq yq) &&
              pwBit pw (64 + uB) (128 + aq) (64 + yq)
            okDom && okW
          else
            steps.all fun st =>
              let aq := a + st.1
              let yq := yo + st.2
              if inVLocal aq yq then true
              else
                (List.range 23).any fun k =>
                  let uLk := k + 1
                  box4Bool uLk aq yq &&
                  (!pwBit pw (64 + uLk) (128 + aq) (64 + yq)) &&
                  steps.any fun dst =>
                    box4Bool (uLk - 1) (aq + dst.1) (yq + dst.2) &&
                    pwBit pw (64 + (uLk - 1)) (128 + aq + dst.1) (64 + yq + dst.2)
  let okOcc :=
    (List.range 28).all fun ib =>
      let b : ℤ := 1 + (ib : ℤ)
      ([0, 3, 4, 5, 6] : List ℤ).all fun d =>
        if (b + d) % 2 != 0 then true
        else
          let a := (b + d) / 2
          let exp := occBoolMod 32 a b
          (List.range 23).any fun k =>
            let uLk := k + 1
            box4Bool uLk a (-b) &&
            ((pwBit pw (64 + uLk) (128 + a) (64 - b)) == exp) &&
            (exp ||
              steps.any fun dst =>
                box4Bool (uLk - 1) (a + dst.1) (-b + dst.2) &&
                pwBit pw (64 + (uLk - 1)) (128 + a + dst.1) (64 - b + dst.2))
  okL2L3 && okOcc

private theorem checkBox28_All_ok : checkBox28_AllAux packedWin = true := by decide +kernel

private lemma extract_box28_L2L3 (pw : List ℕ) (hok : checkBox28_AllAux pw = true)
    (a yo d : ℤ) (hyo : -28 ≤ yo ∧ yo ≤ 28) (hd : d = 1 ∨ d = 2) (hrel : 2 * a - |yo| = d) :
    let r := (a - d - 1) % 4
    let uB := (a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)).toNat
    (r ≠ 2 →
      (∀ st ∈ steps, inVLocal (a + st.1) (yo + st.2) = false →
        box4Bool (uB - 1) (a + st.1) (yo + st.2) = true ∧
        pwBit pw (64 + (uB - 1)) (128 + (a + st.1)) (64 + (yo + st.2)) = false ∧
        box4Bool uB (a + st.1) (yo + st.2) = true) ∧
      checkStepWitnesses r d (fun st => (!inVLocal (a + st.1) (yo + st.2)) &&
        pwBit pw (64 + uB) (128 + (a + st.1)) (64 + (yo + st.2))) = true) ∧
    (r = 2 →
      ∀ st ∈ steps, inVLocal (a + st.1) (yo + st.2) = false →
        ∃ k < 23,
          let uLk := k + 1
          box4Bool uLk (a + st.1) (yo + st.2) = true ∧
          pwBit pw (64 + uLk) (128 + (a + st.1)) (64 + (yo + st.2)) = false ∧
          ∃ dst ∈ steps,
            box4Bool (uLk - 1) (a + st.1 + dst.1) (yo + st.2 + dst.2) = true ∧
            pwBit pw (64 + (uLk - 1)) (128 + (a + st.1) + dst.1) (64 + (yo + st.2) + dst.2) = true) := by
  let iyo : ℕ := (yo + 28).toNat
  have hbox_all := (Bool.and_eq_true_iff.mp hok).1
  have h1 := all_range_of hbox_all (by dsimp only [iyo]; omega : iyo < 57)
  have hd_mem : d ∈ ([1, 2] : List ℤ) := by rcases hd with rfl | rfl <;> decide
  have h2 := List.all_eq_true.mp h1 d hd_mem
  dsimp only at h2
  have hiyo_eq : -28 + (iyo : ℤ) = yo := by dsimp only [iyo]; omega
  rw [hiyo_eq] at h2
  have hpar_f : ((|yo| + d) % 2 != 0) = false := by
    have : (|yo| + d) % 2 = 0 := by omega
    rw [this]; decide
  rw [if_neg (by rw [hpar_f]; decide), show (|yo| + d) / 2 = a by omega] at h2
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · rw [show ((a - d - 1) % 4 != 2) = true by exact bne_iff_ne.mpr hne, if_pos rfl] at h2
    obtain ⟨hdom, hw⟩ := Bool.and_eq_true_iff.mp h2
    refine ⟨fun st hst hnv => ?_, hw⟩
    have hst_ok := List.all_eq_true.mp hdom st hst
    rw [hnv, if_neg (by decide)] at hst_ok
    obtain ⟨h12, hb_uB⟩ := Bool.and_eq_true_iff.mp hst_ok
    obtain ⟨hb_uB1, hdead⟩ := Bool.and_eq_true_iff.mp h12
    rw [Bool.not_eq_true'] at hdead
    exact ⟨hb_uB1, hdead, hb_uB⟩
  · rw [show ((a - d - 1) % 4 != 2) = false by rw [heq]; decide, if_neg Bool.false_ne_true] at h2
    intro st hst hnv
    have hst_ok := List.all_eq_true.mp h2 st hst
    rw [hnv, if_neg (by decide)] at hst_ok
    obtain ⟨k, hk23, hlk⟩ := any_range_of hst_ok
    obtain ⟨h12, hnb⟩ := Bool.and_eq_true_iff.mp hlk
    obtain ⟨hb1, hdead1⟩ := Bool.and_eq_true_iff.mp h12
    rw [Bool.not_eq_true'] at hdead1
    obtain ⟨dst, hdst_mem, hdst_ok⟩ := List.any_eq_true.mp hnb
    obtain ⟨hb2, hlive2⟩ := Bool.and_eq_true_iff.mp hdst_ok
    exact ⟨k, hk23, hb1, hdead1, dst, hdst_mem, hb2, hlive2⟩

private lemma extract_box28_occ (pw : List ℕ) (hok : checkBox28_AllAux pw = true)
    (a b : ℤ) (hb1 : 1 ≤ b) (hb28 : b ≤ 28) (hd : (2 * a - b) ∈ ([0, 3, 4, 5, 6] : List ℤ)) :
    ∃ k < 23,
      let uLk := k + 1
      box4Bool uLk a (-b) = true ∧
      pwBit pw (64 + uLk) (128 + a) (64 - b) = occBoolMod 32 a b ∧
      (occBoolMod 32 a b = true ∨
        ∃ dst ∈ steps,
          box4Bool (uLk - 1) (a + dst.1) (-b + dst.2) = true ∧
          pwBit pw (64 + (uLk - 1)) (128 + a + dst.1) (64 - b + dst.2) = true) := by
  let ib : ℕ := (b - 1).toNat
  have hocc_all := (Bool.and_eq_true_iff.mp hok).2
  have h1 := List.all_eq_true.mp (all_range_of hocc_all (by dsimp only [ib]; omega : ib < 28))
    (2 * a - b) hd
  dsimp only at h1
  have hb_eq : 1 + (ib : ℤ) = b := by dsimp only [ib]; omega
  rw [hb_eq] at h1
  have hpar : ((b + (2 * a - b)) % 2 != 0) = false := by
    have : (b + (2 * a - b)) % 2 = 0 := by omega
    rw [this]; decide
  rw [if_neg (by rw [hpar]; decide), show (b + (2 * a - b)) / 2 = a by omega] at h1
  obtain ⟨k, hk23, hlk⟩ := any_range_of h1
  obtain ⟨h12, hlock1⟩ := Bool.and_eq_true_iff.mp hlk
  obtain ⟨hb_u, hval1⟩ := Bool.and_eq_true_iff.mp h12
  rw [beq_iff_eq] at hval1
  refine ⟨k, hk23, hb_u, hval1, ?_⟩
  rcases Bool.or_eq_true_iff.mp hlock1 with hexp | hnb
  · exact Or.inl hexp
  · obtain ⟨dst, hdst_mem, hdst_ok⟩ := List.any_eq_true.mp hnb
    obtain ⟨hb2, hlive2⟩ := Bool.and_eq_true_iff.mp hdst_ok
    exact Or.inr ⟨dst, hdst_mem, hb2, hlive2⟩

/-! ### `m ≥ 5`, Regime B (`29 ≤ |yo| ≤ 2*s - 1`) via Mod-32 `tbl1Bit 11` -/

private lemma regimeB_dead_gt {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u < 2^m)
    (sgn aq bq : ℤ) (hsgn : sgn = 1 ∨ sgn = -1)
    (haq : 11 ≤ aq) (hbq1 : 2 * (u : ℤ) < bq) (hbq2 : bq ≤ 2 * (2 : ℤ)^m + 1) :
    (4 * (2 : ℤ)^m + aq, 2 * (2 : ℤ)^m + sgn * bq) ∉ gen (2 * 2^m + u) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hu_ltZ : (u : ℤ) < (2 : ℤ)^m := by exact_mod_cast hu
  rcases hsgn with rfl | rfl
  · rw [one_mul]
    exact upper_2s (m := m) (by omega) u aq bq (by omega) hbq1 (by omega)
  · rw [neg_one_mul, ← sub_eq_add_neg]
    by_cases hle2s : bq ≤ 2 * (2 : ℤ)^m
    · exact lower_2s_empty (m := m) (by omega) u (by omega) aq bq (by omega) hbq1 hle2s
    · have htop1 : bq = 2 * (2 : ℤ)^m + 1 := by omega
      rw [htop1, show 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m + 1) = -1 by ring, gen_ny,
          show (1 : ℤ) = 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - 1) by ring]
      exact lower_2s_empty (m := m) (by omega) u (by omega) aq (2 * (2 : ℤ)^m - 1) (by omega) (by omega) (by omega)

private lemma regimeB_tbl1_iff {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 2^m)
    (sgn aq bq : ℤ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hbq25 : 25 ≤ bq) (hbq_lt : bq < 2 * (2 : ℤ)^m)
    (hmv0 : bq ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - bq ≤ 8)
    (hdlo : -24 + 3 * (2 * (u : ℤ) - bq) ≤ 2 * aq - bq) :
    ((4 * (2 : ℤ)^m + aq, 2 * (2 : ℤ)^m + sgn * bq) ∈ gen (2 * 2^m + u)) ↔
      tbl1Bit 11 (u % 16) (2 * aq - bq) (2 * (u : ℤ) - bq).toNat = true := by
  rcases hsgn with rfl | rfl
  · rw [one_mul]; exact tbl1_up2 hm u hu aq bq hbq25 hmv0 hmv8 hdlo
  · rw [neg_one_mul, ← sub_eq_add_neg]
    exact tbl1_down2 hm u hu aq bq hbq25 (by omega) hmv0 hmv8 hdlo (fun _ h => by omega)

private def occPeriodBool (d a : ℤ) : Bool :=
  decide (d = 0 ∨
   (d = 3 ∧ a % 2 = 0) ∨
   (d = 4 ∧ a % 2 = 1) ∨
   (d = 5 ∧ a % 2 = 0) ∨
   (d = 6 ∧ (a % 4 = 0 ∨ a % 4 = 1 ∨ a % 8 = 7)))

private def checkMod32_All : Bool :=
  (List.range 32).all fun r32 =>
    let bRep : ℤ := 64 + (r32 : ℤ)
    let okL2L3 :=
      ([1, 2] : List ℤ).all fun d =>
        if (bRep + d) % 2 != 0 then true
        else
          let aRep := (bRep + d) / 2
          let r := (aRep - d - 1) % 4
          if r != 2 then
            let uBRep : ℤ := aRep + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
            let umB : ℕ := (uBRep % 16).toNat
            let umB1 : ℕ := ((uBRep - 1) % 16).toNat
            let okL2 := steps.all fun st =>
              let aq := aRep + st.1
              let bq := bRep + st.2
              let dq := 2 * aq - bq
              if 1 ≤ dq ∧ dq ≤ 2 then true
              else
                let mv1 := 2 * (uBRep - 1) - bq
                if mv1 < 0 then true
                else decide (mv1 ≤ 8 ∧ -24 + 3 * mv1 ≤ dq) && (!tbl1Bit 11 umB1 dq mv1.toNat)
            let okL3Dom := steps.all fun st =>
              let aq := aRep + st.1
              let bq := bRep + st.2
              let dq := 2 * aq - bq
              if 1 ≤ dq ∧ dq ≤ 2 then true
              else
                let mv0 := 2 * uBRep - bq
                if mv0 < 0 then true
                else decide (mv0 ≤ 8 ∧ -24 + 3 * mv0 ≤ dq)
            let okL3W := checkStepWitnesses r d fun st =>
              let aq := aRep + st.1
              let bq := bRep + st.2
              let dq := 2 * aq - bq
              let mv0 := 2 * uBRep - bq
              (!decide (1 ≤ dq ∧ dq ≤ 2)) && decide (0 ≤ mv0) && tbl1Bit 11 umB dq mv0.toNat
            okL2 && okL3Dom && okL3W
          else
            steps.all fun st =>
              let aq := aRep + st.1
              let bq := bRep + st.2
              let dq := 2 * aq - bq
              if 1 ≤ dq ∧ dq ≤ 2 then true
              else
                let okDirect :=
                  (List.range 6).all fun mvEnd =>
                    if (bq + (mvEnd : ℤ)) % 32 == 30 then
                      decide (-24 + 3 * (mvEnd : ℤ) ≤ dq) && (!tbl1Bit 11 15 dq mvEnd)
                    else true
                let okLock :=
                  (List.range 7).any fun dmv =>
                    if (bq + (dmv : ℤ)) % 2 != 0 then false
                    else
                      let uLkRep := (bq + (dmv : ℤ)) / 2
                      let umLk := (uLkRep % 16).toNat
                      let umLk1 := ((uLkRep - 1) % 16).toNat
                      decide (-24 + 3 * (dmv : ℤ) ≤ dq) &&
                      (!tbl1Bit 11 umLk dq dmv) &&
                      steps.any fun dst =>
                        let aqq := aq + dst.1
                        let bqq := bq + dst.2
                        let dqq := 2 * aqq - bqq
                        let mvqq := 2 * (uLkRep - 1) - bqq
                        decide (0 ≤ mvqq ∧ mvqq ≤ 8 ∧ -24 + 3 * mvqq ≤ dqq) &&
                        tbl1Bit 11 umLk1 dqq mvqq.toNat
                okDirect && okLock
    let okOcc :=
      ([0, 3, 4, 5, 6] : List ℤ).all fun d =>
        if (bRep + d) % 2 != 0 then true
        else
          let aRep := (bRep + d) / 2
          let exp := occPeriodBool d aRep
          let okDirect :=
            (List.range 6).all fun mvEnd =>
              if (bRep + (mvEnd : ℤ)) % 32 == 0 then
                let expHere := if d == 4 && mvEnd == 2 then false else if 3 * (mvEnd : ℤ) < d then false else exp
                decide (-24 + 3 * (mvEnd : ℤ) ≤ d) && (tbl1Bit 11 0 d mvEnd == expHere)
              else true
          let okLock :=
            (List.range 7).any fun dmv =>
              if (bRep + (dmv : ℤ)) % 2 != 0 then false
              else
                let uLkRep := (bRep + (dmv : ℤ)) / 2
                let umLk := (uLkRep % 16).toNat
                let umLk1 := ((uLkRep - 1) % 16).toNat
                decide (-24 + 3 * (dmv : ℤ) ≤ d) &&
                (tbl1Bit 11 umLk d dmv == exp) &&
                (exp ||
                  steps.any fun dst =>
                    let aq := aRep + dst.1
                    let bq := bRep + dst.2
                    let dq := 2 * aq - bq
                    let mvq := 2 * (uLkRep - 1) - bq
                    decide (0 ≤ mvq ∧ mvq ≤ 8 ∧ -24 + 3 * mvq ≤ dq) &&
                    tbl1Bit 11 umLk1 dq mvq.toNat)
          okDirect && okLock
    okL2L3 && okOcc

private theorem checkMod32_All_ok : checkMod32_All = true := by decide +kernel

private lemma sgn_step_mem {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) {st : Cell} (hst : st ∈ steps) :
    (st.1, sgn * st.2) ∈ steps := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst ⊢
  rcases hsgn with rfl | rfl <;>
    (rcases hst with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)

private lemma step_bounds {st : Cell} (hst : st ∈ steps) :
    -2 ≤ st.1 ∧ st.1 ≤ 2 ∧ -2 ≤ st.2 ∧ st.2 ≤ 2 := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 800000 in
theorem leaf2_proof : Leaf2Prop := by
  intro m hm s D V R B p hVp q hqn hqg
  have hs_def : s = (2 : ℤ)^m := rfl
  by_cases hm4 : m = 4
  · subst hm4
    have hV_b : 1 ≤ p.2 ∧ p.2 ≤ 63 ∧ 65 ≤ p.1 ∧ p.1 ≤ 80 := by
      dsimp only [V, D, s] at hVp; norm_num at hVp; rw [abs_eq_max_neg] at hVp; omega
    have hv_t : vBool4 p = true := by
      unfold vBool4; apply decide_eq_true
      dsimp only [V, D, s] at hVp; rw [abs_eq_max_neg] at hVp ⊢; omega
    have hok2 := (extract_L2L3_m4 packedWin checkL2L3_m4_ok p ⟨hV_b.1, hV_b.2.1⟩ ⟨hV_b.2.2.1, hV_b.2.2.2⟩ hv_t).1
    rw [← KnightBits.adj, List.mem_toFinset, List.mem_map] at hqn
    obtain ⟨st, hst_mem, rfl⟩ := hqn
    have hst_ok := hok2 st hst_mem
    have hst_b := step_bounds hst_mem
    have hB_eq : (if (p.1 - 64 - (2 * (p.1 - 64) - |p.2 - 32|) - 1) % 4 = 2 then (48 : ℤ)
        else 32 + (p.1 - 64) + 1 - (2 * (p.1 - 64) - |p.2 - 32|) +
          (if (p.1 - 64 - (2 * (p.1 - 64) - |p.2 - 32|) - 1) % 4 = 3 ∧
              2 * (p.1 - 64) - |p.2 - 32| = 2 then 2 else 0)) = B p := by
      dsimp only [B, R, D, s]; norm_num
    rw [hB_eq] at hst_ok
    have hB_bounds : 31 ≤ (B p - 1).toNat ∧ (B p - 1).toNat ≤ 47 := by
      dsimp only [V, B, R, D, s] at hVp ⊢; norm_num at hVp ⊢; rw [abs_eq_max_neg] at hVp ⊢; split_ifs <;> omega
    rw [pwBit_packedWin (B p - 1).toNat (by omega) (p + st).1 (p + st).2
        (by dsimp only [Prod.fst_add]; omega) (by dsimp only [Prod.snd_add]; omega),
        KnightPacked.alive, decide_eq_true hqg, Bool.not_true, Bool.false_or] at hst_ok
    unfold vBool4 at hst_ok
    rw [decide_eq_true_eq] at hst_ok
    dsimp only [V, D, s, Prod.fst_add, Prod.snd_add] at hst_ok ⊢
    norm_num at hst_ok ⊢
    rw [abs_eq_max_neg] at hst_ok ⊢; omega
  · have hm5 : 5 ≤ m := by omega
    have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
    have hs32_dvd : (32 : ℤ) ∣ s := by dsimp only [s]; exact pow_dvd_pow 2 hm5
    have hs32_mod : s % 32 = 0 := Int.emod_eq_zero_of_dvd hs32_dvd
    have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by push_cast; rfl
    set a : ℤ := p.1 - 4 * s
    set yo : ℤ := p.2 - 2 * s
    have hp_eq : p = (4 * s + a, 2 * s + yo) :=
      Prod.ext (by dsimp only [a]; ring) (by dsimp only [yo]; ring)
    have hD_eq : D p = 2 * a - |yo| := by dsimp only [D, a, yo]
    have hD_12 : D p = 1 ∨ D p = 2 := by have := hVp.2.2; omega
    have hyo_b : -(2 * s - 1) ≤ yo ∧ yo ≤ 2 * s - 1 := by
      have := hVp.1; have := hVp.2.1; dsimp only [yo]; omega
    have ha_b : 1 ≤ a ∧ a ≤ s := by
      have := hVp.2.2; rw [hD_eq, abs_eq_max_neg] at this; omega
    rw [← KnightBits.adj, List.mem_toFinset, List.mem_map] at hqn
    obtain ⟨st, hst_mem, rfl⟩ := hqn
    have hst_b : -2 ≤ st.1 ∧ st.1 ≤ 2 ∧ -2 ≤ st.2 ∧ st.2 ≤ 2 := by
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
      rcases hst_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    let aq := a + st.1
    let yq := yo + st.2
    have hq_eq : p + st = (4 * s + aq, 2 * s + yq) :=
      Prod.ext (by rw [hp_eq]; dsimp only [aq, Prod.fst_add]; ring)
               (by rw [hp_eq]; dsimp only [yq, Prod.snd_add]; ring)
    by_cases hregA : |yo| ≤ 28
    · have hyo28 : -28 ≤ yo ∧ yo ≤ 28 := by rw [abs_le] at hregA; exact hregA
      have hex := extract_box28_L2L3 packedWin checkBox28_All_ok a yo (D p) hyo28 hD_12 hD_eq.symm
      dsimp only at hex
      have hR_eq : (a - D p - 1) % 4 = R p := rfl
      rw [hR_eq] at hex
      by_cases hV_q : inVLocal aq yq = true
      · unfold inVLocal at hV_q
        rw [decide_eq_true_eq] at hV_q
        rw [hq_eq]
        dsimp only [V, D]
        have : -30 ≤ yq ∧ yq ≤ 30 := by dsimp only [yq]; omega
        refine ⟨by omega, by omega, ?_, ?_⟩ <;>
          (rw [show 4 * s + aq - 4 * s = aq by ring, show 2 * s + yq - 2 * s = yq by ring]; omega)
      · exfalso
        simp only [Bool.not_eq_true] at hV_q
        have ha_small : 1 ≤ a ∧ a ≤ 15 := by omega
        by_cases hR2 : R p = 2
        · obtain ⟨k, hk23, hb1, hdead1, dst, hdst_mem, hb2, hlive2⟩ := hex.2 hR2 st hst_mem hV_q
          set uLk := k + 1
          have hdst_b := step_bounds hdst_mem
          unfold box4Bool at hb1 hb2
          rw [decide_eq_true_eq] at hb1 hb2
          have hsnd1 := box4_m5_sound hm5 uLk aq yq hb1
          have hsnd2 := box4_m5_sound hm5 (uLk - 1) (aq + dst.1) (yq + dst.2) hb2
          rw [pwBit_packedWin (64 + uLk) (by omega) (128 + aq) (64 + yq)
              (by dsimp only [aq]; omega) (by dsimp only [yq]; omega)] at hdead1
          rw [pwBit_packedWin (64 + (uLk - 1)) (by omega) (128 + aq + dst.1) (64 + yq + dst.2)
              (by dsimp only [aq]; omega) (by dsimp only [yq]; omega)] at hlive2
          have hnot_uLk : (4 * s + aq, 2 * s + yq) ∉ gen (2 * 2^m + uLk) := by
            rw [hsnd1]; intro hm0; rw [KnightPacked.alive, decide_eq_true hm0] at hdead1
            exact Bool.noConfusion hdead1
          have hmem_nb : (4 * s + (aq + dst.1), 2 * s + (yq + dst.2)) ∈ gen (2 * 2^m + (uLk - 1)) := by
            rw [KnightPacked.alive, decide_eq_true_eq,
                show 128 + aq + dst.1 = 128 + (aq + dst.1) by ring,
                show 64 + yq + dst.2 = 64 + (yq + dst.2) by ring] at hlive2
            exact hsnd2.mpr hlive2
          have hlock : Locked (2 * 2^m + uLk) (4 * s + aq, 2 * s + yq) := by
            refine Or.inr ⟨(4 * s + aq, 2 * s + yq) + dst, ?_, ?_⟩
            · rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]; exact ⟨dst, hdst_mem, rfl⟩
            · rw [show (2 * 2^m + uLk) - 1 = 2 * 2^m + (uLk - 1) by omega]
              have hpt_eq : (4 * s + aq, 2 * s + yq) + dst = (4 * s + (aq + dst.1), 2 * s + (yq + dst.2)) :=
                Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
              rwa [hpt_eq]
          have h32 : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
          have hcast3 : ((3 * 2^m : ℕ) : ℤ) = 3 * s := by push_cast; rfl
          have htB : (B p - 1).toNat = 3 * 2^m - 1 := by
            dsimp only [B]; rw [if_pos hR2]; omega
          rw [hq_eq, KnightSettle.stable (by omega) (by rw [htB]; omega) hlock] at hqg
          exact hnot_uLk hqg
        · obtain ⟨hb1, hdead1, _⟩ := (hex.1 hR2).1 st hst_mem hV_q
          set uB := (a + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0)).toNat
          have huB_b : 1 ≤ a + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0) ∧ uB ≤ 17 := by
            have hR_val : R p = (a - D p - 1) % 4 := rfl
            dsimp only [uB]; split_ifs <;> omega
          unfold box4Bool at hb1
          rw [decide_eq_true_eq] at hb1
          have hsnd1 := box4_m5_sound hm5 (uB - 1) aq yq hb1
          rw [pwBit_packedWin (64 + (uB - 1)) (by omega) (128 + aq) (64 + yq)
              (by dsimp only [aq]; omega) (by dsimp only [yq]; omega)] at hdead1
          have htB1 : (B p - 1).toNat = 2 * 2^m + (uB - 1) := by
            dsimp only [B]; rw [if_neg hR2]
            change ((2 * s + a + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0)) - 1).toNat = 2 * 2^m + (uB - 1)
            dsimp only [uB] at huB_b ⊢; omega
          rw [hq_eq, htB1, hsnd1] at hqg
          rw [KnightPacked.alive, decide_eq_true hqg] at hdead1
          exact Bool.noConfusion hdead1
    · -- Regime B: 29 <= |yo| <= 2*s - 1
      have hb_abs_lo : 29 ≤ |yo| := by omega
      set bAbs : ℤ := |yo|
      obtain ⟨sgn, hsgn, hyo_sgn⟩ : ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ yo = sgn * bAbs := by
        by_cases h0 : 0 ≤ yo
        · exact ⟨1, Or.inl rfl, by dsimp only [bAbs]; rw [abs_of_nonneg h0, one_mul]⟩
        · exact ⟨-1, Or.inr rfl, by dsimp only [bAbs]; rw [abs_of_neg (by omega), neg_one_mul, neg_neg]⟩
      let st' : Cell := (st.1, sgn * st.2)
      have hst'_mem : st' ∈ steps := sgn_step_mem hsgn hst_mem
      have hst'_b := step_bounds hst'_mem
      set bq : ℤ := bAbs + st'.2
      have hyq_sgn : yq = sgn * bq := by
        dsimp only [yq, bq, st']; rw [hyo_sgn]; rcases hsgn with rfl | rfl <;> ring
      have hbq_b : 27 ≤ bq ∧ bq ≤ 2 * s + 1 := by
        have : bAbs ≤ 2 * s - 1 := by dsimp only [bAbs]; rw [abs_le]; exact ⟨hyo_b.1, hyo_b.2⟩
        dsimp only [bq]; omega
      have habs_yq : |yq| = bq := by
        rw [hyq_sgn]; rcases hsgn with rfl | rfl
        · rw [one_mul, abs_of_nonneg (by omega)]
        · rw [neg_one_mul, abs_neg, abs_of_nonneg (by omega)]
      by_cases hVq_true : bq < 2 * s ∧ 1 ≤ 2 * aq - bq ∧ 2 * aq - bq ≤ 2
      · rw [hq_eq]
        dsimp only [V, D]
        rw [show 4 * s + aq - 4 * s = aq by ring, show 2 * s + yq - 2 * s = yq by ring, habs_yq]
        rcases hsgn with h1 | h1 <;> rw [hyq_sgn, h1] <;> exact ⟨by omega, by omega, hVq_true.2.1, hVq_true.2.2⟩
      · exfalso
        let r32 : ℕ := (bAbs % 32).toNat
        have hr32_lt : r32 < 32 := by dsimp only [r32]; omega
        set bRep : ℤ := 64 + (r32 : ℤ)
        set k32 : ℤ := (bAbs - bRep) / 32
        have hbAbs_rep : bAbs = bRep + 32 * k32 := by dsimp only [k32, bRep, r32]; omega
        have hm32 := (Bool.and_eq_true_iff.mp (all_range_of checkMod32_All_ok hr32_lt)).1
        have hd_mem : D p ∈ ([1, 2] : List ℤ) := by rcases hD_12 with h | h <;> rw [h] <;> decide
        have h2 := List.all_eq_true.mp hm32 (D p) hd_mem
        clear hm32
        dsimp only at h2
        have hpar_rep : ((bRep + D p) % 2 != 0) = false := by
          have : (bRep + D p) % 2 = 0 := by omega
          rw [this]; decide
        rw [if_neg (by rw [hpar_rep]; decide)] at h2
        set aRep : ℤ := (bRep + D p) / 2
        have ha_rep : a = aRep + 16 * k32 := by dsimp only [aRep] at *; omega
        have hR_rep : (aRep - D p - 1) % 4 = R p := by dsimp only [R, a] at *; omega
        rw [hR_rep] at h2
        set aqRep := aRep + st'.1
        set bqRep := bRep + st'.2
        have haq_rep : aq = aqRep + 16 * k32 := by dsimp only [aq, aqRep, st']; omega
        have hbq_rep : bq = bqRep + 32 * k32 := by dsimp only [bq, bqRep]; omega
        have hdq_eq : 2 * aqRep - bqRep = 2 * aq - bq := by omega
        by_cases hR2 : R p = 2
        · rw [show (R p != 2) = false by rw [hR2]; decide, if_neg Bool.false_ne_true] at h2
          have hst_ok := List.all_eq_true.mp h2 st' hst'_mem
          clear h2
          have h32N : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
          have hpowZ : ((2^m : ℕ) : ℤ) = s := by push_cast; rfl
          have htB : (B p - 1).toNat = 2 * 2^m + (2^m - 1) := by
            dsimp only [B]; rw [if_pos hR2]; omega
          rw [hq_eq, hyq_sgn, htB] at hqg
          by_cases hgt_end : 2 * ((2^m - 1 : ℕ) : ℤ) < bq
          · exact regimeB_dead_gt hm5 (2^m - 1) (by omega) sgn aq bq hsgn (by omega) hgt_end (by omega) hqg
          have hbq_le_2s2 : bq ≤ 2 * s - 2 := by
            rw [Nat.cast_sub (by omega)] at hgt_end; push_cast [hs_def.symm] at hgt_end; omega
          have hnot_dq12 : ¬ (1 ≤ 2 * aqRep - bqRep ∧ 2 * aqRep - bqRep ≤ 2) := by
            rw [hdq_eq]; intro h12; exact hVq_true ⟨by omega, h12.1, h12.2⟩
          rw [if_neg hnot_dq12] at hst_ok
          obtain ⟨hok_dir, hok_lk⟩ := Bool.and_eq_true_iff.mp hst_ok
          clear hst_ok
          by_cases hmv_small : 2 * (s - 1) - bq ≤ 5
          · clear hok_lk
            let mvEnd : ℕ := (2 * (s - 1) - bq).toNat
            have hmv_lt6 : mvEnd < 6 := by dsimp only [mvEnd]; omega
            have hd_ok := all_range_of hok_dir hmv_lt6
            clear hok_dir
            have hmod30 : ((bqRep + (mvEnd : ℤ)) % 32 == 30) = true := by
              apply beq_iff_eq.mpr; dsimp only [mvEnd] at *; omega
            rw [if_pos hmod30, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hd_ok
            have hu_cast : ((2^m - 1 : ℕ) : ℤ) = s - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast [hs_def.symm]; rfl
            have hum15 : (2^m - 1) % 16 = 15 := by
              have : 16 ∣ 2^m := pow_dvd_pow 2 (by omega : 4 ≤ m)
              omega
            have hiff := regimeB_tbl1_iff hm5 (2^m - 1) (by omega) sgn aq bq hsgn
              (by omega) (by omega) (by rw [hu_cast]; omega) (by rw [hu_cast]; omega)
              (by rw [hu_cast]; dsimp only [mvEnd] at hd_ok; omega)
            have hmv_eq : (2 * ((2^m - 1 : ℕ) : ℤ) - bq).toNat = mvEnd := by rw [hu_cast]
            rw [hum15, hmv_eq, ← hdq_eq, hd_ok.2] at hiff
            exact Bool.noConfusion (hiff.mp hqg)
          · clear hok_dir
            obtain ⟨dmv, hdmv7, hlk⟩ := any_range_of hok_lk
            clear hok_lk
            by_cases hpar_lk : ((bqRep + (dmv : ℤ)) % 2 != 0) = true
            · rw [if_pos hpar_lk] at hlk; exact Bool.noConfusion hlk
            rw [if_neg hpar_lk] at hlk
            obtain ⟨h12_lk, hnb_lk⟩ := Bool.and_eq_true_iff.mp hlk
            clear hlk
            obtain ⟨hdlo_lk, hdead_lk⟩ := Bool.and_eq_true_iff.mp h12_lk
            clear h12_lk
            rw [decide_eq_true_eq] at hdlo_lk
            rw [Bool.not_eq_true'] at hdead_lk
            obtain ⟨dst, hdst_mem, hdst_ok⟩ := List.any_eq_true.mp hnb_lk
            clear hnb_lk
            obtain ⟨hdst_dom, hdst_live⟩ := Bool.and_eq_true_iff.mp hdst_ok
            clear hdst_ok
            rw [decide_eq_true_eq] at hdst_dom
            have hdst_b := step_bounds hdst_mem
            let uLk : ℕ := ((bq + (dmv : ℤ)) / 2).toNat
            have huLk_Z : (uLk : ℤ) = (bq + (dmv : ℤ)) / 2 := Int.toNat_of_nonneg (by omega)
            have hbq_dmv_ev : (bq + (dmv : ℤ)) % 2 = 0 := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hpar_lk; omega
            have huLk_le : uLk ≤ 2^m - 1 := by
              have : (uLk : ℤ) ≤ s - 1 := by omega
              have hZ : ((2^m - 1 : ℕ) : ℤ) = s - 1 := by
                rw [Nat.cast_sub (by omega)]; push_cast [hs_def.symm]; rfl
              omega
            have huLk_pos : 1 ≤ uLk := by omega
            have hum_lk : uLk % 16 = (((bqRep + (dmv : ℤ)) / 2) % 16).toNat := by omega
            have hum_lk1 : (uLk - 1) % 16 = ((((bqRep + (dmv : ℤ)) / 2) - 1) % 16).toNat := by omega
            have hmv_lk : (2 * (uLk : ℤ) - bq).toNat = dmv := by omega
            have hiff_lk := regimeB_tbl1_iff hm5 uLk (by omega) sgn aq bq hsgn
              (by omega) (by omega) (by omega) (by omega) (by omega)
            rw [hum_lk, hmv_lk, ← hdq_eq, hdead_lk] at hiff_lk
            clear hdead_lk
            have hnot_lk : (4 * s + aq, 2 * s + sgn * bq) ∉ gen (2 * 2^m + uLk) :=
              fun hm0 => Bool.noConfusion (hiff_lk.mp hm0)
            clear hiff_lk
            let dst_real : Cell := (dst.1, sgn * dst.2)
            have hdst_real_mem : dst_real ∈ steps := sgn_step_mem hsgn hdst_mem
            have hiff_nb := regimeB_tbl1_iff hm5 (uLk - 1) (by omega) sgn (aq + dst.1) (bq + dst.2) hsgn
              (by omega) (by omega) (by omega) (by omega) (by omega)
            have hdqq_eq : 2 * (aq + dst.1) - (bq + dst.2) = 2 * (aqRep + dst.1) - (bqRep + dst.2) := by omega
            have hmvqq_eq : (2 * ((uLk - 1 : ℕ) : ℤ) - (bq + dst.2)).toNat =
                (2 * (((bqRep + (dmv : ℤ)) / 2) - 1) - (bqRep + dst.2)).toNat := by omega
            rw [hum_lk1, hdqq_eq, hmvqq_eq, hdst_live] at hiff_nb
            clear hdst_live
            have hlive_nb : (4 * s + (aq + dst.1), 2 * s + sgn * (bq + dst.2)) ∈ gen (2 * 2^m + (uLk - 1)) :=
              hiff_nb.mpr rfl
            clear hiff_nb
            have hlock_uLk : Locked (2 * 2^m + uLk) (4 * s + aq, 2 * s + sgn * bq) := by
              refine Or.inr ⟨(4 * s + aq, 2 * s + sgn * bq) + dst_real, ?_, ?_⟩
              · rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]; exact ⟨dst_real, hdst_real_mem, rfl⟩
              · rw [Nat.add_sub_assoc huLk_pos (2 * 2^m)]
                have hpt_eq : (4 * s + aq, 2 * s + sgn * bq) + dst_real =
                    (4 * s + (aq + dst.1), 2 * s + sgn * (bq + dst.2)) :=
                  Prod.ext (by dsimp only [dst_real, Prod.fst_add]; ring)
                           (by dsimp only [dst_real, Prod.snd_add]; ring)
                rwa [hpt_eq]
            rw [KnightSettle.stable (by omega) (Nat.add_le_add_left huLk_le _) hlock_uLk] at hqg
            exact hnot_lk hqg
        · set uB_Z : ℤ := a + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0)
          have huB_bounds : 1 ≤ uB_Z ∧ uB_Z ≤ s - 1 := by
            clear h2
            have hbAbs_hi : bAbs ≤ 2 * s - 1 := by dsimp only [bAbs]; rw [abs_le]; exact ⟨hyo_b.1, hyo_b.2⟩
            have hR_val : R p = (a - (2 * a - bAbs) - 1) % 4 := rfl
            dsimp only [uB_Z]; rw [hD_eq]; split_ifs <;> omega
          let uB : ℕ := uB_Z.toNat
          have huBZ : (uB : ℤ) = uB_Z := Int.toNat_of_nonneg (by clear h2; omega)
          have huB_lt : uB < 2^m := by
            have : (uB : ℤ) < (2 : ℤ)^m := by clear h2; rw [huBZ, ← hs_def]; omega
            exact_mod_cast this
          have htB1 : (B p - 1).toNat = 2 * 2^m + (uB - 1) := by
            clear h2
            have hB_eqZ : 2 * s + (p.1 - 4 * s) + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0) = 2 * s + uB_Z := by
              dsimp only [uB_Z, a]; ring
            dsimp only [B]; rw [if_neg hR2, hB_eqZ]; omega
          rw [hq_eq, hyq_sgn, htB1] at hqg
          by_cases hgt1 : 2 * ((uB - 1 : ℕ) : ℤ) < bq
          · clear h2
            exact regimeB_dead_gt hm5 (uB - 1) (by omega) sgn aq bq hsgn (by omega) hgt1 (by omega) hqg
          have hbq_lt2s : bq < 2 * s := by clear h2; omega
          rw [show (R p != 2) = true by exact bne_iff_ne.mpr hR2, if_pos rfl] at h2
          have hok_l2 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h2).1).1
          clear h2
          have hst_ok := List.all_eq_true.mp hok_l2 st' hst'_mem
          clear hok_l2
          have hnot_dq12 : ¬ (1 ≤ 2 * aqRep - bqRep ∧ 2 * aqRep - bqRep ≤ 2) := by
            rw [hdq_eq]; intro h12; exact hVq_true ⟨hbq_lt2s, h12.1, h12.2⟩
          rw [if_neg hnot_dq12] at hst_ok
          set uBRep : ℤ := aRep + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0)
          have huB_rep : uB_Z = uBRep + 16 * k32 := by dsimp only [uB_Z, uBRep]; omega
          have hmv1_eq : 2 * (uBRep - 1) - bqRep = 2 * ((uB - 1 : ℕ) : ℤ) - bq := by omega
          rw [if_neg (by omega : ¬ (2 * (uBRep - 1) - bqRep < 0))] at hst_ok
          obtain ⟨hdom1, hdead1⟩ := Bool.and_eq_true_iff.mp hst_ok
          rw [decide_eq_true_eq] at hdom1
          rw [Bool.not_eq_true'] at hdead1
          have hum1_eq : (uB - 1) % 16 = ((uBRep - 1) % 16).toNat := by omega
          have hiff := regimeB_tbl1_iff hm5 (uB - 1) (by omega) sgn aq bq hsgn
            (by omega) hbq_lt2s (by omega) (by omega) (by omega)
          rw [hum1_eq, ← hdq_eq, ← hmv1_eq, hdead1] at hiff
          exact Bool.noConfusion (hiff.mp hqg)

theorem leaf3_proof : Leaf3Prop := by
  intro m hm s D V R B p hVp hR2
  have hs_def : s = (2 : ℤ)^m := rfl
  by_cases hm4 : m = 4
  · subst hm4
    have hV_b : 1 ≤ p.2 ∧ p.2 ≤ 63 ∧ 65 ≤ p.1 ∧ p.1 ≤ 80 := by
      dsimp only [V, D, s] at hVp; norm_num at hVp; rw [abs_eq_max_neg] at hVp; omega
    have hv_t : vBool4 p = true := by
      unfold vBool4; apply decide_eq_true
      dsimp only [V, D, s] at hVp; rw [abs_eq_max_neg] at hVp ⊢; omega
    have hok3_fn := (extract_L2L3_m4 packedWin checkL2L3_m4_ok p ⟨hV_b.1, hV_b.2.1⟩ ⟨hV_b.2.2.1, hV_b.2.2.2⟩ hv_t).2
    have hR_eq : (p.1 - 64 - (2 * (p.1 - 64) - |p.2 - 32|) - 1) % 4 = R p := by
      dsimp only [R, D, s]; norm_num
    have hD_eq : 2 * (p.1 - 64) - |p.2 - 32| = D p := by dsimp only [D, s]; norm_num
    have hB_eq : (if R p = 2 then (48 : ℤ) else 32 + (p.1 - 64) + 1 - D p +
        (if R p = 3 ∧ D p = 2 then 2 else 0)) = B p := by dsimp only [B, s]; norm_num
    rw [hR_eq, hD_eq, hB_eq] at hok3_fn
    have hok3 := hok3_fn hR2
    have hB_bounds : 32 ≤ (B p).toNat ∧ (B p).toNat ≤ 48 := by
      dsimp only [V, B, R, D, s] at hVp ⊢; norm_num at hVp ⊢; rw [abs_eq_max_neg] at hVp ⊢; split_ifs <;> omega
    apply leaf3_of_step_fn (f := fun st => (!vBool4 (p + st)) &&
        pwBit packedWin (B p).toNat (p + st).1 (p + st).2)
    · intro st hst_mem
      have hst_b := step_bounds hst_mem
      rw [Bool.and_eq_true, Bool.not_eq_true',
          pwBit_packedWin (B p).toNat (by omega) (p + st).1 (p + st).2
            (by dsimp only [Prod.fst_add]; omega) (by dsimp only [Prod.snd_add]; omega),
          KnightPacked.alive, decide_eq_true_eq]
      have hv_iff : vBool4 (p + st) = false ↔ ¬ V (p + st) := by
        unfold vBool4; rw [decide_eq_false_iff_not]; dsimp only [V, D, s]
        exact not_congr ⟨fun h => by rw [abs_eq_max_neg] at h ⊢; omega,
                         fun h => by rw [abs_eq_max_neg] at h ⊢; omega⟩
      rw [hv_iff, and_comm]
    · exact hok3
  · have hm5 : 5 ≤ m := by omega
    have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
    have hs32_dvd : (32 : ℤ) ∣ s := by dsimp only [s]; exact pow_dvd_pow 2 hm5
    have hs32_mod : s % 32 = 0 := Int.emod_eq_zero_of_dvd hs32_dvd
    have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by push_cast; rfl
    set a : ℤ := p.1 - 4 * s
    set yo : ℤ := p.2 - 2 * s
    have hp_eq : p = (4 * s + a, 2 * s + yo) :=
      Prod.ext (by dsimp only [a]; ring) (by dsimp only [yo]; ring)
    have hD_eq : D p = 2 * a - |yo| := by dsimp only [D, a, yo]
    have hD_12 : D p = 1 ∨ D p = 2 := by have := hVp.2.2; omega
    have hyo_b : -(2 * s - 1) ≤ yo ∧ yo ≤ 2 * s - 1 := by
      have := hVp.1; have := hVp.2.1; dsimp only [yo]; omega
    have ha_b : 1 ≤ a ∧ a ≤ s := by
      have := hVp.2.2; rw [hD_eq, abs_eq_max_neg] at this; omega
    set uB_Z : ℤ := a + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0)
    have huB_bounds : 1 ≤ uB_Z ∧ uB_Z ≤ s - 1 := by
      have hyo_abs : |yo| ≤ 2 * s - 1 := by rw [abs_le]; exact ⟨hyo_b.1, hyo_b.2⟩
      have hR_val : R p = (a - (2 * a - |yo|) - 1) % 4 := rfl
      dsimp only [uB_Z]; rw [abs_eq_max_neg] at hyo_abs hD_eq hR_val; split_ifs <;> omega
    let uB : ℕ := uB_Z.toNat
    have huBZ : (uB : ℤ) = uB_Z := Int.toNat_of_nonneg (by omega)
    have htB : (B p).toNat = 2 * 2^m + uB := by
      have hB_eqZ : 2 * s + (p.1 - 4 * s) + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0) = 2 * s + uB_Z := by
        dsimp only [uB_Z, a]; ring
      dsimp only [B]; rw [if_neg hR2, hB_eqZ]; omega
    by_cases hregA : |yo| ≤ 28
    · have hyo28 : -28 ≤ yo ∧ yo ≤ 28 := by rw [abs_le] at hregA; exact hregA
      have hex := extract_box28_L2L3 packedWin checkBox28_All_ok a yo (D p) hyo28 hD_12 hD_eq.symm
      dsimp only at hex
      have hR_eq : (a - D p - 1) % 4 = R p := rfl
      rw [hR_eq] at hex
      obtain ⟨hok_dom, hok_w⟩ := hex.1 hR2
      have ha_small : 1 ≤ a ∧ a ≤ 15 := by omega
      have huB17 : uB ≤ 17 := by dsimp only [uB, uB_Z]; split_ifs <;> omega
      apply leaf3_of_step_fn (f := fun st =>
        (!inVLocal (a + st.1) (yo + st.2)) &&
        pwBit packedWin (64 + uB) (128 + (a + st.1)) (64 + (yo + st.2)))
      · intro st hst_mem
        have hst_b := step_bounds hst_mem
        let aq := a + st.1
        let yq := yo + st.2
        have hq_eq : p + st = (4 * s + aq, 2 * s + yq) :=
          Prod.ext (by rw [hp_eq]; dsimp only [aq, Prod.fst_add]; ring)
                   (by rw [hp_eq]; dsimp only [yq, Prod.snd_add]; ring)
        have hV_iff : inVLocal aq yq = true ↔ V (p + st) := by
          unfold inVLocal; rw [decide_eq_true_eq, hq_eq]
          dsimp only [V, D]
          rw [show 4 * s + aq - 4 * s = aq by ring, show 2 * s + yq - 2 * s = yq by ring]
          have : -30 ≤ yq ∧ yq ≤ 30 := by dsimp only [yq]; omega
          exact ⟨fun h => ⟨by omega, by omega, h.1, h.2⟩, fun h => ⟨h.2.2.1, h.2.2.2⟩⟩
        by_cases hv : inVLocal aq yq = true
        · rw [hv, Bool.not_true, Bool.false_and]
          exact iff_of_false (by decide) (fun h => h.2 (hV_iff.mp hv))
        · have hnotV : ¬ V (p + st) := fun h => hv (hV_iff.mpr h)
          simp only [Bool.not_eq_true] at hv
          have hbox_uB := (hok_dom st hst_mem hv).2.2
          unfold box4Bool at hbox_uB
          rw [decide_eq_true_eq] at hbox_uB
          have hsnd := box4_m5_sound hm5 uB aq yq hbox_uB
          rw [hv, Bool.not_false, Bool.true_and,
              pwBit_packedWin (64 + uB) (by omega) (128 + aq) (64 + yq)
                (by dsimp only [aq]; omega) (by dsimp only [yq]; omega),
              KnightPacked.alive, decide_eq_true_eq, ← hsnd, hq_eq, htB]
          rw [hq_eq] at hnotV
          exact ⟨fun h => ⟨h, hnotV⟩, fun h => h.1⟩
      · exact hok_w
    · -- Regime B: 29 <= |yo| <= 2*s - 1
      have hb_abs_lo : 29 ≤ |yo| := by omega
      set bAbs : ℤ := |yo|
      obtain ⟨sgn, hsgn, hyo_sgn⟩ : ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ yo = sgn * bAbs := by
        by_cases h0 : 0 ≤ yo
        · exact ⟨1, Or.inl rfl, by dsimp only [bAbs]; rw [abs_of_nonneg h0, one_mul]⟩
        · exact ⟨-1, Or.inr rfl, by dsimp only [bAbs]; rw [abs_of_neg (by omega), neg_one_mul, neg_neg]⟩
      let r32 : ℕ := (bAbs % 32).toNat
      have hr32_lt : r32 < 32 := by dsimp only [r32]; omega
      set bRep : ℤ := 64 + (r32 : ℤ)
      set k32 : ℤ := (bAbs - bRep) / 32
      have hbAbs_rep : bAbs = bRep + 32 * k32 := by dsimp only [k32, bRep, r32]; omega
      have hm32 := (Bool.and_eq_true_iff.mp (all_range_of checkMod32_All_ok hr32_lt)).1
      have hd_mem : D p ∈ ([1, 2] : List ℤ) := by rcases hD_12 with h | h <;> rw [h] <;> decide
      have h2 := List.all_eq_true.mp hm32 (D p) hd_mem
      clear hm32
      dsimp only at h2
      have hpar_rep : ((bRep + D p) % 2 != 0) = false := by
        have : (bRep + D p) % 2 = 0 := by omega
        rw [this]; decide
      rw [if_neg (by rw [hpar_rep]; decide)] at h2
      set aRep : ℤ := (bRep + D p) / 2
      have ha_rep : a = aRep + 16 * k32 := by dsimp only [aRep] at *; omega
      have hR_rep : (aRep - D p - 1) % 4 = R p := by dsimp only [R, a] at *; omega
      rw [hR_rep, show (R p != 2) = true by exact bne_iff_ne.mpr hR2, if_pos rfl] at h2
      obtain ⟨h12_m, hok_w⟩ := Bool.and_eq_true_iff.mp h2
      clear h2
      have hok_dom := (Bool.and_eq_true_iff.mp h12_m).2
      clear h12_m
      set uBRep : ℤ := aRep + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0)
      have huB_rep : uB_Z = uBRep + 16 * k32 := by dsimp only [uB_Z, uBRep]; omega
      let gRep : Cell → Bool := fun st' =>
        let aq := aRep + st'.1
        let bq := bRep + st'.2
        let dq := 2 * aq - bq
        let mv0 := 2 * uBRep - bq
        (!decide (1 ≤ dq ∧ dq ≤ 2)) && decide (0 ≤ mv0) && tbl1Bit 11 (uBRep % 16).toNat dq mv0.toNat
      let fReal : Cell → Bool := fun st => gRep (st.1, sgn * st.2)
      have hok_real : checkStepWitnesses (R p) (D p) fReal = true := by
        unfold checkStepWitnesses at hok_w ⊢
        obtain ⟨st1', hst1'_mem, h1⟩ := List.any_eq_true.mp hok_w
        obtain ⟨h1a, hR3⟩ := Bool.and_eq_true_iff.mp h1
        obtain ⟨hg1, hR0⟩ := Bool.and_eq_true_iff.mp h1a
        let st1 : Cell := (st1'.1, sgn * st1'.2)
        have hst1_inv : (st1.1, sgn * st1.2) = st1' := by
          dsimp only [st1]; ext; rfl; dsimp only; rcases hsgn with rfl | rfl <;> ring
        refine List.any_eq_true.mpr ⟨st1, sgn_step_mem hsgn hst1'_mem, ?_⟩
        apply Bool.and_eq_true_iff.mpr
        refine ⟨Bool.and_eq_true_iff.mpr ⟨by dsimp only [fReal]; rwa [hst1_inv], ?_⟩, ?_⟩
        · by_cases hr0 : (R p == 0) = true
          · rw [if_pos hr0] at hR0 ⊢
            refine List.all_eq_true.mpr fun st2 hst2_mem => ?_
            have hall2 := List.all_eq_true.mp hR0 (st2.1, sgn * st2.2) (sgn_step_mem hsgn hst2_mem)
            rcases Bool.or_eq_true_iff.mp hall2 with hnf | heq2
            · exact Bool.or_eq_true_iff.mpr (Or.inl hnf)
            · rw [beq_iff_eq] at heq2
              refine Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr ?_))
              have hfst := congrArg Prod.fst heq2
              have hsnd := congrArg Prod.snd heq2
              dsimp only [st1] at hfst hsnd ⊢
              ext; exact hfst; rcases hsgn with rfl | rfl <;> dsimp only at hsnd ⊢ <;> omega
          · rw [if_neg hr0]
        · by_cases hr31 : ((R p == 3) && (D p == 1)) = true
          · rw [if_pos hr31] at hR3 ⊢
            obtain ⟨st2', hst2'_mem, h2'⟩ := List.any_eq_true.mp hR3
            obtain ⟨hg2, hne2⟩ := Bool.and_eq_true_iff.mp h2'
            let st2 : Cell := (st2'.1, sgn * st2'.2)
            have hst2_inv : (st2.1, sgn * st2.2) = st2' := by
              dsimp only [st2]; ext; rfl; dsimp only; rcases hsgn with rfl | rfl <;> ring
            refine List.any_eq_true.mpr ⟨st2, sgn_step_mem hsgn hst2'_mem, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
            · dsimp only [fReal]; rwa [hst2_inv]
            · apply bne_iff_ne.mpr; intro heq
              have : st2' = st1' := by rw [← hst2_inv, ← hst1_inv, heq]
              rw [this, bne_self_eq_false] at hne2; exact Bool.noConfusion hne2
          · rw [if_neg hr31]
      apply leaf3_of_step_fn (f := fReal)
      · intro st hst_mem
        let st' : Cell := (st.1, sgn * st.2)
        have hst'_mem : st' ∈ steps := sgn_step_mem hsgn hst_mem
        have hst'_b := step_bounds hst'_mem
        let aq := a + st.1
        let bq := bAbs + st'.2
        let yq := yo + st.2
        have hyq_sgn : yq = sgn * bq := by
          dsimp only [yq, bq, st']; rw [hyo_sgn]; rcases hsgn with rfl | rfl <;> ring
        have hq_eq : p + st = (4 * s + aq, 2 * s + sgn * bq) :=
          Prod.ext (by rw [hp_eq]; dsimp only [aq, Prod.fst_add]; ring)
                   (by rw [hp_eq]; dsimp only [Prod.snd_add]; rw [← hyq_sgn]; dsimp only [yq]; ring)
        have hbq_b : 27 ≤ bq ∧ bq ≤ 2 * s + 1 := by
          have : bAbs ≤ 2 * s - 1 := by dsimp only [bAbs]; rw [abs_le]; exact ⟨hyo_b.1, hyo_b.2⟩
          dsimp only [bq]; omega
        have habs_yq : |sgn * bq| = bq := by
          rcases hsgn with rfl | rfl
          · rw [one_mul, abs_of_nonneg (by omega)]
          · rw [neg_one_mul, abs_neg, abs_of_nonneg (by omega)]
        set aqRep := aRep + st'.1
        set bqRep := bRep + st'.2
        have haq_rep : aq = aqRep + 16 * k32 := by dsimp only [aq, aqRep, st']; omega
        have hbq_rep : bq = bqRep + 32 * k32 := by dsimp only [bq, bqRep]; omega
        have hdq_eq : 2 * aqRep - bqRep = 2 * aq - bq := by omega
        have hmv0_eq : 2 * uBRep - bqRep = 2 * (uB : ℤ) - bq := by omega
        have hum_eq : (uBRep % 16).toNat = uB % 16 := by omega
        have huB_lt : uB < 2^m := by
          have : (uB : ℤ) < (2 : ℤ)^m := by rw [huBZ, ← hs_def]; omega
          exact_mod_cast this
        have hV_iff : V (p + st) ↔ (bq < 2 * s ∧ 1 ≤ 2 * aq - bq ∧ 2 * aq - bq ≤ 2) := by
          rw [hq_eq]; dsimp only [V, D]
          rw [show 4 * s + aq - 4 * s = aq by ring, show 2 * s + sgn * bq - 2 * s = sgn * bq by ring, habs_yq]
          constructor
          · intro h; refine ⟨?_, h.2.2.1, h.2.2.2⟩
            rcases hsgn with rfl | rfl <;> omega
          · intro h; refine ⟨?_, ?_, h.2.1, h.2.2⟩ <;> (rcases hsgn with rfl | rfl <;> omega)
        dsimp only [fReal, gRep]
        by_cases hmv_neg : 2 * (uB : ℤ) - bq < 0
        · rw [decide_eq_false (by omega : ¬ (0 ≤ 2 * uBRep - bqRep)), Bool.and_false, Bool.false_and]
          refine iff_of_false (by decide) fun ⟨hg_mem, _⟩ => ?_
          rw [hq_eq, htB] at hg_mem
          exact regimeB_dead_gt hm5 uB huB_lt sgn aq bq hsgn (by omega) (by omega) (by omega) hg_mem
        · have hbq_lt2s : bq < 2 * s := by omega
          by_cases hdq12 : 1 ≤ 2 * aq - bq ∧ 2 * aq - bq ≤ 2
          · rw [decide_eq_true (by rwa [hdq_eq] : 1 ≤ 2 * aqRep - bqRep ∧ 2 * aqRep - bqRep ≤ 2),
                Bool.not_true, Bool.false_and, Bool.false_and]
            exact iff_of_false (by decide) fun ⟨_, hnV⟩ => hnV (hV_iff.mpr ⟨hbq_lt2s, hdq12.1, hdq12.2⟩)
          · have hdom_st := List.all_eq_true.mp hok_dom st' hst'_mem
            rw [if_neg (by rwa [hdq_eq]), if_neg (by omega : ¬ (2 * uBRep - bqRep < 0)),
                decide_eq_true_eq] at hdom_st
            rw [decide_eq_false (by rwa [hdq_eq]), Bool.not_false,
                decide_eq_true (by omega : 0 ≤ 2 * uBRep - bqRep), Bool.true_and, Bool.true_and,
                hum_eq, hdq_eq, hmv0_eq]
            have hiff := regimeB_tbl1_iff hm5 uB (by omega) sgn aq bq hsgn
              (by omega) hbq_lt2s (by omega) (by omega) (by omega)
            rw [hq_eq, htB, hiff]
            have hnV : ¬ V (p + st) := fun hV => hdq12 ⟨(hV_iff.mp hV).2.1, (hV_iff.mp hV).2.2⟩
            rw [hq_eq] at hnV
            exact ⟨fun h => ⟨h, hnV⟩, fun h => h.1⟩
      · exact hok_real

/-! ### Full `3*s` 7-Level Closed-Form Occupancy (`horiz_3s_up_occ` & `horiz_3s_down_occ`) -/

private lemma reconstruct_band12 (V : ℤ × ℤ → Prop) (D R B : ℤ × ℤ → ℤ) (T : ℤ)
    (init : ¬ V (0,0))
    (endtime : ∀ p, V p → R p = 2 → B p = T)
    (inside : ∀ p, V p → ∀ q ∈ nbrs p, V q → R q = 0 →
      R p ≠ 0 ∧ B p ≤ B q + 1)
    (pair : ∀ p, V p → R p ≠ 0 → R p ≠ 2 →
      (R p = 3 ∧ D p = 1) ∨ ∃ z ∈ nbrs p, V z ∧ R z = 0 ∧ B z < B p)
    (early : ∀ p, V p → ∀ q ∈ nbrs p, q ∈ gen (B p-1).toNat → V q)
    (contact : ∀ p, V p → R p ≠ 2 →
      let ext := fun q => q ∈ nbrs p ∧ q ∈ gen (B p).toNat ∧ ¬ V q
      ∃ q, ext q ∧ (R p = 0 → ∀ z, ext z → z = q) ∧
        (R p = 3 ∧ D p = 1 → ∃ z, ext z ∧ z ≠ q))
    (pos : ∀ p, V p → 0 ≤ B p)
    (t : ℕ) (ht : (t:ℤ) ≤ T) :
    ∀ p, V p → (p ∈ gen t ↔ R p = 0 ∧ B p < t) := by
  induction t with
  | zero =>
    intro p vp
    have ne : p ≠ (0,0) := fun e => init (e ▸ vp)
    have := pos p vp
    simp [gen, ne, not_lt.mpr this]
  | succ t ih =>
    have prev := ih (by omega)
    intro p vp
    rw [KnightBits.birth_iff, prev p vp]
    have pb := pos p vp
    have active (card : ((nbrs p).filter fun q => q ∈ gen t).card = 1) :
        B p ≤ t := by
      obtain ⟨q, eq⟩ := Finset.card_eq_one.mp card
      obtain ⟨adj, live⟩ := Finset.mem_filter.mp (eq.symm ▸ Finset.mem_singleton_self q :
        q ∈ (nbrs p).filter fun z => z ∈ gen t)
      by_contra! lt
      have v := early p vp q adj (KnightBits.gen_le (by omega : t ≤ (B p-1).toNat) live)
      have both := (prev q v).mp live
      have := (inside p vp q adj v both.1).2
      omega
    constructor
    · rintro (⟨a, b⟩ | card)
      · exact ⟨a, by omega⟩
      have le := active card
      refine ⟨?_, by omega⟩
      by_contra ne
      have ne' : R p ≠ 2 := by
        intro h; have := endtime p vp h; omega
      obtain ⟨q, ⟨adj, live, out⟩, _, twice⟩ := contact p vp ne'
      have past : (B p).toNat ≤ t := by omega
      have only (z : ℤ × ℤ) (edge : z ∈ nbrs p) (on' : z ∈ gen t) : z = q := by
        obtain ⟨u, eq⟩ := Finset.card_eq_one.mp card
        have a := Finset.mem_filter.mpr (And.intro edge on')
        have b := Finset.mem_filter.mpr (And.intro adj (KnightBits.gen_le past live))
        rw [eq, Finset.mem_singleton] at a b
        exact a.trans b.symm
      rcases pair p vp ne ne' with double | ⟨z, edge, vz, r, lt⟩
      · obtain ⟨z, ⟨edge, on', _⟩, diff⟩ := twice double
        exact diff (only z edge (KnightBits.gen_le past on'))
      · exact out ((only z edge ((prev z vz).mpr ⟨r, by omega⟩)) ▸ vz)
    · rintro ⟨hit, lt⟩
      by_cases earlier : B p < t
      · exact Or.inl ⟨hit, earlier⟩
      have at' : (B p).toNat = t := by omega
      obtain ⟨q, ⟨adj, live, _⟩, uniq, _⟩ := contact p vp (by omega)
      rw [at'] at live
      refine Or.inr (Finset.card_eq_one.mpr ⟨q, ?_⟩)
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨edge, lit⟩
        apply uniq hit
        refine ⟨edge, by rwa [at'], ?_⟩
        intro vz
        exact (inside p vp z edge vz ((prev z vz).mp lit).1).1 hit
      · rintro rfl
        exact ⟨adj, live⟩

private lemma band12_at_3s {m : ℕ} (hm : 4 ≤ m) (a b : ℤ)
    (hb0 : 0 < b) (hblt : b < 2 * (2 : ℤ)^m)
    (hd12 : 2 * a - b = 1 ∨ 2 * a - b = 2) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (3 * 2^m)) ↔ stripOccProp m a b := by
  let s : ℤ := (2 : ℤ)^m
  let D := fun p : ℤ × ℤ => 2 * (p.1 - 4 * s) - |p.2 - 2 * s|
  let V := fun p : ℤ × ℤ => 0 < p.2 ∧ p.2 < 4 * s ∧ 1 ≤ D p ∧ D p ≤ 2
  let R := fun p : ℤ × ℤ => (p.1 - 4 * s - D p - 1) % 4
  let B := fun p : ℤ × ℤ => if R p = 2 then 3 * s else
    2 * s + (p.1 - 4 * s) + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0)
  have hs : 16 ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have div : s % 4 = 0 := by
    have d : (2 : ℤ)^2 ∣ (2 : ℤ)^m := pow_dvd_pow 2 (by omega)
    dsimp only [s]; norm_num at d; exact Int.emod_eq_zero_of_dvd d
  have init : ¬ V (0, 0) := by simp [V]
  have endtime (p) (_ : V p) (e : R p = 2) : B p = 3 * s := by simp only [B, if_pos e]
  have pos (p) (vp : V p) : 0 ≤ B p := by
    have v := vp.2.2
    have ha1 : 1 ≤ p.1 - 4 * s := by
      have : 1 ≤ 2 * (p.1 - 4 * s) - |p.2 - 2 * s| := v.1
      have := abs_nonneg (p.2 - 2 * s)
      omega
    unfold B; split_ifs <;> omega
  have inside (p) (vp : V p) (q) (adj : q ∈ nbrs p) (vq : V q) (zero : R q = 0) :
      R p ≠ 0 ∧ B p ≤ B q + 1 := by
    have geom : D q = D p ∧ (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1) := by
      rw [mem_nbrs'] at adj
      simp only [V, D, abs_eq_max_neg] at vp vq ⊢
      rcases adj with h|h|h|h|h|h|h|h <;> omega
    have rp : R p = 1 ∨ R p = 3 := by unfold R at zero ⊢; omega
    have bq : B q = 2 * s + (q.1 - 4 * s) + 1 - D q := by simp [B, zero]
    have step : R p = 3 → p.1 + 1 = q.1 := by unfold R at zero ⊢; omega
    rw [bq]; unfold B; split_ifs <;> omega
  have pair (p) (vp : V p) (ne : R p ≠ 0) (ne' : R p ≠ 2) :
      (R p = 3 ∧ D p = 1) ∨ ∃ z ∈ nbrs p, V z ∧ R z = 0 ∧ B z < B p := by
    have vp' := vp
    unfold V at vp'
    have r : R p = 1 ∨ R p = 3 := by unfold R at ne ne' ⊢; omega
    have ha_b : 1 ≤ p.1 - 4 * s ∧ p.1 - 4 * s ≤ s := by
      have d : D p = 2 * (p.1 - 4 * s) - |p.2 - 2 * s| := rfl
      rw [abs_eq_max_neg] at d; omega
    rcases r with one | three
    · right
      let z := (p.1 - 1, if p.2 ≤ 2 * s then p.2 + 2 else p.2 - 2)
      have step : z ∈ nbrs p := by rw [mem_nbrs']; simp only [z]; split <;> omega
      have away : 3 ≤ p.1 - 4 * s := by unfold R at one; omega
      have geom : 0 < z.2 ∧ z.2 < 4 * s ∧ D z = D p := by
        simp only [V, D, z, abs_eq_max_neg] at vp ⊢; split <;> omega
      have zero : R z = 0 := by have zx : z.1 = p.1 - 1 := rfl; unfold R at one ⊢; omega
      have live : V z := ⟨geom.1, geom.2.1, by rw [geom.2.2]; exact vp'.2.2⟩
      refine ⟨z, step, live, zero, ?_⟩
      have zx : z.1 = p.1 - 1 := rfl
      simp [B, one, zero, geom.2.2, zx]
    · rcases eq_or_ne (D p) 1 with d | d
      · exact Or.inl ⟨three, d⟩
      right
      have depth : D p = 2 := by omega
      have bound : p.1 - 4 * s ≤ s - 2 := by unfold R at three; omega
      let z := (p.1 + 1, if p.2 ≤ 2 * s then p.2 - 2 else p.2 + 2)
      have step : z ∈ nbrs p := by rw [mem_nbrs']; simp only [z]; split <;> omega
      have geom : 0 < z.2 ∧ z.2 < 4 * s ∧ D z = D p := by
        simp only [V, D, z, abs_eq_max_neg] at vp depth ⊢; split <;> omega
      have zero : R z = 0 := by have zx : z.1 = p.1 + 1 := rfl; unfold R at three ⊢; omega
      have live : V z := ⟨geom.1, geom.2.1, by rw [geom.2.2]; exact vp'.2.2⟩
      refine ⟨z, step, live, zero, ?_⟩
      have zx : z.1 = p.1 + 1 := rfl
      simp [B, three, zero, geom.2.2, depth, zx]; omega
  have hDp : D (4 * s + a, 2 * s - b) = 2 * a - b := by
    dsimp only [D]; rw [show 4 * s + a - 4 * s = a by ring, show 2 * s - b - 2 * s = -b by ring,
      abs_neg, abs_of_pos hb0]
  have hVp : V (4 * s + a, 2 * s - b) := by
    refine ⟨by dsimp only [s] at *; omega, by dsimp only [s] at *; omega, ?_, ?_⟩ <;>
      (rw [hDp]; omega)
  have hcast3 : ((3 * 2^m : ℕ) : ℤ) = 3 * s := by push_cast; rfl
  have hrec := reconstruct_band12 V D R B (3 * s) init endtime inside pair
    (leaf2_proof m hm) (leaf3_proof m hm) pos (3 * 2^m) (by rw [hcast3])
    (4 * s + a, 2 * s - b) hVp
  rw [hrec, hcast3]
  have hRp : R (4 * s + a, 2 * s - b) = (a - (2 * a - b) - 1) % 4 := by
    dsimp only [R]; rw [hDp, show 4 * s + a - 4 * s = a by ring]
  have hBp : R (4 * s + a, 2 * s - b) = 0 → B (4 * s + a, 2 * s - b) = 2 * s + a + 1 - (2 * a - b) := by
    intro hr0; dsimp only [B]; rw [if_neg (by omega), if_neg (by omega), hDp,
      show 4 * s + a - 4 * s = a by ring, add_zero]
  unfold stripOccProp
  constructor
  · rintro ⟨hr0, hlt⟩
    rw [hBp hr0] at hlt
    rw [hRp] at hr0
    refine ⟨by dsimp only [s] at *; omega, ?_⟩
    rcases hd12 with hd1 | hd2
    · exact Or.inr (Or.inl ⟨hd1, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hd2, by omega⟩))
  · rintro ⟨_, hcases⟩
    have hr0 : R (4 * s + a, 2 * s - b) = 0 := by
      rw [hRp]
      rcases hcases with h0 | ⟨h1, hm4'⟩ | ⟨h2, hm4'⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩ <;> omega
    refine ⟨hr0, ?_⟩
    rw [hBp hr0]
    dsimp only [s] at div hblt ⊢
    rw [hRp] at hr0
    rcases hd12 with hd1 | hd2 <;> omega

theorem horiz_3s_up_occ {m : ℕ} (hm : 4 ≤ m) (a b : ℤ)
    (hb0 : 0 < b) (hblt : b < 2 * (2 : ℤ)^m)
    (hw0 : 0 ≤ 2 * a - b) (hw6 : 2 * a - b ≤ 6) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (3 * 2^m)) ↔ stripOccProp m a b := by
  by_cases hsum : 3 * (2 : ℤ)^m < a + b
  · refine iff_of_false ?_ (fun h => by unfold stripOccProp at h; omega)
    intro hmem
    have hsb := KnightBits.sum_bound hmem
    push_cast at hsb; omega
  · have hg1 : Gates (2^(m + 1)) := KnightGate.gates (by omega) KnightGate.sound
    have hpowN : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
    have hpowZ : ((2^(m + 1) : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; rw [pow_succ]; ring
    have hcopy := KnightUnguarded.copy_lt (n := m + 1) (by omega) hg1 (2^m)
      (by rw [← hpowN]; have hpos : 0 < 2^m := Nat.two_pow_pos m; omega) (a, b)
      (by dsimp only; omega) (by dsimp only; omega)
    unfold Agree at hcopy
    have htip : (a, b) + tip (2^(m + 1)) = (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) := by
      unfold tip; rw [hpowZ]
      exact Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
    rw [htip, ← hpowN, show 2 * 2^m + 2^m = 3 * 2^m by omega] at hcopy
    rw [← hcopy, KnightStripOcc.strip_point hm hb0 hblt hw0 hw6 (by omega)]
    unfold stripOccProp
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private lemma horiz_3s_down_regB {m : ℕ} (hm5 : 5 ≤ m) (a b : ℤ)
    (hb29 : 29 ≤ b) (hblt : b < 2 * (2 : ℤ)^m)
    (hsum : ¬ (3 * (2 : ℤ)^m < a + b))
    (hd12 : ¬ (2 * a - b = 1 ∨ 2 * a - b = 2))
    (hd_rest : (2 * a - b) ∈ ([0, 3, 4, 5, 6] : List ℤ)) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (3 * 2^m)) ↔ stripOccProp m a b := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have hs32_dvd : (32 : ℤ) ∣ (2 : ℤ)^m := pow_dvd_pow 2 hm5
  have hs32_mod : ((2 : ℤ)^m) % 32 = 0 := Int.emod_eq_zero_of_dvd hs32_dvd
  let r32 : ℕ := (b % 32).toNat
  have hr32_lt : r32 < 32 := by dsimp only [r32]; omega
  set bRep : ℤ := 64 + (r32 : ℤ)
  set k32 : ℤ := (b - bRep) / 32
  have hb_rep : b = bRep + 32 * k32 := by dsimp only [k32, bRep, r32]; omega
  have hm32 := (Bool.and_eq_true_iff.mp (all_range_of checkMod32_All_ok hr32_lt)).2
  have h1 := List.all_eq_true.mp hm32 (2 * a - b) hd_rest
  clear hm32
  dsimp only at h1
  have hpar_rep : ((bRep + (2 * a - b)) % 2 != 0) = false := by
    have : (bRep + (2 * a - b)) % 2 = 0 := by omega
    rw [this]; decide
  rw [if_neg (by rw [hpar_rep]; decide)] at h1
  set aRep : ℤ := (bRep + (2 * a - b)) / 2
  have ha_rep : a = aRep + 16 * k32 := by dsimp only [aRep]; omega
  obtain ⟨hok_dir, hok_lk⟩ := Bool.and_eq_true_iff.mp h1
  clear h1
  have h32N : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
  have hexp_iff : (if (2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2) then false
      else occPeriodBool (2 * a - b) aRep) = true ↔ stripOccProp m a b := by
    unfold occPeriodBool stripOccProp
    have hmod2 : aRep % 2 = a % 2 := by omega
    have hmod4 : aRep % 4 = a % 4 := by omega
    have hmod8 : aRep % 8 = a % 8 := by omega
    by_cases h42 : 2 * a - b = 4 ∧ 2 * (2 : ℤ)^m - b = 2
    · have hc : ((2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2)) = true := by
        rw [beq_iff_eq.mpr h42.1, beq_iff_eq.mpr h42.2]; rfl
      rw [if_pos hc]
      exact iff_of_false (by decide) (fun ⟨_, hc2⟩ => by
        rcases hc2 with h|h|h|h|⟨_, _, hle⟩|h|h <;> omega)
    · have hc : ((2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2)) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        exact not_and_or.mp h42
      rw [if_neg (by rw [hc]; decide), decide_eq_true_eq, hmod2, hmod4, hmod8]
      constructor
      · intro hp; refine ⟨by omega, ?_⟩
        rcases hp with h0 | h3 | ⟨h4a, h4b⟩ | h5 | h6
        · exact Or.inl h0
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4a, h4b, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
      · intro ⟨_, hp⟩
        rcases hp with h0 | h1' | h2' | h3 | ⟨h4a, h4b, _⟩ | h5 | h6
        · exact Or.inl h0
        · exfalso; exact hd12 (Or.inl h1'.1)
        · exfalso; exact hd12 (Or.inr h2'.1)
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (Or.inl ⟨h4a, h4b⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h6)))
  by_cases hmv_small : 2 * (2 : ℤ)^m - b ≤ 5
  · clear hok_lk
    let mvEnd : ℕ := (2 * (2 : ℤ)^m - b).toNat
    have hmv_lt6 : mvEnd < 6 := by dsimp only [mvEnd]; omega
    have hd_ok := all_range_of hok_dir hmv_lt6
    clear hok_dir
    have hmod0 : ((bRep + (mvEnd : ℤ)) % 32 == 0) = true := by
      apply beq_iff_eq.mpr; dsimp only [mvEnd] at *; omega
    rw [if_pos hmod0, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_ok
    have hum0 : (2^m) % 16 = 0 := by
      have : 16 ∣ 2^m := pow_dvd_pow 2 (by omega : 4 ≤ m)
      omega
    have hiff := tbl1_down2 hm5 (2^m) le_rfl a b (by omega) (by omega)
      (by push_cast; omega) (by push_cast; omega)
      (by push_cast; dsimp only [mvEnd] at hd_ok; omega) (fun _ h => by omega)
    have hmv_eq : (2 * ((2^m : ℕ) : ℤ) - b).toNat = mvEnd := by push_cast; rfl
    have h3_false : ¬ (3 * (mvEnd : ℤ) < 2 * a - b) := by dsimp only [mvEnd]; omega
    have hcond42 : ((2 * a - b == 4) && (mvEnd == 2)) =
        ((2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2)) := by
      congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; dsimp only [mvEnd]; omega
    have hd_ok2 : tbl1Bit 11 0 (2 * a - b) mvEnd =
        (if (2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2) then false else occPeriodBool (2 * a - b) aRep) := by
      have h := hd_ok.2
      rw [hcond42] at h
      by_cases hc : ((2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2)) = true
      · rw [if_pos hc] at h ⊢; exact h
      · rw [if_neg hc] at h ⊢; rwa [if_neg h3_false] at h
    rw [show 3 * 2^m = 2 * 2^m + 2^m by omega, hiff, hum0, hmv_eq, hd_ok2]
    exact hexp_iff
  · clear hok_dir
    have hnot42 : ((2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2)) = false := by
      apply Bool.and_eq_false_iff.mpr; right; apply beq_eq_false_iff_ne.mpr; omega
    rw [hnot42, if_neg (by decide)] at hexp_iff
    obtain ⟨dmv, hdmv7, hlk⟩ := any_range_of hok_lk
    clear hok_lk
    by_cases hpar_lk : ((bRep + (dmv : ℤ)) % 2 != 0) = true
    · rw [if_pos hpar_lk] at hlk; exact Bool.noConfusion hlk
    rw [if_neg hpar_lk] at hlk
    obtain ⟨h12_lk, hlock_lk⟩ := Bool.and_eq_true_iff.mp hlk
    clear hlk
    obtain ⟨hdlo_lk, hval_lk⟩ := Bool.and_eq_true_iff.mp h12_lk
    clear h12_lk
    rw [decide_eq_true_eq] at hdlo_lk
    rw [beq_iff_eq] at hval_lk
    set uLk : ℕ := ((b + (dmv : ℤ)) / 2).toNat
    have huLk_Z : (uLk : ℤ) = (b + (dmv : ℤ)) / 2 := Int.toNat_of_nonneg (by omega)
    have hb_dmv_ev : (b + (dmv : ℤ)) % 2 = 0 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hpar_lk; omega
    have huLk_le : uLk ≤ 2^m := by
      have : (uLk : ℤ) ≤ (2 : ℤ)^m := by omega
      exact_mod_cast this
    have huLk_pos : 1 ≤ uLk := by omega
    have hum_lk : uLk % 16 = (((bRep + (dmv : ℤ)) / 2) % 16).toNat := by omega
    have hum_lk1 : (uLk - 1) % 16 = ((((bRep + (dmv : ℤ)) / 2) - 1) % 16).toNat := by omega
    have hmv_lk : (2 * (uLk : ℤ) - b).toNat = dmv := by omega
    have hiff_lk := tbl1_down2 hm5 uLk huLk_le a b (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun _ h => by omega)
    rw [hum_lk, hmv_lk, hval_lk] at hiff_lk
    clear hval_lk
    have hlocked : Locked (2 * 2^m + uLk) (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) := by
      rcases Bool.or_eq_true_iff.mp hlock_lk with hexp | hnb
      · exact Or.inl (hiff_lk.mpr hexp)
      · clear hlock_lk
        obtain ⟨dst, hdst_mem, hdst_ok⟩ := List.any_eq_true.mp hnb
        clear hnb
        obtain ⟨hdst_dom, hdst_live⟩ := Bool.and_eq_true_iff.mp hdst_ok
        clear hdst_ok
        rw [decide_eq_true_eq] at hdst_dom
        have hdst_b := step_bounds hdst_mem
        let dst_real : Cell := (dst.1, (-1 : ℤ) * dst.2)
        have hdst_real_mem : dst_real ∈ steps := sgn_step_mem (Or.inr rfl) hdst_mem
        have hiff_nb := tbl1_down2 hm5 (uLk - 1) (by omega) (a + dst.1) (b + dst.2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ h => by omega)
        have hdq_eq : 2 * (a + dst.1) - (b + dst.2) = 2 * (aRep + dst.1) - (bRep + dst.2) := by omega
        have hmvq_eq : (2 * ((uLk - 1 : ℕ) : ℤ) - (b + dst.2)).toNat =
            (2 * (((bRep + (dmv : ℤ)) / 2) - 1) - (bRep + dst.2)).toNat := by omega
        rw [hum_lk1, hdq_eq, hmvq_eq, hdst_live] at hiff_nb
        clear hdst_live
        have hlive_nb : (4 * (2 : ℤ)^m + (a + dst.1), 2 * (2 : ℤ)^m - (b + dst.2)) ∈ gen (2 * 2^m + (uLk - 1)) :=
          hiff_nb.mpr rfl
        clear hiff_nb
        refine Or.inr ⟨(4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) + dst_real, ?_, ?_⟩
        · rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]; exact ⟨dst_real, hdst_real_mem, rfl⟩
        · rw [Nat.add_sub_assoc huLk_pos (2 * 2^m)]
          have hpt_eq : (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) + dst_real =
              (4 * (2 : ℤ)^m + (a + dst.1), 2 * (2 : ℤ)^m - (b + dst.2)) :=
            Prod.ext (by dsimp only [dst_real, Prod.fst_add]; ring)
                     (by dsimp only [dst_real, Prod.snd_add]; ring)
          rwa [hpt_eq]
    have ht_end : 3 * 2^m = 2 * 2^m + 2^m := by omega
    rw [ht_end,
        KnightSettle.stable (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans huLk_pos (Nat.le_add_left uLk _)))
          (Nat.add_le_add_left huLk_le _) hlocked,
        hiff_lk]
    exact hexp_iff

theorem horiz_3s_down_occ {m : ℕ} (hm : 4 ≤ m) (a b : ℤ)
    (hb0 : 0 < b) (hblt : b < 2 * (2 : ℤ)^m)
    (hw0 : 0 ≤ 2 * a - b) (hw6 : 2 * a - b ≤ 6) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (3 * 2^m)) ↔ stripOccProp m a b := by
  by_cases hm4 : m = 4
  · subst hm4
    norm_num at hblt ⊢
    have hdn := extract_horiz3s_m4 packedWin checkHoriz3s_m4_ok a b hb0 hblt hw0 hw6
    rw [pwBit_packedWin 48 (by decide) (64 + a) (32 - b) (by omega) (by omega)] at hdn
    have halive : (KnightPacked.alive 48 (64 + a, 32 - b) = true) ↔ ((64 + a, 32 - b) ∈ gen 48) := by
      simp [KnightPacked.alive]
    rw [← halive, hdn]
    unfold occBoolMod stripOccProp
    norm_num
  · have hm5 : 5 ≤ m := by omega
    have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
    by_cases hsum : 3 * (2 : ℤ)^m < a + b
    · refine iff_of_false ?_ (fun h => by unfold stripOccProp at h; omega)
      rw [show 3 * 2^m = 2 * 2^m + 2^m by omega]
      exact diamond_2s_empty (m := m) (by omega) (2^m) a (2 * (2 : ℤ)^m - b) (by omega)
        (by rw [abs_of_nonneg (by omega)]; push_cast; omega)
    by_cases hd12 : 2 * a - b = 1 ∨ 2 * a - b = 2
    · exact band12_at_3s hm a b hb0 hblt hd12
    have hd_rest : (2 * a - b) ∈ ([0, 3, 4, 5, 6] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    by_cases hregA : b ≤ 28
    · obtain ⟨k, hk23, hb1, hval1, hlock1⟩ :=
        extract_box28_occ packedWin checkBox28_All_ok a b (by omega) hregA hd_rest
      set uLk := k + 1
      unfold box4Bool at hb1
      rw [decide_eq_true_eq] at hb1
      have hsnd1 := box4_m5_sound hm5 uLk a (-b) hb1
      rw [show 2 * (2 : ℤ)^m + -b = 2 * (2 : ℤ)^m - b by ring,
          show 64 + -b = 64 - b by ring] at hsnd1
      have ha_small : 1 ≤ a ∧ a ≤ 17 := by omega
      rw [pwBit_packedWin (64 + uLk) (by omega) (128 + a) (64 - b) (by omega) (by omega)] at hval1
      have hmem_uLk : ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (2 * 2^m + uLk)) ↔
          occBoolMod 32 a b = true := by
        rw [hsnd1]; simpa [KnightPacked.alive] using Bool.eq_iff_iff.mp hval1
      have hlocked : Locked (2 * 2^m + uLk) (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) := by
        rcases hlock1 with hexp | ⟨dst, hdst_mem, hb2, hlive2⟩
        · exact Or.inl (hmem_uLk.mpr hexp)
        · have hdst_b := step_bounds hdst_mem
          unfold box4Bool at hb2
          rw [decide_eq_true_eq] at hb2
          have hsnd2 := box4_m5_sound hm5 (uLk - 1) (a + dst.1) (-b + dst.2) hb2
          rw [pwBit_packedWin (64 + (uLk - 1)) (by omega) (128 + a + dst.1) (64 - b + dst.2)
              (by omega) (by omega)] at hlive2
          have hmem2 : (4 * (2 : ℤ)^m + (a + dst.1), 2 * (2 : ℤ)^m + (-b + dst.2)) ∈ gen (2 * 2^m + (uLk - 1)) := by
            rw [KnightPacked.alive, decide_eq_true_eq,
                show 128 + a + dst.1 = 128 + (a + dst.1) by ring,
                show 64 - b + dst.2 = 64 + (-b + dst.2) by ring] at hlive2
            exact hsnd2.mpr hlive2
          refine Or.inr ⟨(4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) + dst, ?_, ?_⟩
          · rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]; exact ⟨dst, hdst_mem, rfl⟩
          · rw [show (2 * 2^m + uLk) - 1 = 2 * 2^m + (uLk - 1) by omega]
            have hpt_eq : (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) + dst =
                (4 * (2 : ℤ)^m + (a + dst.1), 2 * (2 : ℤ)^m + (-b + dst.2)) :=
              Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
            rwa [hpt_eq]
      have h32N : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
      rw [show 3 * 2^m = 2 * 2^m + 2^m by omega,
          KnightSettle.stable (by omega) (by omega : 2 * 2^m + uLk ≤ 2 * 2^m + 2^m) hlocked,
          hmem_uLk]
      unfold occBoolMod stripOccProp
      rw [decide_eq_true_eq]
      constructor
      · intro h; refine ⟨by omega, ?_⟩
        rcases h.2 with h0 | h1' | h2' | h3' | ⟨h4a, h4b, _⟩ | h5' | h6'
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1')
        · exact Or.inr (Or.inr (Or.inl h2'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4a, h4b, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6')))))
      · intro h; refine ⟨by omega, ?_⟩
        rcases h.2 with h0 | h1' | h2' | h3' | ⟨h4a, h4b, _⟩ | h5' | h6'
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1')
        · exact Or.inr (Or.inr (Or.inl h2'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4a, h4b, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6')))))
    · exact horiz_3s_down_regB hm5 a b (by omega) hblt hsum hd12 hd_rest

end KnightHorizBox


namespace KnightLeaf4

open Finset KnightBits KnightPascal KnightStrip KnightCopy KnightGate KnightSettle
open KnightUnguarded KnightPacked KnightDiamond KnightSectorAnalytic KnightSectorData KnightSectorProofs
open KnightHorizBox
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

/-! ## Section 1: `packedWin128` (`t ≤ 128`) and Base Case `m = 4` (`t = 112`) -/

def packedWin128 : List ℕ := buildPackedAux 128 (KnightPacked.packed 0)

lemma packedWin128_get (t : ℕ) (ht : t ≤ 128) :
    packedWin128.getD t 0 = KnightPacked.packed t := by
  unfold packedWin128
  simpa using buildPackedAux_getD 128 0 t ht

lemma pwBit_packedWin128 (t : ℕ) (ht : t ≤ 128) (x y : ℤ)
    (hx : x + 2 * (t : ℤ) ≤ 800 ∧ -x + 2 * (t : ℤ) ≤ 800)
    (hy : y + 2 * (t : ℤ) ≤ 800 ∧ -y + 2 * (t : ℤ) ≤ 800) :
    pwBit packedWin128 t x y = KnightPacked.alive t (x, y) := by
  unfold pwBit
  rw [packedWin128_get t ht]
  exact KnightPacked.readPacked t x y hx hy

lemma mem_gen_iff_pwBit128 (t : ℕ) (ht : t ≤ 128) (x y : ℤ)
    (hx : x + 2 * (t : ℤ) ≤ 800 ∧ -x + 2 * (t : ℤ) ≤ 800)
    (hy : y + 2 * (t : ℤ) ≤ 800 ∧ -y + 2 * (t : ℤ) ≤ 800) :
    ((x, y) ∈ gen t) ↔ pwBit packedWin128 t x y = true := by
  rw [pwBit_packedWin128 t ht x y hx hy]
  simp [KnightPacked.alive]

private lemma l4_step_bounds {st : Cell} (hst : st ∈ steps) :
    -2 ≤ st.1 ∧ st.1 ≤ 2 ∧ -2 ≤ st.2 ∧ st.2 ≤ 2 := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma l4_neg_step_mem {st : Cell} (hst : st ∈ steps) :
    (st.1, -st.2) ∈ steps := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst ⊢
  rcases hst with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private def l4_occBoolMod (s a b : ℤ) : Bool :=
  let d := 2 * a - b
  decide (a + b ≤ 3 * s ∧
    (d = 0 ∨
     (d = 1 ∧ a % 4 = 2) ∨
     (d = 2 ∧ a % 4 = 3) ∨
     (d = 3 ∧ a % 2 = 0) ∨
     (d = 4 ∧ a % 2 = 1 ∧ a ≤ s) ∨
     (d = 5 ∧ a % 2 = 0) ∨
     (d = 6 ∧ (a % 4 = 0 ∨ a % 4 = 1 ∨ a % 8 = 7))))

private def checkLeaf4_m4Aux (pw : List ℕ) : Bool :=
  (List.range 31).all fun ib =>
    let b : ℤ := 1 + (ib : ℤ)
    (List.range 7).all fun id =>
      let d : ℤ := (id : ℤ)
      if (b + d) % 2 != 0 then true
      else
        let a := (b + d) / 2
        pwBit pw 112 (192 + a) (32 - b) == l4_occBoolMod 16 a b

private theorem checkLeaf4_m4_ok : checkLeaf4_m4Aux packedWin128 = true := by decide +kernel

private lemma extract_leaf4_m4 (pw : List ℕ) (hok : checkLeaf4_m4Aux pw = true)
    (a b : ℤ) (hb0 : 0 < b) (hb32 : b < 32) (hw0 : 0 ≤ 2 * a - b) (hw6 : 2 * a - b ≤ 6) :
    pwBit pw 112 (192 + a) (32 - b) = l4_occBoolMod 16 a b := by
  let ib : ℕ := (b - 1).toNat
  let id : ℕ := (2 * a - b).toNat
  have hrow := all_range_of (all_range_of hok (by dsimp only [ib]; omega : ib < 31))
    (by dsimp only [id]; omega : id < 7)
  dsimp only at hrow
  have hb_eq : 1 + (ib : ℤ) = b := by dsimp only [ib]; omega
  have hd_eq : (id : ℤ) = 2 * a - b := Int.toNat_of_nonneg hw0
  rw [hb_eq, hd_eq] at hrow
  have hpar : ((b + (2 * a - b)) % 2 != 0) = false := by
    have : (b + (2 * a - b)) % 2 = 0 := by omega
    rw [this]; decide
  rw [if_neg (by rw [hpar]; decide), show (b + (2 * a - b)) / 2 = a by omega] at hrow
  exact beq_iff_eq.mp hrow

/-! ## Section 2: Conjunct 2 (`horiz_7s_up_occ`) for All `m ≥ 4` -/

theorem horiz_7s_up_occ {m : ℕ} (hm : 4 ≤ m) (a b : ℤ)
    (hb0 : 0 < b) (hblt : b < 2 * (2 : ℤ)^m)
    (hw0 : 0 ≤ 2 * a - b) (hw6 : 2 * a - b ≤ 6) :
    ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (7 * 2^m)) ↔ stripOccProp m a b := by
  have hs16 : (16 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hg2 : Gates (2^(m + 2)) := KnightGate.gates (by omega) KnightGate.sound
  have hpowN : 4 * 2^m = 2^(m + 2) := by rw [pow_succ, pow_succ]; ring
  have hpowZ : ((2^(m + 2) : ℕ) : ℤ) = 4 * (2 : ℤ)^m := by
    push_cast; rw [pow_succ, pow_succ]; ring
  let p : Cell := (4 * (2 : ℤ)^m + a, -(2 * (2 : ℤ)^m - b))
  have hcopy := KnightUnguarded.copy_lt (n := m + 2) (by omega) hg2 (3 * 2^m)
    (by rw [← hpowN]; have := Nat.two_pow_pos m; omega) p
    (by dsimp only [p]; omega) (by dsimp only [p]; omega)
  unfold Agree at hcopy
  have htip : p + tip (2^(m + 2)) = (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) := by
    unfold tip; rw [hpowZ]
    exact Prod.ext (by dsimp only [p, Prod.fst_add]; ring)
                   (by dsimp only [p, Prod.snd_add]; ring)
  rw [htip, ← hpowN, show 4 * 2^m + 3 * 2^m = 7 * 2^m by omega] at hcopy
  rw [← hcopy]
  dsimp only [p]
  rw [gen_ny (3 * 2^m) (4 * (2 : ℤ)^m + a) (2 * (2 : ℤ)^m - b)]
  exact horiz_3s_down_occ hm a b hb0 hblt hw0 hw6

/-! ## Section 3: Analytic Walls Below `(12*s, 2*s)` at `6*2^m + u` -/

lemma diamond_6s_empty {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (a b : ℤ)
    (ha : -4 * (2 : ℤ)^m - 1 ≤ a) (hb : b ≤ 2 * (2 : ℤ)^m)
    (hdiam : 3 * (u : ℤ) < a + b) :
    (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (6 * 2^m + u) := by
  have hpowN : 6 * 2^m + u = 2 * 2^(m + 1) + (2 * 2^m + u) := by rw [pow_succ]; omega
  have hpowZ4 : 4 * (2 : ℤ)^(m + 1) + (4 * (2 : ℤ)^m + a) = 12 * (2 : ℤ)^m + a := by
    rw [pow_succ]; ring
  rw [hpowN, ← hpowZ4]
  apply diamond_2s_empty (m := m + 1) (by omega) (2 * 2^m + u)
    (4 * (2 : ℤ)^m + a) (2 * (2 : ℤ)^m - b) (by omega)
  rw [abs_of_nonneg (by omega), pow_succ]
  push_cast
  omega

private lemma dead_at_6s_sub1 {m : ℕ} (hm : 5 ≤ m) (a b : ℤ)
    (ha : -4 * (2 : ℤ)^m - 1 ≤ a) (hb : b ≤ 2 * (2 : ℤ)^m) (hab : -2 ≤ a + b) :
    (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (6 * 2^m - 1) := by
  have hpow2 : 1 ≤ 2 * 2^m := by have := Nat.two_pow_pos m; omega
  have ht_eq : 6 * 2^m - 1 = 2 * 2^(m + 1) + (2 * 2^m - 1) := by rw [pow_succ]; omega
  have hx_eq : 4 * (2 : ℤ)^(m + 1) + (4 * (2 : ℤ)^m + a) = 12 * (2 : ℤ)^m + a := by
    rw [pow_succ]; ring
  rw [ht_eq, ← hx_eq]
  apply diamond_2s_empty (m := m + 1) (by omega) (2 * 2^m - 1)
    (4 * (2 : ℤ)^m + a) (2 * (2 : ℤ)^m - b) (by omega)
  rw [abs_of_nonneg (by omega), pow_succ, Nat.cast_sub hpow2]
  push_cast
  omega

private lemma dead_at_6s_sub2 {m : ℕ} (hm : 5 ≤ m) (a b : ℤ)
    (ha : -4 * (2 : ℤ)^m - 1 ≤ a) (hb : b ≤ 2 * (2 : ℤ)^m) (hab : -5 ≤ a + b) :
    (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (6 * 2^m - 2) := by
  have hpow2 : 2 ≤ 2 * 2^m := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have ht_eq : 6 * 2^m - 2 = 2 * 2^(m + 1) + (2 * 2^m - 2) := by rw [pow_succ]; omega
  have hx_eq : 4 * (2 : ℤ)^(m + 1) + (4 * (2 : ℤ)^m + a) = 12 * (2 : ℤ)^m + a := by
    rw [pow_succ]; ring
  rw [ht_eq, ← hx_eq]
  apply diamond_2s_empty (m := m + 1) (by omega) (2 * 2^m - 2)
    (4 * (2 : ℤ)^m + a) (2 * (2 : ℤ)^m - b) (by omega)
  rw [abs_of_nonneg (by omega), pow_succ, Nat.cast_sub hpow2]
  push_cast
  omega

lemma facet_2s_lower {n : ℕ} (hn : 4 ≤ n) (u : ℕ) (hu : u < 2^n) (ap bp : ℤ)
    (hap : -1 ≤ ap) (hbp : bp ≤ 2 * (2 : ℤ)^n) (hsum : ap + bp = 3 * (u : ℤ)) :
    ((4 * (2 : ℤ)^n + ap, 2 * (2 : ℤ)^n - bp) ∈ gen (2 * 2^n + u)) ↔
      KnightPascal.Row u (bp - ap) := by
  have hS16 : (16 : ℤ) ≤ (2 : ℤ)^n := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hn
  have hcast2 : ((2 * 2^n : ℕ) : ℤ) = 2 * (2 : ℤ)^n := by push_cast; rfl
  induction u generalizing ap bp with
  | zero =>
    simp only [Nat.add_zero, Nat.cast_zero, mul_zero] at hsum ⊢
    rw [KnightPascal.row_zero]
    by_cases hap0 : ap = 0
    · have hbp0 : bp = 0 := by omega
      subst hap0; subst hbp0
      simp only [add_zero, sub_zero]
      refine iff_of_true ?_ trivial
      have htip := KnightBits.tip_live (2 * 2^n)
      unfold KnightBits.tip at htip
      rw [hcast2, show (2 * (2 * (2 : ℤ)^n), 2 * (2 : ℤ)^n) = (4 * (2 : ℤ)^n, 2 * (2 : ℤ)^n) from
        Prod.ext (by ring) rfl] at htip
      exact htip
    · refine iff_of_false ?_ (by omega)
      by_cases hap1 : 1 ≤ ap
      · intro hmem
        have hext := (KnightBits.extent hmem).2.1
        rw [hcast2] at hext; omega
      · have hap_m1 : ap = -1 ∧ bp = 1 := by omega
        rw [hap_m1.1, hap_m1.2]
        exact lower_2s_empty hn 0 (Nat.zero_le _) (-1) 1 (by decide) (by norm_num) (by omega)
  | succ k ih =>
    have hk1_lt_Z : ((k + 1 : ℕ) : ℤ) < (2 : ℤ)^n := by exact_mod_cast hu
    by_cases hgt : 2 * ((k + 1 : ℕ) : ℤ) < bp
    · refine iff_of_false
        (lower_2s_empty hn (k + 1) (by omega) ap bp hap hgt hbp) ?_
      intro hr
      have hb := hr.bounds
      omega
    · have hap1 : 1 ≤ ap := by push_cast at hsum hgt; omega
      have hbp_hi : bp ≤ 2 * (2 : ℤ)^n - 2 := by push_cast at hgt hk1_lt_Z; omega
      have hold : (4 * (2 : ℤ)^n + ap, 2 * (2 : ℤ)^n - bp) ∉ gen (2 * 2^n + k) :=
        diamond_2s_empty hn k ap (2 * (2 : ℤ)^n - bp) hap
          (by rw [abs_of_nonneg (by omega)]; push_cast at hsum; omega)
      let q1 : Cell := (4 * (2 : ℤ)^n + (ap - 1), 2 * (2 : ℤ)^n - (bp - 2))
      let q2 : Cell := (4 * (2 : ℤ)^n + (ap - 2), 2 * (2 : ℤ)^n - (bp - 1))
      have hq1_n : q1 ∈ nbrs (4 * (2 : ℤ)^n + ap, 2 * (2 : ℤ)^n - bp) := by
        rw [mem_nbrs']; dsimp only [q1]; omega
      have hq2_n : q2 ∈ nbrs (4 * (2 : ℤ)^n + ap, 2 * (2 : ℤ)^n - bp) := by
        rw [mem_nbrs']; dsimp only [q2]; omega
      have hne : q1 ≠ q2 := by
        intro he; have := congrArg Prod.fst he; dsimp only [q1, q2] at this; omega
      have honly : ∀ q ∈ nbrs (4 * (2 : ℤ)^n + ap, 2 * (2 : ℤ)^n - bp),
          q ∈ gen (2 * 2^n + k) → q = q1 ∨ q = q2 := by
        rintro ⟨qx, qy⟩ hqn hqg
        have hstep := (mem_nbrs' (qx, qy) (4 * (2 : ℤ)^n + ap, 2 * (2 : ℤ)^n - bp)).mp hqn
        dsimp only at hstep
        have hkill : 3 * (k : ℤ) < (qx - 4 * (2 : ℤ)^n) + (2 * (2 : ℤ)^n - qy) → False := by
          intro hdiam_q
          have heq : (4 * (2 : ℤ)^n + (qx - 4 * (2 : ℤ)^n), qy) = (qx, qy) :=
            Prod.ext (by ring) rfl
          have hqy0 : 0 ≤ qy := by rcases hstep with h|h|h|h|h|h|h|h <;> omega
          exact diamond_2s_empty hn k (qx - 4 * (2 : ℤ)^n) qy
            (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
            (by rw [abs_of_nonneg hqy0]; omega)
            (by rwa [heq])
        push_cast at hsum
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hkill (by omega)).elim
        · exact (hkill (by omega)).elim
        · left; exact Prod.ext (by dsimp only [q1]; omega) (by dsimp only [q1]; omega)
        · right; exact Prod.ext (by dsimp only [q2]; omega) (by dsimp only [q2]; omega)
        · exact (hkill (by omega)).elim
        · exact (hkill (by omega)).elim
        · exact (hkill (by omega)).elim
        · exact (hkill (by omega)).elim
      rw [show 2 * 2^n + (k + 1) = (2 * 2^n + k) + 1 by omega,
          KnightSectorAnalytic.two_slots hold hq1_n hq2_n hne honly,
          KnightPascal.row_step]
      have h1_iff : q1 ∈ gen (2 * 2^n + k) ↔ KnightPascal.Row k ((bp - ap) - 1) := by
        have := ih (by omega) (ap - 1) (bp - 2) (by omega) (by omega)
          (by push_cast at hsum; omega)
        simpa only [q1, show (bp - 2) - (ap - 1) = (bp - ap) - 1 by ring] using this
      have h2_iff : q2 ∈ gen (2 * 2^n + k) ↔ KnightPascal.Row k ((bp - ap) + 1) := by
        have := ih (by omega) (ap - 2) (bp - 1) (by omega) (by omega)
          (by push_cast at hsum; omega)
        simpa only [q2, show (bp - 1) - (ap - 2) = (bp - ap) + 1 by ring] using this
      rw [h1_iff, h2_iff]

lemma facet_6s_m1 {m : ℕ} (hm : 4 ≤ m) (b : ℤ)
    (hb1 : -1 ≤ b) (hb2 : b ≤ 2 * (2 : ℤ)^m - 2) :
    (12 * (2 : ℤ)^m + (-3 - b), 2 * (2 : ℤ)^m - b) ∈ gen (6 * 2^m - 1) := by
  have hs16 : (16 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hpow2 : 1 ≤ 2 * 2^m := by have := Nat.two_pow_pos m; omega
  have ht_eq : 6 * 2^m - 1 = 2 * 2^(m + 1) + (2 * 2^m - 1) := by rw [pow_succ]; omega
  have hpt_eq : (12 * (2 : ℤ)^m + (-3 - b), 2 * (2 : ℤ)^m - b) =
      (4 * (2 : ℤ)^(m + 1) + (4 * (2 : ℤ)^m - 3 - b),
       2 * (2 : ℤ)^(m + 1) - (2 * (2 : ℤ)^m + b)) := by
    rw [pow_succ]; ext <;> dsimp only <;> ring
  rw [ht_eq, hpt_eq]
  have hf := facet_2s_lower (n := m + 1) (by omega) (2 * 2^m - 1)
    (by rw [pow_succ]; omega) (4 * (2 : ℤ)^m - 3 - b) (2 * (2 : ℤ)^m + b)
    (by omega) (by rw [pow_succ]; omega)
    (by rw [Nat.cast_sub hpow2]; push_cast; ring)
  rw [hf, show 2 * 2^m - 1 = 2^(m + 1) - 1 by rw [pow_succ]; ring,
      KnightPascal.row_full (m + 1)]
  rw [pow_succ]
  exact ⟨by omega, by omega, by omega⟩

private lemma locked_dead_of_two_nbs {t : ℕ} (ht : 1 ≤ t) {p q1 q2 : Cell}
    (hold : p ∉ gen (t - 1)) (hn1 : q1 ∈ nbrs p) (hn2 : q2 ∈ nbrs p) (hne : q1 ≠ q2)
    (hl1 : q1 ∈ gen (t - 1)) (hl2 : q2 ∈ gen (t - 1)) :
    p ∉ gen t ∧ Locked t p := by
  refine ⟨?_, Or.inr ⟨q1, hn1, hl1⟩⟩
  rw [show t = (t - 1) + 1 by omega, KnightBits.birth_iff]
  rintro (h1 | hcard)
  · exact hold h1
  · have hsub : ({q1, q2} : Finset Cell) ⊆ (nbrs p).filter (· ∈ gen (t - 1)) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact Finset.mem_filter.mpr ⟨hn1, hl1⟩
      · rw [Finset.mem_singleton.mp hz2]; exact Finset.mem_filter.mpr ⟨hn2, hl2⟩
    have hc2 : 2 ≤ ((nbrs p).filter (· ∈ gen (t - 1))).card := by
      calc 2 = ({q1, q2} : Finset Cell).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega

lemma perm_dead_6s_m4 {m : ℕ} (hm : 5 ≤ m) (a b : ℤ)
    (hb0 : 0 ≤ b) (hb_hi : b ≤ 2 * (2 : ℤ)^m - 4) (hab : a + b = -4) :
    (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (6 * 2^m) ∧
      Locked (6 * 2^m) (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h6N : 64 ≤ 6 * 2^m := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast6 : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; ring
  have hd2 := dead_at_6s_sub2 hm a b (by omega) (by omega) (by omega)
  have hd1 : (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (6 * 2^m - 1) := by
    rw [show 6 * 2^m - 1 = (6 * 2^m - 2) + 1 by omega,
        mem_succ_iff_of_wrong_par (by
          have : (((6 * 2^m - 2) + 1 : ℕ) : ℤ) = 6 * (2 : ℤ)^m - 1 := by omega
          rw [this]; omega)]
    exact hd2
  let q1 : Cell := (12 * (2 : ℤ)^m + (-3 - (b - 1)), 2 * (2 : ℤ)^m - (b - 1))
  let q2 : Cell := (12 * (2 : ℤ)^m + (-3 - (b + 2)), 2 * (2 : ℤ)^m - (b + 2))
  apply locked_dead_of_two_nbs (by omega) hd1 (q1 := q1) (q2 := q2)
  · rw [mem_nbrs']; dsimp only [q1]; omega
  · rw [mem_nbrs']; dsimp only [q2]; omega
  · intro he; have := congrArg Prod.snd he; dsimp only [q1, q2] at this; omega
  · exact facet_6s_m1 (by omega) (b - 1) (by omega) (by omega)
  · exact facet_6s_m1 (by omega) (b + 2) (by omega) (by omega)

lemma perm_dead_6s_m2 {m : ℕ} (hm : 5 ≤ m) (a b : ℤ)
    (hb1 : 1 ≤ b) (hb_hi : b ≤ 2 * (2 : ℤ)^m - 3) (hab : a + b = -2) :
    (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (6 * 2^m) ∧
      Locked (6 * 2^m) (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h6N : 64 ≤ 6 * 2^m := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hd1 := dead_at_6s_sub1 hm a b (by omega) (by omega) (by omega)
  let q1 : Cell := (12 * (2 : ℤ)^m + (-3 - (b - 2)), 2 * (2 : ℤ)^m - (b - 2))
  let q2 : Cell := (12 * (2 : ℤ)^m + (-3 - (b + 1)), 2 * (2 : ℤ)^m - (b + 1))
  apply locked_dead_of_two_nbs (by omega) hd1 (q1 := q1) (q2 := q2)
  · rw [mem_nbrs']; dsimp only [q1]; omega
  · rw [mem_nbrs']; dsimp only [q2]; omega
  · intro he; have := congrArg Prod.snd he; dsimp only [q1, q2] at this; omega
  · exact facet_6s_m1 (by omega) (b - 2) (by omega) (by omega)
  · exact facet_6s_m1 (by omega) (b + 1) (by omega) (by omega)

lemma perm_dead_6s_0 {m : ℕ} (hm : 5 ≤ m) (a b : ℤ)
    (hb1 : 1 ≤ b) (hb_hi : b ≤ 2 * (2 : ℤ)^m - 2) (hab : a + b = 0) :
    (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (6 * 2^m) ∧
      Locked (6 * 2^m) (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h6N : 64 ≤ 6 * 2^m := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hd1 := dead_at_6s_sub1 hm a b (by omega) (by omega) (by omega)
  let q1 : Cell := (12 * (2 : ℤ)^m + (-3 - (b - 1)), 2 * (2 : ℤ)^m - (b - 1))
  let q2 : Cell := (12 * (2 : ℤ)^m + (-3 - (b - 2)), 2 * (2 : ℤ)^m - (b - 2))
  apply locked_dead_of_two_nbs (by omega) hd1 (q1 := q1) (q2 := q2)
  · rw [mem_nbrs']; dsimp only [q1]; omega
  · rw [mem_nbrs']; dsimp only [q2]; omega
  · intro he; have := congrArg Prod.snd he; dsimp only [q1, q2] at this; omega
  · exact facet_6s_m1 (by omega) (b - 1) (by omega) (by omega)
  · exact facet_6s_m1 (by omega) (b - 2) (by omega) (by omega)

theorem lower_6s_empty {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 2^m) (a b : ℤ)
    (hab : -2 ≤ a + b) (ha_lo : -2 * (2 : ℤ)^m + 10 + 2 * (u : ℤ) ≤ a)
    (hb1 : 2 * (u : ℤ) < b) (hb2 : b ≤ 2 * (2 : ℤ)^m) :
    (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (6 * 2^m + u) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h6N : 64 ≤ 6 * 2^m := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast6 : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; ring
  induction u generalizing a b with
  | zero =>
    simp only [Nat.add_zero, Nat.cast_zero, mul_zero] at ha_lo hb1 ⊢
    by_cases hab_pos : 0 < a + b
    · exact diamond_6s_empty (by omega) 0 a b (by omega) hb2 (by push_cast; exact hab_pos)
    · have hb_le4 : b ≤ 2 * (2 : ℤ)^m - 4 := by omega
      rcases (by omega : a + b = -2 ∨ a + b = -1 ∨ a + b = 0) with hm2 | hm1 | h0
      · exact (perm_dead_6s_m2 hm a b (by omega) (by omega) hm2).1
      · have hd1 := dead_at_6s_sub1 hm a b (by omega) hb2 (by omega)
        rw [show 6 * 2^m = (6 * 2^m - 1) + 1 by omega,
            mem_succ_iff_of_wrong_par (by
              have : (((6 * 2^m - 1) + 1 : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by omega
              rw [this]; omega)]
        exact hd1
      · exact (perm_dead_6s_0 hm a b (by omega) (by omega) h0).1
  | succ v ih =>
    have hv1Z : ((v + 1 : ℕ) : ℤ) = (v : ℤ) + 1 := by push_cast; ring
    by_cases hb_top : b = 2 * (2 : ℤ)^m
    · rw [hb_top, sub_self]
      exact axis_y_dark _ _ (by omega)
    by_cases hab_m2 : a + b = -2
    · have hpd := perm_dead_6s_m2 hm a b (by omega) (by omega) hab_m2
      rw [KnightSettle.stable (by omega : 0 < 6 * 2^m) (Nat.le_add_right _ _) hpd.2]
      exact hpd.1
    by_cases hab_z : a + b = 0
    · have hpd := perm_dead_6s_0 hm a b (by omega) (by omega) hab_z
      rw [KnightSettle.stable (by omega : 0 < 6 * 2^m) (Nat.le_add_right _ _) hpd.2]
      exact hpd.1
    have hold : (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (6 * 2^m + v) :=
      ih (by omega) a b hab (by omega) (by omega) hb2
    rw [show 6 * 2^m + (v + 1) = (6 * 2^m + v) + 1 by omega, KnightBits.birth_iff]
    rintro (h1 | hcard)
    · exact hold h1
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
      obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
      have hstep := (mem_nbrs' q (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)).mp hqn
      dsimp only at hstep
      let aq := q.1 - 12 * (2 : ℤ)^m
      let bq := 2 * (2 : ℤ)^m - q.2
      have hq_eq : (12 * (2 : ℤ)^m + aq, 2 * (2 : ℤ)^m - bq) = q :=
        Prod.ext (by dsimp only [aq]; ring) (by dsimp only [bq]; ring)
      rw [← hq_eq] at hqg
      have haq_lo : -2 * (2 : ℤ)^m + 10 + 2 * (v : ℤ) ≤ aq := by
        dsimp only [aq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega
      have hbq_gt : 2 * (v : ℤ) < bq := by
        dsimp only [bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega
      by_cases hbq_le : bq ≤ 2 * (2 : ℤ)^m
      · by_cases hab_m1 : a + b = -1
        · have hcases_q : aq + bq = -4 ∨ -2 ≤ aq + bq := by
            dsimp only [aq, bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega
          rcases hcases_q with hm4_q | hge_q
          · have hbq_hi4 : bq ≤ 2 * (2 : ℤ)^m - 4 := by
              dsimp only [aq, bq] at hm4_q ⊢; rcases hstep with h|h|h|h|h|h|h|h <;> omega
            have hpd := perm_dead_6s_m4 hm aq bq (by omega) hbq_hi4 hm4_q
            rw [KnightSettle.stable (by omega : 0 < 6 * 2^m) (Nat.le_add_right _ _) hpd.2] at hqg
            exact hpd.1 hqg
          · exact ih (by omega) aq bq hge_q haq_lo hbq_gt hbq_le hqg
        · have hab_ge1 : 1 ≤ a + b := by omega
          have hge_q : -2 ≤ aq + bq := by
            dsimp only [aq, bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega
          exact ih (by omega) aq bq hge_q haq_lo hbq_gt hbq_le hqg
      · have hbq_refl : b = 2 * (2 : ℤ)^m - 1 ∧ bq = 2 * (2 : ℤ)^m + 1 ∧ a - 1 ≤ aq := by
          dsimp only [aq, bq] at hbq_le ⊢; rcases hstep with h|h|h|h|h|h|h|h <;> omega
        rw [hbq_refl.2.1, show 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m + 1) = -1 by ring, gen_ny,
            show (1 : ℤ) = 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - 1) by ring] at hqg
        exact ih (by omega) aq (2 * (2 : ℤ)^m - 1) (by omega) haq_lo (by omega) (by omega) hqg

/-! ## Section 4: `Box6` (`u ≤ 6`, `a ∈ [-7..14]`, `b ∈ [-12..12]`) Computed from `c = 1` Seed `spread 6 5` -/

private lemma row_6s_sub_24 {m : ℕ} (hm : 5 ≤ m) (y : ℤ)
    (hlo : 2 * (2 : ℤ)^m - 56 ≤ y) (hhi : y ≤ 2 * (2 : ℤ)^m + 87) :
    KnightPascal.Row (6 * 2^m - 24) y ↔
      y = 2 * (2 : ℤ)^m + 24 ∨ y = 2 * (2 : ℤ)^m + 40 := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h2s64 : (64 : ℤ) ∣ 2 * (2 : ℤ)^m := by
    have : (32 : ℤ) ∣ (2 : ℤ)^m := pow_dvd_pow 2 hm
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [hk]; ring⟩
  have h64N : 64 ≤ 2 * 2^m := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hfac : 6 * 2^m - 24 = 2^(m + 2) + (2 * 2^m - 24) := by
    rw [pow_succ, pow_succ]; omega
  have hpowZ4 : (2 : ℤ)^(m + 2) = 4 * (2 : ℤ)^m := by rw [pow_succ, pow_succ]; ring
  rw [hfac, KnightPascal.row_split (by rw [pow_succ, pow_succ]; omega), hpowZ4]
  have hno_right : ¬ KnightPascal.Row (2 * 2^m - 24) (y + 4 * (2 : ℤ)^m) := by
    intro hr
    have hb := hr.bounds
    have hc : ((2 * 2^m - 24 : ℕ) : ℤ) = 2 * (2 : ℤ)^m - 24 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hc] at hb; omega
  rw [or_iff_left hno_right,
      show y - 4 * (2 : ℤ)^m = -(4 * (2 : ℤ)^m - y) by ring,
      KnightPascal.row_neg, row_two_pow_sub_24 hm]
  obtain ⟨k, hk⟩ := h2s64
  have hk1 : 1 ≤ k := by omega
  omega

private lemma seed_6s_sub_24 {m : ℕ} (hm : 5 ≤ m) :
    let s := (2 : ℤ)^m
    Seed (6 * 2^m - 24) (KnightStrip.spread 6 5) (2 * s - 56) (2 * s - 56) (2 * s + 87) := by
  intro s
  refine ⟨le_rfl, fun y hlo hhi => ?_⟩
  rw [KnightStrip.spread_ok, row_6s_sub_24 hm y hlo hhi]
  constructor
  · rintro ⟨j, hj5, hbit, hidx⟩
    have hj12 : j = 1 ∨ j = 2 := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl
      · exfalso; revert hbit; decide
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; revert hbit; decide
      · exfalso; revert hbit; decide
    rcases hj12 with rfl | rfl <;> [left; right] <;> dsimp only [s] at * <;> omega
  · rintro (rfl | rfl)
    · refine ⟨1, by decide, by decide, ?_⟩; dsimp only [s]; omega
    · refine ⟨2, by decide, by decide, ?_⟩; dsimp only [s]; omega

private def c1Read6_0 (a b : ℤ) : Bool × Bool :=
  let tr := (KnightStrip.runTraceAux 1 false (KnightStrip.spread 6 5) 24).2.2
  if (a - b) % 2 == 0 then
    if 0 < a then (true, false)
    else
      let d := -a
      if 0 ≤ d ∧ d ≤ 7 then
        let yIdx := (56 - b).toNat
        (true, (KnightStrip.get (tr[24 - 24]?.getD []) d.toNat).testBit yIdx)
      else (false, false)
  else
    if -2 < a then (true, false)
    else
      let d := -2 - a
      if 0 ≤ d ∧ d ≤ 7 then
        let yIdx := (56 - b).toNat
        (true, (KnightStrip.get (tr[24 - 23]?.getD []) d.toNat).testBit yIdx)
      else (false, false)

private lemma c1Read6_0_sound {m : ℕ} (hm : 5 ≤ m) (a b : ℤ)
    (ha : -7 ≤ a ∧ a ≤ 0) (hb : -12 ≤ b ∧ b ≤ 12) :
    (c1Read6_0 a b).1 = true ∧
      (((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (6 * 2^m)) ↔ (c1Read6_0 a b).2 = true) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h6N : 64 ≤ 6 * 2^m := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast6 : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; ring
  have hseed := seed_6s_sub_24 hm
  have ha8 : 8 ∣ (6 * 2^m - 24) := by
    have : 8 ∣ 2^m := pow_dvd_pow 2 (by omega : 3 ≤ m)
    omega
  have hready : KnightStrip.Ready 1 (6 * 2^m - 24) false := KnightStrip.ready (Or.inl rfl) ha8
  unfold c1Read6_0
  dsimp only
  by_cases hpar : (a - b) % 2 = 0
  · rw [if_pos (beq_iff_eq.mpr hpar),
        if_neg (by omega : ¬ ((0 : ℤ) < a)),
        if_pos (by omega : 0 ≤ -a ∧ -a ≤ 7)]
    refine ⟨rfl, ?_⟩
    dsimp only
    let d : ℕ := (-a).toNat
    have htime : (6 * 2^m - 24) + 24 = 6 * 2^m := by omega
    have hwidth : d ≤ KnightStrip.width false 24 := by
      rw [show KnightStrip.width false 24 = 7 by decide]; dsimp only [d]; omega
    have hsite : KnightStrip.Site 1 ((6 * 2^m - 24) + 24) d (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) := by
      rw [htime]; unfold KnightStrip.Site KnightStrip.L
      simp only [if_true, hcast6]; dsimp only [d]; exact ⟨by omega, by omega⟩
    have hreach : KnightStrip.Reach 1 24 d (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)
        (2 * (2 : ℤ)^m - 56) (2 * (2 : ℤ)^m + 87) := by
      unfold KnightStrip.Reach KnightStrip.Y; simp only [if_true]; dsimp only [d]; omega
    have hm_all := KnightStrip.match_all (Or.inl rfl) hready hseed 24 hwidth hsite hreach
    simp only [KnightStrip.Y, if_true] at hm_all
    have hy_eq : (2 * (2 : ℤ)^m - b - (2 * (2 : ℤ)^m - 56)).toNat = (56 - b).toNat := by
      congr 1; ring
    rw [htime, hy_eq] at hm_all
    rw [KnightStrip.runTraceAux_get (Or.inl rfl) false (KnightStrip.spread 6 5) 24 24 le_rfl]
    exact hm_all.symm
  · rw [if_neg (by rw [beq_iff_eq]; exact hpar)]
    rw [show 6 * 2^m = (6 * 2^m - 1) + 1 by omega,
        mem_succ_iff_of_wrong_par (by
          have : (((6 * 2^m - 1) + 1 : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by omega
          rw [this]; omega)]
    by_cases hgt : (-2 : ℤ) < a
    · rw [if_pos hgt]
      refine ⟨rfl, iff_of_false ?_ (by decide)⟩
      intro hmem
      have hext := (KnightBits.extent hmem).2.1
      have ht1Z : ((6 * 2^m - 1 : ℕ) : ℤ) = 6 * (2 : ℤ)^m - 1 := by
        rw [Nat.cast_sub (by omega), hcast6, Nat.cast_one]
      rw [ht1Z] at hext; omega
    · rw [if_neg hgt,
          if_pos (by omega : 0 ≤ -2 - a ∧ -2 - a ≤ 7)]
      refine ⟨rfl, ?_⟩
      dsimp only
      let d : ℕ := (-2 - a).toNat
      have htime : (6 * 2^m - 24) + 23 = 6 * 2^m - 1 := by omega
      have hwidth : d ≤ KnightStrip.width false 23 := by
        rw [show KnightStrip.width false 23 = 7 by decide]; dsimp only [d]; omega
      have hsite : KnightStrip.Site 1 ((6 * 2^m - 24) + 23) d (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) := by
        rw [htime]; unfold KnightStrip.Site KnightStrip.L
        have ht1Z : ((6 * 2^m - 1 : ℕ) : ℤ) = 6 * (2 : ℤ)^m - 1 := by
          rw [Nat.cast_sub (by omega), hcast6, Nat.cast_one]
        simp only [if_true, ht1Z]; dsimp only [d]; exact ⟨by omega, by omega⟩
      have hreach : KnightStrip.Reach 1 23 d (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)
          (2 * (2 : ℤ)^m - 56) (2 * (2 : ℤ)^m + 87) := by
        unfold KnightStrip.Reach KnightStrip.Y; simp only [if_true]; dsimp only [d]; omega
      have hm_all := KnightStrip.match_all (Or.inl rfl) hready hseed 23 hwidth hsite hreach
      simp only [KnightStrip.Y, if_true] at hm_all
      have hy_eq : (2 * (2 : ℤ)^m - b - (2 * (2 : ℤ)^m - 56)).toNat = (56 - b).toNat := by
        congr 1; ring
      rw [htime, hy_eq] at hm_all
      rw [KnightStrip.runTraceAux_get (Or.inl rfl) false (KnightStrip.spread 6 5) 24 23 (by decide)]
      exact hm_all.symm

def b6Idx (a b : ℤ) : ℕ := ((a + 7) * 25 + (b + 12)).toNat

def analytic6 (u : ℕ) (a b : ℤ) : Bool × Bool :=
  if 2 * (u : ℤ) < a then (true, false)
  else if u = 0 ∧ -7 ≤ a ∧ a ≤ 0 ∧ -12 ≤ b ∧ b ≤ 12 then c1Read6_0 a b
  else if b ≤ 12 ∧ 3 * (u : ℤ) < a + b ∧ -20 ≤ a then (true, false)
  else if 1 ≤ b ∧ b ≤ 12 ∧ 2 * (u : ℤ) < b ∧ -2 ≤ a + b ∧ -20 ≤ a then (true, false)
  else if 0 ≤ b ∧ b ≤ 12 ∧ a + b = -4 then (true, false)
  else if -1 ≤ b ∧ b ≤ 12 ∧ a + b = -3 then (true, true)
  else (false, false)

private lemma analytic6_sound {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 6) (a b : ℤ) :
    (analytic6 u a b).1 = true →
      (((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (6 * 2^m + u)) ↔
        (analytic6 u a b).2 = true) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h6N : 64 ≤ 6 * 2^m := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast6 : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; ring
  unfold analytic6
  split_ifs with h1 h2 h3 h4 h5 h6
  · intro _
    refine iff_of_false ?_ (by decide)
    intro hmem
    have hext := (KnightBits.extent hmem).2.1
    push_cast [hcast6] at hext; omega
  · intro _
    rw [h2.1, Nat.add_zero]
    exact (c1Read6_0_sound hm a b ⟨h2.2.1, h2.2.2.1⟩ ⟨h2.2.2.2.1, h2.2.2.2.2⟩).2
  · intro _
    refine iff_of_false (diamond_6s_empty (by omega) u a b (by omega) (by omega) h3.2.1) (by decide)
  · intro _
    refine iff_of_false (lower_6s_empty hm u (by omega) a b h4.2.2.2.1 (by omega) h4.2.2.1 (by omega)) (by decide)
  · intro _
    refine iff_of_false ?_ (by decide)
    have hpd := perm_dead_6s_m4 hm a b h5.1 (by omega) h5.2.2
    rw [KnightSettle.stable (by omega : 0 < 6 * 2^m) (Nat.le_add_right _ _) hpd.2]
    exact hpd.1
  · intro _
    refine iff_of_true ?_ rfl
    have hlive := facet_6s_m1 (by omega : 4 ≤ m) b h6.1 (by omega)
    rw [show (-3 - b : ℤ) = a by omega] at hlive
    exact KnightBits.gen_le (u := 6 * 2^m - 1) (by omega) hlive
  · intro h; cases h

def box6Read (u km lm : ℕ) (a b : ℤ) : Bool × Bool :=
  let an := analytic6 u a b
  if an.1 then an
  else if -7 ≤ a ∧ a ≤ 14 ∧ -12 ≤ b ∧ b ≤ 12 then
    let idx := b6Idx a b
    if km.testBit idx then (true, lm.testBit idx) else (false, false)
  else (false, false)

def box6Grids : List (ℕ × ℕ) := [
  (0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x80000000000015540010000016220015000017554015444),
  (0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffbfffffffffffefffffeffffffbfffffffffeee, 0x500000440000080000110000055540010000016220015000017554015444),
  (0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7fffff5fffff4fffffe7fffff3fffff5fffffcfffffeffffffbffff75fffeec, 0x2200000000002520000440000080000110000257540010000016220015000017554015444),
  (0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffafffffa7ffffa3ffffa1ffffe0ffffea7ffffa3fffff5fffff8ffffaafffffebffff75fffeec, 0x15400010100016340015150003560004444000080001111000257540454400157220015000017554015444),
  (0x3ffffffffffffffffffffffffffffffffffffffffffd7ffffd7ffffd1fffff0fffff07ffff83ffffa1ffffe0ffffea7ffffa3ffff75fffff8ffffaafffffebffff75fffeec, 0x80800000000015400010100096340015150003560004444000080001111000a57540454400957220015000017554015444),
  (0x3fffffffffffffffffffffffffffffebffffeaffffe87fffe83ffff81ffffa0ffffe07ffff83ffffa1ffffe0ffffea7fffba3ffff75fffff8ffffaafffffebabff75abfeec, 0x505000444400080800111000555500450100096340115150053560004444004080005511005a57545554400d57221115000017554015444),
  (0x3fffffffffffffffff57ffffd7ffff41ffff40ffffe07fffe81ffff81ffffa0ffffe07ffff81ffffa1ffffe07fffea7fffba1ffff75fffff8ffffaadffffe92bff750bfeec, 0x2222000000002505000444402080800111000555500450100096340115150053560004444004080005511005a57545554400d57221115000017554015444)
]

def box6StepCell (u pkm plm : ℕ) (a b : ℤ) : Bool × Bool :=
  let an := analytic6 u a b
  if an.1 then an
  else
    let oldR := box6Read (u - 1) pkm plm a b
    if !oldR.1 then (false, false)
    else if oldR.2 then (true, true)
    else if (a - b - (u : ℤ)) % 2 != 0 then (true, false)
    else
      let r0 := box6Read (u - 1) pkm plm (a + 1) (b - 2)
      let r1 := box6Read (u - 1) pkm plm (a + 2) (b - 1)
      let r2 := box6Read (u - 1) pkm plm (a - 1) (b - 2)
      let r3 := box6Read (u - 1) pkm plm (a - 2) (b - 1)
      let r4 := box6Read (u - 1) pkm plm (a + 1) (b + 2)
      let r5 := box6Read (u - 1) pkm plm (a + 2) (b + 1)
      let r6 := box6Read (u - 1) pkm plm (a - 1) (b + 2)
      let r7 := box6Read (u - 1) pkm plm (a - 2) (b + 1)
      let lc := (r0.1 && r0.2).toNat + (r1.1 && r1.2).toNat +
                (r2.1 && r2.2).toNat + (r3.1 && r3.2).toNat +
                (r4.1 && r4.2).toNat + (r5.1 && r5.2).toNat +
                (r6.1 && r6.2).toNat + (r7.1 && r7.2).toNat
      if 2 ≤ lc then (true, false)
      else if r0.1 && r1.1 && r2.1 && r3.1 && r4.1 && r5.1 && r6.1 && r7.1 then
        (true, lc == 1)
      else (false, false)

def checkBox6GridsValid (gs : List (ℕ × ℕ)) : Bool :=
  (List.range 7).all fun u =>
    let g := gs.getD u (0, 0)
    (List.range 550).all fun idx =>
      let a : ℤ := -7 + ((idx / 25 : ℕ) : ℤ)
      let b : ℤ := -12 + ((idx % 25 : ℕ) : ℤ)
      let r := if u == 0 then analytic6 0 a b
               else box6StepCell u (gs.getD (u - 1) (0, 0)).1 (gs.getD (u - 1) (0, 0)).2 a b
      (g.1.testBit idx == r.1) && ((!g.1.testBit idx) || (g.2.testBit idx == r.2))

private theorem checkBox6GridsValid_ok : checkBox6GridsValid box6Grids = true := by decide +kernel

private lemma extract_box6_valid (gs : List (ℕ × ℕ)) (hok : checkBox6GridsValid gs = true)
    (u : ℕ) (hu : u ≤ 6) (a b : ℤ) (ha : -7 ≤ a ∧ a ≤ 14) (hb : -12 ≤ b ∧ b ≤ 12) :
    let g := gs.getD u (0, 0)
    let idx := b6Idx a b
    let r := if u == 0 then analytic6 0 a b
             else box6StepCell u (gs.getD (u - 1) (0, 0)).1 (gs.getD (u - 1) (0, 0)).2 a b
    g.1.testBit idx = r.1 ∧ (g.1.testBit idx = true → g.2.testBit idx = r.2) := by
  let idx := b6Idx a b
  have hidx_lt : idx < 550 := by unfold idx b6Idx; omega
  have hrow := all_range_of (all_range_of hok (by omega : u < 7)) hidx_lt
  dsimp only at hrow
  have ha_eq : -7 + ((idx / 25 : ℕ) : ℤ) = a := by unfold idx b6Idx; omega
  have hb_eq : -12 + ((idx % 25 : ℕ) : ℤ) = b := by unfold idx b6Idx; omega
  rw [ha_eq, hb_eq] at hrow
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hrow
  rw [beq_iff_eq] at h1
  refine ⟨h1, fun ht => ?_⟩
  rw [ht, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
  exact h2

def b6ReadAt (gs : List (ℕ × ℕ)) (u : ℕ) (a b : ℤ) : Bool × Bool :=
  box6Read u (gs.getD u (0, 0)).1 (gs.getD u (0, 0)).2 a b

lemma b6ReadAt_sound {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 6) (a b : ℤ) :
    let r := b6ReadAt box6Grids u a b
    r.1 = true → (((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (6 * 2^m + u)) ↔ r.2 = true) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hcast6 : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; ring
  induction u generalizing a b with
  | zero =>
    intro r hr1
    dsimp only [r, b6ReadAt, box6Read] at hr1 ⊢
    by_cases han : (analytic6 0 a b).1 = true
    · rw [if_pos han] at hr1 ⊢
      exact analytic6_sound hm 0 (by decide) a b han
    · rw [if_neg han] at hr1 ⊢
      by_cases hbox : -7 ≤ a ∧ a ≤ 14 ∧ -12 ≤ b ∧ b ≤ 12
      · rw [if_pos hbox] at hr1 ⊢
        have hv := extract_box6_valid box6Grids checkBox6GridsValid_ok 0 (by decide) a b
          ⟨hbox.1, hbox.2.1⟩ ⟨hbox.2.2.1, hbox.2.2.2⟩
        dsimp only at hv
        simp only [beq_self_eq_true, if_true] at hv
        by_cases hbit : (box6Grids.getD 0 (0, 0)).1.testBit (b6Idx a b) = true
        · rw [hv.1] at hbit; exact (han hbit).elim
        · rw [if_neg hbit] at hr1; exact Bool.noConfusion hr1
      · rw [if_neg hbox] at hr1; exact Bool.noConfusion hr1
  | succ v ih =>
    intro r hr1
    dsimp only [r, b6ReadAt, box6Read] at hr1 ⊢
    by_cases han : (analytic6 (v + 1) a b).1 = true
    · rw [if_pos han] at hr1 ⊢
      exact analytic6_sound hm (v + 1) hu a b han
    · rw [if_neg han] at hr1 ⊢
      by_cases hbox : -7 ≤ a ∧ a ≤ 14 ∧ -12 ≤ b ∧ b ≤ 12
      · rw [if_pos hbox] at hr1 ⊢
        by_cases hbit : (box6Grids.getD (v + 1) (0, 0)).1.testBit (b6Idx a b) = true
        · rw [if_pos hbit]
          have hv := extract_box6_valid box6Grids checkBox6GridsValid_ok (v + 1) hu a b
            ⟨hbox.1, hbox.2.1⟩ ⟨hbox.2.2.1, hbox.2.2.2⟩
          dsimp only at hv
          have hv0 : ((v + 1 == 0) = false) := by cases v <;> rfl
          rw [hv0] at hv
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hv
          have hr_kn : (box6StepCell (v + 1) (box6Grids.getD v (0, 0)).1
              (box6Grids.getD v (0, 0)).2 a b).1 = true := hv.1.symm.trans hbit
          rw [hv.2 hbit]
          unfold box6StepCell at hr_kn ⊢
          rw [if_neg han] at hr_kn ⊢
          simp only [Nat.add_sub_cancel] at hr_kn ⊢
          set oldR := box6Read v (box6Grids.getD v (0, 0)).1 (box6Grids.getD v (0, 0)).2 a b
          by_cases hold_nk : (!oldR.1) = true
          · rw [if_pos hold_nk] at hr_kn; exact Bool.noConfusion hr_kn
          rw [if_neg hold_nk] at hr_kn ⊢
          have hold_kn : oldR.1 = true := by cases h : oldR.1 <;> simp_all
          have hold_iff := ih (by omega) a b hold_kn
          by_cases hold_lv : oldR.2 = true
          · rw [if_pos hold_lv]
            exact iff_of_true (KnightBits.gen_le (by omega) (hold_iff.mpr hold_lv)) rfl
          rw [if_neg hold_lv] at hr_kn ⊢
          have hold_dead : (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∉ gen (6 * 2^m + v) := by
            intro hmem; exact hold_lv (hold_iff.mp hmem)
          by_cases hpar_w : ((a - b - ((v + 1 : ℕ) : ℤ)) % 2 != 0) = true
          · rw [if_pos hpar_w]
            simp only [Bool.false_eq_true, iff_false]
            rw [show 6 * 2^m + (v + 1) = (6 * 2^m + v) + 1 by omega,
                mem_succ_iff_of_wrong_par (by
                  rw [bne_iff_ne] at hpar_w
                  push_cast [hcast6] at hpar_w ⊢; omega)]
            exact hold_dead
          rw [if_neg hpar_w] at hr_kn ⊢
          set r0 := box6Read v (box6Grids.getD v (0, 0)).1 (box6Grids.getD v (0, 0)).2 (a + 1) (b - 2)
          set r1 := box6Read v (box6Grids.getD v (0, 0)).1 (box6Grids.getD v (0, 0)).2 (a + 2) (b - 1)
          set r2 := box6Read v (box6Grids.getD v (0, 0)).1 (box6Grids.getD v (0, 0)).2 (a - 1) (b - 2)
          set r3 := box6Read v (box6Grids.getD v (0, 0)).1 (box6Grids.getD v (0, 0)).2 (a - 2) (b - 1)
          set r4 := box6Read v (box6Grids.getD v (0, 0)).1 (box6Grids.getD v (0, 0)).2 (a + 1) (b + 2)
          set r5 := box6Read v (box6Grids.getD v (0, 0)).1 (box6Grids.getD v (0, 0)).2 (a + 2) (b + 1)
          set r6 := box6Read v (box6Grids.getD v (0, 0)).1 (box6Grids.getD v (0, 0)).2 (a - 1) (b + 2)
          set r7 := box6Read v (box6Grids.getD v (0, 0)).1 (box6Grids.getD v (0, 0)).2 (a - 2) (b + 1)
          have hs0 := ih (by omega) (a + 1) (b - 2)
          have hs1 := ih (by omega) (a + 2) (b - 1)
          have hs2 := ih (by omega) (a - 1) (b - 2)
          have hs3 := ih (by omega) (a - 2) (b - 1)
          have hs4 := ih (by omega) (a + 1) (b + 2)
          have hs5 := ih (by omega) (a + 2) (b + 1)
          have hs6 := ih (by omega) (a - 1) (b + 2)
          have hs7 := ih (by omega) (a - 2) (b + 1)
          have hp0 : (12 * (2 : ℤ)^m + (a + 1), 2 * (2 : ℤ)^m - (b - 2)) = (12 * (2 : ℤ)^m + a + 1, 2 * (2 : ℤ)^m - b + 2) := Prod.ext (by ring) (by ring)
          have hp1 : (12 * (2 : ℤ)^m + (a + 2), 2 * (2 : ℤ)^m - (b - 1)) = (12 * (2 : ℤ)^m + a + 2, 2 * (2 : ℤ)^m - b + 1) := Prod.ext (by ring) (by ring)
          have hp2 : (12 * (2 : ℤ)^m + (a - 1), 2 * (2 : ℤ)^m - (b - 2)) = (12 * (2 : ℤ)^m + a - 1, 2 * (2 : ℤ)^m - b + 2) := Prod.ext (by ring) (by ring)
          have hp3 : (12 * (2 : ℤ)^m + (a - 2), 2 * (2 : ℤ)^m - (b - 1)) = (12 * (2 : ℤ)^m + a - 2, 2 * (2 : ℤ)^m - b + 1) := Prod.ext (by ring) (by ring)
          have hp4 : (12 * (2 : ℤ)^m + (a + 1), 2 * (2 : ℤ)^m - (b + 2)) = (12 * (2 : ℤ)^m + a + 1, 2 * (2 : ℤ)^m - b - 2) := Prod.ext (by ring) (by ring)
          have hp5 : (12 * (2 : ℤ)^m + (a + 2), 2 * (2 : ℤ)^m - (b + 1)) = (12 * (2 : ℤ)^m + a + 2, 2 * (2 : ℤ)^m - b - 1) := Prod.ext (by ring) (by ring)
          have hp6 : (12 * (2 : ℤ)^m + (a - 1), 2 * (2 : ℤ)^m - (b + 2)) = (12 * (2 : ℤ)^m + a - 1, 2 * (2 : ℤ)^m - b - 2) := Prod.ext (by ring) (by ring)
          have hp7 : (12 * (2 : ℤ)^m + (a - 2), 2 * (2 : ℤ)^m - (b + 1)) = (12 * (2 : ℤ)^m + a - 2, 2 * (2 : ℤ)^m - b - 1) := Prod.ext (by ring) (by ring)
          dsimp only at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7
          rw [hp0] at hs0; rw [hp1] at hs1; rw [hp2] at hs2; rw [hp3] at hs3
          rw [hp4] at hs4; rw [hp5] at hs5; rw [hp6] at hs6; rw [hp7] at hs7
          set lc := (r0.1 && r0.2).toNat + (r1.1 && r1.2).toNat +
                    (r2.1 && r2.2).toNat + (r3.1 && r3.2).toNat +
                    (r4.1 && r4.2).toNat + (r5.1 && r5.2).toNat +
                    (r6.1 && r6.2).toNat + (r7.1 && r7.2).toNat
          rw [show 6 * 2^m + (v + 1) = (6 * 2^m + v) + 1 by omega]
          by_cases hlc2 : 2 ≤ lc
          · rw [if_pos hlc2]
            simp only [Bool.false_eq_true, iff_false]
            exact step_dead_of_nb_ge2 hold_dead
              (fun h => by simp only [Bool.and_eq_true] at h; exact (hs0 h.1).mpr h.2)
              (fun h => by simp only [Bool.and_eq_true] at h; exact (hs1 h.1).mpr h.2)
              (fun h => by simp only [Bool.and_eq_true] at h; exact (hs2 h.1).mpr h.2)
              (fun h => by simp only [Bool.and_eq_true] at h; exact (hs3 h.1).mpr h.2)
              (fun h => by simp only [Bool.and_eq_true] at h; exact (hs4 h.1).mpr h.2)
              (fun h => by simp only [Bool.and_eq_true] at h; exact (hs5 h.1).mpr h.2)
              (fun h => by simp only [Bool.and_eq_true] at h; exact (hs6 h.1).mpr h.2)
              (fun h => by simp only [Bool.and_eq_true] at h; exact (hs7 h.1).mpr h.2)
              hlc2
          · rw [if_neg hlc2] at hr_kn ⊢
            by_cases hall : (r0.1 && r1.1 && r2.1 && r3.1 && r4.1 && r5.1 && r6.1 && r7.1) = true
            · rw [if_pos hall]
              simp only [Bool.and_eq_true] at hall
              obtain ⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := hall
              have hlc_simp : lc = r0.2.toNat + r1.2.toNat + r2.2.toNat + r3.2.toNat +
                                   r4.2.toNat + r5.2.toNat + r6.2.toNat + r7.2.toNat := by
                dsimp only [lc]; rw [k0, k1, k2, k3, k4, k5, k6, k7]; simp
              rw [hlc_simp]
              exact step_iff_of_nb_eq hold_dead
                (hs0 k0) (hs1 k1) (hs2 k2) (hs3 k3) (hs4 k4) (hs5 k5) (hs6 k6) (hs7 k7)
            · rw [if_neg hall] at hr_kn; exact Bool.noConfusion hr_kn
        · rw [if_neg hbit] at hr1; exact Bool.noConfusion hr1
      · rw [if_neg hbox] at hr1; exact Bool.noConfusion hr1

/-! ## Section 5: `row_b2u_down6`, `wave_down6` (`C = 12`), and `tbl1_down6` -/

private def checkRowB2uBase12 (gs : List (ℕ × ℕ)) : Bool :=
  ([2] : List ℕ).all fun u =>
    (List.range 11).all fun ia =>
      let a : ℤ := -7 + (ia : ℤ)
      if a < (u : ℤ) - 8 ∨ (u : ℤ) < a then true
      else
        let r := b6ReadAt gs u a (2 * (u : ℤ))
        let exp := decide ((a + (u : ℤ)) % 2 = 0 ∧ - (u : ℤ) ≤ a ∧
          ((((u : ℤ) - a) / 2).toNat &&& u) = (((u : ℤ) - a) / 2).toNat)
        r.1 && (r.2 == exp)

private theorem checkRowB2uBase12_ok : checkRowB2uBase12 box6Grids = true := by decide +kernel

lemma row_b2u_down6 {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu1 : 2 ≤ u) (hu2 : u ≤ 2^m)
    (a : ℤ) (ha_lo : (u : ℤ) - 8 ≤ a) (hapex : u = 2^m → a ≠ (2 : ℤ)^m) :
    ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * (u : ℤ)) ∈ gen (6 * 2^m + u)) ↔
      KnightPascal.Row u a := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  by_cases hutop : u = 2^m
  · subst hutop
    have hsub : 2 * (2 : ℤ)^m - 2 * ((2^m : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [hsub]
    have ha_pos : 24 ≤ a := by push_cast at ha_lo; omega
    refine iff_of_false (axis_y_dark _ _ (by omega)) ?_
    rw [KnightPascal.row_pow m]
    have hne := hapex rfl
    omega
  have hu_lt : u < 2^m := by omega
  clear hu2 hutop hapex
  induction u generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k ≤ 1
    · have hu_2 : k + 1 = 2 := by omega
      by_cases ha_hi : ((k + 1 : ℕ) : ℤ) < a
      · refine iff_of_false ?_ (fun hr => by have := hr.bounds; omega)
        exact diamond_6s_empty (by omega) (k + 1) a (2 * ((k + 1 : ℕ) : ℤ))
          (by omega) (by push_cast; omega) (by omega)
      · have hu_mem : k + 1 ∈ ([2] : List ℕ) := by rw [hu_2]; decide
        let ia : ℕ := (a + 7).toNat
        have hia_lt : ia < 11 := by dsimp only [ia]; push_cast at ha_lo ha_hi; omega
        have h1 := all_range_of (List.all_eq_true.mp checkRowB2uBase12_ok (k + 1) hu_mem) hia_lt
        dsimp only at h1
        have ha_eq : -7 + (ia : ℤ) = a := by dsimp only [ia]; push_cast at ha_lo; omega
        rw [ha_eq, if_neg (by omega)] at h1
        obtain ⟨hr1, hr2⟩ := Bool.and_eq_true_iff.mp h1
        rw [beq_iff_eq] at hr2
        rw [b6ReadAt_sound hm (k + 1) (by omega) a (2 * ((k + 1 : ℕ) : ℤ)) hr1, hr2,
            decide_eq_true_eq]
        constructor
        · rintro ⟨hpar, hlo_a, hmsk⟩
          refine ⟨(((k + 1 : ℕ) : ℤ) - a).toNat / 2, ?_, ?_⟩
          · unfold KnightPascal.Mask
            have : (((k + 1 : ℕ) : ℤ) - a).toNat / 2 = ((((k + 1 : ℕ) : ℤ) - a) / 2).toNat := by omega
            rwa [this]
          · omega
        · rintro ⟨i, hmsk, heq⟩
          unfold KnightPascal.Mask at hmsk
          have hi_le := KnightPascal.Mask.le hmsk
          refine ⟨by omega, by omega, ?_⟩
          have : ((((k + 1 : ℕ) : ℤ) - a) / 2).toNat = i := by omega
          rwa [this]
    · have hk2 : 2 ≤ k := by omega
      have hk_lt_Z : ((k + 1 : ℕ) : ℤ) < (2 : ℤ)^m := by exact_mod_cast hu_lt
      have hold : (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * ((k + 1 : ℕ) : ℤ)) ∉ gen (6 * 2^m + k) :=
        lower_6s_empty hm k (by omega) a (2 * ((k + 1 : ℕ) : ℤ))
          (by push_cast at ha_lo ⊢; omega)
          (by push_cast at ha_lo hk_lt_Z; omega)
          (by push_cast; omega)
          (by push_cast at hk_lt_Z ⊢; omega)
      let q1 : Cell := (12 * (2 : ℤ)^m + (a - 1), 2 * (2 : ℤ)^m - 2 * (k : ℤ))
      let q2 : Cell := (12 * (2 : ℤ)^m + (a + 1), 2 * (2 : ℤ)^m - 2 * (k : ℤ))
      have hq1_n : q1 ∈ nbrs (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * ((k + 1 : ℕ) : ℤ)) := by
        rw [mem_nbrs']; dsimp only [q1]; push_cast; omega
      have hq2_n : q2 ∈ nbrs (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * ((k + 1 : ℕ) : ℤ)) := by
        rw [mem_nbrs']; dsimp only [q2]; push_cast; omega
      have hne : q1 ≠ q2 := by
        intro he; have := congrArg Prod.fst he; dsimp only [q1, q2] at this; omega
      have honly : ∀ q ∈ nbrs (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * ((k + 1 : ℕ) : ℤ)),
          q ∈ gen (6 * 2^m + k) → q = q1 ∨ q = q2 := by
        rintro ⟨qx, qy⟩ hqn hqg
        have hstep := (mem_nbrs' (qx, qy) (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - 2 * ((k + 1 : ℕ) : ℤ))).mp hqn
        dsimp only at hstep
        push_cast at hstep ha_lo hk_lt_Z
        have hkill : 2 * (k : ℤ) < 2 * (2 : ℤ)^m - qy → False := by
          intro hby
          have heq : (12 * (2 : ℤ)^m + (qx - 12 * (2 : ℤ)^m), 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - qy)) = (qx, qy) :=
            Prod.ext (by ring) (by ring)
          exact lower_6s_empty hm k (by omega) (qx - 12 * (2 : ℤ)^m) (2 * (2 : ℤ)^m - qy)
            (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
            (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
            hby
            (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
            (by rwa [heq])
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact Prod.ext (by dsimp only [q2]; omega) (by dsimp only [q2]; omega)
        · exact (hkill (by omega)).elim
        · left; exact Prod.ext (by dsimp only [q1]; omega) (by dsimp only [q1]; omega)
        · exact (hkill (by omega)).elim
        · exact (hkill (by omega)).elim
        · exact (hkill (by omega)).elim
        · exact (hkill (by omega)).elim
        · exact (hkill (by omega)).elim
      rw [show 6 * 2^m + (k + 1) = (6 * 2^m + k) + 1 by omega,
          KnightSectorAnalytic.two_slots hold hq1_n hq2_n hne honly,
          KnightPascal.row_step]
      have h1_iff : q1 ∈ gen (6 * 2^m + k) ↔ KnightPascal.Row k (a - 1) :=
        ih (by omega) (a - 1) (by push_cast at ha_lo; omega) (by omega)
      have h2_iff : q2 ∈ gen (6 * 2^m + k) ↔ KnightPascal.Row k (a + 1) :=
        ih (by omega) (a + 1) (by push_cast at ha_lo; omega) (by omega)
      rw [h1_iff, h2_iff]

private def checkWave6Base34 (gs : List (ℕ × ℕ)) (pw : List ℕ) : Bool :=
  ([3, 4] : List ℕ).all fun b =>
    (List.range 9).all fun mv =>
      if (b + mv) % 2 != 0 then true
      else
        let u := (b + mv) / 2
        let dLoC : ℤ := -12 + 3 * (mv : ℤ)
        let len := (3 * (mv : ℤ) + 1 - dLoC).toNat
        (List.range len).all fun off =>
          let d := dLoC + (off : ℤ)
          if ((b : ℤ) + d) % 2 != 0 then true
          else
            let a := ((b : ℤ) + d) / 2
            let r := b6ReadAt gs u a (b : ℤ)
            r.1 && (r.2 == pwBit pw u a (b : ℤ))

private theorem checkWave6Base34_ok : checkWave6Base34 box6Grids packedWin128 = true := by decide +kernel

private lemma wave6_base34_sound {m : ℕ} (hm : 5 ≤ m) {u : ℕ} {a b : ℤ}
    (hb : b = 3 ∨ b = 4) (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : -12 + 3 * (2 * (u : ℤ) - b) ≤ 2 * a - b) (hdhi : 2 * a - b ≤ 3 * (2 * (u : ℤ) - b)) :
    ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (6 * 2^m + u)) ↔ ((a, b) ∈ gen u) := by
  let bn : ℕ := b.toNat
  have hbnZ : (bn : ℤ) = b := Int.toNat_of_nonneg (by omega)
  let mv : ℕ := (2 * (u : ℤ) - b).toNat
  have hmvZ : (mv : ℤ) = 2 * (u : ℤ) - b := Int.toNat_of_nonneg (by omega)
  have hbn_mem : bn ∈ ([3, 4] : List ℕ) := by rcases hb with rfl | rfl <;> decide
  have h1 := List.all_eq_true.mp checkWave6Base34_ok bn hbn_mem
  have h2 := all_range_of h1 (by omega : mv < 9)
  have hpar1 : ((bn + mv) % 2 != 0) = false := by
    have : (bn + mv) % 2 = 0 := by omega
    rw [this]; decide
  rw [if_neg (by rw [hpar1]; decide)] at h2
  have hu_eq : (bn + mv) / 2 = u := by omega
  set d := 2 * a - b
  let off : ℕ := (d - (-12 + 3 * (mv : ℤ))).toNat
  have h3 := all_range_of h2 (by dsimp only [off]; omega : off < (3 * (mv : ℤ) + 1 - (-12 + 3 * (mv : ℤ))).toNat)
  have hd_eq : -12 + 3 * (mv : ℤ) + (off : ℤ) = d := by dsimp only [off]; omega
  rw [hu_eq, hd_eq, hbnZ] at h3
  have hpar2 : ((b + d) % 2 != 0) = false := by
    have : (b + d) % 2 = 0 := by dsimp only [d]; omega
    rw [this]; decide
  rw [if_neg (by rw [hpar2]; decide)] at h3
  have ha_eq : (b + d) / 2 = a := by dsimp only [d]; omega
  rw [ha_eq] at h3
  obtain ⟨hr1, hr2⟩ := Bool.and_eq_true_iff.mp h3
  rw [beq_iff_eq] at hr2
  have hu6 : u ≤ 6 := by omega
  have ha_b : -5 ≤ a ∧ a ≤ 14 := by omega
  rw [b6ReadAt_sound hm u hu6 a b hr1, hr2,
      ← mem_gen_iff_pwBit128 u (by omega) a b (by omega) (by omega)]

theorem wave_down6 {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 2^m) (a b : ℤ)
    (hb3 : 3 ≤ b) (hb_hi : b ≤ 2 * (2 : ℤ)^m)
    (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : -12 + 3 * (2 * (u : ℤ) - b) ≤ 2 * a - b)
    (hapex : ¬ (u = 2^m ∧ b = 2 * (2 : ℤ)^m ∧ a = (2 : ℤ)^m)) :
    ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (6 * 2^m + u)) ↔ ((a, b) ∈ gen u) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  induction u generalizing a b with
  | zero => omega
  | succ v ih =>
    have hv1Z : ((v + 1 : ℕ) : ℤ) = (v : ℤ) + 1 := by push_cast; ring
    have hu_Z_le : ((v + 1 : ℕ) : ℤ) ≤ (2 : ℤ)^m := by exact_mod_cast hu
    by_cases hb_top : b = 2 * (2 : ℤ)^m
    · have hutop_Z : ((v + 1 : ℕ) : ℤ) = (2 : ℤ)^m := by omega
      have hutop : v + 1 = 2^m := by exact_mod_cast hutop_Z
      rw [hutop] at hapex ⊢
      rw [hb_top, sub_self]
      have ha_pos : 26 ≤ a := by push_cast at hdlo; omega
      refine iff_of_false (axis_y_dark _ _ (by omega)) ?_
      rw [show 2 * (2 : ℤ)^m = 2 * ((2^m : ℕ) : ℤ) by push_cast; rfl,
          ← gen_sw (2^m) a (2 * ((2^m : ℕ) : ℤ)),
          KnightPascal.vertical (t := 2^m) (p := (2 * ((2^m : ℕ) : ℤ), a)) rfl,
          KnightPascal.row_pow m]
      intro hr
      rcases hr with rfl | rfl
      · exact hapex ⟨rfl, hb_top, rfl⟩
      · omega
    by_cases hdhi : 3 * (2 * ((v + 1 : ℕ) : ℤ) - b) < 2 * a - b
    · refine iff_of_false ?_ ?_
      · exact diamond_6s_empty (by omega) (v + 1) a b (by omega) hb_hi (by omega)
      · intro hmem; have hsb := KnightBits.sum_bound hmem; omega
    by_cases hbase : b ≤ 4
    · exact wave6_base34_sound hm (by omega) hmv0 hmv8 hdlo (by omega)
    have hb5 : 5 ≤ b := by omega
    by_cases hb2u : b = 2 * ((v + 1 : ℕ) : ℤ)
    · rw [hb2u, row_b2u_down6 hm (v + 1) (by omega) hu a (by omega)
            (fun he => by exfalso; rw [he] at hb2u; push_cast at hb2u; exact hb_top hb2u),
          ← gen_sw (v + 1) a (2 * ((v + 1 : ℕ) : ℤ)),
          KnightPascal.vertical (t := v + 1) (p := (2 * ((v + 1 : ℕ) : ℤ), a)) rfl]
    have hbv : b ≤ 2 * (v : ℤ) + 1 := by omega
    have hold : ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (6 * 2^m + v)) ↔ ((a, b) ∈ gen v) := by
      by_cases hle : b ≤ 2 * (v : ℤ)
      · exact ih (by omega) a b hb3 hb_hi hle (by omega) (by omega) (by omega)
      · refine iff_of_false
          (lower_6s_empty hm v (by omega) a b (by omega) (by omega) (by omega) hb_hi) ?_
        intro hmem; have := (KnightBits.extent hmem).2.2.2; omega
    rw [show 6 * 2^m + (v + 1) = (6 * 2^m + v) + 1 by omega,
        KnightBits.birth_iff, KnightBits.birth_iff, hold]
    apply or_congr_right
    have hbij : ((nbrs (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)).filter (· ∈ gen (6 * 2^m + v))).card =
        ((nbrs (a, b)).filter (· ∈ gen v)).card := by
      apply Finset.card_bij'
        (fun q _ => (q.1 - 12 * (2 : ℤ)^m, 2 * (2 : ℤ)^m - q.2))
        (fun q _ => (12 * (2 : ℤ)^m + q.1, 2 * (2 : ℤ)^m - q.2))
      · intro q hq
        obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)).mp hqn
        dsimp only at hstep
        let aq := q.1 - 12 * (2 : ℤ)^m
        let bq := 2 * (2 : ℤ)^m - q.2
        have hq_eq : (12 * (2 : ℤ)^m + aq, 2 * (2 : ℤ)^m - bq) = q :=
          Prod.ext (by dsimp only [aq]; ring) (by dsimp only [bq]; ring)
        rw [← hq_eq] at hqg
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [mem_nbrs']; dsimp only [aq, bq]
          rcases hstep with h|h|h|h|h|h|h|h <;> omega
        · have hbq3 : 3 ≤ bq := by dsimp only [bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega
          by_cases hbq_gt2v : 2 * (v : ℤ) < bq
          · exfalso
            by_cases hbq_le2s : bq ≤ 2 * (2 : ℤ)^m
            · exact lower_6s_empty hm v (by omega) aq bq
                (by dsimp only [aq, bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
                (by dsimp only [aq, bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
                hbq_gt2v hbq_le2s hqg
            · have hrefl : b = 2 * (2 : ℤ)^m - 1 ∧ bq = 2 * (2 : ℤ)^m + 1 := by
                dsimp only [bq] at hbq_le2s ⊢; rcases hstep with h|h|h|h|h|h|h|h <;> omega
              rw [hrefl.2, show 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m + 1) = -1 by ring, gen_ny,
                  show (1 : ℤ) = 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - 1) by ring] at hqg
              exact lower_6s_empty hm v (by omega) aq (2 * (2 : ℤ)^m - 1)
                (by dsimp only [aq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
                (by dsimp only [aq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
                (by omega) (by omega) hqg
          · exact (ih (by omega) aq bq hbq3 (by omega) (by omega)
              (by dsimp only [bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (by dsimp only [aq, bq]; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
              (by omega)).mp hqg
      · intro q hq
        obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (a, b)).mp hqn
        dsimp only at hstep
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [mem_nbrs']; dsimp only
          rcases hstep with h|h|h|h|h|h|h|h <;> omega
        · have hbq_le2v : q.2 ≤ 2 * (v : ℤ) := (KnightBits.extent hqg).2.2.2
          have hbq3 : 3 ≤ q.2 := by rcases hstep with h|h|h|h|h|h|h|h <;> omega
          exact (ih (by omega) q.1 q.2 hbq3 (by omega) hbq_le2v
            (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
            (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
            (by omega)).mpr hqg
      · intro q _; ext <;> dsimp only <;> ring
      · intro q _; ext <;> dsimp only <;> ring
    rw [hbij]

theorem tbl1_down6 {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 2^m) (a b : ℤ)
    (hb3 : 3 ≤ b) (hb_hi : b ≤ 2 * (2 : ℤ)^m)
    (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : -12 + 3 * (2 * (u : ℤ) - b) ≤ 2 * a - b)
    (hapex : ¬ (u = 2^m ∧ b = 2 * (2 : ℤ)^m ∧ a = (2 : ℤ)^m)) :
    ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (6 * 2^m + u)) ↔
      tbl1Bit 11 (u % 16) (2 * a - b) (2 * (u : ℤ) - b).toNat = true := by
  rw [wave_down6 hm u hu a b hb3 hb_hi hmv0 hmv8 hdlo hapex, ← gen_nx u a b]
  have hd_eq : -2 * (-a) - b = 2 * a - b := by ring
  have hdlo_tbl : dLo (2 * (u : ℤ) - b).toNat ≤ -2 * (-a) - b := by
    unfold dLo; omega
  have hg := tbl1_sound_gen u (-a) b (by omega) hmv0 hmv8 hdlo_tbl
  dsimp only at hg
  rwa [hd_eq] at hg

/-! ## Section 6: `band12` and Full 7-Level Occupancy at `7*2^m` (`horiz_7s_down_occ`, `leaf4_proof`) -/

private lemma l4_reconstruct_band12
    (V : ℤ × ℤ → Prop) (D R B : ℤ × ℤ → ℤ) (T : ℤ)
    (init : ¬ V (0, 0))
    (endtime : ∀ p, V p → R p = 2 → B p = T)
    (inside : ∀ p, V p → ∀ q ∈ nbrs p, V q → R q = 0 →
      R p ≠ 0 ∧ B p ≤ B q + 1)
    (pair : ∀ p, V p → R p ≠ 0 → R p ≠ 2 →
      (R p = 3 ∧ D p = 1) ∨ ∃ z ∈ nbrs p, V z ∧ R z = 0 ∧ B z < B p)
    (early : ∀ p, V p → ∀ q ∈ nbrs p, q ∈ gen (B p - 1).toNat → V q)
    (contact : ∀ p, V p → R p ≠ 2 →
      let ext := fun q => q ∈ nbrs p ∧ q ∈ gen (B p).toNat ∧ ¬ V q
      ∃ q, ext q ∧ (R p = 0 → ∀ z, ext z → z = q) ∧
        (R p = 3 ∧ D p = 1 → ∃ z, ext z ∧ z ≠ q))
    (pos : ∀ p, V p → 0 ≤ B p)
    (t : ℕ) (ht : (t : ℤ) ≤ T) :
    ∀ p, V p → (p ∈ gen t ↔ R p = 0 ∧ B p < t) := by
  induction t with
  | zero =>
    intro p vp
    have ne : p ≠ (0, 0) := fun e => init (e ▸ vp)
    have := pos p vp
    simp [gen, ne, not_lt.mpr this]
  | succ t ih =>
    have prev := ih (by omega)
    intro p vp
    rw [KnightBits.birth_iff, prev p vp]
    have pb := pos p vp
    have active (card : ((nbrs p).filter fun q => q ∈ gen t).card = 1) :
        B p ≤ t := by
      obtain ⟨q, eq⟩ := Finset.card_eq_one.mp card
      obtain ⟨adj, live⟩ := Finset.mem_filter.mp (eq.symm ▸ Finset.mem_singleton_self q :
        q ∈ (nbrs p).filter fun z => z ∈ gen t)
      by_contra! lt
      have v := early p vp q adj (KnightBits.gen_le (by omega : t ≤ (B p - 1).toNat) live)
      have both := (prev q v).mp live
      have := (inside p vp q adj v both.1).2
      omega
    constructor
    · rintro (⟨a, b⟩ | card)
      · exact ⟨a, by omega⟩
      have le := active card
      refine ⟨?_, by omega⟩
      by_contra ne
      have ne' : R p ≠ 2 := by intro h; have := endtime p vp h; omega
      obtain ⟨q, ⟨adj, live, out⟩, _, twice⟩ := contact p vp ne'
      have past : (B p).toNat ≤ t := by omega
      have only (z : ℤ × ℤ) (edge : z ∈ nbrs p) (on' : z ∈ gen t) : z = q := by
        obtain ⟨u, eq⟩ := Finset.card_eq_one.mp card
        have a := Finset.mem_filter.mpr (And.intro edge on')
        have b := Finset.mem_filter.mpr (And.intro adj (KnightBits.gen_le past live))
        rw [eq, Finset.mem_singleton] at a b
        exact a.trans b.symm
      rcases pair p vp ne ne' with double | ⟨z, edge, vz, r, lt⟩
      · obtain ⟨z, ⟨edge, on', _⟩, diff⟩ := twice double
        exact diff (only z edge (KnightBits.gen_le past on'))
      · exact out ((only z edge ((prev z vz).mpr ⟨r, by omega⟩)) ▸ vz)
    · rintro ⟨hit, lt⟩
      by_cases earlier : B p < t
      · exact Or.inl ⟨hit, earlier⟩
      have at' : (B p).toNat = t := by omega
      obtain ⟨q, ⟨adj, live, _⟩, uniq, _⟩ := contact p vp (by omega)
      rw [at'] at live
      refine Or.inr (Finset.card_eq_one.mpr ⟨q, ?_⟩)
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨edge, lit⟩
        apply uniq hit
        refine ⟨edge, by rwa [at'], ?_⟩
        intro vz
        exact (inside p vp z edge vz ((prev z vz).mp lit).1).1 hit
      · rintro rfl
        exact ⟨adj, live⟩

private def inV6Local (a b : ℤ) : Bool :=
  let d := 2 * a - |b|
  decide (1 ≤ d ∧ d ≤ 2)

private def checkBox6_L2L3 (gs : List (ℕ × ℕ)) : Bool :=
  (List.range 9).all fun ib =>
    let b : ℤ := -4 + (ib : ℤ)
    ([1, 2] : List ℤ).all fun d =>
      if (|b| + d) % 2 != 0 then true
      else
        let a := (|b| + d) / 2
        let r := (a - d - 1) % 4
        if r != 2 then
          let uB := (a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)).toNat
          let okL2 := steps.all fun st =>
            let aq := a + st.1
            let bq := b - st.2
            if inV6Local aq bq then true
            else
              let r1 := b6ReadAt gs (uB - 1) aq bq
              r1.1 && (!r1.2)
          let okL3Dom :=
            if r == 0 then
              steps.all fun st =>
                let aq := a + st.1
                let bq := b - st.2
                if inV6Local aq bq then true
                else (b6ReadAt gs uB aq bq).1
            else true
          let okW := checkStepWitnesses r d fun st =>
            let aq := a + st.1
            let bq := b - st.2
            let r0 := b6ReadAt gs uB aq bq
            (!inV6Local aq bq) && r0.1 && r0.2
          okL2 && okL3Dom && okW
        else
          steps.all fun st =>
            let aq := a + st.1
            let bq := b - st.2
            if inV6Local aq bq then true
            else
              (List.range 6).any fun k =>
                let uLk := k + 1
                let r0 := b6ReadAt gs uLk aq bq
                r0.1 && (!r0.2) &&
                steps.any fun dst =>
                  let rnb := b6ReadAt gs (uLk - 1) (aq + dst.1) (bq - dst.2)
                  rnb.1 && rnb.2

private def checkBox6_Occ (gs : List (ℕ × ℕ)) : Bool :=
  (List.range 4).all fun ib =>
    let b : ℤ := 1 + (ib : ℤ)
    ([0, 3, 4, 5, 6] : List ℤ).all fun d =>
      if (b + d) % 2 != 0 then true
      else
        let a := (b + d) / 2
        let exp := l4_occBoolMod 32 a b
        (List.range 6).any fun k =>
          let uLk := k + 1
          let r0 := b6ReadAt gs uLk a b
          r0.1 && (r0.2 == exp) &&
          (exp ||
            steps.any fun dst =>
              let rnb := b6ReadAt gs (uLk - 1) (a + dst.1) (b - dst.2)
              rnb.1 && rnb.2)

private theorem checkBox6_L2L3_ok : checkBox6_L2L3 box6Grids = true := by decide +kernel
private theorem checkBox6_Occ_ok : checkBox6_Occ box6Grids = true := by decide +kernel

private lemma extract_box6_L2L3 (gs : List (ℕ × ℕ)) (hok : checkBox6_L2L3 gs = true)
    (ib : ℕ) (hib : ib < 9) (d : ℤ) (hd : d ∈ ([1, 2] : List ℤ)) :
    let b : ℤ := -4 + (ib : ℤ)
    (if (|b| + d) % 2 != 0 then true
     else
       let a := (|b| + d) / 2
       let r := (a - d - 1) % 4
       if r != 2 then
         let uB := (a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)).toNat
         let okL2 := steps.all fun st =>
           let aq := a + st.1
           let bq := b - st.2
           if inV6Local aq bq then true
           else
             let r1 := b6ReadAt gs (uB - 1) aq bq
             r1.1 && (!r1.2)
         let okL3Dom :=
           if r == 0 then
             steps.all fun st =>
               let aq := a + st.1
               let bq := b - st.2
               if inV6Local aq bq then true
               else (b6ReadAt gs uB aq bq).1
           else true
         let okW := checkStepWitnesses r d fun st =>
           let aq := a + st.1
           let bq := b - st.2
           let r0 := b6ReadAt gs uB aq bq
           (!inV6Local aq bq) && r0.1 && r0.2
         okL2 && okL3Dom && okW
       else
         steps.all fun st =>
           let aq := a + st.1
           let bq := b - st.2
           if inV6Local aq bq then true
           else
             (List.range 6).any fun k =>
               let uLk := k + 1
               let r0 := b6ReadAt gs uLk aq bq
               r0.1 && (!r0.2) &&
               steps.any fun dst =>
                 let rnb := b6ReadAt gs (uLk - 1) (aq + dst.1) (bq - dst.2)
                 rnb.1 && rnb.2) = true :=
  List.all_eq_true.mp (all_range_of hok hib) d hd

private lemma extract_box6_Occ (gs : List (ℕ × ℕ)) (hok : checkBox6_Occ gs = true)
    (ib : ℕ) (hib : ib < 4) (d : ℤ) (hd : d ∈ ([0, 3, 4, 5, 6] : List ℤ)) :
    let b : ℤ := 1 + (ib : ℤ)
    (if (b + d) % 2 != 0 then true
     else
       let a := (b + d) / 2
       let exp := l4_occBoolMod 32 a b
       (List.range 6).any fun k =>
         let uLk := k + 1
         let r0 := b6ReadAt gs uLk a b
         r0.1 && (r0.2 == exp) &&
         (exp ||
           steps.any fun dst =>
             let rnb := b6ReadAt gs (uLk - 1) (a + dst.1) (b - dst.2)
             rnb.1 && rnb.2)) = true :=
  List.all_eq_true.mp (all_range_of hok hib) d hd

private def l4_occPeriodBool (d a : ℤ) : Bool :=
  decide (d = 0 ∨
   (d = 3 ∧ a % 2 = 0) ∨
   (d = 4 ∧ a % 2 = 1) ∨
   (d = 5 ∧ a % 2 = 0) ∨
   (d = 6 ∧ (a % 4 = 0 ∨ a % 4 = 1 ∨ a % 8 = 7)))

private def mod32L2NotR2Step (tb : ℕ → ℤ → ℕ → Bool) (aRep bRep d : ℤ) (st : Cell) : Bool :=
  let r := (aRep - d - 1) % 4
  let uBRep : ℤ := aRep + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
  let umB1 : ℕ := ((uBRep - 1) % 16).toNat
  let aq := aRep + st.1
  let bq := bRep - st.2
  let dq := 2 * aq - bq
  if 1 ≤ dq ∧ dq ≤ 2 then true
  else
    let mv1 := 2 * (uBRep - 1) - bq
    if mv1 < 0 then true
    else decide (mv1 ≤ 8 ∧ -12 + 3 * mv1 ≤ dq) && (!tb umB1 dq mv1.toNat)

private def mod32L2R2Step (tb : ℕ → ℤ → ℕ → Bool) (aRep bRep : ℤ) (st : Cell) : Bool :=
  let aq := aRep + st.1
  let bq := bRep - st.2
  let dq := 2 * aq - bq
  if 1 ≤ dq ∧ dq ≤ 2 then true
  else
    (List.range 7).any fun dmv =>
      if (bq + (dmv : ℤ)) % 2 != 0 then false
      else
        let uLkRep := (bq + (dmv : ℤ)) / 2
        let umLk := (uLkRep % 16).toNat
        let umLk1 := ((uLkRep - 1) % 16).toNat
        let okDir :=
          (List.range dmv).all fun mvEnd =>
            if (bq + (mvEnd : ℤ)) % 32 == 30 then
              decide (-12 + 3 * (mvEnd : ℤ) ≤ dq) && (!tb 15 dq mvEnd)
            else true
        okDir &&
        decide (-12 + 3 * (dmv : ℤ) ≤ dq) &&
        (!tb umLk dq dmv) &&
        steps.any fun dst =>
          let aqq := aq + dst.1
          let bqq := bq - dst.2
          let dqq := 2 * aqq - bqq
          let mvqq := 2 * (uLkRep - 1) - bqq
          decide (0 ≤ mvqq ∧ mvqq ≤ 8 ∧ -12 + 3 * mvqq ≤ dqq) &&
          tb umLk1 dqq mvqq.toNat

private def mod32L3DomStep (aRep bRep d : ℤ) (st : Cell) : Bool :=
  let r := (aRep - d - 1) % 4
  let uBRep : ℤ := aRep + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
  let aq := aRep + st.1
  let bq := bRep - st.2
  let dq := 2 * aq - bq
  if 1 ≤ dq ∧ dq ≤ 2 then true
  else
    let mv0 := 2 * uBRep - bq
    if mv0 < 0 then true
    else decide (mv0 ≤ 8 ∧ -12 + 3 * mv0 ≤ dq)

private def mod32L3WitStep (tb : ℕ → ℤ → ℕ → Bool) (aRep bRep d : ℤ) (st : Cell) : Bool :=
  let r := (aRep - d - 1) % 4
  let uBRep : ℤ := aRep + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
  let umB : ℕ := (uBRep % 16).toNat
  let aq := aRep + st.1
  let bq := bRep - st.2
  let dq := 2 * aq - bq
  let mv0 := 2 * uBRep - bq
  (!decide (1 ≤ dq ∧ dq ≤ 2)) &&
  decide (0 ≤ mv0 ∧ mv0 ≤ 8 ∧ -12 + 3 * mv0 ≤ dq) &&
  tb umB dq mv0.toNat

private def checkMod32_6s_L2_notR2 (tb : ℕ → ℤ → ℕ → Bool) : Bool :=
  (List.range 32).all fun r32 =>
    let bRep : ℤ := 64 + (r32 : ℤ)
    ([1, 2] : List ℤ).all fun d =>
      if (bRep + d) % 2 != 0 then true
      else
        let aRep := (bRep + d) / 2
        if (aRep - d - 1) % 4 != 2 then
          steps.all (mod32L2NotR2Step tb aRep bRep d)
        else true

private def checkMod32_6s_L2_R2 (tb : ℕ → ℤ → ℕ → Bool) : Bool :=
  (List.range 32).all fun r32 =>
    let bRep : ℤ := 64 + (r32 : ℤ)
    ([1, 2] : List ℤ).all fun d =>
      if (bRep + d) % 2 != 0 then true
      else
        let aRep := (bRep + d) / 2
        if (aRep - d - 1) % 4 == 2 then
          steps.all (mod32L2R2Step tb aRep bRep)
        else true

private def checkMod32_6s_L3 (tb : ℕ → ℤ → ℕ → Bool) : Bool :=
  (List.range 32).all fun r32 =>
    let bRep : ℤ := 64 + (r32 : ℤ)
    ([1, 2] : List ℤ).all fun d =>
      if (bRep + d) % 2 != 0 then true
      else
        let aRep := (bRep + d) / 2
        let r := (aRep - d - 1) % 4
        if r != 2 then
          (if r == 0 then steps.all (mod32L3DomStep aRep bRep d) else true) &&
          checkStepWitnesses r d (mod32L3WitStep tb aRep bRep d)
        else true

private def checkMod32_6s_Occ (tb : ℕ → ℤ → ℕ → Bool) : Bool :=
  (List.range 32).all fun r32 =>
    let bRep : ℤ := 64 + (r32 : ℤ)
    ([0, 3, 4, 5, 6] : List ℤ).all fun d =>
      if (bRep + d) % 2 != 0 then true
      else
        let aRep := (bRep + d) / 2
        let exp := l4_occPeriodBool d aRep
        let okDirect :=
          (List.range 6).all fun mvEnd =>
            if (bRep + (mvEnd : ℤ)) % 32 == 0 then
              let expHere := if d == 4 && mvEnd == 2 then false else if 3 * (mvEnd : ℤ) < d then false else exp
              decide (-12 + 3 * (mvEnd : ℤ) ≤ d) && (tb 0 d mvEnd == expHere)
            else true
        let okLock :=
          (List.range 7).any fun dmv =>
            if (bRep + (dmv : ℤ)) % 2 != 0 then false
            else
              let uLkRep := (bRep + (dmv : ℤ)) / 2
              let umLk := (uLkRep % 16).toNat
              let umLk1 := ((uLkRep - 1) % 16).toNat
              decide (-12 + 3 * (dmv : ℤ) ≤ d) &&
              (tb umLk d dmv == exp) &&
              (exp ||
                steps.any fun dst =>
                  let aq := aRep + dst.1
                  let bq := bRep - dst.2
                  let dq := 2 * aq - bq
                  let mvq := 2 * (uLkRep - 1) - bq
                  decide (0 ≤ mvq ∧ mvq ≤ 8 ∧ -12 + 3 * mvq ≤ dq) &&
                  tb umLk1 dq mvq.toNat)
        okDirect && okLock

private theorem checkMod32_6s_L2_notR2_ok : checkMod32_6s_L2_notR2 (tbl1Bit 11) = true := by decide +kernel
private theorem checkMod32_6s_L2_R2_ok : checkMod32_6s_L2_R2 (tbl1Bit 11) = true := by decide +kernel
private theorem checkMod32_6s_L3_ok : checkMod32_6s_L3 (tbl1Bit 11) = true := by decide +kernel
private theorem checkMod32_6s_Occ_ok : checkMod32_6s_Occ (tbl1Bit 11) = true := by decide +kernel

private lemma extract_mod32_6s_L2_notR2 (tb : ℕ → ℤ → ℕ → Bool)
    (hok : checkMod32_6s_L2_notR2 tb = true)
    (r32 : ℕ) (hr32 : r32 < 32) (d : ℤ) (hd : d ∈ ([1, 2] : List ℤ))
    (bRep aRep : ℤ) (hbRep : bRep = 64 + (r32 : ℤ)) (hpar : (bRep + d) % 2 = 0)
    (haRep : aRep = (bRep + d) / 2) (hr : (aRep - d - 1) % 4 ≠ 2)
    (st : Cell) (hst : st ∈ steps) :
    mod32L2NotR2Step tb aRep bRep d st = true := by
  have h1 := List.all_eq_true.mp (all_range_of hok hr32) d hd
  dsimp only at h1
  rw [← hbRep] at h1
  have hp : ¬ (((bRep + d) % 2 != 0) = true) := by rw [hpar]; decide
  rw [if_neg hp, ← haRep, if_pos (bne_iff_ne.mpr hr)] at h1
  exact List.all_eq_true.mp h1 st hst

private lemma extract_mod32_6s_L2_R2 (tb : ℕ → ℤ → ℕ → Bool)
    (hok : checkMod32_6s_L2_R2 tb = true)
    (r32 : ℕ) (hr32 : r32 < 32) (d : ℤ) (hd : d ∈ ([1, 2] : List ℤ))
    (bRep aRep : ℤ) (hbRep : bRep = 64 + (r32 : ℤ)) (hpar : (bRep + d) % 2 = 0)
    (haRep : aRep = (bRep + d) / 2) (hr : (aRep - d - 1) % 4 = 2)
    (st : Cell) (hst : st ∈ steps) :
    mod32L2R2Step tb aRep bRep st = true := by
  have h1 := List.all_eq_true.mp (all_range_of hok hr32) d hd
  dsimp only at h1
  rw [← hbRep] at h1
  have hp : ¬ (((bRep + d) % 2 != 0) = true) := by rw [hpar]; decide
  rw [if_neg hp, ← haRep, if_pos (beq_iff_eq.mpr hr)] at h1
  exact List.all_eq_true.mp h1 st hst

private lemma extract_mod32_6s_L3 (tb : ℕ → ℤ → ℕ → Bool)
    (hok : checkMod32_6s_L3 tb = true)
    (r32 : ℕ) (hr32 : r32 < 32) (d : ℤ) (hd : d ∈ ([1, 2] : List ℤ))
    (bRep aRep : ℤ) (hbRep : bRep = 64 + (r32 : ℤ)) (hpar : (bRep + d) % 2 = 0)
    (haRep : aRep = (bRep + d) / 2) (hr : (aRep - d - 1) % 4 ≠ 2) :
    ((if ((aRep - d - 1) % 4) == 0 then steps.all (mod32L3DomStep aRep bRep d) else true) = true) ∧
    (checkStepWitnesses ((aRep - d - 1) % 4) d (mod32L3WitStep tb aRep bRep d) = true) := by
  have h1 := List.all_eq_true.mp (all_range_of hok hr32) d hd
  dsimp only at h1
  rw [← hbRep] at h1
  have hp : ¬ (((bRep + d) % 2 != 0) = true) := by rw [hpar]; decide
  rw [if_neg hp, ← haRep, if_pos (bne_iff_ne.mpr hr)] at h1
  exact Bool.and_eq_true_iff.mp h1

private lemma mod32_decomp (b d : ℤ) (hpar : (b + d) % 2 = 0) :
    ∃ (r32 : ℕ) (bRep aRep k32 : ℤ),
      r32 < 32 ∧
      bRep = 64 + (r32 : ℤ) ∧
      (bRep + d) % 2 = 0 ∧
      aRep = (bRep + d) / 2 ∧
      b = bRep + 32 * k32 ∧
      (b + d) / 2 = aRep + 16 * k32 := by
  refine ⟨(b % 32).toNat, 64 + ((b % 32).toNat : ℤ), (64 + ((b % 32).toNat : ℤ) + d) / 2,
    (b - (64 + ((b % 32).toNat : ℤ))) / 32, by omega, rfl, by omega, rfl, by omega, by omega⟩

private lemma uB_decomp {m : ℕ} (hm5 : 5 ≤ m) (a b d r : ℤ)
    (hb5 : 5 ≤ b) (hblt : b < 2 * (2 : ℤ)^m) (hd : d = 1 ∨ d = 2) (hd_eq : d = 2 * a - b)
    (hr_def : r = (a - d - 1) % 4) (hr2 : r ≠ 2) :
    ∃ uB : ℕ, 1 ≤ uB ∧ uB ≤ 2^m - 1 ∧
      (uB : ℤ) = a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have hs4 : ((2 : ℤ)^m) % 4 = 0 := by
    have dv : (2 : ℤ)^2 ∣ (2 : ℤ)^m := pow_dvd_pow 2 (by omega)
    norm_num at dv; exact Int.emod_eq_zero_of_dvd dv
  let uZ : ℤ := a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
  have huZ : 1 ≤ uZ ∧ uZ ≤ (2 : ℤ)^m - 1 := by dsimp only [uZ]; split_ifs <;> omega
  have hcast : ((2^m - 1 : ℕ) : ℤ) = (2 : ℤ)^m - 1 := by
    have : 1 ≤ 2^m := Nat.one_le_pow m 2 (by decide)
    rw [Nat.cast_sub this]; push_cast; rfl
  refine ⟨uZ.toNat, by omega, ?_, Int.toNat_of_nonneg (by omega)⟩
  have : (uZ.toNat : ℤ) ≤ ((2^m - 1 : ℕ) : ℤ) := by rw [hcast]; omega
  exact_mod_cast this

private lemma l4_witness_sound {p : Cell} {t : ℕ} {V : Cell → Prop} {R D : ℤ}
    {f : Cell → Bool}
    (hf_fwd : ∀ st ∈ steps, f st = true → p + st ∈ gen t ∧ ¬ V (p + st))
    (hf_r0 : R = 0 → ∀ st ∈ steps, p + st ∈ gen t ∧ ¬ V (p + st) → f st = true)
    (hok : checkStepWitnesses R D f = true) :
    let ext := fun q => q ∈ nbrs p ∧ q ∈ gen t ∧ ¬ V q
    ∃ q, ext q ∧ (R = 0 → ∀ z, ext z → z = q) ∧
      (R = 3 ∧ D = 1 → ∃ z, ext z ∧ z ≠ q) := by
  intro ext
  unfold checkStepWitnesses at hok
  obtain ⟨st1, hst1_mem, h1⟩ := List.any_eq_true.mp hok
  obtain ⟨h1a, hR3⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hf1, hR0⟩ := Bool.and_eq_true_iff.mp h1a
  have hst1_nbr : p + st1 ∈ nbrs p := by
    rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]
    exact ⟨st1, hst1_mem, rfl⟩
  have hext1 : ext (p + st1) := ⟨hst1_nbr, (hf_fwd st1 hst1_mem hf1).1, (hf_fwd st1 hst1_mem hf1).2⟩
  refine ⟨p + st1, hext1, ?_, ?_⟩
  · intro hr0 z ⟨hzn, hzg, hzv⟩
    rw [if_pos (beq_iff_eq.mpr hr0)] at hR0
    rw [← KnightBits.adj, List.mem_toFinset, List.mem_map] at hzn
    obtain ⟨st2, hst2_mem, rfl⟩ := hzn
    have hf2 : f st2 = true := hf_r0 hr0 st2 hst2_mem ⟨hzg, hzv⟩
    have hall2 := List.all_eq_true.mp hR0 st2 hst2_mem
    rw [hf2, Bool.not_true, Bool.false_or, beq_iff_eq] at hall2
    rw [hall2]
  · rintro ⟨hr3, hd1⟩
    have hcond31 : ((R == 3) && (D == 1)) = true := by
      rw [beq_iff_eq.mpr hr3, beq_iff_eq.mpr hd1]; rfl
    rw [if_pos hcond31] at hR3
    obtain ⟨st2, hst2_mem, h2⟩ := List.any_eq_true.mp hR3
    obtain ⟨hf2, hne2⟩ := Bool.and_eq_true_iff.mp h2
    have hst2_nbr : p + st2 ∈ nbrs p := by
      rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]
      exact ⟨st2, hst2_mem, rfl⟩
    refine ⟨p + st2, ⟨hst2_nbr, (hf_fwd st2 hst2_mem hf2).1, (hf_fwd st2 hst2_mem hf2).2⟩, ?_⟩
    intro heq
    have hst_eq : st2 = st1 := add_left_cancel heq
    rw [hst_eq, bne_self_eq_false] at hne2
    exact Bool.noConfusion hne2

private lemma copy_up6_iff {m : ℕ} (hm : 5 ≤ m) (t : ℕ) (ht : t < 4 * 2^m) (a yo : ℤ)
    (hc1 : 0 ≤ a + 2 * yo) (hc2 : yo ≤ 2 * (2 : ℤ)^m + 2 * a) :
    ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + yo) ∈ gen (4 * 2^m + t)) ↔
      ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - yo) ∈ gen t) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hg2 : Gates (2^(m + 2)) := KnightGate.gates (by omega) KnightGate.sound
  have hpowN : 4 * 2^m = 2^(m + 2) := by rw [pow_succ, pow_succ]; ring
  have hpowZ : ((2^(m + 2) : ℕ) : ℤ) = 4 * (2 : ℤ)^m := by push_cast; rw [pow_succ, pow_succ]; ring
  let p : Cell := (4 * (2 : ℤ)^m + a, -(2 * (2 : ℤ)^m - yo))
  have hcopy := KnightUnguarded.copy_lt (n := m + 2) (by omega) hg2 t
    (by rwa [← hpowN]) p (by dsimp only [p]; omega) (by dsimp only [p]; omega)
  unfold Agree at hcopy
  have htip : p + tip (2^(m + 2)) = (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + yo) := by
    unfold tip; rw [hpowZ]
    exact Prod.ext (by dsimp only [p, Prod.fst_add]; ring)
                   (by dsimp only [p, Prod.snd_add]; ring)
  rw [htip, ← hpowN] at hcopy
  rw [← hcopy]; dsimp only [p]; exact gen_ny t _ _

private def inV6Global (m : ℕ) (p : Cell) : Prop :=
  0 < p.2 ∧ p.2 < 4 * (2 : ℤ)^m ∧
  1 ≤ 2 * (p.1 - 12 * (2 : ℤ)^m) - |p.2 - 2 * (2 : ℤ)^m| ∧
  2 * (p.1 - 12 * (2 : ℤ)^m) - |p.2 - 2 * (2 : ℤ)^m| ≤ 2

set_option maxHeartbeats 600000 in
private lemma l4_early_6s_up {m : ℕ} (hm5 : 5 ≤ m) (a b d r bp : ℤ)
    (hb_lo : -2 * (2 : ℤ)^m < b) (hup : b ≤ -5)
    (hd12 : d = 1 ∨ d = 2) (hd_eq : d = 2 * a + b)
    (hr_def : r = (a - d - 1) % 4)
    (hbp_def : bp = if r = 2 then 7 * (2 : ℤ)^m else
      6 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0))
    (q : Cell) (hqn : q ∈ nbrs (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b))
    (hqg : q ∈ gen (bp - 1).toNat) :
    inV6Global m q := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have hs4 : ((2 : ℤ)^m) % 4 = 0 := by
    have dv : (2 : ℤ)^2 ∣ (2 : ℤ)^m := pow_dvd_pow 2 (by omega)
    norm_num at dv; exact Int.emod_eq_zero_of_dvd dv
  have hstep := (mem_nbrs' q (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)).mp hqn
  dsimp only at hstep
  have hq2_n : (q.1 - 8 * (2 : ℤ)^m, 4 * (2 : ℤ)^m - q.2) ∈ nbrs (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) := by
    rw [mem_nbrs']; dsimp only; rcases hstep with h|h|h|h|h|h|h|h <;> omega
  let bp2 : ℤ := if r = 2 then 3 * (2 : ℤ)^m else
    2 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
  have hbp_diff : bp - 1 = 4 * (2 : ℤ)^m + (bp2 - 1) := by
    rw [hbp_def]; dsimp only [bp2]; split_ifs <;> ring
  have hbp2_bounds : 1 ≤ bp2 ∧ bp2 ≤ 3 * (2 : ℤ)^m := by
    dsimp only [bp2]; split_ifs <;> omega
  have hc4 : ((4 * 2^m : ℕ) : ℤ) = 4 * (2 : ℤ)^m := by push_cast; rfl
  have ht_eq : (bp - 1).toNat = 4 * 2^m + (bp2 - 1).toNat := by omega
  rw [ht_eq] at hqg
  have hq_form : q = (12 * (2 : ℤ)^m + (q.1 - 12 * (2 : ℤ)^m), 2 * (2 : ℤ)^m + (q.2 - 2 * (2 : ℤ)^m)) :=
    Prod.ext (by ring) (by ring)
  rw [hq_form] at hqg
  have hcopy := (copy_up6_iff hm5 (bp2 - 1).toNat (by omega)
    (q.1 - 12 * (2 : ℤ)^m) (q.2 - 2 * (2 : ℤ)^m)
    (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
    (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)).mp hqg
  have hq2_eq : (4 * (2 : ℤ)^m + (q.1 - 12 * (2 : ℤ)^m), 2 * (2 : ℤ)^m - (q.2 - 2 * (2 : ℤ)^m)) =
      (q.1 - 8 * (2 : ℤ)^m, 4 * (2 : ℤ)^m - q.2) :=
    Prod.ext (by ring) (by ring)
  rw [hq2_eq] at hcopy
  have ha_sub : (4 * (2 : ℤ)^m + a) - 4 * (2 : ℤ)^m = a := by ring
  have hb_sub : (2 * (2 : ℤ)^m + b) - 2 * (2 : ℤ)^m = b := by ring
  have hd_sub : 2 * a - |b| = d := by rw [abs_of_neg (by omega), hd_eq]; ring
  have hr_sub : (a - d - 1) % 4 = r := hr_def.symm
  have h2_fn := leaf2_proof
  unfold Leaf2Prop at h2_fn
  have hhl2 := h2_fn m (by omega)
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b)
    ⟨by dsimp only; omega, by dsimp only; omega,
     by dsimp only; simp only [ha_sub, hb_sub, hd_sub]; omega,
     by dsimp only; simp only [ha_sub, hb_sub, hd_sub]; omega⟩
    (q.1 - 8 * (2 : ℤ)^m, 4 * (2 : ℤ)^m - q.2) hq2_n
  dsimp only at hhl2
  simp only [ha_sub, hb_sub, hd_sub, hr_sub] at hhl2
  have hV2 := hhl2 hcopy
  unfold inV6Global
  rw [show q.1 - 8 * (2 : ℤ)^m - 4 * (2 : ℤ)^m = q.1 - 12 * (2 : ℤ)^m by ring,
      show 4 * (2 : ℤ)^m - q.2 - 2 * (2 : ℤ)^m = -(q.2 - 2 * (2 : ℤ)^m) by ring, abs_neg] at hV2
  exact ⟨by omega, by omega, hV2.2.2.1, hV2.2.2.2⟩

private lemma l4_early_6s_box {m : ℕ} (hm5 : 5 ≤ m) (a b d r bp : ℤ) (st : Cell)
    (hb_lo : -4 ≤ b) (hb_hi : b ≤ 4) (hd12 : d = 1 ∨ d = 2) (hd_eq : d = 2 * a - |b|)
    (hr_def : r = (a - d - 1) % 4)
    (hbp_def : bp = if r = 2 then 7 * (2 : ℤ)^m else
      6 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0))
    (hst_mem : st ∈ steps)
    (hnv : ¬ inV6Global m (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)))
    (hqg : (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) ∈ gen (bp - 1).toNat) :
    False := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have h32N : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
  have hst_b := l4_step_bounds hst_mem
  have hnv_loc : inV6Local (a + st.1) (b - st.2) = false := by
    unfold inV6Local; dsimp only; apply decide_eq_false
    intro hdq; apply hnv; unfold inV6Global; dsimp only
    rw [show 12 * (2 : ℤ)^m + (a + st.1) - 12 * (2 : ℤ)^m = a + st.1 by ring,
        show 2 * (2 : ℤ)^m - (b - st.2) - 2 * (2 : ℤ)^m = -(b - st.2) by ring, abs_neg]
    exact ⟨by omega, by omega, hdq.1, hdq.2⟩
  let ib : ℕ := (b + 4).toNat
  have hd_mem : d ∈ ([1, 2] : List ℤ) := by rcases hd12 with h | h <;> rw [h] <;> decide
  have hbox_ok := checkBox6_L2L3_ok
  have hb6_fn := b6ReadAt_sound hm5
  generalize box6Grids = gs at hbox_ok hb6_fn
  have h2 := extract_box6_L2L3 gs hbox_ok ib (by dsimp only [ib]; omega) d hd_mem
  dsimp only at h2
  have hb_eq : -4 + (ib : ℤ) = b := by dsimp only [ib]; omega
  have hpar_not : ¬ (((|b| + d) % 2 != 0) = true) := by
    have : (|b| + d) % 2 = 0 := by omega
    rw [this]; decide
  rw [hb_eq, if_neg hpar_not, show (|b| + d) / 2 = a by omega, ← hr_def] at h2
  by_cases hr2 : r ≠ 2
  · rw [show (r != 2) = true by exact bne_iff_ne.mpr hr2, if_pos rfl] at h2
    have hdom := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h2).1).1
    have hst_ok := List.all_eq_true.mp hdom st hst_mem
    change (if inV6Local (a + st.1) (b - st.2) then true else _) = true at hst_ok
    rw [hnv_loc, if_neg (by decide), Bool.and_eq_true, Bool.not_eq_true'] at hst_ok
    let uB : ℕ := (a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)).toNat
    have huB_pos : 1 ≤ uB ∧ uB ≤ 4 := by
      rw [abs_eq_max_neg] at hd_eq; dsimp only [uB]; split_ifs <;> omega
    have hc6 : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; rfl
    have ht_eq : (bp - 1).toNat = 6 * 2^m + (uB - 1) := by
      rw [hbp_def, if_neg hr2]; rw [abs_eq_max_neg] at hd_eq; dsimp only [uB]; split_ifs <;> omega
    rw [ht_eq] at hqg
    have hsnd := hb6_fn (uB - 1) (by omega) (a + st.1) (b - st.2) hst_ok.1
    rw [hst_ok.2] at hsnd
    exact Bool.noConfusion (hsnd.mp hqg)
  · have hr_eq2 : r = 2 := Decidable.of_not_not hr2
    rw [hr_eq2] at h2
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false] at h2
    have hst_ok := List.all_eq_true.mp h2 st hst_mem
    change (if inV6Local (a + st.1) (b - st.2) then true else _) = true at hst_ok
    rw [hnv_loc, if_neg (by decide)] at hst_ok
    obtain ⟨k, hk6, hlk⟩ := any_range_of hst_ok
    obtain ⟨h12, hnb⟩ := Bool.and_eq_true_iff.mp hlk
    obtain ⟨hr0_1, hr0_2⟩ := Bool.and_eq_true_iff.mp h12
    rw [Bool.not_eq_true'] at hr0_2
    obtain ⟨dst, hdst_mem, hdst_ok⟩ := List.any_eq_true.mp hnb
    obtain ⟨hrnb_1, hrnb_2⟩ := Bool.and_eq_true_iff.mp hdst_ok
    have hdead_lk : (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) ∉ gen (6 * 2^m + (k + 1)) := by
      intro hm0
      have := (hb6_fn (k + 1) (by omega) (a + st.1) (b - st.2) hr0_1).mp hm0
      rw [hr0_2] at this; exact Bool.noConfusion this
    have hlive_nb : (12 * (2 : ℤ)^m + (a + st.1 + dst.1), 2 * (2 : ℤ)^m - (b - st.2 - dst.2)) ∈ gen (6 * 2^m + k) :=
      (hb6_fn k (by omega) (a + st.1 + dst.1) (b - st.2 - dst.2) hrnb_1).mpr hrnb_2
    have hlock : Locked (6 * 2^m + (k + 1)) (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) := by
      refine Or.inr ⟨(12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) + dst, ?_, ?_⟩
      · rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]; exact ⟨dst, hdst_mem, rfl⟩
      · rw [show (6 * 2^m + (k + 1)) - 1 = 6 * 2^m + k by omega]
        have hpt : (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) + dst =
            (12 * (2 : ℤ)^m + (a + st.1 + dst.1), 2 * (2 : ℤ)^m - (b - st.2 - dst.2)) :=
          Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
        rwa [hpt]
    have hc7 : ((7 * 2^m : ℕ) : ℤ) = 7 * (2 : ℤ)^m := by push_cast; rfl
    have ht_eq : (bp - 1).toNat = 7 * 2^m - 1 := by rw [hbp_def, if_pos hr_eq2]; omega
    rw [ht_eq, KnightSettle.stable (by omega : 0 < 6 * 2^m + (k + 1))
          (by omega : 6 * 2^m + (k + 1) ≤ 7 * 2^m - 1) hlock] at hqg
    exact hdead_lk hqg

private lemma l4_early_6s_regB_inband {m : ℕ} (hm5 : 5 ≤ m) (a b d r bp : ℤ) (st : Cell)
    (hb5 : 5 ≤ b) (hblt : b < 2 * (2 : ℤ)^m) (hd12 : d = 1 ∨ d = 2) (hd_eq : d = 2 * a - b)
    (hr_def : r = (a - d - 1) % 4)
    (hbp_def : bp = if r = 2 then 7 * (2 : ℤ)^m else
      6 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0))
    (hst_mem : st ∈ steps)
    (hdq_in : 1 ≤ 2 * (a + st.1) - (b - st.2) ∧ 2 * (a + st.1) - (b - st.2) ≤ 2)
    (hnv : ¬ inV6Global m (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)))
    (hqg : (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) ∈ gen (bp - 1).toNat) :
    False := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have h32N : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
  have hst_b := l4_step_bounds hst_mem
  have hbq_ge2s : 2 * (2 : ℤ)^m ≤ b - st.2 := by
    by_contra hlt
    apply hnv; unfold inV6Global; dsimp only
    rw [show 12 * (2 : ℤ)^m + (a + st.1) - 12 * (2 : ℤ)^m = a + st.1 by ring,
        show 2 * (2 : ℤ)^m - (b - st.2) - 2 * (2 : ℤ)^m = -(b - st.2) by ring, abs_neg,
        abs_of_nonneg (by omega)]
    exact ⟨by omega, by omega, hdq_in.1, hdq_in.2⟩
  have hbp_pos : 0 < (bp - 1).toNat := by rw [hbp_def]; split_ifs <;> omega
  rcases (by omega : b - st.2 = 2 * (2 : ℤ)^m ∨
      (a = (2 : ℤ)^m ∧ b = 2 * (2 : ℤ)^m - 1 ∧ a + st.1 = (2 : ℤ)^m + 1 ∧ b - st.2 = 2 * (2 : ℤ)^m + 1 ∧ d = 1))
      with hbq_2s | hcorner
  · rw [hbq_2s, sub_self] at hqg
    exact axis_y_dark _ _ (by omega) hqg
  · have hs4 : ((2 : ℤ)^m) % 4 = 0 := by
      have dv : (2 : ℤ)^2 ∣ (2 : ℤ)^m := pow_dvd_pow 2 (by omega)
      norm_num at dv; exact Int.emod_eq_zero_of_dvd dv
    have hr_c2 : r = 2 := by rw [hr_def, hcorner.1, hcorner.2.2.2.2]; omega
    have hc7 : ((7 * 2^m : ℕ) : ℤ) = 7 * (2 : ℤ)^m := by push_cast; rfl
    have ht_c : (bp - 1).toNat = 6 * 2^m + (2^m - 1) := by rw [hbp_def, if_pos hr_c2]; omega
    rw [ht_c, hcorner.2.2.1, hcorner.2.2.2.1,
        show 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m + 1) = -1 by ring, gen_ny] at hqg
    have hpt_c : (12 * (2 : ℤ)^m + ((2 : ℤ)^m + 1), (1 : ℤ)) =
        (12 * (2 : ℤ)^m + ((2 : ℤ)^m + 1), 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - 1)) :=
      Prod.ext rfl (by ring)
    rw [hpt_c] at hqg
    have hcast_m1 : ((2^m - 1 : ℕ) : ℤ) = (2 : ℤ)^m - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    exact diamond_6s_empty (by omega) (2^m - 1) ((2 : ℤ)^m + 1) (2 * (2 : ℤ)^m - 1)
      (by omega) (by omega) (by omega) hqg

private lemma l4_early_6s_regB_notR2 {m : ℕ} (hm5 : 5 ≤ m) (a b d r bp : ℤ) (st : Cell)
    (hb5 : 5 ≤ b) (hblt : b < 2 * (2 : ℤ)^m) (hd12 : d = 1 ∨ d = 2) (hd_eq : d = 2 * a - b)
    (hr_def : r = (a - d - 1) % 4) (hr2 : r ≠ 2)
    (hbp_def : bp = if r = 2 then 7 * (2 : ℤ)^m else
      6 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0))
    (hst_mem : st ∈ steps)
    (hnv_dq : ¬ (1 ≤ 2 * (a + st.1) - (b - st.2) ∧ 2 * (a + st.1) - (b - st.2) ≤ 2))
    (hqg : (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) ∈ gen (bp - 1).toNat) :
    False := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have hst_b := l4_step_bounds hst_mem
  obtain ⟨uB, huB_pos, huB_le, huBZ⟩ := uB_decomp hm5 a b d r hb5 hblt hd12 hd_eq hr_def hr2
  obtain ⟨r32, bRep, aRep, k32, hr32_lt, hbRep_def, hpar_rep, haRep_def, hb_rep, ha_rep'⟩ :=
    mod32_decomp b d (by omega)
  have ha_rep : a = aRep + 16 * k32 := by omega
  have hr_rep : (aRep - d - 1) % 4 = r := by omega
  have htb_ok := checkMod32_6s_L2_notR2_ok
  have htbl_fn := tbl1_down6 hm5
  generalize (tbl1Bit 11) = tb at htb_ok htbl_fn
  have hd_mem : d ∈ ([1, 2] : List ℤ) := by rcases hd12 with h | h <;> rw [h] <;> decide
  have hst_ok := extract_mod32_6s_L2_notR2 tb htb_ok r32 hr32_lt d hd_mem
    bRep aRep hbRep_def hpar_rep haRep_def (by omega) st hst_mem
  unfold mod32L2NotR2Step at hst_ok
  dsimp only at hst_ok
  have hnv_rep : ¬ (1 ≤ 2 * (aRep + st.1) - (bRep - st.2) ∧ 2 * (aRep + st.1) - (bRep - st.2) ≤ 2) := by
    intro hc; apply hnv_dq; omega
  rw [if_neg hnv_rep, hr_rep] at hst_ok
  have hc6 : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; rfl
  have ht_eq : (bp - 1).toNat = 6 * 2^m + (uB - 1) := by rw [hbp_def, if_neg hr2]; omega
  rw [ht_eq] at hqg
  have hcast_m1 : ((2^m - 1 : ℕ) : ℤ) = (2 : ℤ)^m - 1 := by
    have : 1 ≤ 2^m := Nat.one_le_pow m 2 (by decide)
    rw [Nat.cast_sub this]; push_cast; rfl
  have huB1_Z : ((uB - 1 : ℕ) : ℤ) = (uB : ℤ) - 1 := by
    rw [Nat.cast_sub huB_pos]; push_cast; rfl
  let uBRep : ℤ := aRep + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
  have hmv1_eq : 2 * (uBRep - 1) - (bRep - st.2) = 2 * ((uB - 1 : ℕ) : ℤ) - (b - st.2) := by
    dsimp only [uBRep]; omega
  change (if 2 * (uBRep - 1) - (bRep - st.2) < 0 then true else _) = true at hst_ok
  by_cases hmv_neg : 2 * (uBRep - 1) - (bRep - st.2) < 0
  · by_cases hbq_le2s : b - st.2 ≤ 2 * (2 : ℤ)^m
    · exact lower_6s_empty hm5 (uB - 1) (by omega) (a + st.1) (b - st.2)
        (by omega) (by omega) (by omega) hbq_le2s hqg
    · have hrefl : b - st.2 = 2 * (2 : ℤ)^m + 1 := by omega
      rw [hrefl, show 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m + 1) = -1 by ring, gen_ny,
          show (1 : ℤ) = 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - 1) by ring] at hqg
      exact lower_6s_empty hm5 (uB - 1) (by omega) (a + st.1) (2 * (2 : ℤ)^m - 1)
        (by omega) (by omega) (by omega) (by omega) hqg
  · rw [if_neg hmv_neg, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hst_ok
    have huB_ltZ : ((uB - 1 : ℕ) : ℤ) < (2 : ℤ)^m := by
      have : (uB : ℤ) ≤ ((2^m - 1 : ℕ) : ℤ) := by exact_mod_cast huB_le
      omega
    have hiff := htbl_fn (uB - 1) (by omega) (a + st.1) (b - st.2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.1; omega)
    have hum1_eq : (uB - 1) % 16 = ((uBRep - 1) % 16).toNat := by dsimp only [uBRep]; omega
    have hdq_eq : 2 * (a + st.1) - (b - st.2) = 2 * (aRep + st.1) - (bRep - st.2) := by omega
    rw [hum1_eq, hdq_eq, ← hmv1_eq, hst_ok.2] at hiff
    exact Bool.noConfusion (hiff.mp hqg)

set_option maxHeartbeats 600000 in
private lemma l4_early_6s_regB_R2 {m : ℕ} (hm5 : 5 ≤ m) (a b d r bp : ℤ) (st : Cell)
    (hb5 : 5 ≤ b) (hblt : b < 2 * (2 : ℤ)^m) (hd12 : d = 1 ∨ d = 2) (hd_eq : d = 2 * a - b)
    (hr_def : r = (a - d - 1) % 4) (hr_eq2 : r = 2)
    (hbp_def : bp = if r = 2 then 7 * (2 : ℤ)^m else
      6 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0))
    (hst_mem : st ∈ steps)
    (hnv_dq : ¬ (1 ≤ 2 * (a + st.1) - (b - st.2) ∧ 2 * (a + st.1) - (b - st.2) ≤ 2))
    (hqg : (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) ∈ gen (bp - 1).toNat) :
    False := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have h32N : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
  have hs32_mod : ((2 : ℤ)^m) % 32 = 0 := Int.emod_eq_zero_of_dvd (pow_dvd_pow 2 hm5)
  have hst_b := l4_step_bounds hst_mem
  obtain ⟨r32, bRep, aRep, k32, hr32_lt, hbRep_def, hpar_rep, haRep_def, hb_rep, ha_rep'⟩ :=
    mod32_decomp b d (by omega)
  have ha_rep : a = aRep + 16 * k32 := by omega
  have hr_rep : (aRep - d - 1) % 4 = 2 := by omega
  have htb_ok := checkMod32_6s_L2_R2_ok
  have htbl_fn := tbl1_down6 hm5
  generalize (tbl1Bit 11) = tb at htb_ok htbl_fn
  have hd_mem : d ∈ ([1, 2] : List ℤ) := by rcases hd12 with h | h <;> rw [h] <;> decide
  have hst_ok := extract_mod32_6s_L2_R2 tb htb_ok r32 hr32_lt d hd_mem
    bRep aRep hbRep_def hpar_rep haRep_def hr_rep st hst_mem
  unfold mod32L2R2Step at hst_ok
  dsimp only at hst_ok
  have hnv_rep : ¬ (1 ≤ 2 * (aRep + st.1) - (bRep - st.2) ∧ 2 * (aRep + st.1) - (bRep - st.2) ≤ 2) := by
    intro hc; apply hnv_dq; omega
  rw [if_neg hnv_rep] at hst_ok
  have hc7 : ((7 * 2^m : ℕ) : ℤ) = 7 * (2 : ℤ)^m := by push_cast; rfl
  have ht_eq : (bp - 1).toNat = 6 * 2^m + (2^m - 1) := by rw [hbp_def, if_pos hr_eq2]; omega
  rw [ht_eq] at hqg
  have hcast_m1 : ((2^m - 1 : ℕ) : ℤ) = (2 : ℤ)^m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  by_cases hbq_gt : 2 * ((2^m - 1 : ℕ) : ℤ) < b - st.2
  · by_cases hbq_le2s : b - st.2 ≤ 2 * (2 : ℤ)^m
    · exact lower_6s_empty hm5 (2^m - 1) (by omega) (a + st.1) (b - st.2)
        (by omega) (by omega) hbq_gt hbq_le2s hqg
    · have hrefl : b - st.2 = 2 * (2 : ℤ)^m + 1 := by omega
      rw [hrefl, show 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m + 1) = -1 by ring, gen_ny,
          show (1 : ℤ) = 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - 1) by ring] at hqg
      exact lower_6s_empty hm5 (2^m - 1) (by omega) (a + st.1) (2 * (2 : ℤ)^m - 1)
        (by omega) (by omega) (by omega) (by omega) hqg
  obtain ⟨dmv, hdmv7, hlk⟩ := any_range_of hst_ok
  clear hst_ok
  by_cases hpar_lk : ((bRep - st.2 + (dmv : ℤ)) % 2 != 0) = true
  · rw [if_pos hpar_lk] at hlk; exact Bool.noConfusion hlk
  rw [if_neg hpar_lk] at hlk
  obtain ⟨h123_lk, hnb_lk⟩ := Bool.and_eq_true_iff.mp hlk
  clear hlk
  obtain ⟨h12_lk, hdead_lk⟩ := Bool.and_eq_true_iff.mp h123_lk
  clear h123_lk
  obtain ⟨hok_dir, hdlo_lk⟩ := Bool.and_eq_true_iff.mp h12_lk
  clear h12_lk
  by_cases hmv_small : 2 * ((2^m - 1 : ℕ) : ℤ) - (b - st.2) < (dmv : ℤ)
  · clear hdlo_lk hdead_lk hnb_lk
    let mvEnd : ℕ := (2 * ((2^m - 1 : ℕ) : ℤ) - (b - st.2)).toNat
    have hd_ok := all_range_of hok_dir (by dsimp only [mvEnd]; omega : mvEnd < dmv)
    clear hok_dir
    have hmod30 : ((bRep - st.2 + (mvEnd : ℤ)) % 32 == 30) = true := by
      apply beq_iff_eq.mpr; dsimp only [mvEnd] at *; omega
    rw [if_pos hmod30, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hd_ok
    have hum15 : (2^m - 1) % 16 = 15 := by
      have : 16 ∣ 2^m := pow_dvd_pow 2 (by omega : 4 ≤ m)
      omega
    have hdq_eq : 2 * (a + st.1) - (b - st.2) = 2 * (aRep + st.1) - (bRep - st.2) := by omega
    have hiff := htbl_fn (2^m - 1) (by omega) (a + st.1) (b - st.2) (by omega) (by omega)
      (by omega) (by omega) (by dsimp only [mvEnd] at hd_ok; omega) (fun h => by have := h.1; omega)
    have hmv_eq : (2 * ((2^m - 1 : ℕ) : ℤ) - (b - st.2)).toNat = mvEnd := rfl
    rw [hum15, hdq_eq, hmv_eq, hd_ok.2] at hiff
    exact Bool.noConfusion (hiff.mp hqg)
  · clear hok_dir
    rw [decide_eq_true_eq] at hdlo_lk
    rw [Bool.not_eq_true'] at hdead_lk
    obtain ⟨dst, hdst_mem, hdst_ok⟩ := List.any_eq_true.mp hnb_lk
    clear hnb_lk
    obtain ⟨hdst_dom, hdst_live⟩ := Bool.and_eq_true_iff.mp hdst_ok
    clear hdst_ok
    rw [decide_eq_true_eq] at hdst_dom
    have hdst_b := l4_step_bounds hdst_mem
    have hbq_dmv_ev : ((b - st.2) + (dmv : ℤ)) % 2 = 0 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hpar_lk; omega
    obtain ⟨uLk, huLk_pos, huLk_le, huLk_Z⟩ :
        ∃ uLk : ℕ, 1 ≤ uLk ∧ uLk ≤ 2^m - 1 ∧ (uLk : ℤ) = ((b - st.2) + (dmv : ℤ)) / 2 := by
      let uZ : ℤ := ((b - st.2) + (dmv : ℤ)) / 2
      have h1 : 1 ≤ uZ ∧ uZ ≤ ((2^m - 1 : ℕ) : ℤ) := by dsimp only [uZ]; omega
      refine ⟨uZ.toNat, by omega, ?_, Int.toNat_of_nonneg (by omega)⟩
      have : (uZ.toNat : ℤ) ≤ ((2^m - 1 : ℕ) : ℤ) := by omega
      exact_mod_cast this
    have huLk1_Z : ((uLk - 1 : ℕ) : ℤ) = (uLk : ℤ) - 1 := by
      rw [Nat.cast_sub huLk_pos]; push_cast; rfl
    have hdq_eq : 2 * (a + st.1) - (b - st.2) = 2 * (aRep + st.1) - (bRep - st.2) := by omega
    have hiff_lk := htbl_fn uLk (by omega) (a + st.1) (b - st.2) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun h => by have := h.1; omega)
    have hum_lk : uLk % 16 = (((bRep - st.2 + (dmv : ℤ)) / 2) % 16).toNat := by omega
    have hmv_lk : (2 * (uLk : ℤ) - (b - st.2)).toNat = dmv := by omega
    rw [hum_lk, hdq_eq, hmv_lk, hdead_lk] at hiff_lk
    have hnot_uLk : (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) ∉ gen (6 * 2^m + uLk) :=
      fun hm0 => Bool.noConfusion (hiff_lk.mp hm0)
    clear hiff_lk
    have hiff_nb := htbl_fn (uLk - 1) (by omega) (a + st.1 + dst.1) (b - st.2 - dst.2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.1; omega)
    have hum_lk1 : (uLk - 1) % 16 = ((((bRep - st.2 + (dmv : ℤ)) / 2) - 1) % 16).toNat := by omega
    have hdqq_eq : 2 * (a + st.1 + dst.1) - (b - st.2 - dst.2) =
        2 * (aRep + st.1 + dst.1) - (bRep - st.2 - dst.2) := by omega
    have hmvqq_eq : (2 * ((uLk - 1 : ℕ) : ℤ) - (b - st.2 - dst.2)).toNat =
        (2 * (((bRep - st.2 + (dmv : ℤ)) / 2) - 1) - (bRep - st.2 - dst.2)).toNat := by omega
    rw [hum_lk1, hdqq_eq, hmvqq_eq, hdst_live] at hiff_nb
    have hlive_nb := hiff_nb.mpr rfl
    clear hiff_nb
    have hlock : Locked (6 * 2^m + uLk) (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) := by
      refine Or.inr ⟨(12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) + dst, ?_, ?_⟩
      · rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]; exact ⟨dst, hdst_mem, rfl⟩
      · rw [show (6 * 2^m + uLk) - 1 = 6 * 2^m + (uLk - 1) by omega]
        have hpt : (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) + dst =
            (12 * (2 : ℤ)^m + (a + st.1 + dst.1), 2 * (2 : ℤ)^m - (b - st.2 - dst.2)) :=
          Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
        rwa [hpt]
    rw [KnightSettle.stable (by omega : 0 < 6 * 2^m + uLk)
          (Nat.add_le_add_left huLk_le _) hlock] at hqg
    exact hnot_uLk hqg

private lemma l4_early_6s {m : ℕ} (hm5 : 5 ≤ m) :
    let s : ℤ := (2 : ℤ)^m
    let D := fun p : ℤ × ℤ => 2 * (p.1 - 12 * s) - |p.2 - 2 * s|
    let V := fun p : ℤ × ℤ => 0 < p.2 ∧ p.2 < 4 * s ∧ 1 ≤ D p ∧ D p ≤ 2
    let R := fun p : ℤ × ℤ => (p.1 - 12 * s - D p - 1) % 4
    let B := fun p : ℤ × ℤ => if R p = 2 then 7 * s else
      6 * s + (p.1 - 12 * s) + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0)
    ∀ p, V p → ∀ q ∈ nbrs p, q ∈ gen (B p - 1).toNat → V q := by
  intro s D V R B p hVp q hqn hqg
  have hV_iff : ∀ z : Cell, V z ↔ inV6Global m z := fun _ => Iff.rfl
  obtain ⟨a, ha_def⟩ : ∃ a : ℤ, p.1 - 12 * (2 : ℤ)^m = a := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℤ, 2 * (2 : ℤ)^m - p.2 = b := ⟨_, rfl⟩
  have hp_eq : p = (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) :=
    Prod.ext (by omega) (by omega)
  have hb_bounds : -2 * (2 : ℤ)^m < b ∧ b < 2 * (2 : ℤ)^m := by
    have : 0 < p.2 ∧ p.2 < 4 * (2 : ℤ)^m := ⟨hVp.1, hVp.2.1⟩
    omega
  obtain ⟨d, hd_def⟩ : ∃ d : ℤ, D p = d := ⟨_, rfl⟩
  have hd_eq : d = 2 * a - |b| := by
    rw [← hd_def]; dsimp only [D, s]
    rw [ha_def, show p.2 - 2 * (2 : ℤ)^m = -b by omega, abs_neg]
  have hd12 : d = 1 ∨ d = 2 := by
    have : 1 ≤ D p ∧ D p ≤ 2 := hVp.2.2
    omega
  obtain ⟨r, hr_def'⟩ : ∃ r : ℤ, R p = r := ⟨_, rfl⟩
  have hr_def : r = (a - d - 1) % 4 := by
    rw [← hr_def']; dsimp only [R, s]; rw [ha_def, hd_def]
  obtain ⟨bp, hbp_def'⟩ : ∃ bp : ℤ, B p = bp := ⟨_, rfl⟩
  have hbp_def : bp = if r = 2 then 7 * (2 : ℤ)^m else
      6 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0) := by
    rw [← hbp_def']; dsimp only [B, s]; rw [ha_def, hd_def, hr_def']
  rw [hbp_def'] at hqg
  rw [hV_iff]
  by_cases hup : b ≤ -5
  · rw [hp_eq] at hqn
    exact l4_early_6s_up hm5 a b d r bp hb_bounds.1 hup hd12
      (by rw [hd_eq, abs_of_neg (by omega)]; ring) hr_def hbp_def q hqn hqg
  rw [← KnightBits.adj, List.mem_toFinset, List.mem_map] at hqn
  obtain ⟨st, hst_mem, rfl⟩ := hqn
  have hq_pt : p + st = (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) := by
    rw [hp_eq]; exact Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
  rw [hq_pt] at hqg ⊢
  by_cases hV_already : inV6Global m (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2))
  · exact hV_already
  exfalso
  by_cases hbox : b ≤ 4
  · exact l4_early_6s_box hm5 a b d r bp st (by omega) hbox hd12 hd_eq hr_def hbp_def hst_mem hV_already hqg
  have hd_pos : d = 2 * a - b := by rw [hd_eq, abs_of_nonneg (by omega)]
  by_cases hdq_in : 1 ≤ 2 * (a + st.1) - (b - st.2) ∧ 2 * (a + st.1) - (b - st.2) ≤ 2
  · exact l4_early_6s_regB_inband hm5 a b d r bp st (by omega) hb_bounds.2 hd12 hd_pos
      hr_def hbp_def hst_mem hdq_in hV_already hqg
  by_cases hr2 : r ≠ 2
  · exact l4_early_6s_regB_notR2 hm5 a b d r bp st (by omega) hb_bounds.2 hd12 hd_pos
      hr_def hr2 hbp_def hst_mem hdq_in hqg
  · exact l4_early_6s_regB_R2 hm5 a b d r bp st (by omega) hb_bounds.2 hd12 hd_pos
      hr_def (Decidable.of_not_not hr2) hbp_def hst_mem hdq_in hqg

set_option maxHeartbeats 600000 in
private lemma l4_contact_6s_up {m : ℕ} (hm5 : 5 ≤ m) (a b d r bp : ℤ)
    (hb_lo : -2 * (2 : ℤ)^m < b) (hup : b ≤ -5)
    (hd12 : d = 1 ∨ d = 2) (hd_eq : d = 2 * a + b)
    (hr_def : r = (a - d - 1) % 4) (hr2 : r ≠ 2)
    (hbp_def : bp = 6 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)) :
    let p : Cell := (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)
    let ext := fun q => q ∈ nbrs p ∧ q ∈ gen bp.toNat ∧ ¬ inV6Global m q
    ∃ q, ext q ∧ (r = 0 → ∀ z, ext z → z = q) ∧
      (r = 3 ∧ d = 1 → ∃ z, ext z ∧ z ≠ q) := by
  intro p ext
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have hs4 : ((2 : ℤ)^m) % 4 = 0 := by
    have dv : (2 : ℤ)^2 ∣ (2 : ℤ)^m := pow_dvd_pow 2 (by omega)
    norm_num at dv; exact Int.emod_eq_zero_of_dvd dv
  let bp2 : ℤ := 2 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
  have hbp_diff : bp = 4 * (2 : ℤ)^m + bp2 := by rw [hbp_def]; dsimp only [bp2]; ring
  have hbp2_bounds : 1 ≤ bp2 ∧ bp2 ≤ 3 * (2 : ℤ)^m := by
    dsimp only [bp2]; split_ifs <;> omega
  have hc4 : ((4 * 2^m : ℕ) : ℤ) = 4 * (2 : ℤ)^m := by push_cast; rfl
  have ht_eq : bp.toNat = 4 * 2^m + bp2.toNat := by omega
  let V2 : Cell → Prop := fun z =>
    0 < z.2 ∧ z.2 < 4 * (2 : ℤ)^m ∧
    1 ≤ 2 * (z.1 - 4 * (2 : ℤ)^m) - |z.2 - 2 * (2 : ℤ)^m| ∧
    2 * (z.1 - 4 * (2 : ℤ)^m) - |z.2 - 2 * (2 : ℤ)^m| ≤ 2
  let phi : Cell → Cell := fun z => (z.1 + 8 * (2 : ℤ)^m, 4 * (2 : ℤ)^m - z.2)
  let psi : Cell → Cell := fun z => (z.1 - 8 * (2 : ℤ)^m, 4 * (2 : ℤ)^m - z.2)
  have hext_map : ∀ q2 : Cell,
      (q2 ∈ nbrs (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∧ q2 ∈ gen bp2.toNat ∧ ¬ V2 q2) →
      ext (phi q2) := by
    rintro q2 ⟨hqn2, hqg2, hnv2⟩
    have hstep := (mem_nbrs' q2 (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b)).mp hqn2
    dsimp only at hstep
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_nbrs']; dsimp only [phi, p]; rcases hstep with h|h|h|h|h|h|h|h <;> omega
    · rw [ht_eq]
      have hphi_eq : phi q2 = (12 * (2 : ℤ)^m + (q2.1 - 4 * (2 : ℤ)^m), 2 * (2 : ℤ)^m + (2 * (2 : ℤ)^m - q2.2)) :=
        Prod.ext (by dsimp only [phi]; ring) (by dsimp only [phi]; ring)
      rw [hphi_eq, copy_up6_iff hm5 bp2.toNat (by omega)
        (q2.1 - 4 * (2 : ℤ)^m) (2 * (2 : ℤ)^m - q2.2)
        (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
        (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)]
      have hq2_id : (4 * (2 : ℤ)^m + (q2.1 - 4 * (2 : ℤ)^m), 2 * (2 : ℤ)^m - (2 * (2 : ℤ)^m - q2.2)) = q2 :=
        Prod.ext (by ring) (by ring)
      rwa [hq2_id]
    · intro hv
      apply hnv2
      unfold inV6Global at hv
      dsimp only [phi, V2] at hv ⊢
      rw [show q2.1 + 8 * (2 : ℤ)^m - 12 * (2 : ℤ)^m = q2.1 - 4 * (2 : ℤ)^m by ring,
          show 4 * (2 : ℤ)^m - q2.2 - 2 * (2 : ℤ)^m = -(q2.2 - 2 * (2 : ℤ)^m) by ring, abs_neg] at hv
      exact ⟨by omega, by omega, hv.2.2.1, hv.2.2.2⟩
  have hext_inv : ∀ z : Cell, ext z →
      (psi z ∈ nbrs (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∧ psi z ∈ gen bp2.toNat ∧ ¬ V2 (psi z)) := by
    rintro z ⟨hzn, hzg, hnv⟩
    have hstep := (mem_nbrs' z p).mp hzn
    dsimp only [p] at hstep
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_nbrs']; dsimp only [psi]; rcases hstep with h|h|h|h|h|h|h|h <;> omega
    · rw [ht_eq] at hzg
      have hz_eq : z = (12 * (2 : ℤ)^m + (z.1 - 12 * (2 : ℤ)^m), 2 * (2 : ℤ)^m + (z.2 - 2 * (2 : ℤ)^m)) :=
        Prod.ext (by ring) (by ring)
      rw [hz_eq, copy_up6_iff hm5 bp2.toNat (by omega)
        (z.1 - 12 * (2 : ℤ)^m) (z.2 - 2 * (2 : ℤ)^m)
        (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)
        (by rcases hstep with h|h|h|h|h|h|h|h <;> omega)] at hzg
      have hpsi_id : (4 * (2 : ℤ)^m + (z.1 - 12 * (2 : ℤ)^m), 2 * (2 : ℤ)^m - (z.2 - 2 * (2 : ℤ)^m)) = psi z :=
        Prod.ext (by dsimp only [psi]; ring) (by dsimp only [psi]; ring)
      rwa [← hpsi_id]
    · intro hv2
      apply hnv
      unfold inV6Global
      dsimp only [psi, V2] at hv2 ⊢
      rw [show z.1 - 8 * (2 : ℤ)^m - 4 * (2 : ℤ)^m = z.1 - 12 * (2 : ℤ)^m by ring,
          show 4 * (2 : ℤ)^m - z.2 - 2 * (2 : ℤ)^m = -(z.2 - 2 * (2 : ℤ)^m) by ring, abs_neg] at hv2
      exact ⟨by omega, by omega, hv2.2.2.1, hv2.2.2.2⟩
  have ha_sub : (4 * (2 : ℤ)^m + a) - 4 * (2 : ℤ)^m = a := by ring
  have hb_sub : (2 * (2 : ℤ)^m + b) - 2 * (2 : ℤ)^m = b := by ring
  have hd_sub : 2 * a - |b| = d := by rw [abs_of_neg (by omega), hd_eq]; ring
  have hr_sub : (a - d - 1) % 4 = r := hr_def.symm
  have h3_fn := leaf3_proof
  unfold Leaf3Prop at h3_fn
  have hl3 := h3_fn m (by omega)
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b)
    ⟨by dsimp only; omega, by dsimp only; omega,
     by dsimp only; simp only [ha_sub, hb_sub, hd_sub]; omega,
     by dsimp only; simp only [ha_sub, hb_sub, hd_sub]; omega⟩
    (by dsimp only; simp only [ha_sub, hb_sub, hd_sub, hr_sub]; exact hr2)
  dsimp only at hl3
  simp only [ha_sub, hb_sub, hd_sub, hr_sub, if_neg hr2] at hl3
  obtain ⟨q2, hq2_ext, hq2_uniq, hq2_two⟩ := hl3
  refine ⟨phi q2, hext_map q2 hq2_ext, ?_, ?_⟩
  · intro hr0 z hz_ext
    have := hq2_uniq hr0 (psi z) (hext_inv z hz_ext)
    have hphi_psi : phi (psi z) = z := Prod.ext (by dsimp only [phi, psi]; ring) (by dsimp only [phi, psi]; ring)
    rw [← this, hphi_psi]
  · intro hrd
    obtain ⟨z2, hz2_ext, hne2⟩ := hq2_two hrd
    refine ⟨phi z2, hext_map z2 hz2_ext, ?_⟩
    intro heq; apply hne2
    have hpsi_phi : ∀ w : Cell, psi (phi w) = w := fun w =>
      Prod.ext (by dsimp only [phi, psi]; ring) (by dsimp only [phi, psi]; ring)
    have := congrArg psi heq
    rwa [hpsi_phi, hpsi_phi] at this

private lemma l4_contact_6s_box {m : ℕ} (hm5 : 5 ≤ m) (a b d r : ℤ) (uB : ℕ)
    (hb_lo : -4 ≤ b) (hb_hi : b ≤ 4) (hd12 : d = 1 ∨ d = 2) (hd_eq : d = 2 * a - |b|)
    (hr_def : r = (a - d - 1) % 4) (hr2 : r ≠ 2)
    (huB_pos : 1 ≤ uB) (huB4 : uB ≤ 4)
    (huBZ : (uB : ℤ) = a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)) :
    let p : Cell := (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)
    let ext := fun q => q ∈ nbrs p ∧ q ∈ gen (6 * 2^m + uB) ∧ ¬ inV6Global m q
    ∃ q, ext q ∧ (r = 0 → ∀ z, ext z → z = q) ∧
      (r = 3 ∧ d = 1 → ∃ z, ext z ∧ z ≠ q) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  let p : Cell := (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)
  have hv_iff : ∀ st ∈ steps, inV6Global m (p + st) ↔ inV6Local (a + st.1) (b - st.2) = true := by
    intro st hst
    have hst_b := l4_step_bounds hst
    have hpt : p + st = (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) :=
      Prod.ext (by dsimp only [p, Prod.fst_add]; ring) (by dsimp only [p, Prod.snd_add]; ring)
    rw [hpt]; unfold inV6Global inV6Local; dsimp only; rw [decide_eq_true_eq]
    rw [show 12 * (2 : ℤ)^m + (a + st.1) - 12 * (2 : ℤ)^m = a + st.1 by ring,
        show 2 * (2 : ℤ)^m - (b - st.2) - 2 * (2 : ℤ)^m = -(b - st.2) by ring, abs_neg]
    exact ⟨fun hv => hv.2.2, fun hdq => ⟨by omega, by omega, hdq.1, hdq.2⟩⟩
  let ib : ℕ := (b + 4).toNat
  have hd_mem : d ∈ ([1, 2] : List ℤ) := by rcases hd12 with h | h <;> rw [h] <;> decide
  have hbox_ok := checkBox6_L2L3_ok
  have hb6_fn := b6ReadAt_sound hm5
  generalize box6Grids = gs at hbox_ok hb6_fn
  have h2 := extract_box6_L2L3 gs hbox_ok ib (by dsimp only [ib]; omega) d hd_mem
  dsimp only at h2
  have hb_eq : -4 + (ib : ℤ) = b := by dsimp only [ib]; omega
  have hpar_not : ¬ (((|b| + d) % 2 != 0) = true) := by
    have : (|b| + d) % 2 = 0 := by omega
    rw [this]; decide
  rw [hb_eq, if_neg hpar_not, show (|b| + d) / 2 = a by omega,
      ← hr_def, show (r != 2) = true by exact bne_iff_ne.mpr hr2, if_pos rfl] at h2
  obtain ⟨h12_w, hw⟩ := Bool.and_eq_true_iff.mp h2
  have hdom_r0 := (Bool.and_eq_true_iff.mp h12_w).2
  have huB_toNat : (a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)).toNat = uB := by omega
  rw [huB_toNat] at hdom_r0 hw
  apply l4_witness_sound (f := fun st =>
    (!inV6Local (a + st.1) (b - st.2)) && (b6ReadAt gs uB (a + st.1) (b - st.2)).1 &&
    (b6ReadAt gs uB (a + st.1) (b - st.2)).2)
  · intro st hst hfst
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfst
    have hpt : p + st = (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) :=
      Prod.ext (by dsimp only [p, Prod.fst_add]; ring) (by dsimp only [p, Prod.snd_add]; ring)
    refine ⟨?_, ?_⟩
    · rw [hpt]; exact (hb6_fn uB (by omega) (a + st.1) (b - st.2) hfst.1.2).mpr hfst.2
    · rw [hv_iff st hst, hfst.1.1]; decide
  · intro hr0 st hst ⟨hzg, hnv⟩
    rw [if_pos (beq_iff_eq.mpr hr0)] at hdom_r0
    have hkn := List.all_eq_true.mp hdom_r0 st hst
    have hnv_b : inV6Local (a + st.1) (b - st.2) = false := by
      cases h : inV6Local (a + st.1) (b - st.2)
      · rfl
      · exact (hnv ((hv_iff st hst).mpr h)).elim
    change (if inV6Local (a + st.1) (b - st.2) then true else (b6ReadAt gs uB (a + st.1) (b - st.2)).1) = true at hkn
    rw [hnv_b, if_neg (by decide)] at hkn
    have hpt : p + st = (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) :=
      Prod.ext (by dsimp only [p, Prod.fst_add]; ring) (by dsimp only [p, Prod.snd_add]; ring)
    rw [hpt] at hzg
    have hlv := (hb6_fn uB (by omega) (a + st.1) (b - st.2) hkn).mp hzg
    rw [hnv_b, hkn, hlv]; rfl
  · exact hw

set_option maxHeartbeats 600000 in
private lemma l4_contact_6s_regB {m : ℕ} (hm5 : 5 ≤ m) (a b d r : ℤ)
    (hb5 : 5 ≤ b) (hblt : b < 2 * (2 : ℤ)^m) (hd12 : d = 1 ∨ d = 2) (hd_eq : d = 2 * a - b)
    (hr_def : r = (a - d - 1) % 4) (hr2 : r ≠ 2) :
    ∀ uB : ℕ, 1 ≤ uB → uB ≤ 2^m - 1 →
      (uB : ℤ) = a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0) →
      let p : Cell := (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)
      let ext := fun q => q ∈ nbrs p ∧ q ∈ gen (6 * 2^m + uB) ∧ ¬ inV6Global m q
      ∃ q, ext q ∧ (r = 0 → ∀ z, ext z → z = q) ∧
        (r = 3 ∧ d = 1 → ∃ z, ext z ∧ z ≠ q) := by
  intro uB huB_pos huB_le huBZ
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have hs4 : ((2 : ℤ)^m) % 4 = 0 := by
    have dv : (2 : ℤ)^2 ∣ (2 : ℤ)^m := pow_dvd_pow 2 (by omega)
    norm_num at dv; exact Int.emod_eq_zero_of_dvd dv
  have h32N : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
  have hcast_m1 : ((2^m - 1 : ℕ) : ℤ) = (2 : ℤ)^m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have huB_ltZ : (uB : ℤ) ≤ (2 : ℤ)^m - 1 := by
    have : (uB : ℤ) ≤ ((2^m - 1 : ℕ) : ℤ) := by exact_mod_cast huB_le
    omega
  obtain ⟨r32, bRep, aRep, k32, hr32_lt, hbRep_def, hpar_rep, haRep_def, hb_rep, ha_rep'⟩ :=
    mod32_decomp b d (by omega)
  have ha_rep : a = aRep + 16 * k32 := by omega
  have hr_rep : (aRep - d - 1) % 4 = r := by omega
  obtain ⟨uBRep, huBRep_def⟩ : ∃ uBRep : ℤ, uBRep = aRep + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0) :=
    ⟨_, rfl⟩
  have huB_diff : (uB : ℤ) = uBRep + 16 * k32 := by omega
  have htb_ok := checkMod32_6s_L3_ok
  have htbl_fn := tbl1_down6 hm5
  generalize (tbl1Bit 11) = tb at htb_ok htbl_fn
  have hd_mem : d ∈ ([1, 2] : List ℤ) := by rcases hd12 with h | h <;> rw [h] <;> decide
  obtain ⟨hdom_r0, hw⟩ := extract_mod32_6s_L3 tb htb_ok r32 hr32_lt d hd_mem
    bRep aRep hbRep_def hpar_rep haRep_def (by omega)
  rw [hr_rep] at hdom_r0 hw
  let p : Cell := (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b)
  apply l4_witness_sound (f := mod32L3WitStep tb aRep bRep d)
  · intro st hst hfst
    have hst_b := l4_step_bounds hst
    unfold mod32L3WitStep at hfst
    dsimp only at hfst
    rw [hr_rep, ← huBRep_def] at hfst
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hfst
    have hmv_eq : 2 * uBRep - (bRep - st.2) = 2 * (uB : ℤ) - (b - st.2) := by omega
    have hdq_eq : 2 * (aRep + st.1) - (bRep - st.2) = 2 * (a + st.1) - (b - st.2) := by omega
    have hum_eq : uB % 16 = (uBRep % 16).toNat := by omega
    have hiff := htbl_fn uB (by omega) (a + st.1) (b - st.2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.1; omega)
    rw [hum_eq, ← hdq_eq, ← hmv_eq, hfst.2] at hiff
    have hpt : p + st = (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) :=
      Prod.ext (by dsimp only [p, Prod.fst_add]; ring) (by dsimp only [p, Prod.snd_add]; ring)
    refine ⟨by rw [hpt]; exact hiff.mpr rfl, ?_⟩
    intro hv; rw [hpt] at hv; unfold inV6Global at hv; dsimp only at hv
    rw [show 12 * (2 : ℤ)^m + (a + st.1) - 12 * (2 : ℤ)^m = a + st.1 by ring,
        show 2 * (2 : ℤ)^m - (b - st.2) - 2 * (2 : ℤ)^m = -(b - st.2) by ring, abs_neg,
        abs_of_nonneg (by omega)] at hv
    have hdq_in : 1 ≤ 2 * (aRep + st.1) - (bRep - st.2) ∧ 2 * (aRep + st.1) - (bRep - st.2) ≤ 2 := by
      rw [hdq_eq]; exact hv.2.2
    exact hfst.1.1 hdq_in
  · intro hr0 st hst ⟨hzg, hnv⟩
    have hst_b := l4_step_bounds hst
    have ha_lt_s : a ≤ (2 : ℤ)^m - 1 := by omega
    have hbq_le2s : b - st.2 ≤ 2 * (2 : ℤ)^m := by omega
    rw [if_pos (beq_iff_eq.mpr hr0)] at hdom_r0
    have hdom1 := List.all_eq_true.mp hdom_r0 st hst
    unfold mod32L3DomStep at hdom1
    dsimp only at hdom1
    rw [hr_rep, ← huBRep_def] at hdom1
    have hdq_eq : 2 * (aRep + st.1) - (bRep - st.2) = 2 * (a + st.1) - (b - st.2) := by omega
    have hmv_eq : 2 * uBRep - (bRep - st.2) = 2 * (uB : ℤ) - (b - st.2) := by omega
    have hum_eq : uB % 16 = (uBRep % 16).toNat := by omega
    have hnv_dq : ¬ (1 ≤ 2 * (aRep + st.1) - (bRep - st.2) ∧ 2 * (aRep + st.1) - (bRep - st.2) ≤ 2) := by
      rw [hdq_eq]; intro hc; apply hnv
      have hpt : p + st = (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) :=
        Prod.ext (by dsimp only [p, Prod.fst_add]; ring) (by dsimp only [p, Prod.snd_add]; ring)
      rw [hpt]; unfold inV6Global; dsimp only
      rw [show 12 * (2 : ℤ)^m + (a + st.1) - 12 * (2 : ℤ)^m = a + st.1 by ring,
          show 2 * (2 : ℤ)^m - (b - st.2) - 2 * (2 : ℤ)^m = -(b - st.2) by ring, abs_neg,
          abs_of_nonneg (by omega)]
      exact ⟨by omega, by omega, hc.1, hc.2⟩
    rw [if_neg hnv_dq] at hdom1
    have hpt : p + st = (12 * (2 : ℤ)^m + (a + st.1), 2 * (2 : ℤ)^m - (b - st.2)) :=
      Prod.ext (by dsimp only [p, Prod.fst_add]; ring) (by dsimp only [p, Prod.snd_add]; ring)
    rw [hpt] at hzg
    by_cases hmv_neg : 2 * uBRep - (bRep - st.2) < 0
    · exfalso
      exact lower_6s_empty hm5 uB (by omega) (a + st.1) (b - st.2)
        (by omega) (by omega) (by omega) hbq_le2s hzg
    · rw [if_neg hmv_neg, decide_eq_true_eq] at hdom1
      have hiff := htbl_fn uB (by omega) (a + st.1) (b - st.2)
        (by omega) hbq_le2s (by omega) (by omega) (by omega) (fun h => by have := h.1; omega)
      rw [hum_eq, ← hdq_eq, ← hmv_eq] at hiff
      have htbl := hiff.mp hzg
      unfold mod32L3WitStep
      dsimp only
      rw [hr_rep, ← huBRep_def, decide_eq_false hnv_dq, Bool.not_false,
          decide_eq_true ⟨by omega, hdom1.1, hdom1.2⟩, htbl]
      rfl
  · exact hw

private lemma l4_contact_6s {m : ℕ} (hm5 : 5 ≤ m) :
    let s : ℤ := (2 : ℤ)^m
    let D := fun p : ℤ × ℤ => 2 * (p.1 - 12 * s) - |p.2 - 2 * s|
    let V := fun p : ℤ × ℤ => 0 < p.2 ∧ p.2 < 4 * s ∧ 1 ≤ D p ∧ D p ≤ 2
    let R := fun p : ℤ × ℤ => (p.1 - 12 * s - D p - 1) % 4
    let B := fun p : ℤ × ℤ => if R p = 2 then 7 * s else
      6 * s + (p.1 - 12 * s) + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0)
    ∀ p, V p → R p ≠ 2 →
      let ext := fun q => q ∈ nbrs p ∧ q ∈ gen (B p).toNat ∧ ¬ V q
      ∃ q, ext q ∧ (R p = 0 → ∀ z, ext z → z = q) ∧
        (R p = 3 ∧ D p = 1 → ∃ z, ext z ∧ z ≠ q) := by
  intro s D V R B p hVp hR2
  obtain ⟨a, ha_def⟩ : ∃ a : ℤ, p.1 - 12 * (2 : ℤ)^m = a := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℤ, 2 * (2 : ℤ)^m - p.2 = b := ⟨_, rfl⟩
  have hp_eq : p = (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) :=
    Prod.ext (by omega) (by omega)
  have hb_bounds : -2 * (2 : ℤ)^m < b ∧ b < 2 * (2 : ℤ)^m := by
    have : 0 < p.2 ∧ p.2 < 4 * (2 : ℤ)^m := ⟨hVp.1, hVp.2.1⟩
    omega
  obtain ⟨d, hd_def⟩ : ∃ d : ℤ, D p = d := ⟨_, rfl⟩
  have hd_eq : d = 2 * a - |b| := by
    rw [← hd_def]; dsimp only [D, s]
    rw [ha_def, show p.2 - 2 * (2 : ℤ)^m = -b by omega, abs_neg]
  have hd12 : d = 1 ∨ d = 2 := by
    have : 1 ≤ D p ∧ D p ≤ 2 := hVp.2.2
    omega
  obtain ⟨r, hr_def'⟩ : ∃ r : ℤ, R p = r := ⟨_, rfl⟩
  have hr_def : r = (a - d - 1) % 4 := by
    rw [← hr_def']; dsimp only [R, s]; rw [ha_def, hd_def]
  have hr2 : r ≠ 2 := by rwa [← hr_def']
  obtain ⟨bp, hbp_def'⟩ : ∃ bp : ℤ, B p = bp := ⟨_, rfl⟩
  have hbp_def : bp = 6 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0) := by
    rw [← hbp_def']; dsimp only [B, s]; rw [if_neg hR2, ha_def, hd_def, hr_def']
  have hV_eq : V = inV6Global m := rfl
  intro ext
  dsimp only [ext]
  rw [hV_eq, hbp_def', hr_def', hd_def]
  rw [hp_eq]
  by_cases hup : b ≤ -5
  · exact l4_contact_6s_up hm5 a b d r bp hb_bounds.1 hup hd12
      (by rw [hd_eq, abs_of_neg (by omega)]; ring) hr_def hr2 hbp_def
  by_cases hbox : b ≤ 4
  · let uZ : ℤ := a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0)
    have huZ : 1 ≤ uZ ∧ uZ ≤ 4 := by
      rw [abs_eq_max_neg] at hd_eq; dsimp only [uZ]; split_ifs <;> omega
    have hc6 : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; rfl
    have ht_eq : bp.toNat = 6 * 2^m + uZ.toNat := by
      rw [hbp_def, show 6 * (2 : ℤ)^m + a + 1 - d + (if r = 3 ∧ d = 2 then 2 else 0) =
        6 * (2 : ℤ)^m + uZ by dsimp only [uZ]; ring]
      omega
    rw [ht_eq]
    exact l4_contact_6s_box hm5 a b d r uZ.toNat (by omega) hbox hd12 hd_eq hr_def hr2
      (by omega) (by omega) (Int.toNat_of_nonneg (by omega))
  · have hd_pos : d = 2 * a - b := by rw [hd_eq, abs_of_nonneg (by omega)]
    obtain ⟨uB, huB_pos, huB_le, huBZ⟩ := uB_decomp hm5 a b d r (by omega) hb_bounds.2 hd12 hd_pos hr_def hr2
    have hc6 : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; rfl
    have ht_eq : bp.toNat = 6 * 2^m + uB := by rw [hbp_def]; omega
    rw [ht_eq]
    exact l4_contact_6s_regB hm5 a b d r (by omega) hb_bounds.2 hd12 hd_pos hr_def hr2
      uB huB_pos huB_le huBZ

private lemma band12_at_7s {m : ℕ} (hm5 : 5 ≤ m) (a b : ℤ)
    (hb0 : 0 < b) (hblt : b < 2 * (2 : ℤ)^m)
    (hd12 : 2 * a - b = 1 ∨ 2 * a - b = 2) :
    ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (7 * 2^m)) ↔ stripOccProp m a b := by
  let s : ℤ := (2 : ℤ)^m
  let D := fun p : ℤ × ℤ => 2 * (p.1 - 12 * s) - |p.2 - 2 * s|
  let V := fun p : ℤ × ℤ => 0 < p.2 ∧ p.2 < 4 * s ∧ 1 ≤ D p ∧ D p ≤ 2
  let R := fun p : ℤ × ℤ => (p.1 - 12 * s - D p - 1) % 4
  let B := fun p : ℤ × ℤ => if R p = 2 then 7 * s else
    6 * s + (p.1 - 12 * s) + 1 - D p + (if R p = 3 ∧ D p = 2 then 2 else 0)
  have hs : 32 ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have div : s % 4 = 0 := by
    have d : (2 : ℤ)^2 ∣ (2 : ℤ)^m := pow_dvd_pow 2 (by omega)
    dsimp only [s]; norm_num at d; exact Int.emod_eq_zero_of_dvd d
  have init : ¬ V (0, 0) := by simp [V]
  have endtime (p) (_ : V p) (e : R p = 2) : B p = 7 * s := by simp only [B, if_pos e]
  have pos (p) (vp : V p) : 0 ≤ B p := by
    have v := vp.2.2
    have ha1 : 1 ≤ p.1 - 12 * s := by
      have : 1 ≤ 2 * (p.1 - 12 * s) - |p.2 - 2 * s| := v.1
      have := abs_nonneg (p.2 - 2 * s)
      omega
    unfold B; split_ifs <;> omega
  have inside (p) (vp : V p) (q) (adj : q ∈ nbrs p) (vq : V q) (zero : R q = 0) :
      R p ≠ 0 ∧ B p ≤ B q + 1 := by
    have geom : D q = D p ∧ (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1) := by
      rw [mem_nbrs'] at adj
      simp only [V, D, abs_eq_max_neg] at vp vq ⊢
      rcases adj with h|h|h|h|h|h|h|h <;> omega
    have rp : R p = 1 ∨ R p = 3 := by unfold R at zero ⊢; omega
    have bq : B q = 6 * s + (q.1 - 12 * s) + 1 - D q := by simp [B, zero]
    have step : R p = 3 → p.1 + 1 = q.1 := by unfold R at zero ⊢; omega
    rw [bq]; unfold B; split_ifs <;> omega
  have pair (p) (vp : V p) (ne : R p ≠ 0) (ne' : R p ≠ 2) :
      (R p = 3 ∧ D p = 1) ∨ ∃ z ∈ nbrs p, V z ∧ R z = 0 ∧ B z < B p := by
    have vp' := vp
    unfold V at vp'
    have r : R p = 1 ∨ R p = 3 := by unfold R at ne ne' ⊢; omega
    have ha_b : 1 ≤ p.1 - 12 * s ∧ p.1 - 12 * s ≤ s := by
      have d : D p = 2 * (p.1 - 12 * s) - |p.2 - 2 * s| := rfl
      rw [abs_eq_max_neg] at d; omega
    rcases r with one | three
    · right
      let z := (p.1 - 1, if p.2 ≤ 2 * s then p.2 + 2 else p.2 - 2)
      have step : z ∈ nbrs p := by rw [mem_nbrs']; simp only [z]; split <;> omega
      have away : 3 ≤ p.1 - 12 * s := by unfold R at one; omega
      have geom : 0 < z.2 ∧ z.2 < 4 * s ∧ D z = D p := by
        simp only [V, D, z, abs_eq_max_neg] at vp ⊢; split <;> omega
      have zero : R z = 0 := by have zx : z.1 = p.1 - 1 := rfl; unfold R at one ⊢; omega
      have live : V z := ⟨geom.1, geom.2.1, by rw [geom.2.2]; exact vp'.2.2⟩
      refine ⟨z, step, live, zero, ?_⟩
      have zx : z.1 = p.1 - 1 := rfl
      simp [B, one, zero, geom.2.2, zx]
    · rcases eq_or_ne (D p) 1 with d | d
      · exact Or.inl ⟨three, d⟩
      right
      have depth : D p = 2 := by omega
      have bound : p.1 - 12 * s ≤ s - 2 := by unfold R at three; omega
      let z := (p.1 + 1, if p.2 ≤ 2 * s then p.2 - 2 else p.2 + 2)
      have step : z ∈ nbrs p := by rw [mem_nbrs']; simp only [z]; split <;> omega
      have geom : 0 < z.2 ∧ z.2 < 4 * s ∧ D z = D p := by
        simp only [V, D, z, abs_eq_max_neg] at vp depth ⊢; split <;> omega
      have zero : R z = 0 := by have zx : z.1 = p.1 + 1 := rfl; unfold R at three ⊢; omega
      have live : V z := ⟨geom.1, geom.2.1, by rw [geom.2.2]; exact vp'.2.2⟩
      refine ⟨z, step, live, zero, ?_⟩
      have zx : z.1 = p.1 + 1 := rfl
      simp [B, three, zero, geom.2.2, depth, zx]; omega
  have hDp : D (12 * s + a, 2 * s - b) = 2 * a - b := by
    dsimp only [D]; rw [show 12 * s + a - 12 * s = a by ring,
      show 2 * s - b - 2 * s = -b by ring, abs_neg, abs_of_pos hb0]
  have hVp : V (12 * s + a, 2 * s - b) := by
    refine ⟨by dsimp only [s] at *; omega, by dsimp only [s] at *; omega, ?_, ?_⟩ <;>
      (rw [hDp]; omega)
  have hcast7 : ((7 * 2^m : ℕ) : ℤ) = 7 * s := by push_cast; ring
  have hrec := l4_reconstruct_band12 V D R B (7 * s) init endtime inside pair
    (l4_early_6s hm5) (l4_contact_6s hm5) pos (7 * 2^m) (by rw [hcast7])
    (12 * s + a, 2 * s - b) hVp
  rw [hrec, hcast7]
  have hRp : R (12 * s + a, 2 * s - b) = (a - (2 * a - b) - 1) % 4 := by
    dsimp only [R]; rw [hDp, show 12 * s + a - 12 * s = a by ring]
  have hBp : R (12 * s + a, 2 * s - b) = 0 → B (12 * s + a, 2 * s - b) = 6 * s + a + 1 - (2 * a - b) := by
    intro hr0; dsimp only [B]; rw [if_neg (by omega), if_neg (by omega), hDp,
      show 12 * s + a - 12 * s = a by ring, add_zero]
  unfold stripOccProp
  constructor
  · rintro ⟨hr0, hlt⟩
    rw [hBp hr0] at hlt
    rw [hRp] at hr0
    refine ⟨by dsimp only [s] at *; omega, ?_⟩
    rcases hd12 with hd1 | hd2
    · exact Or.inr (Or.inl ⟨hd1, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hd2, by omega⟩))
  · rintro ⟨_, hcases⟩
    have hr0 : R (12 * s + a, 2 * s - b) = 0 := by
      rw [hRp]
      rcases hcases with h0 | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩ <;> omega
    refine ⟨hr0, ?_⟩
    rw [hBp hr0]
    dsimp only [s] at div hblt ⊢
    rw [hRp] at hr0
    rcases hd12 with hd1 | hd2 <;> omega

private lemma horiz_7s_down_regB {m : ℕ} (hm5 : 5 ≤ m) (a b : ℤ)
    (hb5 : 5 ≤ b) (hblt : b < 2 * (2 : ℤ)^m)
    (hsum : ¬ (3 * (2 : ℤ)^m < a + b))
    (hd12 : ¬ (2 * a - b = 1 ∨ 2 * a - b = 2))
    (hd_rest : (2 * a - b) ∈ ([0, 3, 4, 5, 6] : List ℤ)) :
    ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (7 * 2^m)) ↔ stripOccProp m a b := by
  have htb_ok := checkMod32_6s_Occ_ok
  have htbl_fn := tbl1_down6 hm5
  generalize (tbl1Bit 11) = tb at htb_ok htbl_fn
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
  have hs32_mod : ((2 : ℤ)^m) % 32 = 0 := Int.emod_eq_zero_of_dvd (pow_dvd_pow 2 hm5)
  let r32 : ℕ := (b % 32).toNat
  have hr32_lt : r32 < 32 := by dsimp only [r32]; omega
  set bRep : ℤ := 64 + (r32 : ℤ)
  set k32 : ℤ := (b - bRep) / 32
  have hb_rep : b = bRep + 32 * k32 := by dsimp only [k32, bRep, r32]; omega
  have h1 := List.all_eq_true.mp (all_range_of htb_ok hr32_lt) (2 * a - b) hd_rest
  dsimp only at h1
  have hpar_not : ¬ (((64 + (r32 : ℤ) + (2 * a - b)) % 2 != 0) = true) := by
    have : (64 + (r32 : ℤ) + (2 * a - b)) % 2 = 0 := by omega
    rw [this]; decide
  rw [if_neg hpar_not] at h1
  set aRep : ℤ := (bRep + (2 * a - b)) / 2
  have ha_rep : a = aRep + 16 * k32 := by dsimp only [aRep]; omega
  obtain ⟨hok_dir, hok_lk⟩ := Bool.and_eq_true_iff.mp h1
  clear h1
  have h32N : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
  have hexp_iff : (if (2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2) then false
      else l4_occPeriodBool (2 * a - b) aRep) = true ↔ stripOccProp m a b := by
    unfold l4_occPeriodBool stripOccProp
    have hmod2 : aRep % 2 = a % 2 := by omega
    have hmod4 : aRep % 4 = a % 4 := by omega
    have hmod8 : aRep % 8 = a % 8 := by omega
    by_cases h42 : 2 * a - b = 4 ∧ 2 * (2 : ℤ)^m - b = 2
    · have hc : ((2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2)) = true := by
        rw [beq_iff_eq.mpr h42.1, beq_iff_eq.mpr h42.2]; rfl
      rw [if_pos hc]
      exact iff_of_false (by decide) (fun ⟨_, hc2⟩ => by
        rcases hc2 with h|h|h|h|⟨_, _, hle⟩|h|h <;> omega)
    · have hc : ¬ (((2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2)) = true) := by
        intro hh
        obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp hh
        exact h42 ⟨beq_iff_eq.mp e1, beq_iff_eq.mp e2⟩
      rw [if_neg hc, decide_eq_true_eq, hmod2, hmod4, hmod8]
      constructor
      · intro hp; refine ⟨by omega, ?_⟩
        rcases hp with h0 | h3 | ⟨h4a, h4b⟩ | h5 | h6
        · exact Or.inl h0
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4a, h4b, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
      · intro ⟨_, hp⟩
        rcases hp with h0 | h1' | h2' | h3 | ⟨h4a, h4b, _⟩ | h5 | h6
        · exact Or.inl h0
        · exfalso; exact hd12 (Or.inl h1'.1)
        · exfalso; exact hd12 (Or.inr h2'.1)
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (Or.inl ⟨h4a, h4b⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h6)))
  by_cases hmv_small : 2 * (2 : ℤ)^m - b ≤ 5
  · clear hok_lk
    let mvEnd : ℕ := (2 * (2 : ℤ)^m - b).toNat
    have hd_ok := all_range_of hok_dir (by dsimp only [mvEnd]; omega : mvEnd < 6)
    clear hok_dir
    have hmod0 : ((bRep + (mvEnd : ℤ)) % 32 == 0) = true := by
      apply beq_iff_eq.mpr; dsimp only [mvEnd] at *; omega
    rw [if_pos hmod0, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_ok
    have hum0 : (2^m) % 16 = 0 := by
      have : 16 ∣ 2^m := pow_dvd_pow 2 (by omega : 4 ≤ m)
      omega
    have hiff := htbl_fn (2^m) le_rfl a b (by omega) (by omega)
      (by push_cast; omega) (by push_cast; omega)
      (by push_cast; dsimp only [mvEnd] at hd_ok; omega) (fun h => by have := h.2.1; omega)
    have hmv_eq : (2 * ((2^m : ℕ) : ℤ) - b).toNat = mvEnd := by push_cast; rfl
    have h3_false : ¬ (3 * (mvEnd : ℤ) < 2 * a - b) := by
      dsimp only [mvEnd]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_rest
      omega
    have hcond42 : ((2 * a - b == 4) && (mvEnd == 2)) =
        ((2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2)) := by
      congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; dsimp only [mvEnd]; omega
    have hd_ok2 : tb 0 (2 * a - b) mvEnd =
        (if (2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2) then false else l4_occPeriodBool (2 * a - b) aRep) := by
      have h := hd_ok.2
      rw [hcond42] at h
      by_cases hc : ((2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2)) = true
      · rw [if_pos hc] at h ⊢; exact h
      · rw [if_neg hc] at h ⊢; rwa [if_neg h3_false] at h
    rw [show 7 * 2^m = 6 * 2^m + 2^m by omega, hiff, hum0, hmv_eq, hd_ok2]
    exact hexp_iff
  · clear hok_dir
    have hnot42 : ((2 * a - b == 4) && (2 * (2 : ℤ)^m - b == 2)) = false := by
      apply Bool.and_eq_false_iff.mpr; right; apply beq_eq_false_iff_ne.mpr; omega
    rw [hnot42, if_neg (by decide)] at hexp_iff
    obtain ⟨dmv, hdmv7, hlk⟩ := any_range_of hok_lk
    clear hok_lk
    by_cases hpar_lk : ((bRep + (dmv : ℤ)) % 2 != 0) = true
    · rw [if_pos hpar_lk] at hlk; exact Bool.noConfusion hlk
    rw [if_neg hpar_lk] at hlk
    obtain ⟨h12_lk, hlock_lk⟩ := Bool.and_eq_true_iff.mp hlk
    clear hlk
    obtain ⟨hdlo_lk, hval_lk⟩ := Bool.and_eq_true_iff.mp h12_lk
    clear h12_lk
    rw [decide_eq_true_eq] at hdlo_lk
    rw [beq_iff_eq] at hval_lk
    set uLk : ℕ := ((b + (dmv : ℤ)) / 2).toNat
    have huLk_Z : (uLk : ℤ) = (b + (dmv : ℤ)) / 2 := Int.toNat_of_nonneg (by omega)
    have hb_dmv_ev : (b + (dmv : ℤ)) % 2 = 0 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hpar_lk; omega
    have huLk_le : uLk ≤ 2^m := by
      have : (uLk : ℤ) ≤ (2 : ℤ)^m := by omega
      exact_mod_cast this
    have huLk_pos : 1 ≤ uLk := by omega
    have hum_lk : uLk % 16 = (((bRep + (dmv : ℤ)) / 2) % 16).toNat := by omega
    have hum_lk1 : (uLk - 1) % 16 = ((((bRep + (dmv : ℤ)) / 2) - 1) % 16).toNat := by omega
    have hmv_lk : (2 * (uLk : ℤ) - b).toNat = dmv := by omega
    have hiff_lk := htbl_fn uLk huLk_le a b (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun h => by have := h.2.1; omega)
    rw [hum_lk, hmv_lk, hval_lk] at hiff_lk
    clear hval_lk
    have hlocked : Locked (6 * 2^m + uLk) (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) := by
      rcases Bool.or_eq_true_iff.mp hlock_lk with hexp | hnb
      · exact Or.inl (hiff_lk.mpr hexp)
      · clear hlock_lk
        obtain ⟨dst, hdst_mem, hdst_ok⟩ := List.any_eq_true.mp hnb
        clear hnb
        obtain ⟨hdst_dom, hdst_live⟩ := Bool.and_eq_true_iff.mp hdst_ok
        clear hdst_ok
        rw [decide_eq_true_eq] at hdst_dom
        have hdst_b := l4_step_bounds hdst_mem
        have hiff_nb := htbl_fn (uLk - 1) (by omega) (a + dst.1) (b - dst.2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.1; omega)
        have hdq_eq : 2 * (a + dst.1) - (b - dst.2) = 2 * (aRep + dst.1) - (bRep - dst.2) := by omega
        have hmvq_eq : (2 * ((uLk - 1 : ℕ) : ℤ) - (b - dst.2)).toNat =
            (2 * (((bRep + (dmv : ℤ)) / 2) - 1) - (bRep - dst.2)).toNat := by omega
        rw [hum_lk1, hdq_eq, hmvq_eq, hdst_live] at hiff_nb
        clear hdst_live
        have hlive_nb := hiff_nb.mpr rfl
        clear hiff_nb
        refine Or.inr ⟨(12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) + dst, ?_, ?_⟩
        · rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]; exact ⟨dst, hdst_mem, rfl⟩
        · rw [Nat.add_sub_assoc huLk_pos (6 * 2^m)]
          convert hlive_nb using 1
          ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring
    rw [show 7 * 2^m = 6 * 2^m + 2^m by omega,
        KnightSettle.stable (by omega : 0 < 6 * 2^m + uLk)
          (Nat.add_le_add_left huLk_le _) hlocked,
        hiff_lk]
    exact hexp_iff

theorem horiz_7s_down_occ {m : ℕ} (hm : 4 ≤ m) (a b : ℤ)
    (hb0 : 0 < b) (hblt : b < 2 * (2 : ℤ)^m)
    (hw0 : 0 ≤ 2 * a - b) (hw6 : 2 * a - b ≤ 6) :
    ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (7 * 2^m)) ↔ stripOccProp m a b := by
  by_cases hm4 : m = 4
  · subst hm4
    norm_num at hblt ⊢
    rw [mem_gen_iff_pwBit128 112 (by decide) (192 + a) (32 - b) (by omega) (by omega),
        extract_leaf4_m4 packedWin128 checkLeaf4_m4_ok a b hb0 hblt hw0 hw6]
    unfold l4_occBoolMod stripOccProp
    norm_num
  · have hm5 : 5 ≤ m := by omega
    have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm5
    by_cases hsum : 3 * (2 : ℤ)^m < a + b
    · refine iff_of_false ?_ (fun h => by unfold stripOccProp at h; omega)
      rw [show 7 * 2^m = 6 * 2^m + 2^m by omega]
      exact diamond_6s_empty (by omega) (2^m) a b (by omega) (by omega) (by push_cast; exact hsum)
    by_cases hd12 : 2 * a - b = 1 ∨ 2 * a - b = 2
    · exact band12_at_7s hm5 a b hb0 hblt hd12
    have hd_rest : (2 * a - b) ∈ ([0, 3, 4, 5, 6] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    by_cases hregA : b ≤ 4
    · let ib : ℕ := (b - 1).toNat
      have hocc_ok := checkBox6_Occ_ok
      have hb6_fn := b6ReadAt_sound hm5
      generalize box6Grids = gs at hocc_ok hb6_fn
      have h1 := extract_box6_Occ gs hocc_ok ib (by dsimp only [ib]; omega) (2 * a - b) hd_rest
      dsimp only at h1
      have hb_eq : 1 + (ib : ℤ) = b := by dsimp only [ib]; omega
      have hpar_f : ((b + (2 * a - b)) % 2 != 0) = false := by
        have : (b + (2 * a - b)) % 2 = 0 := by omega
        rw [this]; decide
      rw [hb_eq, if_neg (by rw [hpar_f]; decide), show (b + (2 * a - b)) / 2 = a by omega] at h1
      obtain ⟨k, hk6, hlk⟩ := any_range_of h1
      obtain ⟨h12, hlock1⟩ := Bool.and_eq_true_iff.mp hlk
      obtain ⟨hr0_1, hval1⟩ := Bool.and_eq_true_iff.mp h12
      rw [beq_iff_eq] at hval1
      set uLk := k + 1
      have hmem_uLk : ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (6 * 2^m + uLk)) ↔
          l4_occBoolMod 32 a b = true := by
        rw [hb6_fn uLk (by omega) a b hr0_1, hval1]
      have hlocked : Locked (6 * 2^m + uLk) (12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) := by
        rcases Bool.or_eq_true_iff.mp hlock1 with hexp | hnb
        · exact Or.inl (hmem_uLk.mpr hexp)
        · obtain ⟨dst, hdst_mem, hdst_ok⟩ := List.any_eq_true.mp hnb
          obtain ⟨hrnb_1, hrnb_2⟩ := Bool.and_eq_true_iff.mp hdst_ok
          have hlive_nb := (hb6_fn (uLk - 1) (by omega) (a + dst.1) (b - dst.2) hrnb_1).mpr hrnb_2
          refine Or.inr ⟨(12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) + dst, ?_, ?_⟩
          · rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]; exact ⟨dst, hdst_mem, rfl⟩
          · rw [show (6 * 2^m + uLk) - 1 = 6 * 2^m + (uLk - 1) by omega]
            convert hlive_nb using 1
            ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring
      have h32N : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
      rw [show 7 * 2^m = 6 * 2^m + 2^m by omega,
          KnightSettle.stable (by omega : 0 < 6 * 2^m + uLk)
            (by omega : 6 * 2^m + uLk ≤ 6 * 2^m + 2^m) hlocked,
          hmem_uLk]
      unfold l4_occBoolMod stripOccProp
      rw [decide_eq_true_eq]
      constructor
      · intro h; refine ⟨by omega, ?_⟩
        rcases h.2 with h0 | h1' | h2' | h3' | ⟨h4a, h4b, _⟩ | h5' | h6'
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1')
        · exact Or.inr (Or.inr (Or.inl h2'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4a, h4b, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6')))))
      · intro h; refine ⟨by omega, ?_⟩
        rcases h.2 with h0 | h1' | h2' | h3' | ⟨h4a, h4b, _⟩ | h5' | h6'
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1')
        · exact Or.inr (Or.inr (Or.inl h2'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4a, h4b, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6')))))
    · exact horiz_7s_down_regB hm5 a b (by omega) hblt hsum hd12 hd_rest

theorem leaf4_proof :
    ∀ m : ℕ, 4 ≤ m → ∀ a b : ℤ, 0 < b → b < 2 * (2 : ℤ)^m →
      0 ≤ 2 * a - b → 2 * a - b ≤ 6 →
      let occ : Prop :=
        a + b ≤ 3 * (2 : ℤ)^m ∧
        (2 * a - b = 0 ∨
         (2 * a - b = 1 ∧ a % 4 = 2) ∨
         (2 * a - b = 2 ∧ a % 4 = 3) ∨
         (2 * a - b = 3 ∧ a % 2 = 0) ∨
         (2 * a - b = 4 ∧ a % 2 = 1 ∧ a ≤ (2 : ℤ)^m) ∨
         (2 * a - b = 5 ∧ a % 2 = 0) ∨
         (2 * a - b = 6 ∧ (a % 4 = 0 ∨ a % 4 = 1 ∨ a % 8 = 7)))
      ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (3 * 2^m) ↔ occ) ∧
      ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (7 * 2^m) ↔ occ) ∧
      ((12 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m - b) ∈ gen (7 * 2^m) ↔ occ) := by
  intro m hm a b hb0 hblt hw0 hw6
  exact ⟨horiz_3s_down_occ hm a b hb0 hblt hw0 hw6,
         horiz_7s_up_occ hm a b hb0 hblt hw0 hw6,
         horiz_7s_down_occ hm a b hb0 hblt hw0 hw6⟩

end KnightLeaf4


theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 :=
  KnightLeaf4.leaf4_proof
