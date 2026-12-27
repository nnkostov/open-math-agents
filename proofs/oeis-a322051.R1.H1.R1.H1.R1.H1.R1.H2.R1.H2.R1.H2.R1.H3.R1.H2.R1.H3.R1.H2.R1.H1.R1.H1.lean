import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1
-- Credit: @nnkostov
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377897
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/342819
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/334536
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/194167 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383769

/-!
# Full-cone single-tip comparison up to a dyadic instant

Adapts the strip reset (`KnightStrip`) and gate verification (`KnightGate.gates`,
`KnightGate.sound`) machinery from PR #377897 and PR #343100 (Apache-2.0) to remove
the lower height guard `10 < y` across the full cone `0 ≤ x + 2*y`, `y ≤ 2*x` for all
`t ≤ 2^n`, excluding only the two collision apices `(2*2^n, -2^n)` and `(2^n, 2*2^n)`
at the endpoint `t = 2^n`.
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
    (hlo : -2 ≤ i) (hhi : i ≤ 13) (hy : -16 ≤ Y c z) (hy' : Y c z ≤ 8)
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

private lemma split_ray {c s : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell}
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

private lemma wing_bridge (m : ℕ) (hm : 4 ≤ m) (a b : ℤ)
    (hb : 4 ≤ b) (hlo : 0 ≤ 2*a - b) (hhi : 2*a - b ≤ 12) :
    let s := (2:ℤ)^m
    ((4*s + a, 2*s + b) ∈ OMA.S_oeis_a322051.gen (3*2^m) ↔
     (10*s + a, 8*s + b) ∈ OMA.S_oeis_a322051.gen (7*2^m)) := by
  dsimp only
  have hm1 : 5 ≤ m + 1 := by omega
  have hm2 : 5 ≤ m + 2 := by omega
  have hs : 16 ≤ (2:ℤ)^m := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm
  have hpos : 0 < (2:ℕ)^m := by positivity
  have g1 := KnightGate.gates hm1 KnightGate.sound
  have g2 := KnightGate.gates hm2 KnightGate.sound
  have a1 := KnightUnguarded.copy_unguarded hm1 g1 (2^m)
    (by rw [pow_succ]; omega) (a, b) (by omega) (by omega)
    (Or.inl (by rw [pow_succ]; omega))
  have a2 := OMA.R_oeis_a322051_R1_H1_R1.gen_sw (2^m) a b
  have a3 := KnightUnguarded.copy_unguarded hm1 g1 (2^m)
    (by rw [pow_succ]; omega) (b, a) (by omega) (by omega)
    (Or.inl (by rw [pow_succ]; omega))
  have a4 := OMA.R_oeis_a322051_R1_H1_R1.gen_sw (3*2^m)
    (2*(2:ℤ)^m + a) (4*(2:ℤ)^m + b)
  have a5 := KnightUnguarded.copy_unguarded hm2 g2 (3*2^m)
    (by rw [pow_succ, pow_succ]; omega)
    (2*(2:ℤ)^m + a, 4*(2:ℤ)^m + b) (by omega) (by omega)
    (Or.inl (by rw [pow_succ, pow_succ]; omega))
  unfold KnightCopy.Agree at a1 a3 a5
  rw [show (a, b) + KnightBits.tip (2^(m+1)) = (4*(2:ℤ)^m + a, 2*(2:ℤ)^m + b) by
        apply Prod.ext <;> simp [KnightBits.tip, pow_succ] <;> ring,
      show 2^(m+1) + 2^m = 3*2^m by rw [pow_succ]; omega] at a1
  rw [show (b, a) + KnightBits.tip (2^(m+1)) = (4*(2:ℤ)^m + b, 2*(2:ℤ)^m + a) by
        apply Prod.ext <;> simp [KnightBits.tip, pow_succ] <;> ring,
      show 2^(m+1) + 2^m = 3*2^m by rw [pow_succ]; omega] at a3
  rw [show (2*(2:ℤ)^m + a, 4*(2:ℤ)^m + b) + KnightBits.tip (2^(m+2)) =
        (10*(2:ℤ)^m + a, 8*(2:ℤ)^m + b) by
        apply Prod.ext <;> simp [KnightBits.tip, pow_succ] <;> ring,
      show 2^(m+2) + 3*2^m = 7*2^m by rw [pow_succ, pow_succ]; omega] at a5
  exact a1.symm.trans (a2.symm.trans (a3.trans (a4.trans a5)))

theorem OMA.solution :
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro m hm
  dsimp only
  intro x y hsum hlo hhi
  have hs : 16 ≤ (2:ℤ)^m := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm
  let a := x - 4*(2:ℤ)^m
  let b := y - 2*(2:ℤ)^m
  have hbr := wing_bridge m hm a b (by dsimp only [b]; omega)
    (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega)
  dsimp only at hbr
  rwa [show (4*(2:ℤ)^m + a, 2*(2:ℤ)^m + b) = (x, y) by
        apply Prod.ext <;> dsimp only [a, b] <;> ring,
       show (10*(2:ℤ)^m + a, 8*(2:ℤ)^m + b) = (x + 6*(2:ℤ)^m, y + 6*(2:ℤ)^m) by
        apply Prod.ext <;> dsimp only [a, b] <;> ring] at hbr
