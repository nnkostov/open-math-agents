import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @nnkostov
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377897
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383836

open Finset OMA.S_oeis_a322051

private def sqBit (x y : ℤ) : ℕ := (131328 + 512*x + y).toNat

private def uniqueEight (a b c d e f g h : ℕ) : ℕ :=
  (a ||| b ||| c ||| d ||| e ||| f ||| g ||| h) ^^^
    ((a &&& b) ||| (c &&& d) ||| (e &&& f) ||| (g &&& h) |||
      ((a ||| b) &&& (c ||| d)) ||| ((e ||| f) &&& (g ||| h)) |||
      ((a ||| b ||| c ||| d) &&& (e ||| f ||| g ||| h)))

private def nextPacked (u : ℕ) : ℕ :=
  u ||| uniqueEight (u >>> 514) (u >>> 1025) (u <<< 510) (u <<< 1023)
    (u >>> 510) (u >>> 1023) (u <<< 514) (u <<< 1025)

private def packed : ℕ → ℕ
  | 0 => 2^131328
  | n+1 => nextPacked (packed n)

private lemma singleBit (a b c d e f g h i : ℕ) :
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
        a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat = 1 := by decide +kernel
  simp only [uniqueEight, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  exact hh _ _ _ _ _ _ _ _

private def alive (n : ℕ) (p : ℤ × ℤ) := decide (p ∈ gen n)

private lemma nbCount (n : ℕ) (x y : ℤ) :
    ((nbrs (x,y)).filter (· ∈ gen n)).card =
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
    by_cases h : p ∈ gen n <;> simp [alive,h]
  simp only [ha, Prod.mk_add_mk, sub_eq_add_neg, add_assoc]

private lemma ruleStep (n : ℕ) (x y : ℤ) :
    (x,y) ∈ gen (n+1) ↔ (x,y) ∈ gen n ∨
      ((nbrs (x,y)).filter (· ∈ gen n)).card = 1 := by
  rw [gen, mem_union, mem_filter]
  constructor
  · exact fun h => h.imp_right fun g => g.2.2
  rintro (h|h)
  · exact Or.inl h
  by_cases old : (x,y) ∈ gen n
  · exact Or.inl old
  have pos := card_pos.mp (show 0 < ((nbrs (x,y)).filter (· ∈ gen n)).card by omega)
  obtain ⟨a,ha⟩ := pos
  obtain ⟨hn,hm⟩ := mem_filter.mp ha
  refine Or.inr ⟨mem_biUnion.mpr ⟨a,hm,?_⟩,old,h⟩
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
  have sym : ∀ d ∈ knight, -d ∈ knight := by decide
  exact mem_image.mpr ⟨-d,sym d hd,by simp⟩

set_option maxHeartbeats 1600000 in
private lemma readPacked (n : ℕ) (x y : ℤ) (hx : x + 2*n ≤ 256 ∧ -x + 2*n ≤ 256)
    (hy : y + 2*n ≤ 256 ∧ -y + 2*n ≤ 256) :
    (packed n).testBit (sqBit x y) = alive n (x,y) := by
  induction n generalizing x y with
  | zero =>
    simp only [packed, Nat.testBit_two_pow, alive, gen, mem_singleton, Prod.mk.injEq, sqBit]
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    apply Bool.eq_iff_iff.mpr
    rw [packed, nextPacked, Nat.testBit_or, Bool.or_eq_true, singleBit]
    rw [ih x y (by omega) (by omega)]
    have w0 : (packed n >>> 514).testBit (sqBit x y) = alive n (x + 1, y + 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w0]
    have w1 : (packed n >>> 1025).testBit (sqBit x y) = alive n (x + 2, y + 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w1]
    have w2 : (packed n <<< 510).testBit (sqBit x y) = alive n (x - 1, y + 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w2]
    have w3 : (packed n <<< 1023).testBit (sqBit x y) = alive n (x - 2, y + 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w3]
    have w4 : (packed n >>> 510).testBit (sqBit x y) = alive n (x + 1, y - 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w4]
    have w5 : (packed n >>> 1023).testBit (sqBit x y) = alive n (x + 2, y - 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w5]
    have w6 : (packed n <<< 514).testBit (sqBit x y) = alive n (x - 1, y - 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w6]
    have w7 : (packed n <<< 1025).testBit (sqBit x y) = alive n (x - 2, y - 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w7]
    rw [show alive (n+1) (x,y) = true ↔ (x,y) ∈ gen (n+1) by simp [alive],
      ruleStep, nbCount]
    simp [alive]

private lemma bit_one (k i : ℕ) : ((1 : ℕ) <<< k).testBit i = true ↔ k = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

private lemma seeBirth (m n : ℕ) (hn : n ≤ m) (x y : ℤ)
    (hx : x + 2*m ≤ 256 ∧ -x + 2*m ≤ 256)
    (hy : y + 2*m ≤ 256 ∧ -y + 2*m ≤ 256)
    (h : (x,y) ∈ gen m \ gen n) :
    (packed m ^^^ packed n).testBit (sqBit x y) = true := by
  rw [Nat.testBit_xor, readPacked m x y hx hy, readPacked n x y (by omega) (by omega)]
  rw [Finset.mem_sdiff] at h
  unfold alive
  rw [decide_eq_true h.1, decide_eq_false h.2]
  rfl

private def colBits (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | y + 1 => colBits x y |||
      (if 0 < y ∧ y < x ∧ 2 * x ≤ y + 106 ∧ x + y < 186
       then 1 <<< (131328 + 512 * x + y) else 0)

private def triMask : ℕ → ℕ
  | 0 => 0
  | x + 1 => triMask x ||| colBits x 100

private lemma colBits_hit (x k y : ℕ) (hy : y < k)
    (hc : 0 < y ∧ y < x ∧ 2 * x ≤ y + 106 ∧ x + y < 186) :
    (colBits x k).testBit (131328 + 512 * x + y) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [colBits, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (by omega : y ≤ k) with hlt | rfl
    · exact Or.inl (ih hlt)
    · right
      rw [if_pos hc, bit_one]

private lemma triMask_hit (m x y : ℕ) (hx : x < m) (hy : y < 100)
    (hc : 0 < y ∧ y < x ∧ 2 * x ≤ y + 106 ∧ x + y < 186) :
    (triMask m).testBit (131328 + 512 * x + y) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [triMask, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (by omega : x ≤ m) with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr (colBits_hit x 100 y hy hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma frontier62_clear : ((packed 62 ^^^ packed 61) &&& triMask 100) = 0 := by
  decide +kernel

private lemma avoid62 (m n : ℕ) (hm : m = 62) (hn : n = 61)
    (hv : ((packed m ^^^ packed n) &&& triMask 100) = 0) :
    ∀ x y : ℤ, 0 < y → y < x → x ≤ 2*y + 9 → 4*x - 2*y ≤ 212 → x + y < 186 →
      (x, y) ∉ gen m \ gen n := by
  intro x y hy hxy hw1 hw2 hbehind h
  have tb := seeBirth m n (by omega) x y (by omega) (by omega) h
  have hxn : x.toNat < 100 := by omega
  have hyn : y.toNat < 100 := by omega
  have hsq : sqBit x y = 131328 + 512 * x.toNat + y.toNat := by
    unfold sqBit; omega
  have tm : (triMask 100).testBit (sqBit x y) = true := by
    rw [hsq]
    exact triMask_hit 100 x.toNat y.toNat hxn hyn ⟨by omega, by omega, by omega, by omega⟩
  have hzero := congrArg (fun u : ℕ => u.testBit (sqBit x y)) hv
  rw [Nat.testBit_and, tb, tm, Bool.and_self, Nat.zero_testBit] at hzero
  exact Bool.noConfusion hzero

theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  avoid62 62 61 rfl rfl frontier62_clear
