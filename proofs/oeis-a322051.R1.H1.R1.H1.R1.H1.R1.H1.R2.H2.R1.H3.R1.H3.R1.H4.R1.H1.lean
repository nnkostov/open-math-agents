import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H4_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H4.R1.H1
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051

open Finset OMA.S_oeis_a322051

private def sqBit (x y : ℤ) : ℕ := (524800 + 1024*x + y).toNat

private def uniqueEight (a b c d e f g h : ℕ) : ℕ :=
  (a ||| b ||| c ||| d ||| e ||| f ||| g ||| h) ^^^
    ((a &&& b) ||| (c &&& d) ||| (e &&& f) ||| (g &&& h) |||
      ((a ||| b) &&& (c ||| d)) ||| ((e ||| f) &&& (g ||| h)) |||
      ((a ||| b ||| c ||| d) &&& (e ||| f ||| g ||| h)))

private def nextPacked (u : ℕ) : ℕ :=
  u ||| uniqueEight (u >>> 1026) (u >>> 2049) (u <<< 1022) (u <<< 2047)
    (u >>> 1022) (u >>> 2047) (u <<< 1026) (u <<< 2049)

private def packed : ℕ → ℕ
  | 0 => 1 <<< 524800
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
        a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat = 1 := by
    decide +kernel
  simp only [uniqueEight, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  exact hh _ _ _ _ _ _ _ _

private def alive (n : ℕ) (p : ℤ × ℤ) := decide (p ∈ gen n)

private lemma nbCount (n : ℕ) (x y : ℤ) :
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

private lemma ruleStep (n : ℕ) (x y : ℤ) :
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

private lemma bit_one (k i : ℕ) : ((1 : ℕ) <<< k).testBit i = true ↔ k = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

set_option maxHeartbeats 1600000 in
private lemma readPacked (n : ℕ) (x y : ℤ) (hx : x + 2*n ≤ 512 ∧ -x + 2*n ≤ 512)
    (hy : y + 2*n ≤ 512 ∧ -y + 2*n ≤ 512) :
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

private lemma seeBirth (m n : ℕ) (hn : n ≤ m) (x y : ℤ)
    (hx : x + 2*m ≤ 512 ∧ -x + 2*m ≤ 512)
    (hy : y + 2*m ≤ 512 ∧ -y + 2*m ≤ 512)
    (h : (x, y) ∈ gen m \ gen n) :
    (packed m ^^^ packed n).testBit (sqBit x y) = true := by
  rw [Nat.testBit_xor, readPacked m x y hx hy, readPacked n x y (by omega) (by omega)]
  rw [Finset.mem_sdiff] at h
  unfold alive
  rw [decide_eq_true h.1, decide_eq_false h.2]
  rfl

private def colBand (x : ℕ) : ℕ :=
  ((1 <<< 119) - 1) <<< (524800 + 1024 * x + 1)

private def boxMask : ℕ → ℕ
  | 0 => 0
  | x + 1 => boxMask x ||| colBand x

private lemma colBand_hit (x y : ℕ) (hlo : 1 ≤ y) (hhi : y < 120) :
    (colBand x).testBit (524800 + 1024 * x + y) = true := by
  unfold colBand
  rw [Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  omega

private lemma boxMask_hit (m x y : ℕ) (hx : x < m) (hlo : 1 ≤ y) (hhi : y < 120) :
    (boxMask m).testBit (524800 + 1024 * x + y) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [boxMask, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (by omega : x ≤ m) with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr (colBand_hit x y hlo hhi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma births128_clear : ((packed 128 ^^^ packed 127) &&& boxMask 240) = 0 := by
  decide +kernel

private lemma avoid128 (m n : ℕ) (hm : m = 128) (hn : n = 127)
    (hv : ((packed m ^^^ packed n) &&& boxMask 240) = 0) :
    ∀ d y : ℤ, 16 < d → 0 < y → 2*y < d → 2*y + d ≤ 256 → (d + y) % 2 = 0 →
      (256 - d, y) ∉ gen m \ gen n := by
  intro d y hd hy h2yd hs _ hit
  have tb := seeBirth m n (by omega) (256 - d) y (by omega) (by omega) hit
  have hxn : (256 - d).toNat < 240 := by omega
  have hylo : 1 ≤ y.toNat := by omega
  have hyhi : y.toNat < 120 := by omega
  have hsq : sqBit (256 - d) y = 524800 + 1024 * (256 - d).toNat + y.toNat := by
    unfold sqBit; omega
  have bm : (boxMask 240).testBit (sqBit (256 - d) y) = true := by
    rw [hsq]
    exact boxMask_hit 240 (256 - d).toNat y.toNat hxn hylo hyhi
  have hzero := congrArg (fun u : ℕ => u.testBit (sqBit (256 - d) y)) hv
  rw [Nat.testBit_and, tb, bm, Bool.and_self, Nat.zero_testBit] at hzero
  exact Bool.noConfusion hzero

theorem OMA.solution :
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H4_R1.H1 :=
  avoid128 128 127 rfl rfl births128_clear
