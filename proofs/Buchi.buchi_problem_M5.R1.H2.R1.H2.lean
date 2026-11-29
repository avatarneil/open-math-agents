import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1

/-!
# Büchi length five: no small final gap

Let `r₀, …, r₄ ≥ 0` be the roots of a putative length-five Büchi sequence, i.e.
`r_{n+2}^2 - 2 r_{n+1}^2 + r_n^2 = 2` for `n = 0, 1, 2`. Write `s = r₄ - r₃` for the last gap and
`r = r₃ - r₂` for the previous one, and suppose `3 ≤ s < r`. Put `b = r - s ≥ 1`.
The relation at `n = 2` becomes `2 r₃ b = r^2 + s^2 - 2`, and `r₂ ≥ 0` (i.e. `r₃ ≥ r`) gives
`b^2 ≤ 2 (s^2 - 1)`, in particular `b < 2 s`.

So for each pair `(s, b)` there is at most one candidate `r₃`, and then `r₂ = r₃ - r`,
`r₁^2 = 2 r₂^2 - r₃^2 + 2`, `r₀^2 = 2 r₁^2 - r₂^2 + 2` are determined. `okSB s b` checks that
this candidate dies (no divisibility, `r₃ < r`, a negative square, or a non-square, the last
certified by `k^2 < q < (k+1)^2`). The kernel verifies `okSB s b` for all `3 ≤ s ≤ 1023`,
`1 ≤ b < 2 s` (no parity assumption: even `s` and odd `b` are covered too).

No `native_decide`: the certificate is checked with `decide +kernel`.
-/

namespace BuchiSmallLastGap

/-- Newton iteration with fuel (only used to *propose* a square-root candidate). -/
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | fuel + 1, n, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtAux fuel n y else x

/-- Proposed integer square root; correctness is never assumed. -/
def isqrt (n : ℕ) : ℕ := if n = 0 then 0 else isqrtAux 128 n n

/-- Certified non-square test: `k^2 < q < (k+1)^2` for the proposed root `k`. -/
def nonSq (q : ℕ) : Bool :=
  let k := isqrt q
  decide (k * k < q) && decide (q < (k + 1) * (k + 1))

/-- Given `r₂, r₃`, check that `r₁^2 = 2 r₂^2 + 2 - r₃^2` and `r₀^2 = 2 r₁^2 + 2 - r₂^2`
cannot both be squares of naturals. -/
def okTail (r2 r3 : ℕ) : Bool :=
  if 2 * r2 * r2 + 2 < r3 * r3 then true else
  let q1 := 2 * r2 * r2 + 2 - r3 * r3
  if nonSq q1 then true else
  if 2 * q1 + 2 < r2 * r2 then true else
  nonSq (2 * q1 + 2 - r2 * r2)

/-- The check for one pair `(s, b)`, with previous gap `r = s + b`. -/
def okSB (s b : ℕ) : Bool :=
  let N := (s + b) * (s + b) + s * s - 2
  if N % (2 * b) = 0 then
    if s + b ≤ N / (2 * b) then okTail (N / (2 * b) - (s + b)) (N / (2 * b)) else true
  else true

/-- All pairs with `lo ≤ s < hi`, `3 ≤ s`, `1 ≤ b < 2 s`. -/
def checkRange (lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all fun s =>
    decide (s < 3) || (List.range' 1 (2 * s - 1)).all fun b => okSB s b

/-! ## Soundness -/

lemma nonSq_sound {q : ℕ} (h : nonSq q = true) (m : ℕ) : m * m ≠ q := by
  intro hm
  simp only [nonSq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← hm] at h1 h2
  have a := Nat.mul_self_lt_mul_self_iff.mp h1
  have c := Nat.mul_self_lt_mul_self_iff.mp h2
  omega

lemma okTail_sound {r0 r1 r2 r3 : ℕ} (h : okTail r2 r3 = true)
    (e1 : r3 * r3 + r1 * r1 = 2 * r2 * r2 + 2)
    (e0 : r2 * r2 + r0 * r0 = 2 * (r1 * r1) + 2) : False := by
  have hq1 : 2 * r2 * r2 + 2 - r3 * r3 = r1 * r1 := by omega
  have hq0 : 2 * (r1 * r1) + 2 - r2 * r2 = r0 * r0 := by omega
  simp only [okTail, hq1, hq0] at h
  rw [if_neg (by omega)] at h
  by_cases hn : nonSq (r1 * r1) = true
  · exact nonSq_sound hn r1 rfl
  rw [if_neg hn, if_neg (by omega)] at h
  exact nonSq_sound h r0 rfl

/-- Soundness of the single-pair check, stated with natural-number roots. -/
theorem okSB_sound {s b r0 r1 r2 r3 r4 : ℕ} (h : okSB s b = true) (hb : 1 ≤ b)
    (h4 : r4 = r3 + s) (h3 : r3 = r2 + (s + b))
    (e2 : r4 * r4 + r2 * r2 = 2 * (r3 * r3) + 2)
    (e1 : r3 * r3 + r1 * r1 = 2 * (r2 * r2) + 2)
    (e0 : r2 * r2 + r0 * r0 = 2 * (r1 * r1) + 2) : False := by
  have hN : (s + b) * (s + b) + s * s - 2 = 2 * b * r3 := by
    have : (s + b) * (s + b) + s * s = 2 * b * r3 + 2 := by
      subst h4 h3; nlinarith
    omega
  have hb2 : 0 < 2 * b := by omega
  have hdiv : 2 * b * r3 / (2 * b) = r3 := Nat.mul_div_cancel_left r3 hb2
  have hr2 : r3 - (s + b) = r2 := by omega
  simp only [okSB, hN, Nat.mul_mod_right, hdiv, if_true, hr2] at h
  rw [if_pos (by omega)] at h
  exact okTail_sound h (by linarith) e0

lemma checkRange_sound {lo hi : ℕ} (h : checkRange lo hi = true) {s b : ℕ}
    (hlo : lo ≤ s) (hhi : s < hi) (hs : 3 ≤ s) (hb : 1 ≤ b) (hb2 : b < 2 * s) :
    okSB s b = true := by
  simp only [checkRange, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h s ⟨hlo, by omega⟩ with h' | h'
  · omega
  · exact h' b ⟨hb, by omega⟩

/-! ## The certificate (kernel-checked, no `native_decide`) -/

/-- Explicit cutoff for the last gap. -/
def cutoff : ℕ := 1023

theorem cert0 : checkRange 0 256 = true := by decide +kernel
theorem cert1 : checkRange 256 512 = true := by decide +kernel
theorem cert2 : checkRange 512 768 = true := by decide +kernel
theorem cert3 : checkRange 768 1024 = true := by decide +kernel

theorem okSB_of_le {s b : ℕ} (hs : 3 ≤ s) (hS : s ≤ cutoff) (hb : 1 ≤ b) (hb2 : b < 2 * s) :
    okSB s b = true := by
  unfold cutoff at hS
  rcases Nat.lt_or_ge s 256 with h0 | h0
  · exact checkRange_sound cert0 (by omega) h0 hs hb hb2
  rcases Nat.lt_or_ge s 512 with h1 | h1
  · exact checkRange_sound cert1 h0 h1 hs hb hb2
  rcases Nat.lt_or_ge s 768 with h2 | h2
  · exact checkRange_sound cert2 h1 h2 hs hb hb2
  · exact checkRange_sound cert3 h2 (by omega) hs hb hb2

/-! ## Main statements -/

/-- Natural-number form, in terms of `(s, b)` with `r = s + b`. The bound `b < 2 s` is a
hypothesis here; `no_small_last_gap` derives it from `r₂ ≥ 0`. -/
theorem no_small_last_gap_nat_sb {s b r0 r1 r2 r3 r4 : ℕ} (hs : 3 ≤ s) (hS : s ≤ cutoff)
    (hb : 1 ≤ b) (hb2 : b < 2 * s)
    (h4 : r4 = r3 + s) (h3 : r3 = r2 + (s + b))
    (e2 : r4 * r4 + r2 * r2 = 2 * (r3 * r3) + 2)
    (e1 : r3 * r3 + r1 * r1 = 2 * (r2 * r2) + 2)
    (e0 : r2 * r2 + r0 * r0 = 2 * (r1 * r1) + 2) : False :=
  okSB_sound (okSB_of_le hs hS hb hb2) hb h4 h3 e2 e1 e0

/-- **Main theorem (integer form).** Nonnegative integers `r₀, …, r₄` with
`r_{n+2}^2 - 2 r_{n+1}^2 + r_n^2 = 2` (`n = 0, 1, 2`) cannot have last gap `s = r₄ - r₃` with
`3 ≤ s ≤ 1023` and previous gap `r₃ - r₂ > s`. No parity hypothesis is needed. -/
theorem no_small_last_gap (r0 r1 r2 r3 r4 : ℤ)
    (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2)
    (e0 : r2 ^ 2 - 2 * r1 ^ 2 + r0 ^ 2 = 2)
    (e1 : r3 ^ 2 - 2 * r2 ^ 2 + r1 ^ 2 = 2)
    (e2 : r4 ^ 2 - 2 * r3 ^ 2 + r2 ^ 2 = 2)
    (hs : 3 ≤ r4 - r3) (hS : r4 - r3 ≤ 1023) (hgap : r4 - r3 < r3 - r2) : False := by
  -- `b < 2 s` from `r₂ ≥ 0`: `b^2 ≤ 2 s^2 - 2`.
  have key : 2 * (r3 - r2 - (r4 - r3)) * r3 =
      (r3 - r2) ^ 2 + (r4 - r3) ^ 2 - 2 := by nlinarith
  have hb2 : r3 - r2 - (r4 - r3) < 2 * (r4 - r3) := by
    by_contra hc
    nlinarith
  obtain ⟨n0, rfl⟩ : ∃ n : ℕ, (n : ℤ) = r0 := ⟨r0.toNat, Int.toNat_of_nonneg h0⟩
  obtain ⟨n1, rfl⟩ : ∃ n : ℕ, (n : ℤ) = r1 := ⟨r1.toNat, Int.toNat_of_nonneg h1⟩
  obtain ⟨n2, rfl⟩ : ∃ n : ℕ, (n : ℤ) = r2 := ⟨r2.toNat, Int.toNat_of_nonneg h2⟩
  obtain ⟨s, hsd⟩ : ∃ n : ℕ, (n : ℤ) = r4 - r3 := ⟨(r4 - r3).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨b, hbd⟩ : ∃ n : ℕ, (n : ℤ) = r3 - n2 - (r4 - r3) :=
    ⟨(r3 - n2 - (r4 - r3)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hr3 : r3 = ((n2 + (s + b) : ℕ) : ℤ) := by push_cast; omega
  have hr4 : r4 = ((n2 + (s + b) + s : ℕ) : ℤ) := by push_cast; omega
  subst hr3 hr4
  refine no_small_last_gap_nat_sb (s := s) (b := b) (r0 := n0) (r1 := n1) (r2 := n2)
    (r3 := n2 + (s + b)) (r4 := n2 + (s + b) + s) (by omega) (by unfold cutoff; omega)
    (by omega) (by omega) rfl rfl ?_ ?_ ?_
  · have : (((n2 + (s + b) + s) * (n2 + (s + b) + s) + n2 * n2 : ℕ) : ℤ) =
        ((2 * ((n2 + (s + b)) * (n2 + (s + b))) + 2 : ℕ) : ℤ) := by
      push_cast at e2 ⊢; linear_combination e2
    exact_mod_cast this
  · have : (((n2 + (s + b)) * (n2 + (s + b)) + n1 * n1 : ℕ) : ℤ) =
        ((2 * (n2 * n2) + 2 : ℕ) : ℤ) := by
      push_cast at e1 ⊢; linear_combination e1
    exact_mod_cast this
  · have : ((n2 * n2 + n0 * n0 : ℕ) : ℤ) = ((2 * (n1 * n1) + 2 : ℕ) : ℤ) := by
      push_cast; linear_combination e0
    exact_mod_cast this

/-- The reconstruction identity `2 r₃ b = r^2 + s^2 - 2` and the bound `b^2 ≤ 2 (s^2 - 1)`,
exposed for bridges. -/
theorem reconstruction (r2 r3 r4 : ℤ) (h2 : 0 ≤ r2)
    (e2 : r4 ^ 2 - 2 * r3 ^ 2 + r2 ^ 2 = 2) :
    2 * r3 * ((r3 - r2) - (r4 - r3)) = (r3 - r2) ^ 2 + (r4 - r3) ^ 2 - 2 ∧
    (0 < (r3 - r2) - (r4 - r3) →
      ((r3 - r2) - (r4 - r3)) ^ 2 ≤ 2 * ((r4 - r3) ^ 2 - 1)) := by
  refine ⟨by nlinarith, fun hb => ?_⟩
  nlinarith

end BuchiSmallLastGap

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H2 := by
  exact BuchiSmallLastGap.no_small_last_gap
