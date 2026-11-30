import Mathlib

/-! # Zero-residue cap obstruction for every strength r ≥ 2

Profiles: `C_j` components with `j` red edges, `d = r+1 ∣ S_r = ∑_{j≤r} j C_j`.
Certificate `P_r = r C_r + C_1 (S_{r-1} - d)`, with `s = S_{r-1} ≥ C_1`.

* `lattice_nonneg`: `P_r ≥ 0` on every profile with `d ∣ S_r`.
* `sum_R`: telescoping `∑_{j=1}^t R_j = 2m - 2(m-t) R_t`.
* `EP_closed`: `E P_r = (m-d)(R_1 - R_r)/2`.
* `EP_neg`: `E P_r < 0` for `r ≥ 2`, `m ≥ r+2`.
-/

namespace MatchingSmallStrengthCaps

open scoped BigOperators

/-- `P_r ≥ 0`, stated additively over `ℕ`: `C₁ d ≤ r C_r + C₁ s`. -/
theorem lattice_nonneg (r c1 s cr : ℕ) (hc : c1 ≤ s) (hdiv : (r + 1) ∣ s + r * cr) :
    c1 * (r + 1) ≤ r * cr + c1 * s := by
  rcases Nat.eq_zero_or_pos c1 with h0 | hpos
  · subst h0; simp
  by_cases hs : r + 1 ≤ s
  · have := Nat.mul_le_mul_left c1 hs; omega
  push Not at hs
  -- `C_r ≡ s (mod d)` and `1 ≤ s ≤ r` force `s ≤ C_r`.
  have hcr : s ≤ cr := by
    by_contra hlt
    push Not at hlt
    obtain ⟨q, hq⟩ := hdiv
    -- s + r cr = (r+1) cr + (s - cr), with 0 < s - cr < r+1
    have h1 : s + r * cr = (r + 1) * cr + (s - cr) := by
      have : cr ≤ s := hlt.le
      zify [this]; ring
    have h2 : (r + 1) ∣ (s - cr) := by
      have : (r + 1) ∣ (r + 1) * cr + (s - cr) := ⟨q, by rw [← h1, hq]⟩
      exact (Nat.dvd_add_right (Dvd.intro cr rfl)).1 this
    have h3 : 0 < s - cr := by omega
    have h4 : s - cr < r + 1 := by omega
    exact absurd (Nat.le_of_dvd h3 h2) (by omega)
  have hrs : r * s ≤ r * cr := Nat.mul_le_mul_left r hcr
  have key : c1 * (r + 1 - s) ≤ s * r := by
    have a : c1 * (r + 1 - s) ≤ s * (r + 1 - s) := Nat.mul_le_mul_right _ hc
    have b : s * (r + 1 - s) ≤ s * r := Nat.mul_le_mul_left _ (by omega)
    exact a.trans b
  have e : c1 * (r + 1) = c1 * (r + 1 - s) + c1 * s := by
    rw [← Nat.mul_add]; congr 1; omega
  nlinarith [e, key, hrs]

/-- `R_t(m) = ∏_{i<t} 2(m-i)/(2(m-i)-1)`. -/
def R (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | t + 1 => R m t * (2 * ((m : ℚ) - t)) / (2 * ((m : ℚ) - t) - 1)

lemma den_ne (m t : ℕ) : (2 * ((m : ℚ) - t) - 1) ≠ 0 := by
  intro h
  have : (2 * ((m : ℤ) - t) - 1 : ℤ) = 0 := by exact_mod_cast h
  omega

lemma step (m t : ℕ) : 2 * ((m : ℚ) - t) * R m t = (2 * ((m : ℚ) - t) - 1) * R m (t + 1) := by
  simp only [R]; field_simp [den_ne m t]

/-- Telescoping identity, valid for every `t` and `m`. -/
theorem sum_R (m t : ℕ) :
    ∑ j ∈ Finset.range t, R m (j + 1) = 2 * (m : ℚ) - 2 * ((m : ℚ) - t) * R m t := by
  induction t with
  | zero => simp [R]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, step m t]; push_cast; ring

/-- The exact expectation of the certificate,
`E P_r = R_r/2 + (1/4)∑_{j=2}^r R_j - r R_1/2`. -/
def EP (m r : ℕ) : ℚ :=
  R m r / 2 + (∑ j ∈ Finset.range r, R m (j + 1) - R m 1) / 4 - r * R m 1 / 2

theorem EP_closed (m r : ℕ) : EP m r = ((m : ℚ) - (r + 1)) * (R m 1 - R m r) / 2 := by
  have h1 : R m 1 = 2 * (m : ℚ) / (2 * m - 1) := by simp [R]
  have hd : (2 * (m : ℚ) - 1) ≠ 0 := by simpa using den_ne m 0
  unfold EP; rw [sum_R, h1]; field_simp; ring

lemma R_pos (m t : ℕ) (ht : t ≤ m) : 0 < R m t := by
  induction t with
  | zero => simp [R]
  | succ t ih =>
    have hlt : (t : ℚ) + 1 ≤ m := by exact_mod_cast ht
    simp only [R]
    have := ih (by omega)
    apply div_pos (mul_pos this (by linarith)) (by linarith)

lemma R_lt_succ (m t : ℕ) (ht : t + 1 < m) : R m (t + 1) < R m (t + 1 + 1) := by
  have hp := R_pos m (t + 1) ht.le
  have hlt : ((t + 2 : ℕ) : ℚ) ≤ m := by exact_mod_cast ht
  push_cast at hlt
  show R m (t + 1) < R m (t + 1) * (2 * ((m : ℚ) - ↑(t + 1))) / (2 * ((m : ℚ) - ↑(t + 1)) - 1)
  push_cast
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

lemma R_one_lt (m r : ℕ) (hr : 2 ≤ r) (hm : r < m) : R m 1 < R m r := by
  induction r, hr using Nat.le_induction with
  | base => simpa using R_lt_succ m 0 (by omega)
  | succ n hn ih =>
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    exact (ih (by omega)).trans (R_lt_succ m t (by omega))

/-- The critical inequality: for every `r ≥ 2` and `m ≥ r + 2`, `E P_r < 0`,
contradicting `P_r ≥ 0` almost surely. -/
theorem EP_neg (m r : ℕ) (hr : 2 ≤ r) (hm : r + 2 ≤ m) : EP m r < 0 := by
  rw [EP_closed]
  have h1 := R_one_lt m r hr (by omega)
  have h2 : (0 : ℚ) < (m : ℚ) - (r + 1) := by
    have : ((r : ℚ) + 2) ≤ m := by exact_mod_cast hm
    linarith
  have : ((m : ℚ) - (r + 1)) * (R m 1 - R m r) < 0 := mul_neg_of_pos_of_neg h2 (by linarith)
  linarith

/-- At `m = d` the expectation vanishes, matching the trivial realization. -/
theorem EP_at_d (r : ℕ) : EP (r + 1) r = 0 := by rw [EP_closed]; push_cast; ring

end MatchingSmallStrengthCaps
