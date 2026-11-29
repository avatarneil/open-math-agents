import OMAReductions.R_OeisA245212_conjecture_R1_H1_R2

/-! # Full-support bridge for A245212 H3 (assembled; sections copied verbatim from the
workspace files DivisorMomentBound.lean, PrimeRemoval.lean, FullSupportBound.lean). -/


open Finset

namespace DivisorMomentBound

/-- Geometric partial sum with `n` terms: `G x n = ∑_{j<n} x^j`. -/
noncomputable def G (x : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, x ^ j

lemma G_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ G x n :=
  sum_nonneg fun j _ => pow_nonneg hx j

/-- Concavity of partial sums: `G a + G b ≥ 1 + G (a+b-1)` for `a, b ≥ 1`. -/
lemma G_pair {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (a b : ℕ) (ha : 1 ≤ a) :
    1 + G x (a + b) ≤ G x a + G x (b + 1) := by
  have h1 : G x (a + b) = G x a + x ^ a * G x b := by
    unfold G
    rw [sum_range_add, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => pow_add x a j
  have h2 : G x (b + 1) = 1 + x * G x b := by
    unfold G
    rw [sum_range_succ', mul_sum]
    simp only [pow_zero, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _
  have h3 : x ^ a ≤ x := by
    calc x ^ a ≤ x ^ 1 := pow_le_pow_of_le_one hx0 hx1 ha
      _ = x := pow_one x
  rw [h1, h2]
  nlinarith [G_nonneg hx0 b]

/-- Sum of partial sums equals the weighted sum. -/
lemma sum_G (x : ℝ) (n : ℕ) :
    ∑ k ∈ range n, G x (k + 1) = ∑ j ∈ range n, ((n : ℝ) - j) * x ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have : ∑ j ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - j) * x ^ j
        = ∑ j ∈ range (n + 1), (((n : ℝ) - j) * x ^ j) + G x (n + 1) := by
      unfold G
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by push_cast; ring
    rw [this, sum_range_succ]
    simp

/-- `2 ∑_{k<n} G (k+1) ≥ n (1 + G n)` for `n ≥ 1`. -/
lemma two_sum_G {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (n : ℝ) * (1 + G x n) ≤ 2 * ∑ k ∈ range n, G x (k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hrefl : ∑ k ∈ range n, G x (k + 1) = ∑ k ∈ range n, G x (n - 1 - k + 1) := by
    rw [← sum_range_reflect]
  have : ∀ k ∈ range n, 1 + G x n ≤ G x (k + 1) + G x (n - 1 - k + 1) := by
    intro k hk
    have hk' := mem_range.mp hk
    have := G_pair hx0 hx1 (k + 1) (n - 1 - k) (by omega)
    have e : k + 1 + (n - 1 - k) = n := by omega
    rwa [e] at this
  have hs := sum_le_sum this
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← hrefl] at hs
  linarith

/-- **Prime-power lemma.** For `0 ≤ x ≤ 1` and `e : ℕ`, with
`S = ∑_{j=0}^e x^j` and `R = ∑_{j=0}^e (e+1-j)/(e+1) x^j`, we have `S ≤ R^2`
(indeed `2R ≥ 1 + S`). -/
theorem prime_power_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (e : ℕ) :
    ∑ j ∈ range (e + 1), x ^ j ≤
      (∑ j ∈ range (e + 1), (((e : ℝ) + 1 - j) / ((e : ℝ) + 1)) * x ^ j) ^ 2 := by
  have hn : (0 : ℝ) < (e : ℝ) + 1 := by positivity
  set S := ∑ j ∈ range (e + 1), x ^ j with hS
  have hR : ∑ j ∈ range (e + 1), (((e : ℝ) + 1 - j) / ((e : ℝ) + 1)) * x ^ j
      = (∑ k ∈ range (e + 1), G x (k + 1)) / ((e : ℝ) + 1) := by
    rw [sum_G, sum_div]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h2 := two_sum_G hx0 hx1 (e + 1)
  have hG : G x (e + 1) = S := rfl
  rw [hG] at h2
  push_cast at h2
  rw [hR]
  set T := ∑ k ∈ range (e + 1), G x (k + 1)
  have hRge : (1 + S) / 2 ≤ T / ((e : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) hn]
    linarith
  have hS0 : 0 ≤ S := G_nonneg hx0 (e + 1)
  have hAM : S ≤ ((1 + S) / 2) ^ 2 := by nlinarith [sq_nonneg (S - 1)]
  calc S ≤ ((1 + S) / 2) ^ 2 := hAM
    _ ≤ (T / ((e : ℝ) + 1)) ^ 2 := by
        apply pow_le_pow_left₀ (by linarith) hRge

/- ## Bridge to the divisor statement -/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

/-- `M(u) = ∑_{d ∣ u} d τ(d)` as a multiplicative arithmetic function. -/
def Mf : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ζ

lemma Mf_apply (n : ℕ) : Mf n = ∑ d ∈ n.divisors, d * #d.divisors := by
  rw [Mf, mul_zeta_apply]
  simp [pmul_apply, id_apply, sigma_zero_apply]

lemma Mf_mult : Mf.IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta

/-- Reindexing `i ↦ k - j`: `∑_{i≤k} p^i f(i) = p^k ∑_{j≤k} (1/p)^j f(k-j)`. -/
lemma reflect_sum {p : ℝ} (hp : p ≠ 0) (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (k + 1), p ^ i * f i
      = p ^ k * ∑ j ∈ range (k + 1), (1 / p) ^ j * f (k - j) := by
  rw [← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have e : k + 1 - 1 - j = k - j := by omega
  rw [e]
  have : p ^ k = p ^ (k - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  rw [this, one_div, inv_pow]
  field_simp

/-- Per-prime-power inequality, cross-multiplied, in `ℕ`. -/
lemma local_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) * ((p ^ k * σ 0 (p ^ k)) * (p ^ k * σ 0 (p ^ k)))
      ≤ Mf (p ^ k) * Mf (p ^ k) * p ^ k := by
  have hM : Mf (p ^ k) = ∑ i ∈ range (k + 1), p ^ i * (i + 1) := by
    rw [Mf_apply, Nat.sum_divisors_prime_pow hp]
    refine sum_congr rfl fun i _ => ?_
    rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
  rw [hM, sigma_zero_apply_prime_pow hp, sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  set x : ℝ := 1 / p
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [div_le_one hp0]; exact hp1
  have hS : ((∑ j ∈ range (k + 1), p ^ j : ℕ) : ℝ)
      = (p : ℝ) ^ k * ∑ j ∈ range (k + 1), x ^ j := by
    push_cast
    have := reflect_sum hp0.ne' k (fun _ => 1)
    simp only [mul_one] at this
    exact this
  have hT : ((∑ i ∈ range (k + 1), p ^ i * (i + 1) : ℕ) : ℝ)
      = (p : ℝ) ^ k * (((k : ℝ) + 1) *
          ∑ j ∈ range (k + 1), (((k : ℝ) + 1 - j) / ((k : ℝ) + 1)) * x ^ j) := by
    push_cast
    rw [reflect_sum hp0.ne' k (fun i => (i : ℝ) + 1)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Nat.cast_sub hj']
    field_simp
    ring
  have key := prime_power_bound hx0 hx1 k
  set S := ∑ j ∈ range (k + 1), x ^ j
  set R := ∑ j ∈ range (k + 1), (((k : ℝ) + 1 - j) / ((k : ℝ) + 1)) * x ^ j
  have hP : (0 : ℝ) ≤ (p : ℝ) ^ k := by positivity
  rw [← Nat.cast_le (α := ℝ)]
  push_cast at hS hT ⊢
  rw [hS, hT]
  have h3 : 0 ≤ ((p : ℝ) ^ k) ^ 3 * ((k : ℝ) + 1) ^ 2 := by positivity
  calc (p : ℝ) ^ k * S * ((p : ℝ) ^ k * ((k : ℝ) + 1) * ((p : ℝ) ^ k * ((k : ℝ) + 1)))
      = ((p : ℝ) ^ k) ^ 3 * ((k : ℝ) + 1) ^ 2 * S := by ring
    _ ≤ ((p : ℝ) ^ k) ^ 3 * ((k : ℝ) + 1) ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left key h3
    _ = _ := by ring

/-- Cross-multiplied global inequality. -/
theorem global_bound_nat {u : ℕ} (hu : u ≠ 0) :
    σ 1 u * ((u * #u.divisors) * (u * #u.divisors))
      ≤ Mf u * Mf u * u := by
  let L : ArithmeticFunction ℕ :=
    (σ 1).pmul ((ArithmeticFunction.id.pmul (σ 0)).pmul (ArithmeticFunction.id.pmul (σ 0)))
  let H : ArithmeticFunction ℕ := (Mf.pmul Mf).pmul ArithmeticFunction.id
  have hL : L.IsMultiplicative :=
    isMultiplicative_sigma.pmul ((isMultiplicative_id.pmul isMultiplicative_sigma).pmul
      (isMultiplicative_id.pmul isMultiplicative_sigma))
  have hH : H.IsMultiplicative := (Mf_mult.pmul Mf_mult).pmul isMultiplicative_id
  have eL : L u = σ 1 u * ((u * #u.divisors) * (u * #u.divisors)) := by
    simp [L, pmul_apply, id_apply, sigma_zero_apply]
  have eH : H u = Mf u * Mf u * u := by simp [H, pmul_apply, id_apply]
  rw [← eL, ← eH, hL.multiplicative_factorization _ hu, hH.multiplicative_factorization _ hu]
  unfold Finsupp.prod
  refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  simpa [L, H, pmul_apply, id_apply] using local_bound hpr (u.factorization p)

/-- **Main theorem.** For `u > 0`, with `M(u) = ∑_{d ∣ u} d τ(d)`,
`σ₁(u)/u ≤ (M(u) / (u τ(u)))^2`. -/
theorem divisor_moment_bound {u : ℕ} (hu : 0 < u) :
    (σ 1 u : ℝ) / u ≤
      (((∑ d ∈ u.divisors, d * #d.divisors : ℕ) : ℝ) / (u * #u.divisors)) ^ 2 := by
  have h := global_bound_nat hu.ne'
  rw [Mf_apply] at h
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have ht : (0 : ℝ) < #u.divisors := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu.ne'⟩
  rw [div_pow, div_le_div_iff₀ hu' (by positivity)]
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h' ⊢
  nlinarith [h']

end DivisorMomentBound


/-
# A245212: one-prime removal

`M n = ∑_{d ∣ n} d τ(d)` and `N n = n τ(n)`. Then `OeisA245212.a n = 2 N n - M n`.

If `n = m q^c` with `q` prime, `q ∤ m`, and `a n = σ n`, then
`q^c ∣ M m - (q-1) σ m` in `ℤ`.

Proof: multiplicativity of `M`, `N`, `σ`; the telescoping identity
`(q-1) M(q^c) = q N(q^c) - σ(q^c)`; then reduce mod `q^c`, using
`N(q^c) = (c+1) q^c` and `σ(q^c) ≡ 1 (mod q)`.
-/

namespace PrimeRemoval

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

/-- `M n = ∑_{d ∣ n} d τ(d)` (same as `moment` in the A245212 reductions). -/
def M (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d * d.divisors.card

/-- `N n = n τ(n)`. -/
def N (n : ℕ) : ℕ := n * n.divisors.card

/-- `a n = 2 N n - M n`, unfolding the pinned definition. -/
theorem a_eq (n : ℕ) : OeisA245212.a n = 2 * (N n : ℤ) - (M n : ℤ) := by
  unfold OeisA245212.a N M
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : ∑ d ∈ n.divisors, ((d * d.divisors.card : ℕ) : ℤ)
      = ∑ d ∈ n.properDivisors, (d : ℤ) * (d.divisors.card : ℤ)
        + (n : ℤ) * (n.divisors.card : ℤ) := by
    conv_lhs => rw [← Nat.insert_self_properDivisors hn.ne']
    rw [sum_insert Nat.self_notMem_properDivisors, add_comm]
    push_cast; rfl
  rw [Nat.cast_sum, hs]
  push_cast
  ring

/-- `d ↦ d τ(d)` as an arithmetic function. -/
def f : ArithmeticFunction ℕ := pmul ArithmeticFunction.id (σ 0)

lemma f_mult : f.IsMultiplicative :=
  isMultiplicative_id.pmul isMultiplicative_sigma

lemma M_eq_zeta (n : ℕ) : M n = (f * ζ) n := by
  have h := coe_mul_zeta_apply (f := f) (x := n)
  rw [natCoe_nat] at h
  rw [h, M]
  refine sum_congr rfl fun d _ => ?_
  simp [f, sigma_zero_apply]

lemma M_mul {m k : ℕ} (h : m.Coprime k) : M (m * k) = M m * M k := by
  simp only [M_eq_zeta]
  exact (f_mult.mul isMultiplicative_zeta).map_mul_of_coprime h

lemma N_mul {m k : ℕ} (h : m.Coprime k) : N (m * k) = N m * N k := by
  simp only [N, Nat.Coprime.card_divisors_mul h]
  ring

lemma sigma_mul {m k : ℕ} (h : m.Coprime k) : σ 1 (m * k) = σ 1 m * σ 1 k :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma M_prime_pow {q : ℕ} (hq : q.Prime) (c : ℕ) :
    M (q ^ c) = ∑ j ∈ range (c + 1), q ^ j * (j + 1) := by
  rw [M, Nat.sum_divisors_prime_pow hq]
  refine sum_congr rfl fun j _ => ?_
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hq]

lemma N_prime_pow {q : ℕ} (hq : q.Prime) (c : ℕ) : N (q ^ c) = q ^ c * (c + 1) := by
  rw [N, ← sigma_zero_apply, sigma_zero_apply_prime_pow hq]

lemma sigma_prime_pow {q : ℕ} (hq : q.Prime) (c : ℕ) :
    σ 1 (q ^ c) = ∑ j ∈ range (c + 1), q ^ j := by
  rw [sigma_one_apply_prime_pow hq]

/-- Telescoping: `(q-1) ∑_{j≤c} (j+1) q^j = (c+1) q^{c+1} - ∑_{j≤c} q^j`. -/
lemma telescope (q : ℤ) (c : ℕ) :
    (q - 1) * ∑ j ∈ range (c + 1), q ^ j * ((j : ℤ) + 1)
      = q * (q ^ c * ((c : ℤ) + 1)) - ∑ j ∈ range (c + 1), q ^ j := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ, sum_range_succ (fun j => q ^ j), mul_add, ih]
    push_cast
    ring

/-- `(q-1) M(q^c) = q N(q^c) - σ(q^c)` in `ℤ`. -/
lemma telescope_M {q : ℕ} (hq : q.Prime) (c : ℕ) :
    ((q : ℤ) - 1) * (M (q ^ c) : ℤ) = q * (N (q ^ c) : ℤ) - (σ 1 (q ^ c) : ℤ) := by
  rw [M_prime_pow hq, N_prime_pow hq, sigma_prime_pow hq]
  push_cast
  exact telescope q c

lemma sigma_prime_pow_coprime {q : ℕ} (hq : q.Prime) (c : ℕ) :
    (q ^ c).Coprime (σ 1 (q ^ c)) := by
  apply Nat.Coprime.pow_left
  rw [sigma_prime_pow hq, sum_range_succ']
  simp only [pow_zero]
  have : ∑ j ∈ range c, q ^ (j + 1) = q * ∑ j ∈ range c, q ^ j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => pow_succ' q j
  rw [this, Nat.coprime_comm, Nat.coprime_mul_left_add_left]
  exact Nat.coprime_one_left q

/-- **One-prime removal.** If `n = m q^c` with `q` prime, `m` coprime to `q`, and
`a(n) = σ(n)`, then `q^c ∣ M(m) - (q-1) σ(m)` in `ℤ`. -/
theorem prime_removal {m q c : ℕ} (hq : q.Prime) (hmq : m.Coprime q)
    (h : OeisA245212.a (m * q ^ c) = (σ 1 (m * q ^ c) : ℤ)) :
    ((q : ℤ) ^ c) ∣ (M m : ℤ) - ((q : ℤ) - 1) * (σ 1 m : ℤ) := by
  have hcop : m.Coprime (q ^ c) := hmq.pow_right c
  rw [a_eq, M_mul hcop, N_mul hcop, sigma_mul hcop] at h
  push_cast at h
  have hT := telescope_M hq c
  have hN := N_prime_pow hq c
  set Mm : ℤ := (M m : ℤ)
  set Nm : ℤ := (N m : ℤ)
  set Sm : ℤ := (σ 1 m : ℤ)
  set Mq : ℤ := (M (q ^ c) : ℤ)
  set Nq : ℤ := (N (q ^ c) : ℤ)
  set Sq : ℤ := (σ 1 (q ^ c) : ℤ)
  -- h : 2 * (Nm * Nq) - Mm * Mq = Sm * Sq
  have hNq : Nq = (q : ℤ) ^ c * ((c : ℤ) + 1) := by
    simp only [Nq, hN]; push_cast; ring
  -- key integer identity
  have key : Sq * (Mm - ((q : ℤ) - 1) * Sm)
      = (q : ℤ) ^ c * (((c : ℤ) + 1) * ((q : ℤ) * Mm - 2 * ((q : ℤ) - 1) * Nm)) := by
    have h' : ((q : ℤ) - 1) * (2 * (Nm * Nq) - Mm * Mq) = ((q : ℤ) - 1) * (Sm * Sq) := by
      rw [h]
    have : ((q : ℤ) - 1) * (2 * (Nm * Nq) - Mm * Mq)
        = 2 * ((q : ℤ) - 1) * Nm * Nq - Mm * (q * Nq - Sq) := by
      rw [← hT]; ring
    rw [this, hNq] at h'
    linear_combination h'
  have hdvd : ((q : ℤ) ^ c) ∣ Sq * (Mm - ((q : ℤ) - 1) * Sm) := ⟨_, key⟩
  have hc : IsCoprime ((q : ℤ) ^ c) Sq := by
    have := Nat.isCoprime_iff_coprime.mpr (sigma_prime_pow_coprime hq c)
    simpa [Sq] using this
  exact hc.dvd_of_dvd_mul_left hdvd

end PrimeRemoval

namespace FullSupportBound

open Finset

/-- When the resonant set exhausts the tail, its largest prime must be larger
than half the prefix divisor count. All local quantities are normalized. -/
theorem fullSupportBound {s : Finset ℕ} {q : ℕ} (hq : q ∈ s)
    (d x : ℕ → ℚ) (τ ρ : ℚ) (hτ : 0 < τ) (hρ : ρ < 4)
    (hx : ∀ p ∈ s, 0 < x p) (hp : ∀ p ∈ s, 0 < p)
    (hd : ∀ p ∈ s, p * x p ≤ d p - x p)
    (eqn : ρ * (∏ p ∈ s, p * x p) =
      2 * τ * ((∏ p ∈ s, d p) - (∏ p ∈ s, (d p - x p)))) :
    τ / 2 < q := by
  let r := s.erase q
  let D := ∏ p ∈ r, d p
  let L := ∏ p ∈ r, (d p - x p)
  let P := ∏ p ∈ r, p * x p
  have sub : r ⊆ s := erase_subset q s
  have pp (p) (h : p ∈ s) : (0 : ℚ) < p := by exact_mod_cast hp p h
  have px (p) (h : p ∈ s) : 0 < (p : ℚ) * x p := mul_pos (pp p h) (hx p h)
  have hl (p) (h : p ∈ s) : 0 ≤ d p - x p := (px p h).le.trans (hd p h)
  have ppos : 0 < P := prod_pos fun p h => px p (sub h)
  have p_le : P ≤ L := prod_le_prod (fun p h => (px p (sub h)).le) (fun p h => hd p (sub h))
  have l_le : L ≤ D := prod_le_prod (fun p h => hl p (sub h))
    (fun p h => sub_le_self _ (hx p (sub h)).le)
  have splitEq : ρ * ((q * x q) * P) =
      2 * τ * (d q * D - (d q - x q) * L) := by
    dsimp only [P,D,L,r]
    rw [mul_prod_erase _ (fun p : ℕ => (p : ℚ) * x p) hq, mul_prod_erase _ d hq, mul_prod_erase _ (fun p => d p - x p) hq]
    exact eqn
  have dq : 0 ≤ d q := by linarith [hl q hq, hx q hq]
  have bound : x q * P ≤ d q * D - (d q - x q) * L := by
    nlinarith only [mul_nonneg dq (sub_nonneg.mpr l_le),
      mul_nonneg (hx q hq).le (sub_nonneg.mpr p_le)]
  have t := mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ 2 * τ)
  rw [← splitEq] at t
  have key : 2 * τ ≤ ρ * q := by
    apply le_of_mul_le_mul_right _ (mul_pos (hx q hq) ppos)
    linarith only [show (2 * τ) * (x q * P) ≤ (ρ * q) * (x q * P) by linarith only [t,show ρ * ((q * x q) * P) = (ρ * q) * (x q * P) by ring]]
  linarith [mul_lt_mul_of_pos_right hρ (pp q hq)]
end FullSupportBound

/- ## The bridge -/

namespace FullSupportBridge

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta
open PrimeRemoval (M N)

/-- A multiplicative `ℕ`-valued function is the product of its prime-power values. -/
lemma mult_prod {g : ArithmeticFunction ℕ} (hg : g.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    g n = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  rw [hg.multiplicative_factorization _ hn, Finsupp.prod, Nat.support_factorization]

lemma M_prod {n : ℕ} (hn : n ≠ 0) : M n = ∏ p ∈ n.primeFactors, M (p ^ n.factorization p) := by
  simp only [PrimeRemoval.M_eq_zeta]
  exact mult_prod (PrimeRemoval.f_mult.mul isMultiplicative_zeta) hn

lemma N_eq_f (n : ℕ) : N n = PrimeRemoval.f n := by
  simp [PrimeRemoval.N, PrimeRemoval.f, pmul_apply, sigma_zero_apply]

lemma N_prod {n : ℕ} (hn : n ≠ 0) : N n = ∏ p ∈ n.primeFactors, N (p ^ n.factorization p) := by
  simp only [N_eq_f]
  exact mult_prod PrimeRemoval.f_mult hn

lemma sigma_prod {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) :=
  mult_prod isMultiplicative_sigma hn

/-- **Multiplicative normalized product identity** over all primes of `v`.
With `d p = e+1`, `x p = σ(p^e)/p^(e+1)` for `p^e ∥ v`, `ρ = σ(u)/u`, `τ = τ(u)`:
`ρ ∏ p x(p) = 2τ (∏ d(p) - ∏ (d(p) - x(p)))`. -/
theorem product_identity {u v : ℕ} (hu : 0 < u) (hv : v ≠ 0) (hcop : u.Coprime v)
    (h : OeisA245212.a (u * v) = (σ 1 (u * v) : ℤ))
    (hres : M u * ∏ p ∈ v.primeFactors, p = 2 * (u * σ 0 u) * ∏ p ∈ v.primeFactors, (p - 1)) :
    ((σ 1 u : ℚ) / u) * ∏ p ∈ v.primeFactors,
        (p : ℚ) * ((σ 1 (p ^ v.factorization p) : ℚ) / (p : ℚ) ^ (v.factorization p + 1)) =
      2 * (σ 0 u : ℚ) * ((∏ p ∈ v.primeFactors, ((v.factorization p : ℚ) + 1)) -
        ∏ p ∈ v.primeFactors, (((v.factorization p : ℚ) + 1) -
          (σ 1 (p ^ v.factorization p) : ℚ) / (p : ℚ) ^ (v.factorization p + 1))) := by
  set s := v.primeFactors
  set e : ℕ → ℕ := fun p => v.factorization p
  set E : ℕ → ℚ := fun p => (p : ℚ) ^ e p
  set d : ℕ → ℚ := fun p => (e p : ℚ) + 1
  set x : ℕ → ℚ := fun p => (σ 1 (p ^ e p) : ℚ) / (p : ℚ) ^ (e p + 1)
  set m : ℕ → ℚ := fun p => (p : ℚ) * (d p - x p) / ((p : ℚ) - 1)
  change ((σ 1 u : ℚ) / u) * ∏ p ∈ s, (p : ℚ) * x p = 2 * (σ 0 u : ℚ) *
    ((∏ p ∈ s, d p) - ∏ p ∈ s, (d p - x p))
  -- the integer equation, split by coprimality
  rw [PrimeRemoval.a_eq, PrimeRemoval.M_mul hcop, PrimeRemoval.N_mul hcop,
    PrimeRemoval.sigma_mul hcop] at h
  have hQ : 2 * ((N u : ℚ) * (N v : ℚ)) - (M u : ℚ) * (M v : ℚ) = (σ 1 u : ℚ) * (σ 1 v : ℚ) := by
    exact_mod_cast h
  -- local facts
  have pp : ∀ p ∈ s, (1 : ℚ) < p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hEne : ∀ p ∈ s, E p ≠ 0 := fun p hp => pow_ne_zero _ (by linarith [pp p hp])
  have hN : ∀ p ∈ s, (N (p ^ e p) : ℚ) = E p * d p := fun p hp => by
    rw [PrimeRemoval.N_prime_pow (Nat.prime_of_mem_primeFactors hp)]; push_cast; rfl
  have hS : ∀ p ∈ s, (σ 1 (p ^ e p) : ℚ) = E p * ((p : ℚ) * x p) := fun p hp => by
    have h1 : (p : ℚ) ^ (e p + 1) ≠ 0 := pow_ne_zero _ (by linarith [pp p hp])
    simp only [E, x]
    field_simp
    ring
  have hM : ∀ p ∈ s, (M (p ^ e p) : ℚ) = E p * m p := fun p hp => by
    have ht := PrimeRemoval.telescope_M (Nat.prime_of_mem_primeFactors hp) (e p)
    have ht' : ((p : ℚ) - 1) * (M (p ^ e p) : ℚ) =
        p * (N (p ^ e p) : ℚ) - (σ 1 (p ^ e p) : ℚ) := by exact_mod_cast ht
    rw [hN p hp, hS p hp] at ht'
    have h1 : (p : ℚ) - 1 ≠ 0 := by linarith [pp p hp]
    simp only [m]
    field_simp
    linear_combination ht'
  -- global products
  have hNv : (N v : ℚ) = (∏ p ∈ s, E p) * ∏ p ∈ s, d p := by
    rw [N_prod hv, ← prod_mul_distrib]; push_cast
    exact prod_congr rfl hN
  have hMv : (M v : ℚ) = (∏ p ∈ s, E p) * ∏ p ∈ s, m p := by
    rw [M_prod hv, ← prod_mul_distrib]; push_cast
    exact prod_congr rfl hM
  have hSv : (σ 1 v : ℚ) = (∏ p ∈ s, E p) * ∏ p ∈ s, (p : ℚ) * x p := by
    rw [sigma_prod hv, ← prod_mul_distrib]; push_cast
    exact prod_congr rfl hS
  have hm : ∏ p ∈ s, m p = (∏ p ∈ s, (p : ℚ)) * (∏ p ∈ s, (d p - x p)) /
      ∏ p ∈ s, ((p : ℚ) - 1) := by
    simp only [m]; rw [prod_div_distrib, prod_mul_distrib]
  have hres' : (M u : ℚ) * ∏ p ∈ s, (p : ℚ) = 2 * (N u : ℚ) * ∏ p ∈ s, ((p : ℚ) - 1) := by
    have : ((M u * ∏ p ∈ s, p : ℕ) : ℚ) = ((2 * (u * σ 0 u) * ∏ p ∈ s, (p - 1) : ℕ) : ℚ) := by
      rw [hres]
    push_cast at this
    rw [prod_congr rfl fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le] at this
    push_cast at this
    rw [this, PrimeRemoval.N]; push_cast
    rw [← sigma_zero_apply]
  have hP1 : ∏ p ∈ s, ((p : ℚ) - 1) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => by linarith [pp p hp]
  have key : (M u : ℚ) * ∏ p ∈ s, m p = 2 * (N u : ℚ) * ∏ p ∈ s, (d p - x p) := by
    rw [hm, mul_div_assoc', div_eq_iff hP1, ← mul_assoc, hres']; ring
  have hNu : (N u : ℚ) = (u : ℚ) * (σ 0 u : ℚ) := by
    rw [PrimeRemoval.N, sigma_zero_apply]; push_cast; ring
  have hV : ∏ p ∈ s, E p ≠ 0 := prod_ne_zero_iff.mpr hEne
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [hNv, hMv, hSv] at hQ
  rw [div_mul_eq_mul_div, div_eq_iff hu']
  apply mul_left_cancel₀ hV
  set V := ∏ p ∈ s, E p
  set D := ∏ p ∈ s, d p
  set L := ∏ p ∈ s, (d p - x p)
  linear_combination (-1 : ℚ) * hQ - V * key + 2 * V * (D - L) * hNu

/-- Local bound `p x ≤ d - x` for an odd prime `p ≥ 3` with exponent `e ≥ 1`. -/
lemma local_le {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ e) :
    (p : ℚ) * ((σ 1 (p ^ e) : ℚ) / (p : ℚ) ^ (e + 1)) ≤
      ((e : ℚ) + 1) - (σ 1 (p ^ e) : ℚ) / (p : ℚ) ^ (e + 1) := by
  have hP3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
  have hS : (σ 1 (p ^ e) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
    rw [sigma_one_apply_prime_pow hp]; push_cast; exact geom_sum_mul _ _
  have hQ1 : (1 : ℚ) ≤ (p : ℚ) ^ (e + 1) := one_le_pow₀ (by linarith)
  have hQ0 : (0 : ℚ) < (p : ℚ) ^ (e + 1) := by linarith
  set S := (σ 1 (p ^ e) : ℚ)
  set Q := (p : ℚ) ^ (e + 1)
  have hS0 : 0 ≤ S := by positivity
  rw [← sub_nonneg]
  have : ((e : ℚ) + 1) - S / Q - p * (S / Q) = (((e : ℚ) + 1) * Q - (p + 1) * S) / Q := by
    field_simp; ring
  rw [this]
  apply div_nonneg _ hQ0.le
  -- (p+1) S (p-1) = (p+1)(Q-1) ≤ 2(p-1)(Q-1) ≤ (e+1)(p-1) Q
  have h2 : ((p : ℚ) + 1) * S * ((p : ℚ) - 1) ≤ ((e : ℚ) + 1) * Q * ((p : ℚ) - 1) := by
    rw [mul_assoc, hS]
    nlinarith [mul_le_mul_of_nonneg_right he' (mul_nonneg (by linarith) hQ0.le : (0 : ℚ) ≤ ((p : ℚ) - 1) * Q)]
  have := le_of_mul_le_mul_right h2 (by linarith : (0 : ℚ) < (p : ℚ) - 1)
  linarith

/-- `σ(u) < 4u` from the divisor-moment bound and `M(u) < 2 u τ(u)`. -/
lemma sigma_lt_four {u : ℕ} (hu : 0 < u) (hlt : M u < 2 * (u * σ 0 u)) : σ 1 u < 4 * u := by
  have hg := DivisorMomentBound.global_bound_nat hu.ne'
  have hMf : DivisorMomentBound.Mf u = M u := by rw [DivisorMomentBound.Mf_apply]; rfl
  rw [hMf, ← sigma_zero_apply] at hg
  set K := u * σ 0 u
  have hK : 0 < K := Nat.mul_pos hu (by
    rw [sigma_zero_apply]; exact card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu.ne'⟩)
  have h1 : M u * M u * u < (2 * K) * (2 * K) * u :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_self_lt_mul_self hlt) hu
  have h2 : σ 1 u * (K * K) < (4 * u) * (K * K) := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right h2

/-- Prime-power prefixes are impossible: `r ∤ M(r^k)`, so `r^k ∤ M(r^k)` for `k ≥ 1`. -/
lemma not_prime_pow_dvd {r k : ℕ} (hr : r.Prime) (hk : 1 ≤ k) : ¬ r ^ k ∣ M (r ^ k) := by
  intro h
  have h' : r ∣ M (r ^ k) := (dvd_pow_self r (by omega)).trans h
  rw [PrimeRemoval.M_prime_pow hr, sum_range_succ'] at h'
  simp only [pow_zero, zero_add, one_mul] at h'
  have : r ∣ ∑ j ∈ range k, r ^ (j + 1) * (j + 1 + 1) :=
    dvd_sum fun j _ => (dvd_pow_self r (by omega)).mul_right _
  have := (Nat.dvd_add_right this).mp h'
  exact hr.one_lt.ne' (Nat.dvd_one.mp this)

/-- If `τ(u)` is prime then `u` is a prime power `r^k` with `k ≥ 1`. -/
lemma prime_pow_of_card_prime {u : ℕ} (hu : 1 < u) (hq : (σ 0 u).Prime) :
    ∃ r k, r.Prime ∧ 1 ≤ k ∧ u = r ^ k := by
  have hu0 : u ≠ 0 := by omega
  set r := u.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  set k := u.factorization r
  have hk : 1 ≤ k := hr.factorization_pos_of_dvd hu0 (Nat.minFac_dvd u)
  set m := u / r ^ k
  have hum : r ^ k * m = u := Nat.ordProj_mul_ordCompl_eq_self u r
  have hcop : (r ^ k).Coprime m := (Nat.coprime_ordCompl hr hu0).pow_left k
  have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hum; omega
  have hτ : σ 0 u = (k + 1) * σ 0 m := by
    rw [← hum, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_zero_apply_prime_pow hr]
  rw [hτ] at hq
  rcases Nat.prime_mul_iff.mp hq with ⟨_, h1⟩ | ⟨_, h1⟩
  · refine ⟨r, k, hr, hk, ?_⟩
    rw [sigma_zero_apply, Finset.card_eq_one] at h1
    obtain ⟨a, ha⟩ := h1
    have h1m : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm0
    have hmm : m ∈ m.divisors := Nat.mem_divisors_self m hm0
    rw [ha, mem_singleton] at h1m hmm
    rw [← hum, hmm, ← h1m, mul_one]
  · omega

/-- **End-to-end exclusion for `T = v.primeFactors`.** The ceiling hypotheses of H3 are
not needed. -/
theorem full_support_excluded {u v : ℕ} (hu : 1 < u) (hv : 1 < v) (hodd : Odd (u * v))
    (hcop : u.Coprime v) (hdiv : u ∣ M u) (hlt : M u < 2 * (u * σ 0 u))
    (non : v.primeFactors.Nonempty)
    (hres : M u * ∏ p ∈ v.primeFactors, p = 2 * (u * σ 0 u) * ∏ p ∈ v.primeFactors, (p - 1))
    (hmax : v.primeFactors.max' non ∣ σ 0 u) :
    OeisA245212.a (u * v) ≠ (σ 1 (u * v) : ℤ) := by
  intro h
  have hu0 : 0 < u := by omega
  have hv0 : v ≠ 0 := by omega
  have hvodd : Odd v := Nat.Odd.of_mul_right hodd
  set s := v.primeFactors
  set q := s.max' non
  have hqs : q ∈ s := max'_mem s non
  have hp3 : ∀ p ∈ s, 3 ≤ p := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpo : Odd p := Odd.of_dvd_nat hvodd (Nat.dvd_of_mem_primeFactors hp)
    have := hpr.two_le
    rcases hpo with ⟨k, hk⟩; omega
  have hτ0 : 0 < σ 0 u := by
    rw [sigma_zero_apply]; exact card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu0.ne'⟩
  have hbound := FullSupportBound.fullSupportBound hqs
    (fun p => ((v.factorization p : ℚ) + 1))
    (fun p => (σ 1 (p ^ v.factorization p) : ℚ) / (p : ℚ) ^ (v.factorization p + 1))
    (σ 0 u : ℚ) ((σ 1 u : ℚ) / u)
    (by exact_mod_cast hτ0)
    (by
      rw [div_lt_iff₀ (by exact_mod_cast hu0)]
      exact_mod_cast sigma_lt_four hu0 hlt)
    (fun p hp => by
      have : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have : (0 : ℕ) < σ 1 (p ^ v.factorization p) := by
        rw [sigma_one_apply]; exact sum_pos (fun i hi => Nat.pos_of_mem_divisors hi)
          ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)⟩
      positivity)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    (fun p hp => local_le (Nat.prime_of_mem_primeFactors hp) (hp3 p hp)
      ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hv0
        (Nat.dvd_of_mem_primeFactors hp)))
    (product_identity hu0 hv0 hcop h hres)
  -- τ/2 < q and q ∣ τ force τ = q
  obtain ⟨k, hk⟩ := hmax
  have hk1 : k = 1 := by
    have hq0 : 0 < q := (Nat.prime_of_mem_primeFactors hqs).pos
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; omega
      · exact h0
    have : ((q * k : ℕ) : ℚ) / 2 < q := by rw [← hk]; exact hbound
    push_cast at this
    have : (q : ℚ) * k < 2 * q := by linarith
    have : q * k < 2 * q := by exact_mod_cast this
    have : k < 2 := by nlinarith
    omega
  rw [hk1, mul_one] at hk
  have hqp : (σ 0 u).Prime := hk ▸ Nat.prime_of_mem_primeFactors hqs
  obtain ⟨r, j, hr, hj, rfl⟩ := prime_pow_of_card_prime hu hqp
  exact not_prime_pow_dvd hr hj hdiv

/-- The merged H3 reduces to tails with a prime outside the resonant set. -/
theorem of_proper_support (residual :
  let moment := fun h : ℕ => ∑ d ∈ h.divisors, d * d.divisors.card
  let budget := fun A : ℕ => Nat.rec (motive := fun _ => ℕ) 1
    (fun j b => max (2*b) ((2 + 2*A*2^j*b)^(j+1)))
  let ceiling := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h) (fun k next h =>
    let r := k+1
    let A := moment h
    let D := 2 * (h * σ 0 h)
    let E := budget A r * (2*A*r*2^r + 2*σ 1 h)
    let P := max (E+1) (r*D*(σ 1 h+1)/(D-A))
    ((range (P+1)).product (range (E+1))).sup (fun b => next (h*b.1^b.2)))
  ∀ u v : ℕ, 1 < u → 1 < v → Odd (u*v) → u.Coprime v →
    let B := ceiling (u*v).primeFactors.card 1
    u ≤ B → B < u*v → u ∣ moment u → moment u < 2*(u*σ 0 u) →
    ∀ T ⊆ v.primeFactors, T ≠ v.primeFactors → ∀ non : T.Nonempty,
      moment u * (∏ p ∈ T, p) = 2*(u*σ 0 u) * (∏ p ∈ T, (p-1)) →
      T.max' non ∣ σ 0 u → OeisA245212.a (u*v) ≠ (σ 1 (u*v) : ℤ)) :
    OMA.R_OeisA245212_conjecture_R1_H1_R2.H3 := by
  unfold OMA.R_OeisA245212_conjecture_R1_H1_R2.H3
  intro moment budget ceiling u v hu hv odd cop B small large dvd lt T sub ne hit divides
  by_cases h : T = v.primeFactors
  · subst T
    exact full_support_excluded hu hv odd cop dvd lt ne hit divides
  · exact residual u v hu hv odd cop small large dvd lt T sub h ne hit divides

end FullSupportBridge

namespace OddExtensionBound

open Finset ArithmeticFunction PrimeRemoval
open scoped ArithmeticFunction.sigma

private lemma odd_sigma_iff {m : ℕ} (hm : Odd m) :
    Odd (σ 1 m) ↔ Odd m.divisors.card := by
  rw [sigma_one_apply, Finset.odd_sum_iff_odd_card_odd (fun i : ℕ => i)]
  rw [Finset.filter_true_of_mem (fun d hd => hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd))]

/-- In the odd case, the integer in the one-prime removal test is nonzero. -/
theorem removal_ne_zero {m q c : ℕ} (hm : Odd m) (hq : q.Prime) (ho : Odd q)
    (hcop : m.Coprime q)
    (he : OeisA245212.a (m * q ^ c) = (σ 1 (m * q ^ c) : ℤ)) :
    (M m : ℤ) - ((q : ℤ) - 1) * (σ 1 m : ℤ) ≠ 0 := by
  intro hz
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hs := sigma_pos 1 m hm0
  have ht : 0 < m.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
  have hc := hcop.pow_right c
  rw [a_eq, M_mul hc, N_mul hc, sigma_mul hc] at he
  push_cast at he
  have htel := telescope_M hq c
  have hNpos : 0 < (N (q^c) : ℤ) := by
    rw [N_prime_pow hq]
    exact_mod_cast Nat.mul_pos (pow_pos hq.pos _) (Nat.succ_pos _)
  have hz' : (M m : ℤ) = ((q : ℤ) - 1) * (σ 1 m : ℤ) := sub_eq_zero.mp hz
  rw [hz'] at he
  have eq1 : (q : ℤ) * (σ 1 m : ℤ) = 2 * (N m : ℤ) := by
    apply mul_right_cancel₀ hNpos.ne' (b := (N (q^c) : ℤ))
    linear_combination -he - (σ 1 m : ℤ) * htel
  have eqn : q * σ 1 m = 2 * (m * m.divisors.card) := by exact_mod_cast eq1
  have hsum : M m + σ 1 m = 2 * N m := by
    exact_mod_cast (show (M m : ℤ) + σ 1 m = 2 * (N m : ℤ) by
      rw [hz', ← eq1]; ring)
  have hMlt : M m < 2 * N m := by omega
  have b := DivisorMomentBound.global_bound_nat hm0
  rw [DivisorMomentBound.Mf_apply] at b
  change σ 1 m * (N m * N m) ≤ M m * M m * m at b
  have hNs : 0 < N m := Nat.mul_pos (Nat.pos_of_ne_zero hm0) ht
  have sq := Nat.mul_self_lt_mul_self hMlt
  have hslt : σ 1 m < 4 * m := by
    by_contra! hn
    have h1 := Nat.mul_le_mul_right (N m * N m) hn
    have h2 := Nat.mul_lt_mul_of_pos_right sq (Nat.pos_of_ne_zero hm0)
    nlinarith only [b, h1, h2]
  have hq2 : q.Coprime 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact ho
  have hd : q ∣ m.divisors.card :=
    hcop.symm.dvd_of_dvd_mul_left (hq2.dvd_of_dvd_mul_left ⟨_, eqn.symm⟩)
  have htlt : m.divisors.card < q * 2 := by
    have h := Nat.mul_lt_mul_of_pos_left hslt hq.pos
    rw [eqn] at h
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * m)
    nlinarith only [h]
  obtain ⟨k, hk⟩ := hd
  have hk1 : k = 1 := by
    rw [hk] at ht htlt
    have := Nat.lt_of_mul_lt_mul_left htlt
    rcases k with _ | k
    · simp at ht
    · omega
  rw [hk1, mul_one] at hk
  have hso : Odd (σ 1 m) := (odd_sigma_iff hm).mpr (hk ▸ ho)
  have := ho.mul hso
  rw [eqn] at this
  exact (Nat.not_even_iff_odd.mpr this) (even_two.mul_right _)

/-- Every prime-power tail of an odd solution is bounded using its cofactor. -/
theorem odd_extension_bounds {m q c : ℕ} (hm : Odd m) (hq : q.Prime) (ho : Odd q)
    (hc : 0 < c) (hcop : m.Coprime q)
    (he : OeisA245212.a (m * q ^ c) = (σ 1 (m * q ^ c) : ℤ)) :
    q ∣ M m + σ 1 m ∧ q ^ c ≤ ((M m : ℤ) - ((q : ℤ) - 1) * (σ 1 m : ℤ)).natAbs := by
  have hd := prime_removal hq hcop he
  have hdq := dvd_trans (dvd_pow_self (q : ℤ) hc.ne') hd
  have hd' := dvd_add hdq (dvd_mul_right (q : ℤ) (σ 1 m : ℤ))
  have hi : (q : ℤ) ∣ (M m : ℤ) + (σ 1 m : ℤ) := by
    rw [show (M m : ℤ) + (σ 1 m : ℤ) =
      ((M m : ℤ) - ((q : ℤ) - 1) * (σ 1 m : ℤ)) + (q : ℤ) * (σ 1 m : ℤ) by ring]
    exact hd'
  refine ⟨by exact_mod_cast hi, ?_⟩
  have habs := (Int.natAbs_dvd_natAbs).mpr hd
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (removal_ne_zero hm hq ho hcop he)) habs
  simpa using hh

end OddExtensionBound

namespace ExtraPrimeBound

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

-- ### Copied from `PrimeRemoval.lean`

def M (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d * d.divisors.card

def N (n : ℕ) : ℕ := n * n.divisors.card

theorem a_eq (n : ℕ) : OeisA245212.a n = 2 * (N n : ℤ) - (M n : ℤ) := by
  unfold OeisA245212.a N M
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : ∑ d ∈ n.divisors, ((d * d.divisors.card : ℕ) : ℤ)
      = ∑ d ∈ n.properDivisors, (d : ℤ) * (d.divisors.card : ℤ)
        + (n : ℤ) * (n.divisors.card : ℤ) := by
    conv_lhs => rw [← Nat.insert_self_properDivisors hn.ne']
    rw [sum_insert Nat.self_notMem_properDivisors, add_comm]
    push_cast; rfl
  rw [Nat.cast_sum, hs]
  push_cast
  ring

def f : ArithmeticFunction ℕ := pmul ArithmeticFunction.id (σ 0)

lemma f_mult : f.IsMultiplicative :=
  isMultiplicative_id.pmul isMultiplicative_sigma

lemma M_eq_zeta (n : ℕ) : M n = (f * ζ) n := by
  have h := coe_mul_zeta_apply (f := f) (x := n)
  rw [natCoe_nat] at h
  rw [h, M]
  refine sum_congr rfl fun d _ => ?_
  simp [f, sigma_zero_apply]

lemma M_mul {m k : ℕ} (h : m.Coprime k) : M (m * k) = M m * M k := by
  simp only [M_eq_zeta]
  exact (f_mult.mul isMultiplicative_zeta).map_mul_of_coprime h

lemma N_mul {m k : ℕ} (h : m.Coprime k) : N (m * k) = N m * N k := by
  simp only [N, Nat.Coprime.card_divisors_mul h]
  ring

lemma sigma_mul {m k : ℕ} (h : m.Coprime k) : σ 1 (m * k) = σ 1 m * σ 1 k :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma M_prime_pow {q : ℕ} (hq : q.Prime) (c : ℕ) :
    M (q ^ c) = ∑ j ∈ range (c + 1), q ^ j * (j + 1) := by
  rw [M, Nat.sum_divisors_prime_pow hq]
  refine sum_congr rfl fun j _ => ?_
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hq]

lemma N_prime_pow {q : ℕ} (hq : q.Prime) (c : ℕ) : N (q ^ c) = q ^ c * (c + 1) := by
  rw [N, ← sigma_zero_apply, sigma_zero_apply_prime_pow hq]

lemma sigma_prime_pow {q : ℕ} (hq : q.Prime) (c : ℕ) :
    σ 1 (q ^ c) = ∑ j ∈ range (c + 1), q ^ j := by
  rw [sigma_one_apply_prime_pow hq]

lemma telescope (q : ℤ) (c : ℕ) :
    (q - 1) * ∑ j ∈ range (c + 1), q ^ j * ((j : ℤ) + 1)
      = q * (q ^ c * ((c : ℤ) + 1)) - ∑ j ∈ range (c + 1), q ^ j := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ, sum_range_succ (fun j => q ^ j), mul_add, ih]
    push_cast
    ring

lemma telescope_M {q : ℕ} (hq : q.Prime) (c : ℕ) :
    ((q : ℤ) - 1) * (M (q ^ c) : ℤ) = q * (N (q ^ c) : ℤ) - (σ 1 (q ^ c) : ℤ) := by
  rw [M_prime_pow hq, N_prime_pow hq, sigma_prime_pow hq]
  push_cast
  exact telescope q c

lemma sigma_prime_pow_coprime {q : ℕ} (hq : q.Prime) (c : ℕ) :
    (q ^ c).Coprime (σ 1 (q ^ c)) := by
  apply Nat.Coprime.pow_left
  rw [sigma_prime_pow hq, sum_range_succ']
  simp only [pow_zero]
  have : ∑ j ∈ range c, q ^ (j + 1) = q * ∑ j ∈ range c, q ^ j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => pow_succ' q j
  rw [this, Nat.coprime_comm, Nat.coprime_mul_left_add_left]
  exact Nat.coprime_one_left q

-- ### The `σ(p^e)`-side of the removal identity

/-- If `n = m p^e` with `p` prime, `m` coprime to `p`, and `a n = σ n`, then
`σ(p^e) ∣ (e+1) (p M(m) - 2 (p-1) N(m))` in `ℤ`. -/
theorem sigma_dvd_removal {m p e : ℕ} (hp : p.Prime) (hmp : m.Coprime p)
    (h : OeisA245212.a (m * p ^ e) = (σ 1 (m * p ^ e) : ℤ)) :
    (σ 1 (p ^ e) : ℤ) ∣
      ((e : ℤ) + 1) * ((p : ℤ) * (M m : ℤ) - 2 * ((p : ℤ) - 1) * (N m : ℤ)) := by
  have hcop : m.Coprime (p ^ e) := hmp.pow_right e
  rw [a_eq, M_mul hcop, N_mul hcop, sigma_mul hcop] at h
  push_cast at h
  have hT := telescope_M hp e
  have hN := N_prime_pow hp e
  set Mm : ℤ := (M m : ℤ)
  set Nm : ℤ := (N m : ℤ)
  set Sm : ℤ := (σ 1 m : ℤ)
  set Mq : ℤ := (M (p ^ e) : ℤ)
  set Nq : ℤ := (N (p ^ e) : ℤ)
  set Sq : ℤ := (σ 1 (p ^ e) : ℤ)
  have hNq : Nq = (p : ℤ) ^ e * ((e : ℤ) + 1) := by
    simp only [Nq, hN]; push_cast; ring
  have key : Sq * (Mm - ((p : ℤ) - 1) * Sm)
      = (p : ℤ) ^ e * (((e : ℤ) + 1) * ((p : ℤ) * Mm - 2 * ((p : ℤ) - 1) * Nm)) := by
    have h' : ((p : ℤ) - 1) * (2 * (Nm * Nq) - Mm * Mq) = ((p : ℤ) - 1) * (Sm * Sq) := by
      rw [h]
    have : ((p : ℤ) - 1) * (2 * (Nm * Nq) - Mm * Mq)
        = 2 * ((p : ℤ) - 1) * Nm * Nq - Mm * (p * Nq - Sq) := by
      rw [← hT]; ring
    rw [this, hNq] at h'
    linear_combination h'
  have hdvd : Sq ∣ (p : ℤ) ^ e * (((e : ℤ) + 1) * ((p : ℤ) * Mm - 2 * ((p : ℤ) - 1) * Nm)) :=
    ⟨_, key.symm⟩
  have hc : IsCoprime Sq ((p : ℤ) ^ e) := by
    have := Nat.isCoprime_iff_coprime.mpr (sigma_prime_pow_coprime hp e).symm
    simpa [Sq] using this
  exact hc.dvd_of_dvd_mul_left hdvd

-- ### The single extra prime

lemma M_prime {q : ℕ} (hq : q.Prime) : M q = 1 + 2 * q := by
  have := M_prime_pow hq 1
  rw [pow_one] at this
  rw [this]; simp [sum_range_succ]; ring

lemma N_prime {q : ℕ} (hq : q.Prime) : N q = 2 * q := by
  have := N_prime_pow hq 1
  rw [pow_one] at this
  rw [this]; ring

/-- **Single-extra-prime divisibility.** Let `n = u p^e q` with `p ≠ q` primes, both coprime
to `u`, resonance `p M(u) = 2 (p-1) N(u)`, and `a n = σ n`. Then
`σ(p^e) ∣ 2 (e+1) (p-1) N(u)`. -/
theorem extra_prime_dvd {u p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hres : p * M u = 2 * (p - 1) * N u)
    (h : OeisA245212.a (u * p ^ e * q) = (σ 1 (u * p ^ e * q) : ℤ)) :
    σ 1 (p ^ e) ∣ 2 * (e + 1) * (p - 1) * N u := by
  have hqp : q.Coprime p := (Nat.coprime_primes hq hp).mpr hpq.symm
  have hmp : (u * q).Coprime p := Nat.Coprime.mul_left hup hqp
  have hn : u * p ^ e * q = (u * q) * p ^ e := by ring
  rw [hn] at h
  have hd := sigma_dvd_removal hp hmp h
  rw [M_mul huq, N_mul huq, M_prime hq, N_prime hq] at hd
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hres' : (p : ℤ) * (M u : ℤ) = 2 * ((p : ℤ) - 1) * (N u : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hres
    push_cast [Nat.cast_sub hp1] at this
    exact this
  have hL : ((e : ℤ) + 1) * ((p : ℤ) * ((M u * (1 + 2 * q) : ℕ) : ℤ)
      - 2 * ((p : ℤ) - 1) * ((N u * (2 * q) : ℕ) : ℤ))
      = ((2 * (e + 1) * (p - 1) * N u : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hp1]
    linear_combination ((e : ℤ) + 1) * (1 + 2 * (q : ℤ)) * hres'
  rw [hL] at hd
  exact Int.natCast_dvd_natCast.mp hd

/-- Size form: `p^e ≤ σ(p^e) ≤ 2 (e+1) (p-1) N(u)` (needs `u ≠ 0`). -/
theorem extra_prime_pow_le {u p q e : ℕ} (hu : 0 < u) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hup : u.Coprime p) (huq : u.Coprime q)
    (hres : p * M u = 2 * (p - 1) * N u)
    (h : OeisA245212.a (u * p ^ e * q) = (σ 1 (u * p ^ e * q) : ℤ)) :
    p ^ e ≤ 2 * (e + 1) * (p - 1) * N u := by
  have hd := extra_prime_dvd hp hq hpq hup huq hres h
  have hN : 0 < N u := Nat.mul_pos hu (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu.ne'⟩)
  have hpos : 0 < 2 * (e + 1) * (p - 1) * N u :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by have := hp.two_le; omega)) hN
  have h1 : σ 1 (p ^ e) ≤ 2 * (e + 1) * (p - 1) * N u := Nat.le_of_dvd hpos hd
  have h2 : p ^ e ≤ σ 1 (p ^ e) := by
    rw [sigma_prime_pow hp, sum_range_succ]; omega
  omega

lemma sq_le_three_pow {e : ℕ} (he : 2 ≤ e) : (e + 1) ^ 2 ≤ 3 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 3]
    nlinarith

/-- **Explicit exponent bound.** For odd `p` (i.e. `p ≥ 3`), `e < 2 (p-1) N(u)`. -/
theorem extra_prime_exp_lt {u p q e : ℕ} (hu : 0 < u) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hpq : p ≠ q) (hup : u.Coprime p) (huq : u.Coprime q)
    (hres : p * M u = 2 * (p - 1) * N u)
    (h : OeisA245212.a (u * p ^ e * q) = (σ 1 (u * p ^ e * q) : ℤ)) :
    e < 2 * (p - 1) * N u := by
  have hle := extra_prime_pow_le hu hp hq hpq hup huq hres h
  set K := 2 * (p - 1) * N u with hK
  have hN : 0 < N u := Nat.mul_pos hu (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu.ne'⟩)
  have hK4 : 4 ≤ K := by
    have : 2 ≤ p - 1 := by omega
    calc 4 = 2 * 2 * 1 := by norm_num
      _ ≤ 2 * (p - 1) * N u := Nat.mul_le_mul (by omega) hN
  have hle' : p ^ e ≤ (e + 1) * K := by
    calc p ^ e ≤ 2 * (e + 1) * (p - 1) * N u := hle
      _ = (e + 1) * K := by rw [hK]; ring
  by_contra hcon
  replace hcon := Nat.le_of_not_lt hcon
  have he2 : 2 ≤ e := by omega
  have h3 : 3 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp3 e
  have hsq := sq_le_three_pow he2
  have : (e + 1) * K ≤ (e + 1) * e := Nat.mul_le_mul_left _ hcon
  nlinarith

end ExtraPrimeBound
