import Mathlib

/-!
# Hecke-type recurrence for the formal L-function of an elliptic curve over ℚ

Standalone combination of the checked scratch files `RationalEulerCoefficients.lean`,
`LocalEulerShift.lean` and `GlobalDivisorShift.lean` (inlined verbatim, in their own closed
namespaces), followed by the main results in namespace `RationalHeckeRecurrence`:

* `RationalHeckeRecurrence.LFunction_one`, `LFunction_mul_of_coprime` – multiplicativity;
* `RationalHeckeRecurrence.prime_recurrence` – for every prime `p` there is `c : ℤ` with
  `c = p ∨ c = 0` and `a (p^(k+2)) = a p * a (p^(k+1)) - c * a (p^k)` for all `k`;
* `RationalHeckeRecurrence.H1` – the quantified `WeierstrassCurve.Affine ℚ` / `[E.IsElliptic]`
  wrapper (the ellipticity instance is not used);
* `RationalHeckeRecurrence.H3` – the `ℤ`-valued global divisor shift, via
  `GlobalDivisorShift.divShift_of_local`.
-/

namespace RationalEulerCoefficients

open ArithmeticFunction NumberField IsDedekindDomain Filter
open Rat.HeightOneSpectrum

abbrev Place := HeightOneSpectrum (𝓞 ℚ)

/-- The residue field used in the Euler factor over ℚ has precisely the
cardinality of the rational prime indexing its place. -/
theorem residueCard (v : Place) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (primesEquiv v).val := by
  let p := primesEquiv v
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let e := IsLocalRing.ResidueField.mapEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  calc
    _ = Nat.card (ZMod p.val) := Nat.card_congr (e.trans PadicInt.residueField).toEquiv
    _ = _ := by simp [Nat.card_eq_fintype_card, p]

noncomputable def localSeries (E : WeierstrassCurve ℚ) (v : Place) : PowerSeries ℤ :=
  (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)

@[simp] theorem localSeries_constant (E : WeierstrassCurve ℚ) (v : Place) :
    (localSeries E v).constantCoeff = 1 := by simp [localSeries, WeierstrassCurve.localPowerSeries]

theorem LFunction_eq (E : WeierstrassCurve ℚ) :
    E.LFunction = eulerProduct (fun v : Place ↦ ofPowerSeries (primesEquiv v).val (localSeries E v)) := by
  simp only [WeierstrassCurve.LFunction, WeierstrassCurve.localEulerFactor, residueCard, localSeries]

theorem isMultiplicative (E : WeierstrassCurve ℚ) : E.LFunction.IsMultiplicative := by
  rw [LFunction_eq]
  apply isMultiplicative_eulerProduct
  intro v
  exact isMultiplicative_ofPowerSeries_of_isPrimePow _ (primesEquiv v).property.isPrimePow _ (by simp)

private theorem mul_congr_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    {f g f' g' : ArithmeticFunction R} (hf : ∀ k, f (p ^ k) = f' (p ^ k))
    (hg : ∀ k, g (p ^ k) = g' (p ^ k)) (k : ℕ) :
    (f * g) (p ^ k) = (f' * g') (p ^ k) := by
  rw [mul_apply, mul_apply]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have he := (Nat.mem_divisorsAntidiagonal.mp hab).1
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (show a ∣ p ^ k from ⟨b, he.symm⟩)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (show b ∣ p ^ k from Dvd.intro_left a he)
  simpa only [hi, hj] using congrArg₂ (· * ·) (hf i) (hg j)

private theorem prod_congr_prime_pow {R ι : Type*} [CommSemiring R] {p : ℕ}
    (hp : p.Prime) (s : Finset ι) {F G : ι → ArithmeticFunction R}
    (h : ∀ v ∈ s, ∀ j, F v (p ^ j) = G v (p ^ j)) (k : ℕ) :
    (∏ v ∈ s, F v) (p ^ k) = (∏ v ∈ s, G v) (p ^ k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    exact mul_congr_prime_pow hp (h v (by simp)) (ih fun w hw ↦ h w (by simp [hw])) k

/-- Restricting a formal Euler product to powers of one prime recovers exactly
the corresponding power series, provided distinct indices carry distinct primes. -/
theorem eulerProduct_prime_pow {R ι : Type*} [CommRing R] (P : ι → Nat.Primes)
    (hinj : Function.Injective P) (F : ι → PowerSeries R) (hF : ∀ v, (F v).constantCoeff = 1)
    (v : ι) (k : ℕ) :
    eulerProduct (fun w ↦ ofPowerSeries (P w).val (F w)) ((P v).val ^ k) = (F v).coeff k := by
  classical
  let q := fun w ↦ (P w).val
  have hq : Function.Injective q := Subtype.val_injective.comp hinj
  let _ : Northcott q := ⟨fun b ↦ (Set.finite_Iic b).preimage hq.injOn⟩
  let A := fun w ↦ ofPowerSeries (q w) (F w)
  let B := fun w ↦ if w = v then A v else 1
  have congr (w : ι) (j : ℕ) : A w (q v ^ j) = B w (q v ^ j) := by
    by_cases hw : w = v
    · simp [hw, B]
    simp only [B, if_neg hw]
    cases j with
    | zero => simp [A, hF]
    | succ j =>
      have hpow : 1 < q v ^ (j+1) := one_lt_pow' (P v).property.one_lt (by omega)
      change ofPowerSeries (q w) (F w) (q v ^ (j+1)) = _
      rw [ofPowerSeries_apply (P w).property.one_lt, Function.extend_apply', Pi.zero_apply,
        one_apply_ne hpow.ne']
      rintro ⟨i, hi⟩
      cases i with
      | zero => exact hpow.ne (by simpa using hi)
      | succ i => exact hw (hq (((P w).property.pow_inj (P v).property hi).1))
  have hstable := tendsTo_eulerProduct_ofPowerSeries q F hF (q v ^ k)
  obtain ⟨s, hs, hv⟩ := (hstable.and (eventually_ge_atTop ({v} : Finset ι))).exists
  have hv' : v ∈ s := hv (by simp)
  calc
    _ = (∏ w ∈ s, A w) (q v ^ k) := hs.symm
    _ = (∏ w ∈ s, B w) (q v ^ k) :=
      prod_congr_prime_pow (P v).property s (fun w _ ↦ congr w) k
    _ = A v (q v ^ k) := by simp [B, hv']
    _ = _ := ofPowerSeries_apply_pow (P v).property.one_lt _ k

/-- The coefficient of the global elliptic L-function at a rational prime power. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction (p.val ^ k) = (localSeries E (primesEquiv.symm p)).coeff k := by
  rw [LFunction_eq]
  simpa only [Equiv.apply_symm_apply] using
    eulerProduct_prime_pow (primesEquiv (R := 𝓞 ℚ)) primesEquiv.injective (localSeries E)
      (localSeries_constant E) (primesEquiv.symm p) k

end RationalEulerCoefficients

namespace LocalEulerShift

variable {R : Type*} [CommRing R]

/-- `A_j(t,b)`: `A 0 = 1`, `A 1 = t`, `A (j+2) = t A (j+1) - b A j`. -/
def seq (t b : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | j + 2 => t * seq t b (j + 1) - b * seq t b j

@[simp] theorem seq_zero (t b : R) : seq t b 0 = 1 := rfl
@[simp] theorem seq_one (t b : R) : seq t b 1 = t := rfl
theorem seq_add_two (t b : R) (j : ℕ) :
    seq t b (j + 2) = t * seq t b (j + 1) - b * seq t b j := rfl

/-- Addition law, shifted form: `A (e+k+2) = A (e+1) A (k+1) - b A e A k` for all `e k`. -/
theorem seq_add_shift (t b : R) (e k : ℕ) :
    seq t b (e + k + 2) = seq t b (e + 1) * seq t b (k + 1) - b * seq t b e * seq t b k := by
  -- prove the statement for `k` and `k+1` simultaneously
  let P : ℕ → Prop := fun k =>
    seq t b (e + k + 2) = seq t b (e + 1) * seq t b (k + 1) - b * seq t b e * seq t b k
  have key : ∀ k, P k ∧ P (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · show seq t b (e + 2) = _
        rw [seq_add_two]; simp; ring
      · show seq t b ((e + 1) + 2) = _
        rw [seq_add_two, seq_add_two t b e, seq_add_two t b 0]; simp; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨h0, h1⟩ := ih
      simp only [P] at h0 h1 ⊢
      rw [show e + (k + 1 + 1) + 2 = (e + k + 2) + 2 by omega, seq_add_two,
        show e + k + 2 + 1 = e + (k + 1) + 2 by omega, h1, h0,
        show k + 1 + 1 + 1 = (k + 1) + 2 by omega, seq_add_two t b (k + 1),
        show k + 1 + 1 = k + 2 by omega, seq_add_two t b k]
      ring
  exact (key k).1

/-- Addition law with positive indices and `ℕ`-subtraction. -/
theorem seq_add_pos (t b : R) {e k : ℕ} (he : 0 < e) (hk : 0 < k) :
    seq t b (e + k) = seq t b e * seq t b k - b * seq t b (e - 1) * seq t b (k - 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show 0 + e + 1 + (0 + k + 1) = e + k + 2 by omega,
    show 0 + e + 1 - 1 = e by omega, show 0 + k + 1 - 1 = k by omega,
    show 0 + e + 1 = e + 1 by omega, show 0 + k + 1 = k + 1 by omega]
  exact seq_add_shift t b e k

/-- `ℤ`-indexed extension with `A (-1) = 0` (and `0` at all negative indices). -/
def seqZ (t b : R) (j : ℤ) : R := if 0 ≤ j then seq t b j.toNat else 0

/-- The `ℤ`-extension satisfies the same recursion at `j = -1`: `A 1 = t A 0 - b A (-1)`. -/
theorem seqZ_rec_neg_one (t b : R) :
    seqZ t b 1 = t * seqZ t b 0 - b * seqZ t b (-1) := by simp [seqZ]

/-- Addition law for all `e k : ℕ`, boundary cases via `A (-1) = 0`. -/
theorem seqZ_add (t b : R) (e k : ℕ) :
    seqZ t b (e + k) = seqZ t b e * seqZ t b k - b * seqZ t b (e - 1) * seqZ t b (k - 1) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [seqZ]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [seqZ]
  have h1 : (0 : ℤ) ≤ (e : ℤ) - 1 := by omega
  have h2 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
  simp only [seqZ, if_pos h1, if_pos h2, if_pos (by omega : (0 : ℤ) ≤ (e : ℤ) + k),
    if_pos (Int.natCast_nonneg e), if_pos (Int.natCast_nonneg k), Int.toNat_natCast]
  rw [show ((e : ℤ) + k).toNat = e + k by omega, show ((e : ℤ) - 1).toNat = e - 1 by omega,
    show ((k : ℤ) - 1).toNat = k - 1 by omega]
  exact seq_add_pos t b he hk

/-! ### Power series -/

open PowerSeries

/-- `(1 - t X + b X²) * Σ A_j X^j = 1` in `R⟦X⟧`. -/
theorem localQuad_mul_mk (t b : R) :
    (1 - C t * X + C b * X ^ 2 : R⟦X⟧) * mk (seq t b) = 1 := by
  rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, pow_two, mul_assoc]
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [coeff_succ_X_mul]
  · simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_one]
    rw [seq_add_two]; simp

/-- Coefficients of `invOfUnit (1 - t X + b X²) 1` are `A_n(t,b)`. -/
theorem coeff_invOfUnit_localQuad (t b : R) (n : ℕ) :
    coeff n (invOfUnit (1 - C t * X + C b * X ^ 2 : R⟦X⟧) 1) = seq t b n := by
  set φ : R⟦X⟧ := 1 - C t * X + C b * X ^ 2
  have hc : constantCoeff φ = ((1 : Rˣ) : R) := by simp [φ]
  have h1 := localQuad_mul_mk t b
  have h2 := invOfUnit_mul φ 1 hc
  have : invOfUnit φ 1 = mk (seq t b) := by
    calc invOfUnit φ 1 = invOfUnit φ 1 * (φ * mk (seq t b)) := by rw [h1, mul_one]
      _ = (invOfUnit φ 1 * φ) * mk (seq t b) := by ring
      _ = mk (seq t b) := by rw [h2, one_mul]
  rw [this, coeff_mk]

/-! ### Mathlib's local Euler factors of a Weierstrass curve -/

section Weierstrass

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type*}
  [Field K] [Algebra O K] [IsFractionRing O K] (W : WeierstrassCurve K)

open Classical in
/-- The parameters `(t, b)` of the local polynomial `1 - t X + b X²` in each reduction type. -/
noncomputable def localParams : ℤ × ℤ :=
  letI W' := W.minimal O
  letI q : ℤ := Nat.card (IsLocalRing.ResidueField O)
  letI a : ℤ := q + 1 - (Nat.card (W'.reduction O).toAffine.Point)
  if W'.HasGoodReduction O then (a, q)
  else if W'.HasSplitMultiplicativeReduction O then (1, 0)
  else if W'.HasMultiplicativeReduction O then (-1, 0)
  else (0, 0)

theorem localPolynomial_eq :
    W.localPolynomial O = 1 - Polynomial.C (localParams O W).1 * Polynomial.X +
      Polynomial.C (localParams O W).2 * Polynomial.X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial localParams
  split_ifs <;> simp

/-- In every reduction type, the `n`-th coefficient of `localPowerSeries` is `A_n(t,b)`. -/
theorem coeff_localPowerSeries (n : ℕ) :
    coeff n (W.localPowerSeries O) = seq (localParams O W).1 (localParams O W).2 n := by
  rw [WeierstrassCurve.localPowerSeries, localPolynomial_eq]
  rw [← coeff_invOfUnit_localQuad]
  congr 2
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]

/-- Hence the shift law holds for the local power series coefficients. -/
theorem coeff_localPowerSeries_add_shift (e k : ℕ) :
    coeff (e + k + 2) (W.localPowerSeries O) =
      coeff (e + 1) (W.localPowerSeries O) * coeff (k + 1) (W.localPowerSeries O) -
        (localParams O W).2 * coeff e (W.localPowerSeries O) *
          coeff k (W.localPowerSeries O) := by
  simp only [coeff_localPowerSeries]; exact seq_add_shift _ _ e k

/-- The local Euler factor at `q ^ n` (finite residue field, `q > 1`) is `A_n(t,b)`. -/
theorem localEulerFactor_pow (hq : 1 < Nat.card (IsLocalRing.ResidueField O)) (n : ℕ) :
    W.localEulerFactor O (Nat.card (IsLocalRing.ResidueField O) ^ n) =
      seq (localParams O W).1 (localParams O W).2 n := by
  rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply_pow hq,
    coeff_localPowerSeries]

/-- Shift law for the local Euler factor at prime powers, all four reduction types at once. -/
theorem localEulerFactor_add_shift (hq : 1 < Nat.card (IsLocalRing.ResidueField O)) (e k : ℕ) :
    letI q := Nat.card (IsLocalRing.ResidueField O)
    W.localEulerFactor O (q ^ (e + k + 2)) =
      W.localEulerFactor O (q ^ (e + 1)) * W.localEulerFactor O (q ^ (k + 1)) -
        (localParams O W).2 * W.localEulerFactor O (q ^ e) * W.localEulerFactor O (q ^ k) := by
  simp only [localEulerFactor_pow O W hq]; exact seq_add_shift _ _ e k

end Weierstrass

end LocalEulerShift

section GlobalDivisorShiftSection
open ArithmeticFunction Finset

namespace GlobalDivisorShift

variable {R : Type*} [CommRing R]

/-! ### Local sequence addition law -/

/-- If `f 0 = 1`, `f 1 = t` and `f (j+2) = t f (j+1) - b f j`, then
`f (e+k+2) = f (e+1) f (k+1) - b f e f k`. -/
theorem seq_add_shift (f : ℕ → R) (t b : R) (h0 : f 0 = 1) (h1 : f 1 = t)
    (hrec : ∀ j, f (j + 2) = t * f (j + 1) - b * f j) (e k : ℕ) :
    f (e + k + 2) = f (e + 1) * f (k + 1) - b * f e * f k := by
  let P : ℕ → Prop := fun k => f (e + k + 2) = f (e + 1) * f (k + 1) - b * f e * f k
  have key : ∀ k, P k ∧ P (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · show f (e + 0 + 2) = f (e + 1) * f (0 + 1) - b * f e * f 0
        simp only [Nat.add_zero, Nat.zero_add, h0, h1, hrec]; ring
      · show f (e + (0 + 1) + 2) = f (e + 1) * f (0 + 1 + 1) - b * f e * f (0 + 1)
        rw [show e + (0 + 1) + 2 = (e + 1) + 2 by omega, hrec, hrec e,
          show 0 + 1 + 1 = 0 + 2 by omega, hrec 0]
        simp only [Nat.zero_add, h0, h1]; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨h0', h1'⟩ := ih
      simp only [P] at h0' h1' ⊢
      rw [show e + (k + 1 + 1) + 2 = (e + k + 2) + 2 by omega, hrec,
        show e + k + 2 + 1 = e + (k + 1) + 2 by omega, h1', h0',
        show k + 1 + 1 + 1 = (k + 1) + 2 by omega, hrec (k + 1),
        show k + 1 + 1 = k + 2 by omega, hrec k]
      ring
  exact (key k).1

/-! ### The divisor-shift property -/

/-- Divisor-shift property of the index `d` for the coefficient function `a`. -/
def DivShift (a : ℕ → R) (d : ℕ) : Prop :=
  ∃ B : ℕ → R, ∀ n, a (d * n) = ∑ h ∈ d.divisors, if h ∣ n then B h * a (n / h) else 0

theorem DivShift.one (a : ℕ → R) : DivShift a 1 :=
  ⟨fun h => if h = 1 then 1 else 0, fun n => by simp⟩

/-- A sum over divisors of a coprime product splits as a double sum. -/
theorem sum_divisors_mul_of_coprime {M : Type*} [AddCommMonoid M] {d₁ d₂ : ℕ}
    (hcop : d₁.Coprime d₂) (F : ℕ → M) :
    ∑ h ∈ (d₁ * d₂).divisors, F h = ∑ x ∈ d₁.divisors, ∑ y ∈ d₂.divisors, F (x * y) := by
  rw [Nat.Coprime.divisors_mul hcop, Finset.sum_map, ← Finset.sum_product']
  exact Finset.sum_attach _ (fun x : ℕ × ℕ => F (x.1 * x.2))

/-- The divisor-shift property is closed under products of coprime indices. -/
theorem DivShift.mul_of_coprime {a : ℕ → R} {d₁ d₂ : ℕ} (hcop : d₁.Coprime d₂)
    (h₁ : DivShift a d₁) (h₂ : DivShift a d₂) : DivShift a (d₁ * d₂) := by
  obtain ⟨B₁, hB₁⟩ := h₁
  obtain ⟨B₂, hB₂⟩ := h₂
  refine ⟨fun h => B₁ (Nat.gcd h d₁) * B₂ (Nat.gcd h d₂), fun n => ?_⟩
  rw [sum_divisors_mul_of_coprime hcop, mul_assoc, hB₁]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 : x ∣ d₁ := Nat.dvd_of_mem_divisors hx
  have hxc : x.Coprime d₂ := Nat.Coprime.coprime_dvd_left hx1 hcop
  simp only [hxc.dvd_mul_left]
  by_cases hxn : x ∣ n
  · rw [if_pos hxn, Nat.mul_div_assoc _ hxn, hB₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy2 : y ∣ d₂ := Nat.dvd_of_mem_divisors hy
    have hyc : y.Coprime d₁ := Nat.Coprime.coprime_dvd_left hy2 hcop.symm
    have g1 : Nat.gcd (x * y) d₁ = x := by
      rw [Nat.Coprime.gcd_mul_right_cancel x hyc]; exact Nat.gcd_eq_left hx1
    have g2 : Nat.gcd (x * y) d₂ = y := by
      rw [Nat.Coprime.gcd_mul_left_cancel y hxc]; exact Nat.gcd_eq_left hy2
    rw [g1, g2]
    have hiff : x * y ∣ n ↔ y ∣ n / x := by
      exact (Nat.dvd_div_iff_mul_dvd hxn).symm
    by_cases hyn : y ∣ n / x
    · rw [if_pos hyn, if_pos (hiff.2 hyn), Nat.div_div_eq_div_mul]; ring
    · rw [if_neg hyn, if_neg (fun h => hyn (hiff.1 h)), mul_zero]
  · rw [if_neg hxn]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg (fun h => hxn (Dvd.dvd.trans (Dvd.intro y rfl) h))]

/-! ### Prime-power indices -/

/-- Local shift identity at the prime `p`: `A (e+k+2) = A (e+1) A (k+1) - b A e A k`
for `A j = a (p^j)`. -/
def LocalShift (a : ℕ → R) (p : ℕ) (b : R) : Prop :=
  ∀ e k, a (p ^ (e + k + 2)) = a (p ^ (e + 1)) * a (p ^ (k + 1)) - b * a (p ^ e) * a (p ^ k)

/-- The local shift identity follows from the quadratic local recurrence. -/
theorem localShift_of_recurrence (a : ArithmeticFunction R) (ha : a.IsMultiplicative) (p : ℕ)
    (b : R) (hrec : ∀ j, a (p ^ (j + 2)) = a p * a (p ^ (j + 1)) - b * a (p ^ j)) :
    LocalShift a p b :=
  seq_add_shift (fun j => a (p ^ j)) (a p) b (by simpa using ha.map_one) (by simp) hrec

/-- Divisor shift at a prime-power index `p^e`, `e > 0`, with correction supported on `{1, p}`:
`B 1 = a (p^e)`, `B p = -b a (p^(e-1))`. -/
theorem divShift_prime_pow (a : ArithmeticFunction R) (ha : a.IsMultiplicative) {p : ℕ}
    (hp : p.Prime) {b : R} (hloc : LocalShift a p b) {e : ℕ} (he : 0 < e) :
    DivShift a (p ^ e) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt he
  simp only [Nat.zero_add]
  refine ⟨fun h => if h = 1 then a (p ^ (e + 1)) else if h = p then -b * a (p ^ e) else 0,
    fun n => ?_⟩
  have hp1 : p ≠ 1 := hp.one_lt.ne'
  rw [Finset.sum_eq_add (1 : ℕ) p (Ne.symm hp1)]
  rotate_left
  · intro c _ hc; simp [hc.1, hc.2]
  · intro h; exact absurd (Nat.one_mem_divisors.2 (pow_ne_zero _ hp.ne_zero)) h
  · intro h
    exact absurd ((Nat.mem_divisors_prime_pow hp _).2 ⟨1, by omega, by simp⟩) h
  simp only [one_dvd, if_true, Nat.div_one, if_neg hp1]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp1
  have hcop : ∀ j, (p ^ j).Coprime m := fun j =>
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  rw [← mul_assoc, ← pow_add, ha.map_mul_of_coprime (hcop _), ha.map_mul_of_coprime (hcop _)]
  rcases k with _ | k
  · have : ¬ p ∣ p ^ 0 * m := by simpa using hpm
    rw [if_neg this]; simp [ha.map_one]
  · have hdvd : p ∣ p ^ (k + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m
    rw [if_pos hdvd]
    have : p ^ (k + 1) * m / p = p ^ k * m := by
      rw [pow_succ, mul_comm (p ^ k) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [this, ha.map_mul_of_coprime (hcop _), show e + 1 + (k + 1) = e + k + 2 by omega, hloc]
    ring

/-! ### Main theorem -/

/-- **Global divisor-shift.** A multiplicative arithmetic function whose prime-power coefficients
satisfy quadratic local Euler recurrences has the divisor-shift property at every index `d > 0`. -/
theorem divShift_of_local (a : ArithmeticFunction R) (ha : a.IsMultiplicative)
    (hloc : ∀ p, p.Prime → ∃ b : R, ∀ j, a (p ^ (j + 2)) = a p * a (p ^ (j + 1)) - b * a (p ^ j)) :
    ∀ d, 0 < d → ∃ B : ℕ → R, ∀ n,
      a (d * n) = ∑ h ∈ d.divisors, if h ∣ n then B h * a (n / h) else 0 := by
  intro d
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _
    obtain ⟨b, hb⟩ := hloc p hp
    exact divShift_prime_pow a ha hp (localShift_of_recurrence a ha p b hb) he
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; exact DivShift.one a
  | coprime d₁ d₂ h₁ h₂ hcop ih₁ ih₂ =>
    intro _
    exact DivShift.mul_of_coprime hcop (ih₁ (by omega)) (ih₂ (by omega))

/-- The statement specialised to `ℂ`-valued arithmetic functions. -/
theorem divShift_of_local_complex (a : ArithmeticFunction ℂ) (ha : a.IsMultiplicative)
    (hloc : ∀ p, p.Prime → ∃ b : ℂ, ∀ j, a (p ^ (j + 2)) = a p * a (p ^ (j + 1)) - b * a (p ^ j)) :
    ∀ d, 0 < d → ∃ B : ℕ → ℂ, ∀ n,
      a (d * n) = ∑ h ∈ d.divisors, if h ∣ n then B h * a (n / h) else 0 :=
  divShift_of_local a ha hloc

end GlobalDivisorShift
end GlobalDivisorShiftSection

namespace RationalHeckeRecurrence

open ArithmeticFunction NumberField IsDedekindDomain Rat.HeightOneSpectrum

theorem LFunction_one (E : WeierstrassCurve ℚ) : E.LFunction 1 = 1 :=
  (RationalEulerCoefficients.isMultiplicative E).map_one

theorem LFunction_mul_of_coprime (E : WeierstrassCurve ℚ) {m n : ℕ} (h : m.Coprime n) :
    E.LFunction (m * n) = E.LFunction m * E.LFunction n :=
  (RationalEulerCoefficients.isMultiplicative E).map_mul_of_coprime h

/-- Local quadratic recurrence at every rational prime, with `c = p` (good reduction) or
`c = 0` (bad reduction). -/
theorem prime_recurrence (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧ ∀ k,
      E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) -
        c * E.LFunction (p ^ k) := by
  let P : Nat.Primes := ⟨p, hp⟩
  let v : RationalEulerCoefficients.Place := primesEquiv.symm P
  let O := v.adicCompletionIntegers ℚ
  let W := E.baseChange (v.adicCompletion ℚ)
  have hcoeff : ∀ k, E.LFunction (p ^ k) =
      LocalEulerShift.seq (LocalEulerShift.localParams O W).1
        (LocalEulerShift.localParams O W).2 k := by
    intro k
    have := RationalEulerCoefficients.LFunction_prime_pow E P k
    rw [this, RationalEulerCoefficients.localSeries, LocalEulerShift.coeff_localPowerSeries]
  have hcard : (Nat.card (IsLocalRing.ResidueField O) : ℤ) = p := by
    have := RationalEulerCoefficients.residueCard v
    simp only [v, Equiv.apply_symm_apply] at this
    exact_mod_cast this
  refine ⟨(LocalEulerShift.localParams O W).2, ?_, fun k => ?_⟩
  · unfold LocalEulerShift.localParams
    split_ifs <;> simp [hcard]
  · have h1 : E.LFunction p = (LocalEulerShift.localParams O W).1 := by
      simpa using hcoeff 1
    rw [hcoeff, hcoeff, hcoeff, h1, LocalEulerShift.seq_add_two]

/-- H1 (as proposed in PR #116547), quantified over elliptic curves `E/ℚ`. -/
theorem H1 : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.LFunction 1 = 1 ∧
    (∀ m n : ℕ, m.Coprime n → E.LFunction (m * n) = E.LFunction m * E.LFunction n) ∧
    ∀ p : ℕ, p.Prime → ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧ ∀ k : ℕ,
      E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) -
        c * E.LFunction (p ^ k) :=
  fun E _ => ⟨LFunction_one E, fun _ _ h => LFunction_mul_of_coprime E h,
    prime_recurrence E⟩

/-- H3 (`ℤ`-valued global divisor shift, cf. PR #115481), via
`GlobalDivisorShift.divShift_of_local`. -/
theorem H3 : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ d : ℕ, 0 < d → ∃ B : ℕ → ℤ, ∀ n : ℕ,
      E.LFunction (d * n) = ∑ h ∈ d.divisors, if h ∣ n then B h * E.LFunction (n / h) else 0 :=
  fun E _ => GlobalDivisorShift.divShift_of_local E.LFunction
    (RationalEulerCoefficients.isMultiplicative E)
    fun p hp => (prime_recurrence E p hp).imp fun _ h => h.2

end RationalHeckeRecurrence



namespace RationalPrimeDilation

open Finset

/-- A dilation by a prime has only two divisor terms. This is the complex
coefficient identity for the ordinary elliptic L-series after casting an
integral divisor-shift formula. -/
theorem prime_dilation {a : ℕ → ℤ} {p : ℕ} (hp : p.Prime)
    (shift : ∃ B : ℕ → ℤ, ∀ n, a (p*n) =
      ∑ h ∈ p.divisors, if h ∣ n then B h * a (n/h) else 0) :
    ∃ A C : ℂ, ∀ m : ℕ, (a (p*m) : ℂ) =
      A * (a m : ℂ) - C * (if p ∣ m then (a (m/p) : ℂ) else 0) := by
  classical
  obtain ⟨B,hB⟩ := shift
  refine ⟨B 1, -(B p : ℂ), ?_⟩
  intro m
  have val := hB m
  rw [hp.divisors, Finset.sum_insert (by simpa using hp.ne_one.symm),
      Finset.sum_singleton] at val
  by_cases hd : p ∣ m
  · simp [hd] at val ⊢
    exact_mod_cast val
  · simp [hd] at val ⊢
    exact_mod_cast val

end RationalPrimeDilation

namespace RationalHeckeRecurrence

theorem complex_prime_shift (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ) (hp : p.Prime) :
    ∃ A C : ℂ, ∀ m : ℕ, (E.LFunction (p*m) : ℂ) = A * (E.LFunction m : ℂ) -
      C * (if p ∣ m then (E.LFunction (m/p) : ℂ) else 0) :=
  RationalPrimeDilation.prime_dilation hp (H3 E p hp.pos)

end RationalHeckeRecurrence
