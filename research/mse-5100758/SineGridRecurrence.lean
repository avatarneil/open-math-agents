import Mathlib

/-!
# Second-moment hitting theorem (measure-theoretic end)

On a probability space, let `E n` be measurable events with `t n = μ (E n)`.
Write `S M N = ∑_{M ≤ n < N} t n` and `Q M N = ∑_{M ≤ i,j < N} μ (E i ∩ E j)`
(so `Q = 𝔼[X²]` for the hit count `X = ∑_{M ≤ n < N} 1_{E n}`).

* `measure_noHit_mul_sq_le` : `μ(no hit in [M,N)) · S² ≤ Q - S²` (Chebyshev / second moment).
* `ae_frequently_of_variance` : if for every `M` the ratio `(Q - S²)/S²` can be made
  arbitrarily small by choosing `N`, then a.e. point lies in infinitely many `E n`.
* `ae_frequently_of_excess_le` : the same, assuming `∑ t n = ∞` and the full excess bound
  `Q M N - S M N ² ≤ C + K · S M N` for all `M, N`.
* `ae_frequently_of_offDiag_excess_le` : the same, assuming `∑ t n = ∞` and the
  off-diagonal pairwise excess `∑_{i ≠ j ∈ [M,N)} (μ(E i ∩ E j) - t i t j) ≤ C` uniformly.
-/

namespace SineGridRecurrence

open MeasureTheory Finset Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ℕ → Set Ω}

/-- Hit count over a finite index set. -/
noncomputable def hits (E : ℕ → Set Ω) (s : Finset ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ s, (E i).indicator (1 : Ω → ℝ) ω

lemma integrable_indicator_one (hE : ∀ n, MeasurableSet (E n)) (i : ℕ) :
    Integrable ((E i).indicator (1 : Ω → ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator (hE i)

lemma integrable_ind {A : Set Ω} (hA : MeasurableSet A) :
    Integrable (A.indicator (1 : Ω → ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hA

lemma integral_hits (hE : ∀ n, MeasurableSet (E n)) (s : Finset ℕ) :
    ∫ ω, hits E s ω ∂μ = ∑ i ∈ s, μ.real (E i) := by
  unfold hits
  rw [integral_finsetSum _ (fun i _ => integrable_indicator_one (μ := μ) hE i)]
  refine sum_congr rfl fun i _ => ?_
  exact integral_indicator_one (hE i)

omit [MeasurableSpace Ω] in
lemma hits_sq (s : Finset ℕ) (ω : Ω) :
    hits E s ω ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (E i ∩ E j).indicator (1 : Ω → ℝ) ω := by
  unfold hits
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Set.inter_indicator_one]
  rfl

lemma integral_hits_sq (hE : ∀ n, MeasurableSet (E n)) (s : Finset ℕ) :
    ∫ ω, hits E s ω ^ 2 ∂μ = ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) := by
  simp_rw [hits_sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => integrable_ind (μ := μ) ((hE i).inter (hE j))))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_ind (μ := μ) ((hE i).inter (hE j)))]
  exact sum_congr rfl fun j _ => integral_indicator_one ((hE i).inter (hE j))

lemma integrable_hits (hE : ∀ n, MeasurableSet (E n)) (s : Finset ℕ) :
    Integrable (hits E s) μ :=
  integrable_finsetSum _ (fun i _ => integrable_indicator_one (μ := μ) hE i)

lemma integrable_hits_sq (hE : ∀ n, MeasurableSet (E n)) (s : Finset ℕ) :
    Integrable (fun ω => hits E s ω ^ 2) μ := by
  simp_rw [hits_sq]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => integrable_ind (μ := μ) ((hE i).inter (hE j))))

/-- **Second-moment bound.** If `Z` avoids every `E i`, `i ∈ s`, then
`μ(Z) · S² ≤ Q - S²` where `S = ∑ μ(E i)` and `Q = ∑∑ μ(E i ∩ E j)`. -/
theorem measure_noHit_mul_sq_le (hE : ∀ n, MeasurableSet (E n)) (s : Finset ℕ)
    {Z : Set Ω} (hZ : MeasurableSet Z) (hZE : ∀ i ∈ s, ∀ ω ∈ Z, ω ∉ E i) :
    μ.real Z * (∑ i ∈ s, μ.real (E i)) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) - (∑ i ∈ s, μ.real (E i)) ^ 2 := by
  set S := ∑ i ∈ s, μ.real (E i)
  have hX := integrable_hits (μ := μ) hE s
  have hX2 := integrable_hits_sq (μ := μ) hE s
  -- `∫ (X - S)² = Q - S²`
  have hfun : (fun ω => (hits E s ω - S) ^ 2) =
      fun ω => (hits E s ω ^ 2 - (2 * S) * hits E s ω) + S ^ 2 := by
    funext ω; ring
  have hint : Integrable (fun ω => (hits E s ω - S) ^ 2) μ := by
    rw [hfun]; exact (hX2.sub (hX.const_mul _)).add (integrable_const _)
  have hexp : ∫ ω, (hits E s ω - S) ^ 2 ∂μ =
      (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) - S ^ 2 := by
    rw [hfun, integral_add (f := fun ω => hits E s ω ^ 2 - (2 * S) * hits E s ω)
        (g := fun _ => S ^ 2) (hX2.sub (hX.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω => hits E s ω ^ 2) (g := fun ω => (2 * S) * hits E s ω)
        hX2 (hX.const_mul _), integral_const_mul, integral_hits_sq hE,
      integral_hits hE, integral_const]
    simp [S]
    ring
  rw [← hexp]
  have hpt : ∀ ω, Z.indicator (fun _ => S ^ 2) ω ≤ (hits E s ω - S) ^ 2 := by
    intro ω
    by_cases hω : ω ∈ Z
    · rw [Set.indicator_of_mem hω]
      have : hits E s ω = 0 := by
        unfold hits
        exact sum_eq_zero fun i hi => Set.indicator_of_notMem (hZE i hi ω hω) _
      rw [this]; nlinarith
    · rw [Set.indicator_of_notMem hω]; positivity
  calc μ.real Z * S ^ 2 = ∫ ω, Z.indicator (fun _ => S ^ 2) ω ∂μ := by
        rw [integral_indicator_const _ hZ, smul_eq_mul]
    _ ≤ ∫ ω, (hits E s ω - S) ^ 2 ∂μ :=
        integral_mono ((integrable_const _).indicator hZ)
          hint hpt

/-- Expected hits on `[M, N)`. -/
noncomputable def S (μ : Measure Ω) (E : ℕ → Set Ω) (M N : ℕ) : ℝ :=
  ∑ i ∈ Ico M N, μ.real (E i)

/-- Second moment of the hit count on `[M, N)`. -/
noncomputable def Q (μ : Measure Ω) (E : ℕ → Set Ω) (M N : ℕ) : ℝ :=
  ∑ i ∈ Ico M N, ∑ j ∈ Ico M N, μ.real (E i ∩ E j)

/-- Points that never hit `E n` for `n ≥ M`. -/
def tailMiss (E : ℕ → Set Ω) (M : ℕ) : Set Ω := ⋂ n, ⋂ (_ : M ≤ n), (E n)ᶜ

lemma measurableSet_tailMiss (hE : ∀ n, MeasurableSet (E n)) (M : ℕ) :
    MeasurableSet (tailMiss E M) :=
  MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (hE n).compl

omit [MeasurableSpace Ω] in
lemma mem_tailMiss {M : ℕ} {ω : Ω} : ω ∈ tailMiss E M ↔ ∀ n, M ≤ n → ω ∉ E n := by
  simp [tailMiss]

/-- **Abstract a.e. hitting theorem.** If for every lower index `M` the normalized variance
`(Q M N - S M N²) / S M N²` of the hit count on `[M, N)` can be made arbitrarily small by
choosing `N`, then almost every point lies in infinitely many `E n`. -/
theorem ae_frequently_of_variance (hE : ∀ n, MeasurableSet (E n))
    (hvar : ∀ M : ℕ, ∀ ε > (0 : ℝ), ∃ N, 0 < S μ E M N ∧
      Q μ E M N - S μ E M N ^ 2 ≤ ε * S μ E M N ^ 2) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ E n := by
  have hnull : ∀ M, μ (tailMiss E M) = 0 := by
    intro M
    have hle : ∀ ε > (0 : ℝ), μ.real (tailMiss E M) ≤ ε := by
      intro ε hε
      obtain ⟨N, hSpos, hQ⟩ := hvar M ε hε
      have hcore := measure_noHit_mul_sq_le (μ := μ) hE (Ico M N)
        (measurableSet_tailMiss hE M)
        (fun i hi ω hω => mem_tailMiss.1 hω i (mem_Ico.1 hi).1)
      have h2 : μ.real (tailMiss E M) * S μ E M N ^ 2 ≤ ε * S μ E M N ^ 2 :=
        le_trans hcore hQ
      exact le_of_mul_le_mul_right h2 (by positivity)
    have h0 : μ.real (tailMiss E M) = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hle ε hε)
        measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h0
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null hnull)
  intro ω hω
  simp only [Set.mem_ofPred_eq, not_frequently, eventually_atTop] at hω
  obtain ⟨M, hM⟩ := hω
  exact Set.mem_iUnion.2 ⟨M, mem_tailMiss.2 hM⟩

omit [IsProbabilityMeasure μ] in
/-- Tail divergence: if the partial sums of `t` diverge, so do the sums over `[M, N)`. -/
lemma tendsto_S (hdiv : Tendsto (fun N => ∑ i ∈ range N, μ.real (E i)) atTop atTop) (M : ℕ) :
    Tendsto (fun N => S μ E M N) atTop atTop := by
  have : (fun N => S μ E M N) =ᶠ[atTop]
      fun N => ∑ i ∈ range N, μ.real (E i) - ∑ i ∈ range M, μ.real (E i) := by
    filter_upwards [eventually_ge_atTop M] with N hN
    unfold S
    rw [sum_Ico_eq_sub _ hN]
  exact (tendsto_atTop_add_const_right _ _ hdiv).congr' this.symm

/-- **A.e. hitting from divergence plus a linear excess bound.** Assume `∑ μ(E n) = ∞` and
`Q M N - S M N² ≤ C + K · S M N` for all `M, N`. Then a.e. point lies in infinitely many
`E n`. -/
theorem ae_frequently_of_excess_le (hE : ∀ n, MeasurableSet (E n))
    (hdiv : Tendsto (fun N => ∑ i ∈ range N, μ.real (E i)) atTop atTop) (C K : ℝ)
    (hexc : ∀ M N, Q μ E M N - S μ E M N ^ 2 ≤ C + K * S μ E M N) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ E n := by
  refine ae_frequently_of_variance hE fun M ε hε => ?_
  obtain ⟨N, hN⟩ := ((tendsto_S hdiv M).eventually_ge_atTop
    (max 1 ((|C| + |K|) / ε))).exists
  have h1 : 1 ≤ S μ E M N := le_trans (le_max_left _ _) hN
  have h2 : (|C| + |K|) / ε ≤ S μ E M N := le_trans (le_max_right _ _) hN
  have h3 : |C| + |K| ≤ ε * S μ E M N := by
    rw [div_le_iff₀ hε] at h2; linarith
  refine ⟨N, by linarith, ?_⟩
  set s := S μ E M N
  have hC : C ≤ |C| * s := by nlinarith [le_abs_self C, abs_nonneg C]
  have hK : K * s ≤ |K| * s := by nlinarith [le_abs_self K]
  calc Q μ E M N - s ^ 2 ≤ C + K * s := hexc M N
    _ ≤ (|C| + |K|) * s := by nlinarith
    _ ≤ ε * s * s := by nlinarith
    _ = ε * s ^ 2 := by ring

omit [IsProbabilityMeasure μ] in
/-- `Q - S²` as a double sum of pairwise excesses. -/
lemma Q_sub_S_sq (M N : ℕ) :
    Q μ E M N - S μ E M N ^ 2 = ∑ i ∈ Ico M N, ∑ j ∈ Ico M N,
      (μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)) := by
  unfold Q S
  rw [sq, sum_mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (sum_sub_distrib _ _).symm

/-- **A.e. hitting from divergence plus bounded off-diagonal excess.** Assume
`∑ μ(E n) = ∞` and the cumulative off-diagonal joint excess is uniformly bounded:
`∑_{i ≠ j ∈ [M, N)} (μ(E i ∩ E j) - μ(E i) μ(E j)) ≤ C` for all `M, N`. Then a.e. point lies
in infinitely many `E n`. -/
theorem ae_frequently_of_offDiag_excess_le (hE : ∀ n, MeasurableSet (E n))
    (hdiv : Tendsto (fun N => ∑ i ∈ range N, μ.real (E i)) atTop atTop) (C : ℝ)
    (hoff : ∀ M N, ∑ i ∈ Ico M N, ∑ j ∈ (Ico M N).erase i,
      (μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)) ≤ C) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ E n := by
  refine ae_frequently_of_excess_le hE hdiv C 1 fun M N => ?_
  rw [Q_sub_S_sq]
  have hsplit : ∑ i ∈ Ico M N, ∑ j ∈ Ico M N,
      (μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)) =
      ∑ i ∈ Ico M N, (μ.real (E i ∩ E i) - μ.real (E i) * μ.real (E i)) +
      ∑ i ∈ Ico M N, ∑ j ∈ (Ico M N).erase i,
        (μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => (add_sum_erase _ _ hi).symm
  have hdiag : ∑ i ∈ Ico M N, (μ.real (E i ∩ E i) - μ.real (E i) * μ.real (E i)) ≤
      S μ E M N := by
    unfold S
    refine sum_le_sum fun i _ => ?_
    rw [Set.inter_self]
    nlinarith [mul_self_nonneg (μ.real (E i))]
  rw [hsplit]
  linarith [hoff M N]

end SineGridRecurrence
