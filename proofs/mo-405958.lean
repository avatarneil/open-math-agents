import OMAStatements.S_mo_405958

/-! For an additive Hamiltonian the Gibbs mean splits into one mean per site.
At one site the expected comparison follows by averaging over which spin is
deleted: all deletions have the same law, and the finite deletion inequality
is a weighted covariance of two functions increasing in the energy. -/

namespace RandomEnergyComparison

open Finset MeasureTheory ProbabilityTheory OMA.S_mo_405958

/-- Gibbs (softmax-weighted) mean of the coordinates in `s`. -/
noncomputable def gibbsMean {ι : Type*} (β : ℝ) (s : Finset ι) (z : ι → ℝ) : ℝ :=
  (∑ j ∈ s, z j * Real.exp (β * z j)) / (∑ j ∈ s, Real.exp (β * z j))

lemma measurable_gibbsMean {ι : Type*} (β : ℝ) (s : Finset ι) :
    Measurable (gibbsMean β s) := by
  unfold gibbsMean
  fun_prop

/-- The Gibbs mean is bounded by the `ℓ¹` norm of the coordinates in `s`. -/
lemma abs_gibbsMean_le {ι : Type*} (β : ℝ) (s : Finset ι) (z : ι → ℝ) :
    |gibbsMean β s z| ≤ ∑ j ∈ s, |z j| := by
  unfold gibbsMean
  set D := ∑ j ∈ s, Real.exp (β * z j)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  rw [abs_div, abs_of_nonneg hD]
  rcases hD.eq_or_lt with h | h
  · rw [← h, div_zero]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  rw [div_le_iff₀ h]
  calc |∑ j ∈ s, z j * Real.exp (β * z j)|
      ≤ ∑ j ∈ s, |z j * Real.exp (β * z j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s, |z j| * Real.exp (β * z j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ ∑ j ∈ s, |z j| * D := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j => Real.exp (β * z j))
            (fun i _ => (Real.exp_pos _).le) hj) (abs_nonneg _)
    _ = (∑ j ∈ s, |z j|) * D := (Finset.sum_mul _ _ _).symm

/-- Relabelling coordinates commutes with the Gibbs mean. -/
lemma gibbsMean_comp_perm {ι : Type*} (β : ℝ) (s : Finset ι) (σ : Equiv.Perm ι)
    (z : ι → ℝ) : gibbsMean β (s.map σ.toEmbedding) z = gibbsMean β s (z ∘ σ) := by
  simp [gibbsMean, Finset.sum_map]

section General

variable {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsProbabilityMeasure ν]

lemma integrable_gibbsMean (hν : Integrable id ν) (β : ℝ) (s : Finset ι) :
    Integrable (gibbsMean β s) (Measure.pi fun _ : ι => ν) := by
  have hsum : Integrable (fun z : ι → ℝ => ∑ j ∈ s, |z j|) (Measure.pi fun _ : ι => ν) := by
    refine integrable_finsetSum _ fun j _ => ?_
    have := (measurePreserving_eval (fun _ : ι => ν) j).integrable_comp_of_integrable hν.abs
    simpa [Function.comp_def] using this
  refine hsum.mono' (measurable_gibbsMean β s).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by
    simpa [Real.norm_eq_abs] using abs_gibbsMean_le β s z

/-- Exchangeability: the expectation of a Gibbs mean only depends on the relabelled set. -/
lemma integral_gibbsMean_map_perm (β : ℝ) (s : Finset ι) (σ : Equiv.Perm ι) :
    ∫ z, gibbsMean β (s.map σ.toEmbedding) z ∂(Measure.pi fun _ : ι => ν) =
      ∫ z, gibbsMean β s z ∂(Measure.pi fun _ : ι => ν) := by
  have hmp : MeasurePreserving (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ))
      (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : ι => ν) :=
    measurePreserving_arrowCongr' _ _ σ.symm _ fun _ => MeasurePreserving.id ν
  have hfun : ∀ z : ι → ℝ, MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) z = z ∘ σ := by
    intro z; funext i
    simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr]
  simp_rw [gibbsMean_comp_perm]
  rw [← hmp.integral_comp' (g := gibbsMean β s)]
  simp [hfun]

variable [DecidableEq ι]

/-- Deleting any index gives the same expected Gibbs mean as deleting index `i₀`. -/
lemma integral_gibbsMean_erase (β : ℝ) (i i₀ : ι) :
    ∫ z, gibbsMean β (univ.erase i) z ∂(Measure.pi fun _ : ι => ν) =
      ∫ z, gibbsMean β (univ.erase i₀) z ∂(Measure.pi fun _ : ι => ν) := by
  have hset : (univ.erase i₀).map (Equiv.swap i₀ i).toEmbedding = univ.erase i := by
    ext x
    simp only [mem_map_equiv, mem_erase, mem_univ, and_true, Equiv.symm_swap]
    constructor
    · intro h hx; apply h; subst hx; simp
    · intro h hx; apply h
      have := congrArg (Equiv.swap i₀ i) hx
      simpa using this
  rw [← hset, integral_gibbsMean_map_perm]

/-- Exchangeability step for a general index type. -/
theorem integral_gibbsMean_erase_le (hν : Integrable id ν) (β : ℝ) (i₀ : ι)
    (hdet : ∀ z : ι → ℝ, ∑ i, gibbsMean β (univ.erase i) z ≤
      (Fintype.card ι : ℝ) * gibbsMean β univ z) :
    ∫ z, gibbsMean β (univ.erase i₀) z ∂(Measure.pi fun _ : ι => ν) ≤
      ∫ z, gibbsMean β univ z ∂(Measure.pi fun _ : ι => ν) := by
  set μ := Measure.pi fun _ : ι => ν
  have hcard : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i₀⟩
    exact_mod_cast Fintype.card_pos
  have hint : ∀ s : Finset ι, Integrable (gibbsMean β s) μ := integrable_gibbsMean ν hν β
  have hsum : ∫ z, ∑ i, gibbsMean β (univ.erase i) z ∂μ =
      (Fintype.card ι : ℝ) * ∫ z, gibbsMean β (univ.erase i₀) z ∂μ := by
    rw [integral_finsetSum _ fun i _ => hint _]
    rw [Finset.sum_congr rfl fun i _ => integral_gibbsMean_erase ν β i i₀]
    simp [μ]
  have hle := integral_mono (integrable_finsetSum _ fun i _ => hint (univ.erase i))
    ((hint univ).const_mul (Fintype.card ι : ℝ)) hdet
  rw [hsum, integral_const_mul] at hle
  exact le_of_mul_le_mul_left hle hcard

end General

section Row

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- The deleted-row expectation on `Fin (k+1)` equals the full expectation on `Fin k`. -/
theorem integral_gibbsMean_erase_last (β : ℝ) (k : ℕ) :
    ∫ z, gibbsMean β (univ.erase (Fin.last k)) z ∂(Measure.pi fun _ : Fin (k + 1) => ν) =
      ∫ y, gibbsMean β univ y ∂(Measure.pi fun _ : Fin k => ν) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) (Fin.last k))
  have hsnd : MeasurePreserving (Prod.snd ∘ MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k + 1) => ℝ) (Fin.last k))
      (Measure.pi fun _ : Fin (k + 1) => ν) (Measure.pi fun _ : Fin k => ν) := by
    have := (measurePreserving_snd (μ := ν)
      (ν := Measure.pi fun j : Fin k => (fun _ : Fin (k + 1) => ν) ((Fin.last k).succAbove j))).comp hmp
    simpa using this
  have hfun : ∀ z : Fin (k + 1) → ℝ, gibbsMean β (univ.erase (Fin.last k)) z =
      gibbsMean β univ ((Prod.snd ∘ MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (k + 1) => ℝ) (Fin.last k)) z) := by
    intro z
    have h : ∀ f : Fin (k + 1) → ℝ, ∑ j ∈ univ.erase (Fin.last k), f j =
        ∑ j : Fin k, f (Fin.castSucc j) := by
      intro f
      have := Finset.sum_erase_add univ f (mem_univ (Fin.last k))
      rw [Fin.sum_univ_castSucc] at this
      linarith
    simp only [gibbsMean, h]
    simp [MeasurableEquiv.piFinSuccAbove, Fin.init]
  simp_rw [hfun]
  rw [← hsnd.map_eq, integral_map hsnd.measurable.aemeasurable
    (measurable_gibbsMean β univ).aestronglyMeasurable]

/-- Single row, `k + 1` coordinates, last one deleted, iid integrable marginal `ν`. -/
theorem row_le (hν : Integrable id ν) (β : ℝ) (k : ℕ)
    (hdet : ∀ z : Fin (k + 1) → ℝ, ∑ i, gibbsMean β (univ.erase i) z ≤
      ((k + 1 : ℕ) : ℝ) * gibbsMean β univ z) :
    ∫ z, gibbsMean β (univ.erase (Fin.last k)) z ∂(Measure.pi fun _ : Fin (k + 1) => ν) ≤
      ∫ z, gibbsMean β univ z ∂(Measure.pi fun _ : Fin (k + 1) => ν) :=
  integral_gibbsMean_erase_le ν hν β (Fin.last k) (by simpa using hdet)

/-- Same, phrased as: the `Fin k` expectation is at most the `Fin (k+1)` expectation. -/
theorem row_le_succ (hν : Integrable id ν) (β : ℝ) (k : ℕ)
    (hdet : ∀ z : Fin (k + 1) → ℝ, ∑ i, gibbsMean β (univ.erase i) z ≤
      ((k + 1 : ℕ) : ℝ) * gibbsMean β univ z) :
    ∫ y, gibbsMean β univ y ∂(Measure.pi fun _ : Fin k => ν) ≤
      ∫ z, gibbsMean β univ z ∂(Measure.pi fun _ : Fin (k + 1) => ν) :=
  integral_gibbsMean_erase_last ν β k ▸ row_le ν hν β k hdet

end Row

theorem sum_gibbsMean_erase_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hcard : 2 ≤ Fintype.card ι) :
    ∑ i, gibbsMean β (Finset.univ.erase i) x ≤
      (Fintype.card ι : ℝ) * gibbsMean β Finset.univ x := by
  set w : ι → ℝ := fun j => Real.exp (β * x j) with hw
  have wpos : ∀ j, 0 < w j := fun j => Real.exp_pos _
  set S0 := ∑ j, w j with hS0
  set A := ∑ j, x j * w j with hA
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hS0pos : 0 < S0 := Finset.sum_pos (fun j _ => wpos j) Finset.univ_nonempty
  -- S0 - w i > 0 since there is another index
  have hgap : ∀ i, 0 < S0 - w i := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      by_contra h
      push Not at h
      have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [h a, h b])
      omega
    rw [hS0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : 0 < ∑ k ∈ Finset.univ.erase i, w k :=
      Finset.sum_pos (fun k _ => wpos k) ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
    linarith
  set c : ι → ℝ := fun i => (S0 - w i)⁻¹ with hc
  -- monotonicity: (x i - x j) (c i - c j) ≥ 0
  have hmono : ∀ i j, 0 ≤ (x i - x j) * (c i - c j) := by
    intro i j
    have key : ∀ a b, x a ≤ x b → c a ≤ c b := by
      intro a b hab
      have : w a ≤ w b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hβ)
      exact inv_anti₀ (hgap b) (by linarith)
    rcases le_total (x i) (x j) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [key i j h])
    · exact mul_nonneg (by linarith) (by linarith [key j i h])
  -- symmetrized double sum
  have hdouble : 0 ≤ ∑ i, ∑ j, w i * w j * ((x i - x j) * (c i - c j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (wpos i).le (wpos j).le) (hmono i j)
  have hexpand : ∑ i, ∑ j, w i * w j * ((x i - x j) * (c i - c j)) =
      2 * (S0 * ∑ i, w i * x i * c i - A * ∑ i, w i * c i) := by
    have e : ∀ i j, w i * w j * ((x i - x j) * (c i - c j)) =
        w j * (w i * x i * c i) + w i * (w j * x j * c j)
          - (x i * w i) * (w j * c j) - (x j * w j) * (w i * c i) := by
      intro i j; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rw [← hS0, ← hA]
    ring
  have hcov : 0 ≤ S0 * ∑ i, w i * x i * c i - A * ∑ i, w i * c i := by linarith
  -- pointwise identity for leave-one-out means
  have hM : gibbsMean β Finset.univ x = A / S0 := rfl
  have hloo : ∀ i, gibbsMean β (Finset.univ.erase i) x =
      A / S0 - w i * c i * (x i - A / S0) := by
    intro i
    have h1 : gibbsMean β (Finset.univ.erase i) x = (A - x i * w i) / (S0 - w i) := by
      unfold gibbsMean
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),
        Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    rw [h1, hc]
    have := (hgap i).ne'
    field_simp
    ring
  simp only [hloo, hM, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hsum : ∑ i, w i * c i * (x i - A / S0) =
      (S0 * ∑ i, w i * x i * c i - A * ∑ i, w i * c i) / S0 := by
    rw [eq_div_iff hS0pos.ne', Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have : 0 ≤ ∑ i, w i * c i * (x i - A / S0) := by
    rw [hsum]; exact div_nonneg hcov hS0pos.le
  linarith

/-- Sum one weighted coordinate over the entire configuration space. -/
lemma weighted_coordinate {n k : ℕ} (w : Fin n → Fin k → ℝ) (i : Fin n)
    (v : Fin k → ℝ) :
    (∑ j : Fin n → Fin k, v (j i) * ∏ r, w r (j r)) =
      (∑ a, v a * w i a) * ∏ r ∈ univ.erase i, ∑ a, w r a := by
  classical
  let f (r : Fin n) (a : Fin k) := if r = i then v a * w r a else w r a
  have he (j : Fin n → Fin k) :
      ∏ r ∈ univ.erase i, f r (j r) = ∏ r ∈ univ.erase i, w r (j r) :=
    prod_congr rfl fun r hr => if_neg (mem_erase.mp hr).1
  have hs : ∏ r ∈ univ.erase i, ∑ a, f r a = ∏ r ∈ univ.erase i, ∑ a, w r a := by
    refine prod_congr rfl fun r hr => sum_congr rfl fun a _ => ?_
    exact if_neg (mem_erase.mp hr).1
  calc
    _ = ∑ j : Fin n → Fin k, ∏ r, f r (j r) := by
      apply sum_congr rfl
      intro j _
      rw [← mul_prod_erase univ (fun r => f r (j r)) (mem_univ i), he,
          ← mul_prod_erase univ (fun r => w r (j r)) (mem_univ i)]
      simp [f, mul_assoc]
    _ = ∏ r, ∑ a, f r a := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [← mul_prod_erase univ (fun r => ∑ a, f r a) (mem_univ i), hs]
      simp [f]

/-- The full finite Gibbs mean is the sum of the one-site Gibbs means. -/
theorem gibbs_sum {n k : ℕ} (hk : 0 < k) (β : ℝ) (z : Fin n → Fin k → ℝ) :
    (∑ j : Fin n → Fin k, (∑ i, z i (j i)) * Real.exp (β * ∑ i, z i (j i))) /
      (∑ j : Fin n → Fin k, Real.exp (β * ∑ i, z i (j i))) = ∑ i, gibbsMean β univ (z i) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let w (i : Fin n) (a : Fin k) := Real.exp (β * z i a)
  have weight (j : Fin n → Fin k) : Real.exp (β * ∑ i, z i (j i)) = ∏ i, w i (j i) := by
    rw [mul_sum, Real.exp_sum]
  simp_rw [weight, sum_mul]
  rw [sum_comm, ← Fintype.prod_sum w, sum_div]
  apply sum_congr rfl
  intro i _
  rw [weighted_coordinate w i (z i), ← mul_prod_erase univ (fun r => ∑ a, w r a) (mem_univ i)]
  have hpos : 0 < ∏ r ∈ univ.erase i, ∑ a, w r a := by
    apply prod_pos
    intro r _
    exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  exact mul_div_mul_right _ _ hpos.ne'

/-- Integrating the row decomposition multiplies the one-site expectation by `n`. -/
theorem integral_sum_rows {n k : ℕ} (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (F : (Fin k → ℝ) → ℝ) (hF : Integrable F μ) :
    (∫ z : Fin n → Fin k → ℝ, ∑ i, F (z i) ∂Measure.pi (fun _ => μ)) =
      (n:ℝ) * ∫ x, F x ∂μ := by
  have h (i : Fin n) := measurePreserving_eval (fun _ : Fin n => μ) i
  rw [integral_finsetSum univ (f := fun i (z : Fin n → Fin k → ℝ) => F (z i))
    (fun i _ => (h i).integrable_comp_of_integrable hF)]
  have each (i : Fin n) :
      (∫ z : Fin n → Fin k → ℝ, F (z i) ∂Measure.pi (fun _ => μ)) = ∫ x, F x ∂μ := by
    have m := (h i).map_eq
    have hf : AEStronglyMeasurable F ((Measure.pi (fun _ : Fin n => μ)).map (Function.eval i)) :=
      m.symm ▸ hF.aestronglyMeasurable
    have e := integral_map (h i).measurable.aemeasurable hf
    rw [m] at e
    exact e.symm
  simp_rw [each]
  simp

lemma expectedEnergy_eq_one_site (n k : ℕ) (hk : 0 < k) (β : ℝ)
    (h : Integrable (gibbsMean (ι := Fin k) β univ) (Measure.pi (fun _ : Fin k => gaussianReal 0 1))) :
    expectedEnergy n k β =
      n * ∫ x, gibbsMean β univ x ∂Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by
  calc
    _ = ∫ z : Fin n → Fin k → ℝ, ∑ i, gibbsMean β univ (z i)
        ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin k => gaussianReal 0 1)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => gibbs_sum hk β z)
    _ = _ := integral_sum_rows _ _ h

end RandomEnergyComparison

open Finset MeasureTheory ProbabilityTheory RandomEnergyComparison in
theorem OMA.solution : type_of% @OMA.S_mo_405958.main := by
  intro n k _ hk β hβ
  have hν : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [expectedEnergy_eq_one_site n k (by omega) β
        (integrable_gibbsMean _ hν β univ),
      expectedEnergy_eq_one_site n (k+1) (by omega) β
        (integrable_gibbsMean _ hν β univ)]
  refine mul_le_mul_of_nonneg_left (row_le_succ _ hν β k ?_) (Nat.cast_nonneg _)
  intro z
  simpa using sum_gibbsMean_erase_le z β hβ (by simp; omega)
