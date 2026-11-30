import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The finite convex hull step for the sharp matching cap

This file formalizes the finite-dimensional convexity step in the prose
proof of `MatchingCapLower.lean` (paragraph "Asymptotically optimal cap").

Let `F : α → E` send each cycle profile to its vector of nonconstant
statistics, in a finite-dimensional real normed space `E`, and let `μ ∈ E`.

* `exists_finset_mem_interior_convexHull`: if every nonzero continuous
  functional `f` has some profile with `f μ < f (F a)`, then finitely many
  profiles `T` satisfy `μ ∈ interior (convexHull ℝ (F '' T))`.
  The proof covers the unit sphere of the dual by the open sets
  `{f | f μ < f (F a)}`, extracts a finite subcover, shows that the finite
  hull has full affine span, and separates `μ` from the open interior.
* `eventually_mem_convexHull`: any sequence (or filter) of moment vectors
  converging to `μ` eventually lies in that finite convex hull.
* `sign_of_hasSum`: for a full-support discrete law `p` with
  `HasSum p 1` and finite mean `HasSum (p a • F a) μ`, the sign hypothesis
  follows once every nonzero functional is nonconstant along `F`.
* `nonconstant_of_linearIndependent`: in coordinates `E = ι → ℝ`, that
  nonconstancy follows from linear independence of the coordinate
  statistics together with the constant `1`.
* `exists_finset_of_law` and `eventually_mem_convexHull_of_law` combine these.

## Hooks that remain in prose

* The factorial-moment statistics are linearly independent with `1` as
  functions of nonnegative integer profiles, and the Poisson law has full
  support with finite moments.
* The uniform-matching moment vector converges to the Poisson vector.
* Realizability of every chosen profile with cycles of red lengths `d`
  and `d + 1`, the rational choice of convex weights, and the shuffle and
  transporter argument giving exact `k`-wise uniformity.
-/

namespace MatchingMomentInterior

open Set Filter Topology

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compactness of the dual unit sphere gives a finite family with the same sign property. -/
theorem exists_finset_sign (F : α → E) (μ : E)
    (hsign : ∀ f : StrongDual ℝ E, f ≠ 0 → ∃ a, f μ < f (F a)) :
    ∃ T : Finset α, ∀ f : StrongDual ℝ E, f ≠ 0 → ∃ a ∈ T, f μ < f (F a) := by
  let U : α → Set (StrongDual ℝ E) := fun a => {f | f μ < f (F a)}
  have hU : ∀ a, IsOpen (U a) := fun a =>
    isOpen_lt (ContinuousLinearMap.apply ℝ ℝ μ).continuous
      (ContinuousLinearMap.apply ℝ ℝ (F a)).continuous
  have hcover : Metric.sphere (0 : StrongDual ℝ E) 1 ⊆ ⋃ a, U a := by
    intro f hf
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    obtain ⟨a, ha⟩ := hsign f hf0
    exact mem_iUnion.2 ⟨a, ha⟩
  obtain ⟨T, hT⟩ := (isCompact_sphere (0 : StrongDual ℝ E) 1).elim_finite_subcover U hU hcover
  refine ⟨T, fun f hf => ?_⟩
  have hn : 0 < ‖f‖ := norm_pos_iff.2 hf
  have hmem : ‖f‖⁻¹ • f ∈ Metric.sphere (0 : StrongDual ℝ E) 1 := by
    simp [norm_smul, hn.ne']
  obtain ⟨a, haT, ha⟩ := mem_iUnion₂.1 (hT hmem)
  refine ⟨a, haT, ?_⟩
  have ha' : ‖f‖⁻¹ * f μ < ‖f‖⁻¹ * f (F a) := by simpa [U] using ha
  exact lt_of_mul_lt_mul_left ha' (inv_nonneg.2 hn.le)

/-- A finite family with the sign property has full affine span. -/
theorem affineSpan_eq_top_of_sign (F : α → E) (μ : E) (T : Finset α)
    (hne : T.Nonempty)
    (hsign : ∀ f : StrongDual ℝ E, f ≠ 0 → ∃ a ∈ T, f μ < f (F a)) :
    affineSpan ℝ (F '' (T : Set α)) = ⊤ := by
  by_contra htop
  set A := affineSpan ℝ (F '' (T : Set α))
  have hAne : (A : Set E).Nonempty :=
    (hne.to_set.image F).mono (subset_affineSpan ℝ _)
  have hdir : A.direction < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => htop ?_
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty hAne).1 h
  obtain ⟨g, hg0, hgker⟩ := Submodule.exists_le_ker_of_lt_top _ hdir
  let f : StrongDual ℝ E := LinearMap.toContinuousLinearMap g
  have hf0 : f ≠ 0 := by
    intro h
    apply hg0
    ext v
    have := congrArg (fun φ : StrongDual ℝ E => φ v) h
    simpa [f] using this
  obtain ⟨a, haT, ha⟩ := hsign f hf0
  obtain ⟨b, hbT, hb⟩ := hsign (-f) (neg_ne_zero.2 hf0)
  have hmemA : ∀ c ∈ T, F c ∈ A := fun c hc =>
    subset_affineSpan ℝ _ (mem_image_of_mem F (Finset.mem_coe.2 hc))
  have hdiff : F a - F b ∈ A.direction :=
    AffineSubspace.vsub_mem_direction (hmemA a haT) (hmemA b hbT)
  have hzero : g (F a - F b) = 0 := hgker hdiff
  have heq : f (F a) = f (F b) := by
    have : g (F a) = g (F b) := by simpa [map_sub, sub_eq_zero] using hzero
    simpa [f] using this
  simp only [neg_apply, neg_lt_neg_iff] at hb
  linarith

/-- **Core convexity step.** The sign property for every nonzero functional puts `μ` in
the interior of the convex hull of finitely many statistic vectors. -/
theorem exists_finset_mem_interior_convexHull [Nonempty α] (F : α → E) (μ : E)
    (hsign : ∀ f : StrongDual ℝ E, f ≠ 0 → ∃ a, f μ < f (F a)) :
    ∃ T : Finset α, μ ∈ interior (convexHull ℝ (F '' (T : Set α))) := by
  classical
  obtain ⟨T₀, hT₀⟩ := exists_finset_sign F μ hsign
  obtain ⟨a₀⟩ := ‹Nonempty α›
  set T := insert a₀ T₀
  have hT : ∀ f : StrongDual ℝ E, f ≠ 0 → ∃ a ∈ T, f μ < f (F a) := fun f hf => by
    obtain ⟨a, ha, h⟩ := hT₀ f hf
    exact ⟨a, Finset.mem_insert_of_mem ha, h⟩
  refine ⟨T, ?_⟩
  set C := convexHull ℝ (F '' (T : Set α))
  have hint : (interior C).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.2
      (affineSpan_eq_top_of_sign F μ T (Finset.insert_nonempty _ _) hT)
  by_contra hμ
  obtain ⟨f, hf⟩ :=
    geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior isOpen_interior hμ
  have hf0 : f ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ := hint
    simpa using hf y hy
  have hclosure : ∀ y ∈ C, f y ≤ f μ := by
    intro y hy
    have hy' : y ∈ closure (interior C) := by
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure hy
    have hsub : closure (interior C) ⊆ {z | f z ≤ f μ} :=
      closure_minimal (fun z hz => (hf z hz).le)
        (isClosed_le f.continuous continuous_const)
    exact hsub hy'
  obtain ⟨a, haT, ha⟩ := hT f hf0
  have := hclosure (F a)
    (subset_convexHull ℝ _ (mem_image_of_mem F (Finset.mem_coe.2 haT)))
  linarith

/-- Anything converging to an interior point of a finite convex hull eventually lies in it. -/
theorem eventually_mem_convexHull {β : Type*} {l : Filter β} [Nonempty α]
    (F : α → E) (μ : E)
    (hsign : ∀ f : StrongDual ℝ E, f ≠ 0 → ∃ a, f μ < f (F a))
    (x : β → E) (hx : Tendsto x l (𝓝 μ)) :
    ∃ T : Finset α, μ ∈ interior (convexHull ℝ (F '' (T : Set α))) ∧
      ∀ᶠ n in l, x n ∈ convexHull ℝ (F '' (T : Set α)) := by
  obtain ⟨T, hT⟩ := exists_finset_mem_interior_convexHull F μ hsign
  exact ⟨T, hT, (hx.eventually (mem_interior_iff_mem_nhds.1 hT)).mono
    fun _ h => h⟩

omit [FiniteDimensional ℝ E] in
/-- A full-support law with finite mean gives the sign property for every functional
that is nonconstant along the statistics. -/
theorem sign_of_hasSum (F : α → E) (μ : E) (p : α → ℝ) (hp : ∀ a, 0 < p a)
    (hp1 : HasSum p 1) (hmean : HasSum (fun a => p a • F a) μ)
    (hnc : ∀ f : StrongDual ℝ E, f ≠ 0 → ∃ a, f (F a) ≠ f μ) :
    ∀ f : StrongDual ℝ E, f ≠ 0 → ∃ a, f μ < f (F a) := by
  intro f hf
  by_contra! hle
  obtain ⟨a, ha⟩ := hnc f hf
  have hlt : f (F a) < f μ := lt_of_le_of_ne (hle a) ha
  have hsum : HasSum (fun b => p b * (f (F b) - f μ)) 0 := by
    have h1 : HasSum (fun b => p b * f (F b)) (f μ) := by
      simpa [map_smul, smul_eq_mul] using hmean.mapL f
    have h2 : HasSum (fun b => p b * f μ) (1 * f μ) := hp1.mul_right (f μ)
    simpa [mul_sub] using h1.sub h2
  have hneg : HasSum (fun b => p b * (f (F b) - f μ)) 0 → False := by
    intro h
    have := hasSum_lt (f := fun b => p b * (f (F b) - f μ)) (g := fun _ => (0 : ℝ))
      (i := a) (fun b => mul_nonpos_of_nonneg_of_nonpos (hp b).le (by linarith [hle b]))
      (mul_neg_of_pos_of_neg (hp a) (by linarith)) h hasSum_zero
    exact lt_irrefl _ this
  exact hneg hsum

/-- In coordinates, linear independence of the statistics together with `1` makes every
nonzero functional nonconstant along the statistics. -/
theorem nonconstant_of_linearIndependent {ι : Type*} [Fintype ι] (F : α → ι → ℝ)
    (hli : LinearIndependent ℝ
      (fun o : Option ι => fun a => Option.elim o (1 : ℝ) (fun i => F a i)))
    (κ : ℝ) (f : StrongDual ℝ (ι → ℝ)) (hf : f ≠ 0) :
    ∃ a, f (F a) ≠ κ := by
  classical
  by_contra! hconst
  let c : Option ι → ℝ := fun o => Option.elim o (-κ) (fun i => f (Pi.single i 1))
  have hrel : ∑ o, c o • (fun a => Option.elim o (1 : ℝ) (fun i => F a i)) = 0 := by
    funext a
    have hfa : f (F a) = ∑ i, F a i * f (Pi.single i 1) := by
      conv_lhs => rw [show F a = ∑ i, F a i • (Pi.single i (1 : ℝ) : ι → ℝ) by
        funext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, smul_eq_mul]
    simp only [Fintype.sum_option, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Option.elim, c, Pi.zero_apply]
    rw [hconst a] at hfa
    rw [mul_one, hfa, Finset.sum_congr rfl fun i _ => mul_comm _ _]
    ring
  have hc := Fintype.linearIndependent_iff.1 hli c hrel
  apply hf
  ext v
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  have hzero : ∀ i, f (Pi.single i 1) = 0 := fun i => by simpa [c] using hc (some i)
  simp [map_sum, map_smul, hzero]

/-- **Law version.** A full-support law with finite mean `μ` for statistics that are linearly
independent together with `1` has `μ` in the interior of a finite convex hull. -/
theorem exists_finset_of_law {ι : Type*} [Fintype ι] [Nonempty α]
    (F : α → ι → ℝ) (μ : ι → ℝ) (p : α → ℝ) (hp : ∀ a, 0 < p a)
    (hp1 : HasSum p 1) (hmean : HasSum (fun a => p a • F a) μ)
    (hli : LinearIndependent ℝ
      (fun o : Option ι => fun a => Option.elim o (1 : ℝ) (fun i => F a i))) :
    ∃ T : Finset α, μ ∈ interior (convexHull ℝ (F '' (T : Set α))) :=
  exists_finset_mem_interior_convexHull F μ
    (sign_of_hasSum F μ p hp hp1 hmean fun f hf =>
      nonconstant_of_linearIndependent F hli (f μ) f hf)

/-- **Law version, convergent moments.** Moment vectors converging to the mean of such a law
eventually lie in one fixed finite convex hull of statistic vectors. -/
theorem eventually_mem_convexHull_of_law {ι β : Type*} [Fintype ι] [Nonempty α]
    {l : Filter β} (F : α → ι → ℝ) (μ : ι → ℝ) (p : α → ℝ) (hp : ∀ a, 0 < p a)
    (hp1 : HasSum p 1) (hmean : HasSum (fun a => p a • F a) μ)
    (hli : LinearIndependent ℝ
      (fun o : Option ι => fun a => Option.elim o (1 : ℝ) (fun i => F a i)))
    (x : β → ι → ℝ) (hx : Tendsto x l (𝓝 μ)) :
    ∃ T : Finset α, μ ∈ interior (convexHull ℝ (F '' (T : Set α))) ∧
      ∀ᶠ n in l, x n ∈ convexHull ℝ (F '' (T : Set α)) :=
  eventually_mem_convexHull F μ
    (sign_of_hasSum F μ p hp hp1 hmean fun f hf =>
      nonconstant_of_linearIndependent F hli (f μ) f hf) x hx

end MatchingMomentInterior
