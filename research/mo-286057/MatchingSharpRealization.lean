import MatchingConcreteSurgery
import MatchingProfileLaw

/-!
# Realizing short profiles with bounded alternating cycles

A coordinate `j : Fin r` prescribes the count of cycles of half-length
`j.val + 1`. The short profile has total half-length at most `r`. Put
`d = r + 1`. For `m ≥ d² − 1`, the remaining half-length is at least
`d(d−1)`, so division by `d` fills it using only `d` and `d+1`.
Realizing the resulting list gives a blue matching over canonical red.
-/

namespace MatchingSharpRealization

open scoped BigOperators
open MatchingProfileLaw (Profile size)
open MatchingConcreteSurgery (Vertices Model)
open MatchingCyclePartition (red)

/-- The actual list of prescribed short half-lengths. -/
def shortWidths {r : ℕ} (p : Profile r) : List ℕ :=
  (List.ofFn (fun i : Fin r => i)).flatMap (fun i => List.replicate (p i) (i.val + 1))

private theorem sum_flatMap_nat {ι : Type*} (l : List ι) (f : ι → List ℕ) :
    (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
  induction l <;> simp [*]

theorem shortWidths_sum {r : ℕ} (p : Profile r) : (shortWidths p).sum = size p := by
  rw [shortWidths, sum_flatMap_nat, List.map_ofFn, List.sum_ofFn, size]
  apply Finset.sum_congr rfl
  intro j _
  simp [List.sum_replicate, Nat.mul_comm]

theorem shortWidths_mem {r : ℕ} (p : Profile r) {n : ℕ} (hn : n ∈ shortWidths p) :
    0 < n ∧ n ≤ r := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hn
  have h := List.eq_of_mem_replicate hi
  have hr := i.isLt
  omega

theorem shortWidths_count {r : ℕ} (p : Profile r) (j : Fin r) :
    List.count (j.val + 1) (shortWidths p) = p j := by
  rw [shortWidths, List.count_flatMap, List.map_ofFn, List.sum_ofFn]
  change (∑ i : Fin r, List.count (j.val + 1) (List.replicate (p i) (i.val + 1))) = p j
  calc
    _ = ∑ i : Fin r, if i = j then p i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = j
      · subst i
        simp
      · have hv : i.val ≠ j.val := fun hh => h (Fin.ext hh)
        simp [List.count_replicate, h, hv]
    _ = _ := by simp

/-- A quotient-and-remainder allocation of long half-lengths. -/
def filler (d n : ℕ) : List ℕ :=
  List.replicate (n / d - n % d) d ++ List.replicate (n % d) (d + 1)

theorem filler_mem {d n t : ℕ} (ht : t ∈ filler d n) : t = d ∨ t = d + 1 := by
  rcases List.mem_append.1 ht with h | h
  · exact Or.inl (List.eq_of_mem_replicate h)
  · exact Or.inr (List.eq_of_mem_replicate h)

theorem filler_sum {d n : ℕ} (hd : 0 < d) (hn : d * (d - 1) ≤ n) :
    (filler d n).sum = n := by
  have hq : d - 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm] using hn)
  have hm := Nat.mod_lt n hd
  have hbalance : n / d - n % d + n % d = n / d :=
    Nat.sub_add_cancel (by omega)
  calc
    _ = (n / d - n % d) * d + n % d * (d + 1) := by
      simp [filler, List.sum_replicate]
    _ = (n / d - n % d + n % d) * d + n % d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.add_assoc]
    _ = n := by
      rw [hbalance]
      simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n d

/-- The concrete list realizing the profile, including its long filler. -/
def widthsFor {r : ℕ} (m : ℕ) (p : Profile r) : List ℕ :=
  shortWidths p ++ filler (r + 1) (m - size p)

theorem widthsFor_mem {m r : ℕ} (p : Profile r) {n : ℕ} (hn : n ∈ widthsFor m p) :
    (0 < n ∧ n ≤ r) ∨ n = r + 1 ∨ n = r + 2 := by
  rcases List.mem_append.1 hn with h | h
  · exact Or.inl (shortWidths_mem p h)
  · exact Or.inr (filler_mem h)

theorem widthsFor_count {m r : ℕ} (p : Profile r) (j : Fin r) :
    List.count (j.val + 1) (widthsFor m p) = p j := by
  have hd : r ≠ j.val := by have := j.isLt; omega
  have he : r + 1 ≠ j.val := by have := j.isLt; omega
  simp [widthsFor, filler, List.count_append, List.count_replicate,
    shortWidths_count, hd, he]

theorem widthsFor_sum {m r : ℕ} (p : Profile r) (hp : size p ≤ r)
    (hm : (r + 1)^2 - 1 ≤ m) : (widthsFor m p).sum = m := by
  have hsq : (r + 1)^2 - 1 = (r + 1) * r + r := by
    rw [pow_two, Nat.mul_succ]
    omega
  rw [hsq] at hm
  have hf : (r + 1) * ((r + 1) - 1) ≤ m - size p := by
    rw [Nat.add_sub_cancel]
    omega
  have hfSum := filler_sum (by omega : 0 < r + 1) hf
  rw [widthsFor, List.sum_append, shortWidths_sum, hfSum]
  omega

/-- An actual perfect matching realizing the specified short histogram. -/
structure Realization (m : ℕ) {r : ℕ} (p : Profile r) where
  blue : Vertices m → Vertices m
  model : Model blue
  short_count : ∀ j : Fin r, List.count (j.val + 1) model.widths = p j
  long_kind : ∀ n ∈ model.widths, r < n → n = r + 1 ∨ n = r + 2
  involutive : Function.Involutive blue
  fixedPointFree : ∀ x, blue x ≠ x
  lift : Equiv.Perm (Vertices m)
  lift_red : ∀ x, lift (red x) = blue (lift x)
  reachable_bound : ∀ x,
    Nat.card {y // MatchingCyclePartition.Reach red blue x y} ≤ 2 * (r + 2)

/-- Realize any profile in the cutoff of `MatchingProfileLaw`, with
no components larger than `2(d+1)` for `d = r + 1`. -/
def realize {m r : ℕ} (p : Profile r) (hp : size p ≤ r)
    (hm : (r + 1)^2 - 1 ≤ m) : Realization m p := by
  let l := widthsFor m p
  let h := widthsFor_sum p hp hm
  have hpos (i : Fin l.length) : 0 < l.get i := by
    have hmem := widthsFor_mem p (List.get_mem l i)
    rcases hmem with ht | he | he
    · exact ht.1
    · omega
    · omega
  have hbound (i : Fin l.length) : l.get i ≤ r + 2 := by
    have hmem := widthsFor_mem p (List.get_mem l i)
    rcases hmem with ht | he | he
    · omega
    · omega
    · omega
  refine
    ⟨MatchingConcreteSurgery.blueFor l h, MatchingConcreteSurgery.constructedModel l h hpos,
      widthsFor_count p, ?_, MatchingConcreteSurgery.blueFor_involutive l h,
      MatchingConcreteSurgery.blueFor_ne_self l h, MatchingConcreteSurgery.liftFor l h,
      MatchingConcreteSurgery.liftFor_red l h, ?_⟩
  · intro n hn hnr
    rcases widthsFor_mem p hn with hn' | hn' | hn'
    · exact (not_lt_of_ge hn'.2 hnr).elim
    · exact Or.inl hn'
    · exact Or.inr hn'
  · intro x
    unfold MatchingConcreteSurgery.blueFor
    rw [MatchingCyclePartition.component_size]
    exact Nat.mul_le_mul_left 2 (hbound _)

/-- The finite cutoff shape directly matches the profile weights. -/
def realize_cutoff {m r : ℕ} (p : Profile r)
    (hp : p ∈ MatchingProfileLaw.cutoff r r)
    (hm : (r + 1)^2 - 1 ≤ m) : Realization m p :=
  realize p ((MatchingProfileLaw.mem_cutoff _).1 hp) hm

/-- The modular model counts full short cycle lengths as prescribed. -/
theorem Realization.even_length_count {m r : ℕ} {p : Profile r}
    (a : Realization m p) (j : Fin r) :
    (MatchingSurgeryCounts.lengths a.model.evenLength).count (2 * (j.val + 1)) = p j := by
  rw [a.model.lengths_eq, Multiset.coe_count]
  rw [List.count_map_of_injective a.model.widths (2 * ·) (by
    intro x y h
    change 2 * x = 2 * y at h
    omega)]
  exact a.short_count j

end MatchingSharpRealization
