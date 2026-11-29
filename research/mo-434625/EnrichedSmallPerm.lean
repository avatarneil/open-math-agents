/-!
# Enriched inversion graphs of small permutations (MathOverflow 434625)

A permutation of `{0,…,n-1}` is encoded as a list `p` of length `n` with
distinct entries `< n` (`IsPerm n p`). Vertices of the enriched graph are the
positions `0,…,n-1`. For positions `i < j`, the edge `{i,j}` is

* hidden (colour `0`) if some `i < k < j` has `p k` strictly between `p i` and `p j`;
* otherwise red (colour `1`) if `p i < p j` and blue (colour `2`) if `p i > p j`.

An isomorphism `p ⟶ q` is a vertex bijection `σ` (itself encoded as a permutation
list) with `colour q (σ a) (σ b) = colour p a b` for all `a < b`.

Main results (no `sorry`, no `native_decide`, no extra axioms):

* `recovery4`, `recovery5`: if `p, q` are permutations of size `4` (resp. `5`) with
  isomorphic enriched graphs, then `q ∈ {p, p⁻¹, rc p, rc p⁻¹}`, where `rc` is
  reverse-complement.
* `symmetry_iso4`, `symmetry_iso5`: conversely each of those four is isomorphic to `p`.
* `counterexample6`: an explicit pair at `n = 6` showing the statement fails there.

All finite checks are done by kernel reduction (`decide +kernel`). For `n = 4` every
triple `(p, σ, q)` is checked directly. For `n = 5` (where that is too slow) a precomputed
canonical-form table `tbl5` is verified, and `recovery_of_table` proves in general that
such a verified table implies recovery.
-/

namespace EnrichedSmallPerm

/-- Strict betweenness of `v` relative to `x, y`. -/
def between (x y v : Nat) : Bool :=
  (decide (x < v) && decide (v < y)) || (decide (y < v) && decide (v < x))

/-- Colour of the pair of positions `i < j` in `p`: 0 hidden, 1 red, 2 blue. -/
def col (p : List Nat) (i j : Nat) : Nat :=
  let x := p.getD i 0
  let y := p.getD j 0
  if (List.range' (i+1) (j-i-1)).any (fun k => between x y (p.getD k 0)) then 0
  else if x < y then 1 else 2

/-- Symmetric colour (diagonal gets the dummy colour 3). -/
def colS (p : List Nat) (a b : Nat) : Nat :=
  if a < b then col p a b else if b < a then col p b a else 3

def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs

def isPermB (n : Nat) (p : List Nat) : Bool :=
  decide (p.length = n) && p.all (fun x => decide (x < n)) && nodupB p

/-- `p` is a permutation of `{0,…,n-1}` in one-line notation. -/
def IsPerm (n : Nat) (p : List Nat) : Prop := isPermB n p = true

/-- Inverse permutation. -/
def inv (n : Nat) (p : List Nat) : List Nat :=
  (List.range n).map (fun v => p.idxOf v)

/-- Reverse-complement. -/
def rc (n : Nat) (p : List Nat) : List Nat :=
  p.reverse.map (fun v => n - 1 - v)

/-- `σ` is an isomorphism from the enriched graph of `p` to that of `q`. -/
def IsIso (n : Nat) (p q σ : List Nat) : Prop :=
  ∀ a b, a < b → b < n → colS q (σ.getD a 0) (σ.getD b 0) = colS p a b

def isoB (n : Nat) (p q σ : List Nat) : Bool :=
  (List.range n).all fun b => (List.range b).all fun a =>
    colS q (σ.getD a 0) (σ.getD b 0) == colS p a b

def relB (n : Nat) (p q : List Nat) : Bool :=
  q == p || q == inv n p || q == rc n p || q == rc n (inv n p)

/-! ### Enumeration of permutations -/

def insertAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

def perms : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (perms n).flatMap (insertAll n)

/-! ### Soundness lemmas -/

theorem isoB_of_IsIso {n p q σ} (h : IsIso n p q σ) : isoB n p q σ = true := by
  simp only [isoB, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro b hb a ha
  exact h a b ha hb

theorem relB_sound {n p q} (h : relB n p q = true) :
    q = p ∨ q = inv n p ∨ q = rc n p ∨ q = rc n (inv n p) := by
  simpa [relB, or_assoc] using h

theorem len_of_IsPerm {n p} (h : IsPerm n p) : p.length = n := by
  simp only [IsPerm, isPermB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem mem_of_contains {p : List Nat} {L : List (List Nat)} (h : L.contains p = true) :
    p ∈ L := by simpa using h

/-- Completeness of the enumeration for `n = 4`. -/
theorem mem_perms4 {p : List Nat} (h : IsPerm 4 p) : p ∈ perms 4 := by
  have hl := len_of_IsPerm h
  match p, hl with
  | [a, b, c, d], _ =>
    have key : (List.range 4).all (fun a => (List.range 4).all fun b =>
        (List.range 4).all fun c => (List.range 4).all fun d =>
          !isPermB 4 [a, b, c, d] || (perms 4).contains [a, b, c, d]) = true := by
      decide +kernel
    have hb : isPermB 4 [a, b, c, d] = true := h
    have hall := hb
    simp only [isPermB, Bool.and_eq_true, List.all_cons, List.all_nil,
      decide_eq_true_eq, Bool.and_true] at hall
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at key
    rcases key a hall.1.2.1 b hall.1.2.2.1 c hall.1.2.2.2.1 d hall.1.2.2.2.2 with h' | h'
    · rw [hb] at h'; cases h'
    · exact mem_of_contains h'

/-- Completeness of the enumeration for `n = 5`. -/
theorem mem_perms5 {p : List Nat} (h : IsPerm 5 p) : p ∈ perms 5 := by
  have hl := len_of_IsPerm h
  match p, hl with
  | [a, b, c, d, e], _ =>
    have key : (List.range 5).all (fun a => (List.range 5).all fun b =>
        (List.range 5).all fun c => (List.range 5).all fun d => (List.range 5).all fun e =>
          !isPermB 5 [a, b, c, d, e] || (perms 5).contains [a, b, c, d, e]) = true := by
      decide +kernel
    have hb : isPermB 5 [a, b, c, d, e] = true := h
    have hall := hb
    simp only [isPermB, Bool.and_eq_true, List.all_cons, List.all_nil,
      decide_eq_true_eq, Bool.and_true] at hall
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at key
    rcases key a hall.1.2.1 b hall.1.2.2.1 c hall.1.2.2.2.1 d hall.1.2.2.2.2.1 e
      hall.1.2.2.2.2.2 with h' | h'
    · rw [hb] at h'; cases h'
    · exact mem_of_contains h'

/-! ### n = 4 -/

theorem check4 : (perms 4).all (fun p => (perms 4).all fun σ => (perms 4).all fun q =>
    !isoB 4 p q σ || relB 4 p q) = true := by decide +kernel

theorem recovery4 (p q σ : List Nat) (hp : IsPerm 4 p) (hq : IsPerm 4 q) (hσ : IsPerm 4 σ)
    (h : IsIso 4 p q σ) :
    q = p ∨ q = inv 4 p ∨ q = rc 4 p ∨ q = rc 4 (inv 4 p) := by
  have c := check4
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at c
  rcases c p (mem_perms4 hp) σ (mem_perms4 hσ) q (mem_perms4 hq) with h' | h'
  · rw [isoB_of_IsIso h] at h'; cases h'
  · exact relB_sound h'

/-! ### Canonical forms (used for `n = 5`)

For a vertex relabelling `σ`, `relab n p σ` lists `colS p (σ a) (σ b)` over all `a < b < n`.
An isomorphism `τ : p ⟶ q` satisfies `relab q (τ ∘ σ) = relab p σ`, so the lexicographic
minimum of `relab p σ` over all `σ` is an isomorphism invariant. A precomputed table
records, for each `p`, this minimum together with a witness `σ` attaining it; the kernel
checks minimality, attainment, and that equal canonical forms only occur for related pairs.
-/

def leB : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x < y) || (x == y && leB xs ys)

theorem leB_antisymm : ∀ {l m : List Nat}, leB l m = true → leB m l = true → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [leB] at h
  | _ :: _, [], h, _ => by simp [leB] at h
  | x :: xs, y :: ys, h1, h2 => by
    simp only [leB, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rcases h2 with h2 | ⟨h2, _⟩ <;> omega
    · rcases h2 with h2 | ⟨_, h2⟩
      · omega
      · rw [leB_antisymm h1 h2]

theorem flatMap_congr' {l : List Nat} {f g : Nat → List Nat} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

def relab (n : Nat) (p σ : List Nat) : List Nat :=
  (List.range n).flatMap fun b => (List.range b).map fun a =>
    colS p (σ.getD a 0) (σ.getD b 0)

theorem relab_congr {n p q σ τ : _}
    (h : ∀ a b, a < b → b < n →
      colS q (τ.getD a 0) (τ.getD b 0) = colS p (σ.getD a 0) (σ.getD b 0)) :
    relab n q τ = relab n p σ := by
  unfold relab
  apply flatMap_congr'
  intro b hb
  apply List.map_congr_left
  intro a ha
  simp only [List.mem_range] at ha hb
  exact h a b ha hb

def comp (n : Nat) (τ σ : List Nat) : List Nat :=
  (List.range n).map fun a => τ.getD (σ.getD a 0) 0

theorem comp_getD {n τ σ a} (ha : a < n) :
    (comp n τ σ).getD a 0 = τ.getD (σ.getD a 0) 0 := by
  simp [comp, List.getD_eq_getElem?_getD, ha]

theorem colS_symm (p : List Nat) (a b : Nat) : colS p a b = colS p b a := by
  unfold colS
  by_cases h1 : a < b <;> by_cases h2 : b < a <;> simp [h1, h2] <;> omega

def permOkB (n : Nat) (σ : List Nat) : Bool :=
  (List.range n).all fun a => decide (σ.getD a 0 < n) &&
    (List.range n).all fun b => a == b || σ.getD a 0 != σ.getD b 0

theorem permOk_lt {n σ} (h : permOkB n σ = true) {a} (ha : a < n) : σ.getD a 0 < n := by
  simp only [permOkB, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact (h a ha).1

theorem permOk_inj {n σ} (h : permOkB n σ = true) {a b} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : σ.getD a 0 ≠ σ.getD b 0 := by
  simp only [permOkB, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases (h a ha).2 b hb with h' | h'
  · exact absurd h' hab
  · exact h'

/-- An isomorphism respects colours of all pairs of distinct vertices. -/
theorem iso_ne {n p q τ} (h : IsIso n p q τ) {a b} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    colS q (τ.getD a 0) (τ.getD b 0) = colS p a b := by
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact h a b hlt hb
  · rw [colS_symm q, colS_symm p]; exact h b a hlt ha

theorem iso_comp {n p q τ σ} (h : IsIso n p q τ) (hσ : permOkB n σ = true) :
    relab n q (comp n τ σ) = relab n p σ := by
  apply relab_congr
  intro a b hab hb
  have ha : a < n := by omega
  rw [comp_getD ha, comp_getD hb]
  exact iso_ne h (permOk_lt hσ ha) (permOk_lt hσ hb) (permOk_inj hσ ha hb (by omega))

theorem iso_symm {n p q τ τ'} (h : IsIso n p q τ) (hτ' : permOkB n τ' = true)
    (hinv : ∀ a, a < n → τ.getD (τ'.getD a 0) 0 = a) : IsIso n q p τ' := by
  intro a b hab hb
  have ha : a < n := by omega
  have := iso_ne h (permOk_lt hτ' ha) (permOk_lt hτ' hb) (permOk_inj hτ' ha hb (by omega))
  rw [hinv a ha, hinv b hb] at this
  exact this.symm

/-- Generic soundness of a canonical-form table. -/
theorem recovery_of_table (n : Nat) (tbl : List (List Nat × List Nat × List Nat))
    (hmem : ∀ p, IsPerm n p → p ∈ perms n)
    (T1 : tbl.all (fun e => (perms n).all fun σ => leB e.2.1 (relab n e.1 σ)) = true)
    (T2 : tbl.all (fun e => isPermB n e.2.2 && relab n e.1 e.2.2 == e.2.1) = true)
    (T3 : (perms n).all (fun p => tbl.any fun e => e.1 == p) = true)
    (T4 : tbl.all (fun e => tbl.all fun e' => !(e.2.1 == e'.2.1) || relB n e.1 e'.1) = true)
    (T5 : (perms n).all (fun τ => (perms n).all fun σ => isPermB n (comp n τ σ)) = true)
    (T6 : (perms n).all (fun τ => isPermB n (inv n τ) &&
      (List.range n).all fun a => τ.getD ((inv n τ).getD a 0) 0 == a) = true)
    (T7 : (perms n).all (permOkB n) = true)
    (p q τ : List Nat) (hp : IsPerm n p) (hq : IsPerm n q) (hτ : IsPerm n τ)
    (h : IsIso n p q τ) : relB n p q = true := by
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.mem_range] at T1 T2 T3 T4 T5 T6 T7
  obtain ⟨⟨p', cp, wp⟩, hep, rfl⟩ := T3 p (hmem p hp)
  obtain ⟨⟨q', cq, wq⟩, heq, rfl⟩ := T3 q (hmem q hq)
  obtain ⟨hwp, hcp⟩ := T2 _ hep
  obtain ⟨hwq, hcq⟩ := T2 _ heq
  simp only at hwp hcp hwq hcq
  have hτm := hmem τ hτ
  have hwpm := hmem wp hwp
  have hwqm := hmem wq hwq
  obtain ⟨hτ'p, hτ'inv⟩ := T6 τ hτm
  have hτ'm := hmem _ hτ'p
  -- cq ≤ cp
  have c1 : leB cq cp = true := by
    have := T1 _ heq (comp n τ wp) (hmem _ (T5 τ hτm wp hwpm))
    simp only at this
    rwa [iso_comp h (T7 wp hwpm), hcp] at this
  -- cp ≤ cq
  have c2 : leB cp cq = true := by
    have hsym := iso_symm h (T7 _ hτ'm) hτ'inv
    have := T1 _ hep (comp n (inv n τ) wq) (hmem _ (T5 _ hτ'm wq hwqm))
    simp only at this
    rwa [iso_comp hsym (T7 wq hwqm), hcq] at this
  have := T4 _ hep _ heq
  simp only at this
  rcases this with h' | h'
  · exact absurd (leB_antisymm c2 c1) (by simpa using h')
  · exact h'

/-! ### n = 5 -/

def tbl5 : List (List Nat × List Nat × List Nat) := [
  ([0, 1, 2, 3, 4], [0, 0, 0, 0, 1, 1, 1, 0, 1, 0], [0, 4, 2, 3, 1]),
  ([0, 1, 2, 4, 3], [0, 0, 1, 0, 1, 2, 1, 1, 0, 0], [0, 2, 3, 4, 1]),
  ([0, 1, 3, 2, 4], [0, 0, 1, 0, 1, 2, 1, 0, 1, 1], [0, 4, 2, 3, 1]),
  ([0, 1, 3, 4, 2], [0, 0, 1, 0, 2, 2, 1, 0, 1, 1], [0, 3, 2, 4, 1]),
  ([0, 1, 4, 2, 3], [0, 0, 1, 0, 2, 2, 1, 0, 1, 1], [0, 4, 3, 2, 1]),
  ([0, 1, 4, 3, 2], [0, 0, 0, 0, 2, 2, 1, 1, 1, 1], [0, 2, 4, 3, 1]),
  ([0, 2, 1, 3, 4], [0, 0, 1, 0, 1, 2, 1, 0, 1, 1], [4, 0, 1, 2, 3]),
  ([0, 2, 1, 4, 3], [0, 0, 2, 1, 1, 1, 1, 1, 1, 2], [0, 3, 4, 1, 2]),
  ([0, 2, 3, 1, 4], [0, 0, 1, 1, 0, 1, 1, 1, 2, 2], [0, 4, 2, 1, 3]),
  ([0, 2, 3, 4, 1], [0, 0, 1, 1, 0, 1, 1, 2, 2, 2], [0, 3, 2, 1, 4]),
  ([0, 2, 4, 1, 3], [0, 0, 2, 1, 1, 1, 1, 1, 2, 2], [0, 4, 2, 1, 3]),
  ([0, 2, 4, 3, 1], [0, 0, 1, 1, 1, 2, 2, 0, 2, 1], [2, 0, 4, 1, 3]),
  ([0, 3, 1, 2, 4], [0, 0, 1, 1, 0, 1, 1, 1, 2, 2], [0, 4, 3, 2, 1]),
  ([0, 3, 1, 4, 2], [0, 0, 2, 1, 1, 1, 1, 1, 2, 2], [0, 3, 4, 2, 1]),
  ([0, 3, 2, 1, 4], [0, 1, 1, 1, 1, 0, 1, 1, 2, 2], [0, 4, 1, 3, 2]),
  ([0, 3, 2, 4, 1], [0, 1, 1, 1, 1, 2, 1, 2, 0, 2], [0, 3, 1, 2, 4]),
  ([0, 3, 4, 1, 2], [0, 0, 2, 1, 1, 2, 1, 2, 1, 2], [0, 2, 4, 1, 3]),
  ([0, 3, 4, 2, 1], [0, 0, 1, 1, 0, 1, 2, 2, 1, 2], [2, 4, 0, 1, 3]),
  ([0, 4, 1, 2, 3], [0, 0, 1, 1, 0, 1, 1, 2, 2, 2], [0, 4, 3, 2, 1]),
  ([0, 4, 1, 3, 2], [0, 0, 1, 1, 1, 2, 2, 0, 2, 1], [4, 0, 1, 2, 3]),
  ([0, 4, 2, 1, 3], [0, 1, 1, 1, 1, 2, 1, 2, 0, 2], [0, 4, 3, 2, 1]),
  ([0, 4, 2, 3, 1], [0, 1, 1, 1, 2, 2, 1, 2, 2, 0], [0, 3, 2, 1, 4]),
  ([0, 4, 3, 1, 2], [0, 0, 1, 1, 0, 1, 2, 2, 1, 2], [4, 1, 0, 3, 2]),
  ([0, 4, 3, 2, 1], [0, 0, 2, 1, 1, 1, 2, 0, 2, 1], [1, 4, 3, 0, 2]),
  ([1, 0, 2, 3, 4], [0, 0, 1, 0, 1, 2, 1, 1, 0, 0], [4, 2, 0, 1, 3]),
  ([1, 0, 2, 4, 3], [0, 0, 2, 1, 1, 1, 2, 0, 0, 1], [0, 3, 4, 2, 1]),
  ([1, 0, 3, 2, 4], [0, 0, 2, 1, 1, 1, 1, 1, 1, 2], [4, 0, 1, 2, 3]),
  ([1, 0, 3, 4, 2], [0, 0, 2, 1, 1, 1, 2, 1, 1, 2], [3, 0, 1, 2, 4]),
  ([1, 0, 4, 2, 3], [0, 0, 2, 1, 1, 1, 2, 1, 1, 2], [4, 0, 1, 3, 2]),
  ([1, 0, 4, 3, 2], [0, 1, 1, 1, 1, 2, 2, 2, 1, 1], [2, 4, 0, 1, 3]),
  ([1, 2, 0, 3, 4], [0, 0, 1, 0, 2, 2, 1, 0, 1, 1], [4, 0, 1, 2, 3]),
  ([1, 2, 0, 4, 3], [0, 0, 2, 1, 1, 1, 2, 1, 1, 2], [0, 3, 4, 1, 2]),
  ([1, 2, 3, 0, 4], [0, 0, 1, 1, 0, 1, 1, 2, 2, 2], [4, 0, 1, 2, 3]),
  ([1, 2, 3, 4, 0], [0, 0, 1, 1, 0, 1, 2, 2, 2, 2], [0, 3, 2, 1, 4]),
  ([1, 2, 4, 0, 3], [0, 0, 2, 1, 1, 1, 2, 1, 2, 2], [0, 4, 2, 1, 3]),
  ([1, 2, 4, 3, 0], [0, 0, 2, 1, 1, 1, 2, 0, 2, 2], [0, 2, 3, 1, 4]),
  ([1, 3, 0, 2, 4], [0, 0, 2, 1, 1, 1, 1, 1, 2, 2], [4, 0, 2, 3, 1]),
  ([1, 3, 0, 4, 2], [0, 1, 1, 1, 2, 2, 2, 1, 2, 1], [0, 3, 1, 4, 2]),
  ([1, 3, 2, 0, 4], [0, 1, 1, 1, 1, 2, 1, 2, 0, 2], [4, 0, 1, 2, 3]),
  ([1, 3, 2, 4, 0], [0, 1, 1, 1, 1, 2, 2, 2, 0, 2], [0, 3, 1, 2, 4]),
  ([1, 3, 4, 0, 2], [0, 1, 1, 1, 2, 2, 2, 2, 2, 1], [0, 2, 1, 4, 3]),
  ([1, 3, 4, 2, 0], [0, 0, 1, 2, 0, 1, 2, 2, 2, 1], [4, 2, 1, 0, 3]),
  ([1, 4, 0, 2, 3], [0, 0, 2, 1, 1, 1, 2, 1, 2, 2], [4, 0, 2, 3, 1]),
  ([1, 4, 0, 3, 2], [0, 1, 1, 1, 2, 2, 2, 2, 1, 1], [4, 1, 0, 2, 3]),
  ([1, 4, 2, 0, 3], [0, 1, 1, 1, 2, 2, 2, 1, 2, 0], [0, 4, 2, 1, 3]),
  ([1, 4, 2, 3, 0], [0, 1, 1, 1, 2, 2, 2, 2, 2, 0], [0, 3, 2, 1, 4]),
  ([1, 4, 3, 0, 2], [0, 0, 1, 1, 1, 2, 2, 2, 2, 1], [1, 4, 3, 0, 2]),
  ([1, 4, 3, 2, 0], [0, 0, 2, 1, 1, 2, 2, 2, 0, 1], [1, 3, 4, 0, 2]),
  ([2, 0, 1, 3, 4], [0, 0, 1, 0, 2, 2, 1, 0, 1, 1], [4, 1, 2, 0, 3]),
  ([2, 0, 1, 4, 3], [0, 0, 2, 1, 1, 1, 2, 1, 1, 2], [1, 3, 4, 2, 0]),
  ([2, 0, 3, 1, 4], [0, 0, 2, 1, 1, 1, 1, 1, 2, 2], [4, 1, 0, 2, 3]),
  ([2, 0, 3, 4, 1], [0, 0, 2, 1, 1, 1, 2, 1, 2, 2], [3, 1, 0, 2, 4]),
  ([2, 0, 4, 1, 3], [0, 1, 1, 1, 2, 2, 2, 1, 2, 1], [1, 4, 3, 2, 0]),
  ([2, 0, 4, 3, 1], [0, 1, 1, 1, 2, 2, 2, 2, 1, 1], [2, 4, 1, 0, 3]),
  ([2, 1, 0, 3, 4], [0, 0, 0, 0, 2, 2, 1, 1, 1, 1], [4, 0, 2, 1, 3]),
  ([2, 1, 0, 4, 3], [0, 1, 1, 1, 1, 2, 2, 2, 1, 1], [0, 2, 3, 4, 1]),
  ([2, 1, 3, 0, 4], [0, 0, 1, 1, 1, 2, 2, 0, 2, 1], [0, 4, 3, 2, 1]),
  ([2, 1, 3, 4, 0], [0, 0, 2, 1, 1, 1, 2, 0, 2, 2], [3, 0, 1, 2, 4]),
  ([2, 1, 4, 0, 3], [0, 1, 1, 1, 2, 2, 2, 2, 1, 1], [0, 3, 4, 2, 1]),
  ([2, 1, 4, 3, 0], [0, 0, 1, 2, 1, 2, 2, 2, 1, 1], [4, 0, 2, 3, 1]),
  ([2, 3, 0, 1, 4], [0, 0, 2, 1, 1, 2, 1, 2, 1, 2], [4, 0, 2, 1, 3]),
  ([2, 3, 0, 4, 1], [0, 1, 1, 1, 2, 2, 2, 2, 2, 1], [3, 0, 1, 2, 4]),
  ([2, 3, 1, 0, 4], [0, 0, 1, 1, 0, 1, 2, 2, 1, 2], [0, 3, 4, 1, 2]),
  ([2, 3, 1, 4, 0], [0, 0, 1, 2, 0, 1, 2, 2, 2, 1], [4, 0, 1, 3, 2]),
  ([2, 3, 4, 0, 1], [0, 1, 1, 2, 2, 2, 2, 2, 2, 1], [0, 2, 1, 3, 4]),
  ([2, 3, 4, 1, 0], [0, 0, 0, 0, 1, 1, 2, 2, 2, 2], [4, 0, 2, 1, 3]),
  ([2, 4, 0, 1, 3], [0, 1, 1, 1, 2, 2, 2, 2, 2, 1], [4, 2, 3, 0, 1]),
  ([2, 4, 0, 3, 1], [0, 1, 2, 2, 1, 2, 2, 2, 1, 1], [1, 4, 0, 2, 3]),
  ([2, 4, 1, 0, 3], [0, 0, 1, 1, 1, 2, 2, 2, 2, 1], [3, 0, 1, 4, 2]),
  ([2, 4, 1, 3, 0], [0, 0, 1, 2, 1, 2, 2, 2, 2, 1], [4, 0, 1, 3, 2]),
  ([2, 4, 3, 0, 1], [0, 0, 1, 1, 2, 2, 2, 2, 2, 1], [1, 3, 4, 0, 2]),
  ([2, 4, 3, 1, 0], [0, 0, 1, 0, 1, 2, 2, 2, 0, 2], [4, 0, 1, 2, 3]),
  ([3, 0, 1, 2, 4], [0, 0, 1, 1, 0, 1, 1, 2, 2, 2], [4, 1, 2, 3, 0]),
  ([3, 0, 1, 4, 2], [0, 0, 2, 1, 1, 1, 2, 1, 2, 2], [1, 3, 4, 2, 0]),
  ([3, 0, 2, 1, 4], [0, 1, 1, 1, 1, 2, 1, 2, 0, 2], [4, 1, 3, 2, 0]),
  ([3, 0, 2, 4, 1], [0, 1, 1, 1, 2, 2, 2, 1, 2, 0], [1, 3, 2, 4, 0]),
  ([3, 0, 4, 1, 2], [0, 1, 1, 1, 2, 2, 2, 2, 2, 1], [1, 4, 3, 2, 0]),
  ([3, 0, 4, 2, 1], [0, 0, 1, 1, 1, 2, 2, 2, 2, 1], [4, 2, 0, 1, 3]),
  ([3, 1, 0, 2, 4], [0, 0, 1, 1, 1, 2, 2, 0, 2, 1], [2, 4, 0, 3, 1]),
  ([3, 1, 0, 4, 2], [0, 1, 1, 1, 2, 2, 2, 2, 1, 1], [2, 0, 3, 4, 1]),
  ([3, 1, 2, 0, 4], [0, 1, 1, 1, 2, 2, 1, 2, 2, 0], [4, 1, 2, 0, 3]),
  ([3, 1, 2, 4, 0], [0, 1, 1, 1, 2, 2, 2, 2, 2, 0], [3, 1, 2, 0, 4]),
  ([3, 1, 4, 0, 2], [0, 1, 2, 2, 1, 2, 2, 2, 1, 1], [0, 3, 2, 4, 1]),
  ([3, 1, 4, 2, 0], [0, 0, 1, 2, 1, 2, 2, 2, 2, 1], [4, 2, 0, 1, 3]),
  ([3, 2, 0, 1, 4], [0, 0, 1, 1, 0, 1, 2, 2, 1, 2], [2, 0, 4, 3, 1]),
  ([3, 2, 0, 4, 1], [0, 0, 1, 1, 1, 2, 2, 2, 2, 1], [0, 2, 4, 3, 1]),
  ([3, 2, 1, 0, 4], [0, 0, 2, 1, 1, 1, 2, 0, 2, 1], [0, 3, 2, 4, 1]),
  ([3, 2, 1, 4, 0], [0, 0, 2, 1, 1, 2, 2, 2, 0, 1], [0, 2, 4, 3, 1]),
  ([3, 2, 4, 0, 1], [0, 0, 1, 1, 2, 2, 2, 2, 2, 1], [0, 3, 4, 2, 1]),
  ([3, 2, 4, 1, 0], [0, 0, 1, 0, 1, 2, 2, 2, 0, 2], [4, 2, 0, 1, 3]),
  ([3, 4, 0, 1, 2], [0, 1, 1, 2, 2, 2, 2, 2, 2, 1], [2, 4, 3, 0, 1]),
  ([3, 4, 0, 2, 1], [0, 0, 1, 1, 2, 2, 2, 2, 2, 1], [4, 0, 1, 2, 3]),
  ([3, 4, 1, 0, 2], [0, 0, 1, 1, 2, 2, 2, 2, 2, 1], [3, 0, 1, 4, 2]),
  ([3, 4, 1, 2, 0], [0, 0, 1, 2, 2, 2, 2, 2, 2, 1], [4, 0, 1, 2, 3]),
  ([3, 4, 2, 0, 1], [0, 0, 1, 1, 0, 0, 2, 2, 2, 2], [0, 3, 4, 1, 2]),
  ([3, 4, 2, 1, 0], [0, 0, 1, 0, 2, 2, 2, 0, 0, 2], [4, 0, 1, 2, 3]),
  ([4, 0, 1, 2, 3], [0, 0, 1, 1, 0, 1, 2, 2, 2, 2], [1, 4, 3, 2, 0]),
  ([4, 0, 1, 3, 2], [0, 0, 2, 1, 1, 1, 2, 0, 2, 2], [1, 4, 3, 2, 0]),
  ([4, 0, 2, 1, 3], [0, 1, 1, 1, 1, 2, 2, 2, 0, 2], [1, 4, 3, 2, 0]),
  ([4, 0, 2, 3, 1], [0, 1, 1, 1, 2, 2, 2, 2, 2, 0], [1, 3, 2, 4, 0]),
  ([4, 0, 3, 1, 2], [0, 0, 1, 2, 0, 1, 2, 2, 2, 1], [0, 4, 3, 1, 2]),
  ([4, 0, 3, 2, 1], [0, 0, 2, 1, 1, 2, 2, 2, 0, 1], [4, 2, 0, 1, 3]),
  ([4, 1, 0, 2, 3], [0, 0, 2, 1, 1, 1, 2, 0, 2, 2], [4, 2, 1, 3, 0]),
  ([4, 1, 0, 3, 2], [0, 0, 1, 2, 1, 2, 2, 2, 1, 1], [0, 2, 4, 3, 1]),
  ([4, 1, 2, 0, 3], [0, 1, 1, 1, 2, 2, 2, 2, 2, 0], [4, 1, 2, 3, 0]),
  ([4, 1, 2, 3, 0], [0, 1, 1, 2, 2, 2, 2, 2, 2, 0], [1, 3, 2, 0, 4]),
  ([4, 1, 3, 0, 2], [0, 0, 1, 2, 1, 2, 2, 2, 2, 1], [0, 4, 3, 1, 2]),
  ([4, 1, 3, 2, 0], [0, 0, 2, 2, 0, 2, 2, 2, 1, 1], [0, 4, 3, 2, 1]),
  ([4, 2, 0, 1, 3], [0, 0, 1, 2, 0, 1, 2, 2, 2, 1], [0, 2, 3, 4, 1]),
  ([4, 2, 0, 3, 1], [0, 0, 1, 2, 1, 2, 2, 2, 2, 1], [0, 2, 4, 3, 1]),
  ([4, 2, 1, 0, 3], [0, 0, 2, 1, 1, 2, 2, 2, 0, 1], [3, 1, 0, 4, 2]),
  ([4, 2, 1, 3, 0], [0, 0, 2, 2, 0, 2, 2, 2, 1, 1], [0, 4, 2, 1, 3]),
  ([4, 2, 3, 0, 1], [0, 0, 1, 2, 2, 2, 2, 2, 2, 1], [0, 3, 4, 1, 2]),
  ([4, 2, 3, 1, 0], [0, 0, 1, 0, 2, 2, 2, 2, 2, 0], [4, 1, 2, 0, 3]),
  ([4, 3, 0, 1, 2], [0, 0, 0, 0, 1, 1, 2, 2, 2, 2], [0, 2, 4, 3, 1]),
  ([4, 3, 0, 2, 1], [0, 0, 1, 0, 1, 2, 2, 2, 0, 2], [0, 2, 4, 3, 1]),
  ([4, 3, 1, 0, 2], [0, 0, 1, 0, 1, 2, 2, 2, 0, 2], [0, 4, 3, 2, 1]),
  ([4, 3, 1, 2, 0], [0, 0, 1, 0, 2, 2, 2, 2, 2, 0], [0, 2, 3, 4, 1]),
  ([4, 3, 2, 0, 1], [0, 0, 1, 0, 2, 2, 2, 0, 0, 2], [0, 3, 4, 2, 1]),
  ([4, 3, 2, 1, 0], [0, 0, 0, 0, 2, 2, 2, 0, 2, 0], [0, 4, 2, 3, 1])
]

theorem t5_1 : tbl5.all (fun e => (perms 5).all fun σ => leB e.2.1 (relab 5 e.1 σ)) = true := by
  decide +kernel
theorem t5_2 : tbl5.all (fun e => isPermB 5 e.2.2 && relab 5 e.1 e.2.2 == e.2.1) = true := by
  decide +kernel
theorem t5_3 : (perms 5).all (fun p => tbl5.any fun e => e.1 == p) = true := by
  decide +kernel
theorem t5_4 : tbl5.all (fun e => tbl5.all fun e' => !(e.2.1 == e'.2.1) || relB 5 e.1 e'.1)
    = true := by
  decide +kernel
theorem t5_5 : (perms 5).all (fun τ => (perms 5).all fun σ => isPermB 5 (comp 5 τ σ)) = true := by
  decide +kernel
theorem t5_6 : (perms 5).all (fun τ => isPermB 5 (inv 5 τ) &&
    (List.range 5).all fun a => τ.getD ((inv 5 τ).getD a 0) 0 == a) = true := by
  decide +kernel
theorem t5_7 : (perms 5).all (permOkB 5) = true := by
  decide +kernel

theorem recovery5 (p q σ : List Nat) (hp : IsPerm 5 p) (hq : IsPerm 5 q) (hσ : IsPerm 5 σ)
    (h : IsIso 5 p q σ) :
    q = p ∨ q = inv 5 p ∨ q = rc 5 p ∨ q = rc 5 (inv 5 p) :=
  relB_sound (recovery_of_table 5 tbl5 (fun _ => mem_perms5) t5_1 t5_2 t5_3 t5_4 t5_5 t5_6 t5_7
    p q σ hp hq hσ h)

/-! ### Converse: the four symmetries really are graph isomorphisms -/

theorem IsIso_of_isoB {n p q σ} (h : isoB n p q σ = true) : IsIso n p q σ := by
  simp only [isoB, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro a b hab hb
  exact h b hb a hab

/-- Explicit isomorphisms: identity, `p` itself (to `p⁻¹`), reversal (to `rc p`),
and `rc ∘ p` (to `rc p⁻¹`). -/
def symIsos (n : Nat) (p : List Nat) : List (List Nat × List Nat) :=
  let idn := List.range n
  let rev := idn.map (fun i => n - 1 - i)
  [(p, idn), (inv n p, p), (rc n p, rev), (rc n (inv n p), p.map (fun v => n - 1 - v))]

theorem symcheck4 : (perms 4).all (fun p => (symIsos 4 p).all fun qs =>
    isPermB 4 qs.1 && isPermB 4 qs.2 && isoB 4 p qs.1 qs.2) = true := by decide +kernel

theorem symcheck5 : (perms 5).all (fun p => (symIsos 5 p).all fun qs =>
    isPermB 5 qs.1 && isPermB 5 qs.2 && isoB 5 p qs.1 qs.2) = true := by decide +kernel

theorem symmetry_iso4 (p q : List Nat) (hp : IsPerm 4 p)
    (hq : q = p ∨ q = inv 4 p ∨ q = rc 4 p ∨ q = rc 4 (inv 4 p)) :
    IsPerm 4 q ∧ ∃ σ, IsPerm 4 σ ∧ IsIso 4 p q σ := by
  have c := symcheck4
  simp only [List.all_eq_true, Bool.and_eq_true] at c
  have c' := c p (mem_perms4 hp)
  have key : ∃ qs ∈ symIsos 4 p, qs.1 = q := by
    rcases hq with rfl | rfl | rfl | rfl <;> simp [symIsos]
  obtain ⟨qs, hmem, rfl⟩ := key
  obtain ⟨⟨h1, h2⟩, h3⟩ := c' qs hmem
  exact ⟨h1, qs.2, h2, IsIso_of_isoB h3⟩

theorem symmetry_iso5 (p q : List Nat) (hp : IsPerm 5 p)
    (hq : q = p ∨ q = inv 5 p ∨ q = rc 5 p ∨ q = rc 5 (inv 5 p)) :
    IsPerm 5 q ∧ ∃ σ, IsPerm 5 σ ∧ IsIso 5 p q σ := by
  have c := symcheck5
  simp only [List.all_eq_true, Bool.and_eq_true] at c
  have c' := c p (mem_perms5 hp)
  have key : ∃ qs ∈ symIsos 5 p, qs.1 = q := by
    rcases hq with rfl | rfl | rfl | rfl <;> simp [symIsos]
  obtain ⟨qs, hmem, rfl⟩ := key
  obtain ⟨⟨h1, h2⟩, h3⟩ := c' qs hmem
  exact ⟨h1, qs.2, h2, IsIso_of_isoB h3⟩

/-! ### n = 6: the recovery statement fails -/

theorem counterexample6 :
    let p := [1, 2, 0, 4, 5, 3]
    let q := [1, 2, 0, 5, 3, 4]
    IsPerm 6 p ∧ IsPerm 6 q ∧ IsPerm 6 [0, 1, 2, 4, 5, 3] ∧ IsIso 6 p q [0, 1, 2, 4, 5, 3] ∧
      ¬ (q = p ∨ q = inv 6 p ∨ q = rc 6 p ∨ q = rc 6 (inv 6 p)) := by
  refine ⟨?_, ?_, ?_, IsIso_of_isoB (by decide +kernel), by decide +kernel⟩ <;>
    (unfold IsPerm; decide +kernel)

end EnrichedSmallPerm

open EnrichedSmallPerm in
#print axioms recovery4
open EnrichedSmallPerm in
#print axioms recovery5
open EnrichedSmallPerm in
#print axioms symmetry_iso4
open EnrichedSmallPerm in
#print axioms symmetry_iso5
open EnrichedSmallPerm in
#print axioms counterexample6
