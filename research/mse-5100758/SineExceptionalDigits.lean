import SineGridArithmetic
import SineExceptionalParameter

namespace SineExceptionalDigits

open Filter Set

/-- The parameterized version of the exact desk statement. -/
def endpointRecurs (x : ℝ) : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
    let d := ⌊(n:ℝ)^(n+1)*x⌋ % (n:ℤ)
    min d ((n:ℤ)-1-d) ≤ (B:ℤ)

/-- Every open interval contains a transcendental coefficient for which bounded endpoint digits
occur only finitely often, for each fixed bound. -/
theorem exceptions {u v : ℝ} (huv : u<v) :
    ∃ x ∈ Ioo u v, Transcendental ℤ x ∧ Irrational x ∧ ¬ endpointRecurs x := by
  obtain ⟨x,hx,ht,hi,hev⟩ := SineExceptionalParameter.exists_transcendental_exceptional_pow_self huv
  refine ⟨x,hx,ht,hi,?_⟩
  rintro ⟨B,hB⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  obtain ⟨n,hn,h2,hm⟩ := hB (max N (4*(B+1)+1))
  have hleft : N≤n := (le_max_left ..).trans hn
  have hright : 4*(B+1)+1≤n := (le_max_right ..).trans hn
  have he := SineGridArithmetic.middle_digit_lower n (by omega) x (hN n hleft)
  dsimp only at he hm
  omega

end SineExceptionalDigits
