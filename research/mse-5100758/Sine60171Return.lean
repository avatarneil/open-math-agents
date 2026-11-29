import OMAReductions.R_mse_5100758_R1
import SineBinaryCertificate

namespace SineCertifiedReturns
open OMA.S_mse_5100758 OMA.R_mse_5100758_R1 Real

theorem abs_le_pi_of_zero {n : ℕ} (hn : 2 ≤ n)
    (hz : ⌊(n : ℝ) ^ (n + 1) / (2 * π)⌋ % (n : ℤ) = 0) : |a n| ≤ π := by
  have h := (digit_bounds n hn).2
  rw [hz, sub_zero, min_eq_left (by omega : (0 : ℤ) ≤ (n : ℤ) - 1)] at h
  simpa using h

theorem return_60171 : |a 60171| ≤ π :=
  abs_le_pi_of_zero (by decide) SineBinaryCertificate.endpoint_60171

end SineCertifiedReturns
