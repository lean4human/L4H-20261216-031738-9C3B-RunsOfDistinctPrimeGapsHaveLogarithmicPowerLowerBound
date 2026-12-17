import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import GoodPrimeWeights
import EulerHarmonic

open Finset

noncomputable def primeSieveEulerFactor (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹

theorem primeSieveEulerFactor_pos {p : ℕ} (hp : 1 < p) :
    0 < primeSieveEulerFactor p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  unfold primeSieveEulerFactor
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp'))

theorem primeSieve_product_bound {r y z : ℕ} (hy : 1 ≤ y) (hz : 1 < z)
    (S : Finset ℕ) (selected : S ⊆ Nat.primesLE y)
    (nonSmall : ∀ p ∈ S, 2*r < p)
    (levels : 8 * (r : ℝ) * Real.log y ≤ Real.log z) :
    ((Real.log ((y : ℝ) + 1) /
      ∏ p ∈ Nat.primesLE y \ S, primeSieveEulerFactor p)^r) / 2 ≤
      ∑ T ∈ S.powerset with (∏ p ∈ T, p) ≤ z, ∏ p ∈ T, goodPrimeWeight r p := by
  classical
  let bad := Nat.primesLE y \ S
  let g := primeSieveEulerFactor
  have hbad : 0 < ∏ p ∈ bad, g p := by
    apply prod_pos
    intro p hp
    exact primeSieveEulerFactor_pos (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).one_lt
  have split : (∏ p ∈ bad, g p) * (∏ p ∈ S, g p) = ∏ p ∈ Nat.primesLE y, g p :=
    prod_sdiff selected
  have byEuler : Real.log ((y : ℝ)+1) ≤ (∏ p ∈ bad, g p) * (∏ p ∈ S, g p) := by
    rw [split]
    exact primeSieve_log_le_euler y
  have hbase : Real.log ((y : ℝ)+1) / (∏ p ∈ bad, g p) ≤ ∏ p ∈ S, g p :=
    (div_le_iff₀ hbad).mpr (by simpa only [mul_comm] using byEuler)
  have hnn : 0 ≤ Real.log ((y : ℝ)+1) / (∏ p ∈ bad, g p) :=
    div_nonneg (Real.log_nonneg (by have : (0 : ℝ) ≤ y := Nat.cast_nonneg _; linarith)) hbad.le
  have hpow : (Real.log ((y : ℝ)+1) / (∏ p ∈ bad, g p))^r ≤ ∏ p ∈ S, (g p)^r := by
    rw [prod_pow]
    exact pow_le_pow_left₀ hnn hbase r
  have hweight : (∏ p ∈ S, (g p)^r) ≤ ∏ p ∈ S, (1 + goodPrimeWeight r p) := by
    apply prod_le_prod₀
    · intro p hp
      exact pow_nonneg (primeSieveEulerFactor_pos (Nat.prime_of_mem_primesLE (selected hp)).one_lt).le _
    · intro p hp
      apply goodPrimeWeight_euler_factor (Nat.prime_of_mem_primesLE (selected hp)).one_lt
      have := nonSmall p hp
      omega
  exact (div_le_div_of_nonneg_right (hpow.trans hweight) (by norm_num)).trans
    (goodPrimeWeight_truncate hy hz S selected nonSmall levels)
