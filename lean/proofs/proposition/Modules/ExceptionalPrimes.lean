import DenominatorProduct
import Mathlib.Data.Nat.Squarefree

open Finset

theorem primeSieveEulerFactor_le_two {p : ℕ} (hp : 1 < p) :
    primeSieveEulerFactor p ≤ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℝ) < p := by linarith
  have h : (p : ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    simpa using hp'
  have lower : (1/2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by linarith
  apply (inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) lower).trans
  norm_num

theorem primeSieve_exceptional_product {S : Finset ℕ} {delta : ℕ}
    (positive : 0 < delta) (prime : ∀ p ∈ S, p.Prime)
    (divides : ∀ p ∈ S, p ∣ delta) (K : ℕ) :
    (∏ p ∈ S, primeSieveEulerFactor p)^K ≤
      ((2 : ℝ)^K)^(2^K : ℕ) * (delta : ℝ) := by
  classical
  let small := S.filter fun p => p < 2^K
  let large := S.filter fun p => ¬ p < 2^K
  have stepSmall : (∏ p ∈ small, primeSieveEulerFactor p ^ K) ≤
      ((2 : ℝ)^K)^(2^K : ℕ) := by
    have hs : small ⊆ range (2^K) := fun p hp =>
      mem_range.mpr (mem_filter.mp hp).2
    have hcompare :
        (∏ p ∈ small, primeSieveEulerFactor p ^ K) ≤ ∏ _p ∈ small, (2 : ℝ)^K := by
      apply prod_le_prod₀
      · intro p hp
        exact pow_nonneg (primeSieveEulerFactor_pos (prime p (mem_filter.mp hp).1).one_lt).le _
      · intro p hp
        have hp' := (prime p (mem_filter.mp hp).1).one_lt
        exact pow_le_pow_left₀ (primeSieveEulerFactor_pos hp').le
          (primeSieveEulerFactor_le_two hp') _
    exact hcompare.trans (by
      simpa only [prod_const, card_range] using
        (prod_le_prod_of_subset_of_one_le₀ (f := fun _ => (2 : ℝ)^K) hs
          (fun _ _ => by positivity) (fun _ _ _ => one_le_pow₀ (by norm_num))))
  have stepLarge : (∏ p ∈ large, primeSieveEulerFactor p ^ K) ≤ (delta : ℝ) := by
    have comp :
        (∏ p ∈ large, primeSieveEulerFactor p ^ K) ≤ ∏ p ∈ large, (p : ℝ) := by
      apply prod_le_prod₀
      · intro p hp
        exact pow_nonneg (primeSieveEulerFactor_pos (prime p (mem_filter.mp hp).1).one_lt).le _
      · intro p hp
        have hp' := (prime p (mem_filter.mp hp).1).one_lt
        have hbound : ((2 : ℝ)^K) ≤ (p : ℝ) := by
          exact_mod_cast (le_of_not_gt (mem_filter.mp hp).2 : 2^K ≤ p)
        exact (pow_le_pow_left₀ (primeSieveEulerFactor_pos hp').le
          (primeSieveEulerFactor_le_two hp') _).trans hbound
    have subset : large ⊆ delta.primeFactors := by
      intro p hp
      have hs := (mem_filter.mp hp).1
      exact Nat.mem_primeFactors.mpr ⟨prime p hs, divides p hs, positive.ne'⟩
    have hdvd : (∏ p ∈ large, p) ∣ delta :=
      (prod_dvd_prod_of_subset _ _ _ subset).trans (Nat.prod_primeFactors_dvd _)
    have hle := Nat.le_of_dvd positive hdvd
    exact comp.trans (by rw [← Nat.cast_prod]; exact_mod_cast hle)
  rw [← prod_pow, ← prod_filter_mul_prod_filter_not S (fun p => p < 2^K)]
  exact mul_le_mul stepSmall stepLarge
    (prod_nonneg fun p hp => pow_nonneg
      (primeSieveEulerFactor_pos (prime p (mem_filter.mp hp).1).one_lt).le _) (by positivity)
