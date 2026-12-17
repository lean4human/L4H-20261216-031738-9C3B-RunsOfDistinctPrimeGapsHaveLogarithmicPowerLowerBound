import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

open Finset
open scoped ArithmeticFunction

theorem primeSieve_multiples_card (y p : ℕ) (hp : 0 < p) :
    ((Icc 1 y).filter (p ∣ ·)).card = y / p := by
  classical
  have he : (Icc 1 y).filter (p ∣ ·) = (Icc 1 (y/p)).image (p * ·) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn, hny⟩, ⟨d,rfl⟩⟩
      have hd : 0 < d := Nat.pos_of_mul_pos_left (by omega : 0 < p*d)
      exact ⟨d,⟨hd,(Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])⟩,rfl⟩
    · rintro ⟨d,⟨hd,hdy⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hp hd,by
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hdy⟩, dvd_mul_right _ _⟩
  have hinj : Function.Injective (p * ·) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left hp h
  rw [he,card_image_of_injective _ hinj,Nat.card_Icc]
  simp

theorem primeSieve_prime_log_moment (y : ℕ) (hy : 1 ≤ y) :
    (∑ p ∈ Nat.primesLE y, Real.log p / p) ≤ 2 * Real.log y := by
  classical
  have hny : (0 : ℝ) < y := by exact_mod_cast hy
  have budget :
      (∑ p ∈ Nat.primesLE y, ((y/p : ℕ) : ℝ) * Real.log p) ≤
        (y : ℝ) * Real.log y := by
    have hf (p : ℕ) (hp : p ∈ Nat.primesLE y) :
        ((y/p : ℕ) : ℝ) * Real.log p =
          ∑ k ∈ Icc 1 y, if p ∣ k then Real.log p else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, primeSieve_multiples_card y p
        (Nat.prime_of_mem_primesLE hp).pos]
    rw [sum_congr rfl hf, sum_comm]
    calc
      _ ≤ ∑ k ∈ Icc 1 y, Real.log k := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hk, hky⟩ := mem_Icc.mp hk
        rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
        have sub : ((Nat.primesLE y).filter (· ∣ k)) ⊆ k.divisors := by
          intro p hp
          exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2, by omega⟩
        have hEq : (∑ p ∈ (Nat.primesLE y).filter (· ∣ k), Real.log p) =
            ∑ p ∈ (Nat.primesLE y).filter (· ∣ k), (Λ p : ℝ) := by
          refine sum_congr rfl fun p hp => ?_
          exact (ArithmeticFunction.vonMangoldt_apply_prime
            (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).symm
        rw [hEq]
        exact sum_le_sum_of_subset_of_nonneg sub
          (fun p _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ ∑ k ∈ Icc 1 y, Real.log y := by
        exact sum_le_sum fun k hk => Real.log_le_log
          (by exact_mod_cast (mem_Icc.mp hk).1) (by exact_mod_cast (mem_Icc.mp hk).2)
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
  have localFloor (p : ℕ) (hp : p ∈ Nat.primesLE y) :
      (y : ℝ) * (Real.log p / p) ≤ 2 * (((y/p : ℕ) : ℝ) * Real.log p) := by
    have hprime := Nat.prime_of_mem_primesLE hp
    have hle := Nat.le_of_mem_primesLE hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hq : 1 ≤ y/p := Nat.one_le_div_iff hprime.pos |>.mpr hle
    have hmod := Nat.mod_lt y hprime.pos
    have hdiv := Nat.mod_add_div y p
    rw [Nat.mul_comm p (y/p)] at hdiv
    have hb : y ≤ 2 * ((y/p) * p) := by
      have hqp : p ≤ (y/p) * p := by simpa using Nat.mul_le_mul_right p hq
      omega
    have hb' : (y : ℝ) ≤ (2 * ((y/p : ℕ) : ℝ)) * p := by exact_mod_cast (show y ≤ 2*(y/p)*p by simpa [Nat.mul_assoc] using hb)
    have ratio : (y : ℝ) / p ≤ 2 * ((y/p : ℕ) : ℝ) := (div_le_iff₀ hpos).mpr hb'
    calc
      (y : ℝ) * (Real.log p / p) = ((y : ℝ) / p) * Real.log p := by ring
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ratio (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  apply le_of_mul_le_mul_left _ hny
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE y, 2 * (((y/p : ℕ) : ℝ) * Real.log p) := sum_le_sum localFloor
    _ = 2 * (∑ p ∈ Nat.primesLE y, ((y/p : ℕ) : ℝ) * Real.log p) := by rw [mul_sum]
    _ ≤ 2 * ((y : ℝ) * Real.log y) := mul_le_mul_of_nonneg_left budget (by positivity)
    _ = _ := by ring
