import Mathlib.NumberTheory.SelbergSieve
import D5.S3.Analytic.PetojevicTamura.Sieve.SelbergWeights

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem primeSieve_exists_weights (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    let D := s.prodPrimes.divisors.filter (· ≤ z)
    let G := ∑ d ∈ D, s.selbergTerms d
    ∃ w : ℕ → ℝ, w 1 = 1 ∧
      (∀ d ∈ s.prodPrimes.divisors, |w d| ≤ (s.nu d)⁻¹) ∧
      (∀ d ∈ s.prodPrimes.divisors, z < d → w d = 0) ∧
      s.mainSum (BoundingSieve.lambdaSquared w) = G⁻¹ := by
  classical
  intro D G
  let P := s.prodPrimes
  have hP : 0 < P := Nat.pos_of_ne_zero s.prodPrimes_ne_zero
  have h1 : 1 ∈ P.divisors := mem_divisors.mpr ⟨one_dvd _,hP.ne'⟩
  have hD : 1 ∈ D := mem_filter.mpr ⟨h1,hz⟩
  have gPos {d : ℕ} (hd : d ∈ P.divisors) : 0 < s.selbergTerms d :=
    s.selbergTerms_pos (dvd_of_mem_divisors hd)
  have hG : 0 < G := sum_pos' (fun d hd => (gPos (mem_filter.mp hd).1).le)
    ⟨1,hD,gPos h1⟩
  let y (l : ℕ) := if l ≤ z then (μ l : ℝ) * (s.selbergTerms l / G) else 0
  obtain ⟨v,hv,hvAbs,hvOne⟩ := PetojevicTamura.upper_divisor_inversion hP y
  have hMu {d : ℕ} (hd : d ∈ P.divisors) : (μ d : ℝ)^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree (s.squarefree_of_mem_divisors_prodPrimes hd)
  have hMuAbs {d : ℕ} (hd : d ∈ P.divisors) : |(μ d : ℝ)| = 1 := by
    rw [← Int.cast_abs, abs_moebius_eq_one_of_squarefree (s.squarefree_of_mem_divisors_prodPrimes hd)]
    norm_num
  have sumMass :
      (∑ d ∈ P.divisors, if d ≤ z then s.selbergTerms d / G else 0) = 1 := by
    rw [← sum_filter, ← sum_div]
    exact div_self hG.ne'
  have hmass : (∑ d ∈ P.divisors, |y d|) = 1 := by
    refine (sum_congr rfl fun d hd => ?_).trans sumMass
    by_cases hc : d ≤ z
    · rw [ite_eq_left hc]
      simp only [y,ite_eq_left hc,abs_mul,hMuAbs hd,one_mul]
      exact abs_of_pos (div_pos (gPos hd) hG)
    · simp [y,hc]
  have vzero {d : ℕ} (hd : d ∈ P.divisors) (hlt : z < d) : v d = 0 := by
    have h := hvAbs d hd
    have emptyMass : (∑ k ∈ P.divisors.filter (d ∣ ·), |y k|) = 0 := by
      apply sum_eq_zero
      intro k hk
      obtain ⟨hk,hdk⟩ := mem_filter.mp hk
      have hlt' := hlt.trans_le (Nat.le_of_dvd (pos_of_mem_divisors hk) hdk)
      simp [y,not_le.mpr hlt']
    rw [emptyMass] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  let w (d : ℕ) := v d / s.nu d
  have hCoeff (d : ℕ) (hd : d ∈ P.divisors) : s.nu d * w d = v d := by
    have hn := s.nu_ne_zero (dvd_of_mem_divisors hd)
    dsimp [w]
    field_simp
  refine ⟨w,?_,?_,?_,?_⟩
  · have hvone : v 1 = 1 := by
      rw [hvOne]
      refine (sum_congr rfl fun d hd => ?_).trans sumMass
      by_cases hc : d ≤ z
      · rw [ite_eq_left hc]
        simp only [y,ite_eq_left hc,← mul_assoc,← sq,hMu hd,one_mul]
      · simp [y,hc]
    simpa only [s.nu_mult.map_one,one_mul] using (hCoeff 1 h1).trans hvone
  · intro d hd
    have bound : |v d| ≤ 1 := (hvAbs d hd).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => abs_nonneg (y i))).trans_eq hmass)
    have hn := s.nu_pos_of_dvd_prodPrimes (dvd_of_mem_divisors hd)
    dsimp [w]
    rw [abs_div,abs_of_pos hn,inv_eq_one_div]
    exact div_le_div_of_nonneg_right bound hn.le
  · intro d hd hlt
    simp [w,vzero hd hlt]
  · rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
    calc
      _ = ∑ l ∈ P.divisors, (s.selbergTerms l)⁻¹ * (y l)^2 := by
        apply sum_congr rfl
        intro l hl
        congr 2
        refine (sum_congr rfl fun d hd => ?_).trans (hv l hl)
        by_cases hc : l ∣ d <;> simp [hc,hCoeff d hd]
      _ = ∑ l ∈ P.divisors, if l ≤ z then s.selbergTerms l / G^2 else 0 := by
        apply sum_congr rfl
        intro l hl
        by_cases hc : l ≤ z
        · simp only [y,ite_eq_left hc,mul_pow,hMu hl,one_mul]
          have hh := (gPos hl).ne'
          field_simp
        · simp [y,hc]
      _ = G / G^2 := by rw [← sum_filter,← sum_div]
      _ = G⁻¹ := by field_simp
