import SieveTruncation
import PrimeLogMoment

open Finset

noncomputable def goodPrimeWeight (r p : ℕ) : ℝ := r / ((p : ℝ) - r)

theorem goodPrimeWeight_bound {r p : ℕ} (h : 2*r < p) :
    0 ≤ goodPrimeWeight r p ∧ goodPrimeWeight r p ≤ ((2 : ℝ)*r)/p := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have htwo : (2 : ℝ)*r < p := by exact_mod_cast h
  have hp : (0 : ℝ) < p := by linarith
  have hden : (0 : ℝ) < p-r := by linarith
  unfold goodPrimeWeight
  refine ⟨div_nonneg hr hden.le, (div_le_div_iff₀ hden hp).mpr ?_⟩
  have hprod := mul_nonneg hr (sub_nonneg.mpr htwo.le)
  linarith only [hprod, mul_assoc ((2 : ℝ)) r ((p : ℝ)-r)]

theorem goodPrimeWeight_euler_factor {r p : ℕ} (hp : 1 < p) (h : r < p) :
    ((1 - (p : ℝ)⁻¹)⁻¹)^r ≤ 1 + goodPrimeWeight r p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hr : (r : ℝ) < p := by exact_mod_cast h
  have ppos : (0 : ℝ) < p := by linarith
  have rhsPos : (0 : ℝ) < 1 - (r : ℝ) / p := by
    linarith [(div_lt_one ppos).mpr hr]
  have lhsPos : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    rw [inv_eq_one_div]
    linarith [(div_lt_one ppos).mpr hp']
  have hBern := one_add_mul_sub_le_pow (a := 1 - (p : ℝ)⁻¹)
    (show (-1 : ℝ) ≤ 1 - (p : ℝ)⁻¹ from by linarith) r
  have hBern' : 1 - (r : ℝ)/p ≤ (1 - (p : ℝ)⁻¹)^r := by
    convert hBern using 1
    rw [div_eq_mul_inv]
    ring
  rw [inv_pow]
  calc
    _ ≤ (1 - (r : ℝ)/p)⁻¹ := inv_anti₀ rhsPos hBern'
    _ = _ := by
      have hp0 : (p : ℝ) ≠ 0 := ppos.ne'
      have hpr : (p : ℝ) - r ≠ 0 := (sub_pos.mpr hr).ne'
      have hden : (1 - (r : ℝ)/p) ≠ 0 := rhsPos.ne'
      unfold goodPrimeWeight
      field_simp [hp0,hpr,hden]
      ring

theorem goodPrimeWeight_truncate {r y z : ℕ} (hy : 1 ≤ y) (hz : 1 < z)
    (S : Finset ℕ) (selected : S ⊆ Nat.primesLE y)
    (nonSmall : ∀ p ∈ S, 2*r < p)
    (levels : 8 * (r : ℝ) * Real.log y ≤ Real.log z) :
    (∏ p ∈ S, (1 + goodPrimeWeight r p)) / 2 ≤
      ∑ T ∈ S.powerset with (∏ p ∈ T, p) ≤ z, ∏ p ∈ T, goodPrimeWeight r p := by
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primesLE (selected hp)).pos
  apply primeSieve_half_weight_below_product S _ hz hpos
    (fun p hp => (goodPrimeWeight_bound (nonSmall p hp)).1)
  have sumBound :
      (∑ p ∈ S, goodPrimeWeight r p * Real.log p) ≤
        2 * (r : ℝ) * (2 * Real.log y) := by
    calc
      _ ≤ ∑ p ∈ S, (2 * (r : ℝ)) * (Real.log p / p) := by
        apply sum_le_sum
        intro p hp
        rw [show (2 * (r : ℝ)) * (Real.log p / p) =
          ((2 * (r : ℝ)) / p) * Real.log p by ring]
        exact mul_le_mul_of_nonneg_right (goodPrimeWeight_bound (nonSmall p hp)).2
          (Real.log_nonneg (by exact_mod_cast hpos p hp))
      _ = _ * (∑ p ∈ S, Real.log p / p) := by rw [mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ (primeSieve_prime_log_moment y hy)
        apply sum_le_sum_of_subset_of_nonneg selected
        intro p hp _
        exact div_nonneg (Real.log_nonneg
          (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)) (Nat.cast_nonneg _)
  linarith only [sumBound,levels]
