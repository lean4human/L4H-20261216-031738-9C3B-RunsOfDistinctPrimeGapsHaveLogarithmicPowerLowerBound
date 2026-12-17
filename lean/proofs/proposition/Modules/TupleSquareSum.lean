import TupleDensities

open Finset Nat ArithmeticFunction

theorem primeSieve_square_count_error (s : BoundingSieve) {z : ℕ} (X : ℕ)
    (f : ℕ → ℕ) (w : ℕ → ℝ)
    (small : ∀ d ∈ s.prodPrimes.divisors, z < d → w d = 0)
    (bound : ∀ d ∈ s.prodPrimes.divisors, |w d| ≤ (d : ℝ))
    (hcount : ∀ d, d ∣ s.prodPrimes →
      |(((range X).filter (fun x => d ∣ f x)).card : ℝ) -
        (X : ℝ)*s.nu d| ≤ d) :
    (∑ x ∈ range X, (∑ d ∈ s.prodPrimes.divisors, if d ∣ f x then w d else 0)^2) ≤
      (X : ℝ) * s.mainSum (BoundingSieve.lambdaSquared w) + (z : ℝ)^6 := by
  classical
  let D := s.prodPrimes.divisors
  let A := range X
  let count (l : ℕ) := ((A.filter (fun x => l ∣ f x)).card : ℝ)
  let wt (d : ℕ) := |w d|
  have hExpand :
      (∑ x ∈ A, (∑ d ∈ D, if d ∣ f x then w d else 0)^2) =
        ∑ d ∈ D, ∑ e ∈ D, w d * w e * count (d.lcm e) := by
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm (s := A)]
    apply sum_congr rfl
    intro d _
    rw [sum_comm (s := A)]
    apply sum_congr rfl
    intro e _
    calc
      _ = ∑ x ∈ A, if d.lcm e ∣ f x then w d*w e else 0 := by
        apply sum_congr rfl
        intro x _
        simp only [Nat.lcm_dvd_iff]
        split_ifs <;> simp_all
      _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have main : s.mainSum (BoundingSieve.lambdaSquared w) =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * s.nu (d.lcm e) := by
    rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_sum_mul]
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro e he
    have nonzero := s.nu_ne_zero ((Nat.gcd_dvd_left d e).trans (dvd_of_mem_divisors hd))
    rw [s.nu_mult.map_lcm nonzero]
    ring
  have totalWt : (∑ d ∈ D, wt d) ≤ (z : ℝ)^2 := by
    let T := D.filter (· ≤ z)
    have he : (∑ d ∈ D, wt d) = ∑ d ∈ T, wt d := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d hd
      by_cases hz : d ≤ z
      · simp [hz]
      · simp [hz,wt,small _ hd (by omega)]
    rw [he]
    have hsub : T ⊆ Icc 1 z := fun d hd =>
      mem_Icc.mpr ⟨pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
    have hc : T.card ≤ z := (card_le_card hsub).trans_eq (by simp)
    calc
      _ ≤ ∑ _d ∈ T, (z : ℝ) := by
        apply sum_le_sum
        intro d hd
        exact (bound _ (mem_filter.mp hd).1).trans (by exact_mod_cast (mem_filter.mp hd).2)
      _ = (T.card : ℝ)*z := by simp
      _ ≤ _ := by rw [sq]; gcongr
  have errorBound (d e : ℕ) (hd : d ∈ D) (he : e ∈ D) :
      w d * w e * (count (d.lcm e) - (X : ℝ)*s.nu (d.lcm e)) ≤
        wt d * wt e * (z : ℝ)^2 := by
    by_cases hd' : z < d
    · simp [wt,small _ hd hd']
    by_cases he' : z < e
    · simp [wt,small _ he he']
    have hde : d.lcm e ∣ s.prodPrimes :=
      Nat.lcm_dvd (dvd_of_mem_divisors hd) (dvd_of_mem_divisors he)
    have hLcm : ((d.lcm e : ℕ) : ℝ) ≤ (z : ℝ)^2 := by
      have h : d.lcm e ≤ d * e := Nat.le_of_dvd
        (Nat.mul_pos (pos_of_mem_divisors hd) (pos_of_mem_divisors he)) (Nat.lcm_dvd_mul _ _)
      apply (show ((d.lcm e : ℕ) : ℝ) ≤ ((d : ℝ)*e) by exact_mod_cast h).trans
      rw [sq]
      gcongr <;> exact_mod_cast le_of_not_gt (by assumption)
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left ((hcount _ hde).trans hLcm)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have htotalError :
      (∑ d ∈ D, ∑ e ∈ D,
        w d*w e*(count (d.lcm e)-(X : ℝ)*s.nu (d.lcm e))) ≤ (z : ℝ)^6 := by
    calc
      _ ≤ ∑ d ∈ D, ∑ e ∈ D, wt d * wt e * (z : ℝ)^2 :=
        sum_le_sum fun d hd => sum_le_sum fun e he => errorBound d e hd he
      _ = (∑ d ∈ D, wt d)^2 * (z : ℝ)^2 := by
        calc
          _ = (∑ d ∈ D, ∑ e ∈ D, wt d * wt e) * (z : ℝ)^2 := by
            simp only [sum_mul]
          _ = _ := by
            exact congrArg (fun v : ℝ => v * (z : ℝ)^2)
              (by simpa only [pow_two] using (sum_mul_sum D D wt wt).symm)
      _ ≤ ((z : ℝ)^2)^2 * (z : ℝ)^2 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) totalWt 2) (by positivity)
      _ = _ := by ring
  rw [hExpand,main]
  calc
    _ = (X : ℝ) * (∑ d ∈ D, ∑ e ∈ D, w d*w e*s.nu (d.lcm e)) +
        ∑ d ∈ D, ∑ e ∈ D, w d*w e*(count (d.lcm e)-(X : ℝ)*s.nu (d.lcm e)) := by
      simp_rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
    _ ≤ _ := add_le_add_right htotalError _
