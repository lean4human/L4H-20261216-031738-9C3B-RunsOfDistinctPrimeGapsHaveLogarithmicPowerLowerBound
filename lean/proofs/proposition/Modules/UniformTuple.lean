import PatternUnion

open Finset

noncomputable def primePatternC : ℝ :=
  ((2 : ℝ)^1000)^(2^1000 : ℕ) * (Nat.factorial 10 : ℝ) + 1

theorem primePatternC_ge_one : 1 ≤ primePatternC := by
  unfold primePatternC
  exact le_add_of_nonneg_left (by positivity)

theorem primePattern_uniform_bound {X W y z : ℕ} {L : ℝ}
    (hL : 1 ≤ L) (hW : 1 ≤ W) (width : (W : ℝ) ≤ L^2)
    (hy : 1 ≤ y) (hz : 1 < z) (hylog : L/600 ≤ Real.log ((y : ℝ)+1))
    (levels : 40 * Real.log y ≤ Real.log z)
    (O : Finset ℕ) (offsets : O ⊆ range (W+1))
    (nonempty : 0 < O.card) (maxSize : O.card ≤ 5) :
    ((primePatternCountSet X O).card : ℝ) ≤
      (y : ℝ)+1 + (z : ℝ)^6 + (2*(600*primePatternC)^5) *
        ((X : ℝ) * L^(1/4 : ℝ) / L^O.card) := by
  classical
  let r := O.card
  let S := primeSieve_goodPrimes y O
  let E := ∏ p ∈ Nat.primesLE y \ S, primeSieveEulerFactor p
  have selected : S ⊆ Nat.primesLE y := filter_subset _ _
  have prime (p : ℕ) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primesLE (selected hp)
  have large (p : ℕ) (hp : p ∈ S) : 2*r < p := (mem_filter.mp hp).2.1
  have good (p : ℕ) (hp : p ∈ S) : ¬ p ∣ primeSieve_offsetDifferenceProduct O :=
    (mem_filter.mp hp).2.2
  let s := primeSieve_tuple S r nonempty prime large
  let G := ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms d
  have hlevels : 8*(r : ℝ)*Real.log y ≤ Real.log z := by
    have hr : (r : ℝ) ≤ 5 := by exact_mod_cast maxSize
    have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
    have h := mul_le_mul_of_nonneg_right (show 8*(r : ℝ) ≤ 40 by linarith) hlog
    exact h.trans levels
  have hE : 0 < E := by
    apply prod_pos
    intro p hp
    exact primeSieveEulerFactor_pos (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).one_lt
  have lpos : 0 < L := by linarith
  have hC : 1 ≤ primePatternC := primePatternC_ge_one
  have hEpow : E^1000 ≤ primePatternC * L^50 := by
    let C := ((2 : ℝ)^1000)^(2^1000 : ℕ) * (Nat.factorial 10 : ℝ)
    have key : E^1000 ≤ C*(W : ℝ)^25 := by
      simpa only [C] using primeSieve_badPrimesBound (y := y) hW O
        (fun a ha => Nat.lt_succ_iff.mp (mem_range.mp (offsets ha))) 5 maxSize 1000
    refine key.trans ?_
    have Cnn : 0 ≤ C := by positivity
    have C_le : C ≤ primePatternC := by
      change C ≤ C + 1
      exact le_add_of_nonneg_right zero_le_one
    have hWP : (W : ℝ)^25 ≤ L^50 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (W : ℝ)) width 25
      rw [← pow_mul] at h
      exact h
    exact mul_le_mul C_le hWP (by positivity) (by linarith)
  have hEbound : E ≤ primePatternC * L^(1/20 : ℝ) := by
    have hp : (L^(1/20 : ℝ))^1000 = L^50 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul lpos.le]
      norm_num
    have hq : primePatternC ≤ primePatternC^1000 := by
      conv_lhs => rw [← pow_one primePatternC]
      exact pow_le_pow_right₀ hC (by norm_num)
    apply le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) (by positivity)
    rw [mul_pow,hp]
    exact hEpow.trans (mul_le_mul_of_nonneg_right hq (by positivity))
  have hEboundR : E^r ≤ primePatternC^5 * L^(1/4 : ℝ) := by
    have step := pow_le_pow_left₀ hE.le hEbound r
    rw [mul_pow,← Real.rpow_natCast (L^((1:ℝ)/20)) r,← Real.rpow_mul lpos.le] at step
    refine step.trans (mul_le_mul (pow_le_pow_right₀ hC maxSize) ?_ (by positivity) (by positivity))
    apply Real.rpow_le_rpow_of_exponent_le hL
    have rr : (r : ℝ) ≤ 5 := by exact_mod_cast maxSize
    linarith
  have den : ((Real.log ((y : ℝ)+1) / E)^r)/2 ≤ G :=
    primeSieve_tuple_denominator nonempty prime large hy hz selected hlevels
  have hylogPos : 0 < Real.log ((y : ℝ)+1) := lt_of_lt_of_le (by positivity) hylog
  have hG : 0 < G := lt_of_lt_of_le (by positivity) den
  have denPow : (L/600)^r ≤ 2*G*E^r := by
    have hD := (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).mp den
    rw [div_pow] at hD
    have hD' := (div_le_iff₀ (pow_pos hE _)).mp hD
    exact (pow_le_pow_left₀ (by positivity) hylog r).trans (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hD')
  have core : L^r ≤ (2 * (600*primePatternC)^5) * G * L^(1/4 : ℝ) := by
    have hi := mul_le_mul_of_nonneg_left hEboundR (by positivity : 0 ≤ 2*G)
    have combine := denPow.trans hi
    rw [div_pow] at combine
    have hNum := (div_le_iff₀ (by positivity : 0 < (600 : ℝ)^r)).mp combine
    have h600 : (600 : ℝ)^r ≤ (600 : ℝ)^5 :=
      pow_le_pow_right₀ (by norm_num) maxSize
    refine hNum.trans ?_
    have hb := mul_le_mul_of_nonneg_left h600
      (by positivity : 0 ≤ 2*G*(primePatternC^5*L^(1/4 : ℝ)))
    calc
      _ ≤ (2*G*(primePatternC^5*L^(1/4 : ℝ))) * (600 : ℝ)^5 := hb
      _ = _ := by ring
  have invBound : G⁻¹ ≤ (2*(600*primePatternC)^5) * L^(1/4 : ℝ)/L^r := by
    rw [inv_eq_one_div,div_le_div_iff₀ hG (pow_pos lpos _),one_mul]
    convert core using 1
    ring
  have htuples := primeSieve_tuple_count (S := S) (offsets := O) (y := y) X
    nonempty selected large good (le_of_lt hz)
  change ((primePatternCountSet X O).card : ℝ) ≤ (y : ℝ)+1 + (X : ℝ)*G⁻¹ + _ at htuples
  have hh := mul_le_mul_of_nonneg_left invBound (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
  calc
    _ ≤ (y : ℝ)+1 + (X : ℝ)*G⁻¹ + (z : ℝ)^6 := htuples
    _ ≤ _ := by linarith only [hh, show (X : ℝ) * (2*(600*primePatternC)^5*L^(1/4 : ℝ)/L^r) =
      2*(600*primePatternC)^5*((X : ℝ)*L^(1/4 : ℝ)/L^r) by ring]
