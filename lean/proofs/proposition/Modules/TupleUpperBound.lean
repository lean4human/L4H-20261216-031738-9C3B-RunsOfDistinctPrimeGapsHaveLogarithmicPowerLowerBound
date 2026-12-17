import TupleSquareSum

open Finset Nat ArithmeticFunction

theorem primeSieve_tuple_count {S offsets : Finset ℕ} {y z : ℕ} (X : ℕ)
    (positive : 0 < offsets.card) (selected : S ⊆ Nat.primesLE y)
    (large : ∀ p ∈ S, 2*offsets.card < p)
    (good : ∀ p ∈ S, ¬ p ∣ primeSieve_offsetDifferenceProduct offsets)
    (hz : 1 ≤ z) :
    let s := primeSieve_tuple S offsets.card positive
      (fun _p hp => Nat.prime_of_mem_primesLE (selected hp)) large
    let G := ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms d
    (((range X).filter (fun x => ∀ a ∈ offsets, (x+a).Prime)).card : ℝ) ≤
      (y : ℝ)+1 + (X : ℝ)*G⁻¹ + (z : ℝ)^6 := by
  classical
  let r := offsets.card
  have prime (p : ℕ) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primesLE (selected hp)
  let s := primeSieve_tuple S r positive prime large
  let G := ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms d
  let f (x : ℕ) := offsets.prod fun a => x+a
  obtain ⟨w,wOne,wAbs,wSmall,wMain⟩ := primeSieve_exists_weights s hz
  have density (d : ℕ) (hd : d ∣ s.prodPrimes) : s.nu d = (r : ℝ)^d.primeFactors.card / d :=
    primeSieve_tuple_nu positive prime large hd
  have count (d : ℕ) (hd : d ∣ s.prodPrimes) :
      |(((range X).filter fun x => d ∣ f x).card : ℝ) - (X : ℝ)*s.nu d| ≤ d := by
    have dsq := s.squarefree_of_dvd_prodPrimes hd
    have subset : d.primeFactors ⊆ S := by
      intro p hp
      rw [← Nat.primeFactors_prod prime]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans hd,s.prodPrimes_ne_zero⟩
    have hfilter :
        (range X).filter (fun x => d ∣ f x) =
          (range X).filter (fun x => ∀ p ∈ d.primeFactors, ∃ a ∈ offsets, p ∣ x+a) := by
      apply filter_congr
      intro x _
      constructor
      · intro hd' p hp
        exact ((Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)).dvd_finsetProd_iff (fun a => x+a)).mp
          ((Nat.dvd_of_mem_primeFactors hp).trans hd')
      · intro hh
        by_cases hfx : f x = 0
        · exact hfx.symm ▸ dvd_zero _
        rw [← Nat.prod_primeFactors_of_squarefree dsq, Nat.prod_primeFactors_dvd_iff hfx]
        intro p hp
        obtain ⟨a,ha,hdiv⟩ := hh p hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          hdiv.trans (dvd_prod_of_mem (fun a => x+a) ha),hfx⟩
    have estimate := primeSieve_prime_offset_error d.primeFactors offsets
      (fun p hp => prime p (subset hp)) (fun p hp => good p (subset hp)) X
    dsimp only at estimate
    rw [Nat.prod_primeFactors_of_squarefree dsq] at estimate
    rw [hfilter,density d hd]
    push_cast at estimate
    rw [← mul_div_assoc]
    apply estimate.trans
    have hpow : (r : ℝ)^d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← prod_const]
      apply prod_le_prod₀
      · exact fun _ _ => Nat.cast_nonneg _
      · intro p hp
        exact_mod_cast (show r ≤ p by have := large p (subset hp); omega)
    rwa [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree dsq] at hpow
  have absBound (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) : |w d| ≤ (d : ℝ) := by
    have dpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hn : (r : ℝ)^d.primeFactors.card ≥ 1 :=
      one_le_pow₀ (by exact_mod_cast positive)
    apply (wAbs d hd).trans
    rw [density d (dvd_of_mem_divisors hd), inv_div]
    exact div_le_self dpos.le hn
  have sumBound := primeSieve_square_count_error s X f w wSmall absBound count
  rw [wMain] at sumBound
  change _ ≤ _ + (X : ℝ)*G⁻¹ + _
  let small := (range X).filter fun x => (∀ a ∈ offsets, (x+a).Prime) ∧ x ≤ y
  let big := (range X).filter fun x => (∀ a ∈ offsets, (x+a).Prime) ∧ y < x
  have parts : ((range X).filter (fun x => ∀ a ∈ offsets, (x+a).Prime)).card =
      small.card + big.card := by
    simpa only [small,big,filter_filter,not_le,and_comm] using
      (card_filter_add_card_filter_not
        (s := (range X).filter (fun x => ∀ a ∈ offsets, (x+a).Prime)) (fun x => x ≤ y)).symm
  have smallBound : small.card ≤ y+1 :=
    (card_le_card (t := range (y+1)) (fun x hx =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2.2))).trans_eq (card_range _)
  have bigBound : (big.card : ℝ) ≤
      ∑ x ∈ range X, (∑ d ∈ s.prodPrimes.divisors, if d ∣ f x then w d else 0)^2 := by
    rw [show (big.card : ℝ) = ∑ x ∈ big, (1 : ℝ) by simp]
    rw [show big = (range X).filter
      (fun x => (∀ a ∈ offsets, (x+a).Prime) ∧ y < x) from rfl,sum_filter]
    apply sum_le_sum
    intro x _
    split_ifs with hx
    · have hdiv (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) : d ∣ f x ↔ d = 1 := by
        refine ⟨?_,fun h => h.symm ▸ one_dvd _⟩
        intro div
        by_contra hne
        obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
        have hpP := hpd.trans (dvd_of_mem_divisors hd)
        have hpS : p ∈ S := (Nat.primeFactors_prod prime) ▸
          (Nat.mem_primeFactors.mpr ⟨hp,hpP,s.prodPrimes_ne_zero⟩)
        have hpy := Nat.le_of_mem_primesLE (selected hpS)
        obtain ⟨a,ha,hpa⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun a => x+a)).mp (hpd.trans div)
        rcases (Nat.dvd_prime (hx.1 a ha)).mp hpa with he | he
        · exact hp.ne_one he
        · omega
      have hOne : 1 ∈ s.prodPrimes.divisors :=
        mem_divisors.mpr ⟨one_dvd _,s.prodPrimes_ne_zero⟩
      have core : (∑ d ∈ s.prodPrimes.divisors, if d ∣ f x then w d else 0) = 1 := by
        calc
          _ = ∑ d ∈ s.prodPrimes.divisors, if d = 1 then w d else 0 :=
            sum_congr rfl (fun d hd => by simp only [hdiv d hd])
          _ = 1 := by rw [sum_ite_eq_of_mem' _ _ _ hOne,wOne]
      rw [core,one_pow]
    · exact sq_nonneg _
  rw [parts,Nat.cast_add]
  have hsmall : (small.card : ℝ) ≤ (y : ℝ)+1 := by exact_mod_cast smallBound
  have hbig := bigBound.trans sumBound
  linarith only [hsmall,hbig]
