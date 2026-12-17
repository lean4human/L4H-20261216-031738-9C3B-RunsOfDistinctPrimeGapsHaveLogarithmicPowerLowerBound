import OptimizedSelberg
import OffsetResidues
import DenominatorProduct

open Finset Nat ArithmeticFunction

noncomputable def primeSieve_tuple (S : Finset ℕ) (r : ℕ) (positive : 0 < r)
    (prime : ∀ p ∈ S, p.Prime) (large : ∀ p ∈ S, 2*r < p) : BoundingSieve where
  support := ∅
  prodPrimes := ∏ p ∈ S, p
  prodPrimes_squarefree := by
    apply squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne)
    · exact fun p hp => (prime p hp).squarefree
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := ArithmeticFunction.prodPrimeFactors fun p => (r : ℝ)/p
  nu_mult := IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp _
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    exact div_pos (by exact_mod_cast positive) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hd
    have hmem : p ∈ S := (Nat.primeFactors_prod prime) ▸
      (Nat.mem_primeFactors.mpr ⟨hp,hd,(prod_pos fun q hq => (prime q hq).pos).ne'⟩)
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    apply (div_lt_one (by exact_mod_cast hp.pos)).mpr
    exact_mod_cast (show r < p by have := large p hmem; omega)

theorem primeSieve_tuple_nu {S : Finset ℕ} {r : ℕ} (positive : 0 < r)
    (prime : ∀ p ∈ S, p.Prime) (large : ∀ p ∈ S, 2*r < p)
    {d : ℕ} (hd : d ∣ (primeSieve_tuple S r positive prime large).prodPrimes) :
    (primeSieve_tuple S r positive prime large).nu d =
      ((r : ℝ)^d.primeFactors.card) / d := by
  let s := primeSieve_tuple S r positive prime large
  have sqfree := s.squarefree_of_dvd_prodPrimes hd
  change (ArithmeticFunction.prodPrimeFactors (fun p => (r : ℝ)/p)) d = _
  rw [ArithmeticFunction.prodPrimeFactors_apply sqfree.ne_zero, prod_div_distrib, prod_const,
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree sqfree]

theorem primeSieve_tuple_selbergTerm {S : Finset ℕ} {r : ℕ} (positive : 0 < r)
    (prime : ∀ p ∈ S, p.Prime) (large : ∀ p ∈ S, 2*r < p)
    {d : ℕ} (hd : d ∣ (primeSieve_tuple S r positive prime large).prodPrimes) :
    (primeSieve_tuple S r positive prime large).selbergTerms d =
      ∏ p ∈ d.primeFactors, goodPrimeWeight r p := by
  let s := primeSieve_tuple S r positive prime large
  change s.selbergTerms d = _
  have hnonzero := (s.squarefree_of_dvd_prodPrimes hd).ne_zero
  have dense : s.nu d = ∏ p ∈ d.primeFactors, (r : ℝ)/p :=
    ArithmeticFunction.prodPrimeFactors_apply hnonzero
  rw [BoundingSieve.selbergTerms_apply, dense, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have np := Nat.prime_of_mem_primeFactors hp
  have hν : s.nu p = (r : ℝ)/p := by
    change ArithmeticFunction.prodPrimeFactors _ p = _
    rw [ArithmeticFunction.prodPrimeFactors_apply np.ne_zero, np.primeFactors, prod_singleton]
  rw [hν]
  have hp' : (0 : ℝ) < p := by exact_mod_cast np.pos
  have hgap := s.nu_lt_one_of_prime p np ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  rw [hν] at hgap
  have hsub : (p : ℝ) - r ≠ 0 := (sub_pos.mpr ((div_lt_one hp').mp hgap)).ne'
  have hpart : 1 - (r : ℝ)/p ≠ 0 := (sub_pos.mpr hgap).ne'
  unfold goodPrimeWeight
  field_simp [hp'.ne',hsub,hpart]

theorem primeSieve_tuple_denominator {S : Finset ℕ} {r y z : ℕ}
    (positive : 0 < r) (prime : ∀ p ∈ S, p.Prime) (large : ∀ p ∈ S, 2*r < p)
    (hy : 1 ≤ y) (hz : 1 < z)
    (selected : S ⊆ Nat.primesLE y) (levels : 8 * (r : ℝ) * Real.log y ≤ Real.log z) :
    let s := primeSieve_tuple S r positive prime large
    ((Real.log ((y : ℝ) + 1) /
      ∏ p ∈ Nat.primesLE y \ S, primeSieveEulerFactor p)^r) / 2 ≤
        ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms d := by
  classical
  let s := primeSieve_tuple S r positive prime large
  let f (T : Finset ℕ) := ∏ p ∈ T, p
  let D := s.prodPrimes.divisors.filter (· ≤ z)
  let Tset := S.powerset.filter fun T => f T ≤ z
  have hT (T : Finset ℕ) (hT : T ∈ Tset) : T ⊆ S := mem_powerset.mp (mem_filter.mp hT).1
  have hf (T : Finset ℕ) (h : T ∈ Tset) : f T ∈ D := by
    refine mem_filter.mpr ⟨mem_divisors.mpr ⟨?_,s.prodPrimes_ne_zero⟩,(mem_filter.mp h).2⟩
    exact prod_dvd_prod_of_subset _ _ _ (hT T h)
  have fFactors (T : Finset ℕ) (h : T ∈ Tset) : (f T).primeFactors = T :=
    Nat.primeFactors_prod (fun p hp => prime p (hT T h hp))
  have inj : Set.InjOn f (Tset : Set (Finset ℕ)) := by
    intro T hT U hU he
    simpa only [fFactors T hT, fFactors U hU] using congrArg Nat.primeFactors he
  have factors : ∀ T ∈ Tset, s.selbergTerms (f T) = ∏ p ∈ T, goodPrimeWeight r p := by
    intro T h
    rw [primeSieve_tuple_selbergTerm positive prime large (dvd_of_mem_divisors (mem_filter.mp (hf T h)).1),
      fFactors T h]
  change _ ≤ ∑ d ∈ D, s.selbergTerms d
  apply (primeSieve_product_bound hy hz S selected large levels).trans
  change (∑ T ∈ Tset, ∏ p ∈ T, goodPrimeWeight r p) ≤ _
  rw [sum_congr rfl (fun T hT => (factors T hT).symm), ← sum_image (fun T hT U hU => inj hT hU)]
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd => by
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hd
      exact hf T hT)
    (fun d hd _ => (s.selbergTerms_pos (dvd_of_mem_divisors (mem_filter.mp hd).1)).le)
