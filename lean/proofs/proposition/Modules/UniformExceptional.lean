import ExceptionalPrimes
import OffsetResidues

open Finset Nat

noncomputable def primeSieve_goodPrimes (y : ℕ) (offsets : Finset ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE y).filter fun p =>
    2*offsets.card < p ∧ ¬ p ∣ primeSieve_offsetDifferenceProduct offsets

theorem primeSieve_offsetProduct_le {W : ℕ} (hW : 1 ≤ W) (offsets : Finset ℕ)
    (hOffsets : ∀ a ∈ offsets, a ≤ W) :
    primeSieve_offsetDifferenceProduct offsets ≤ W^(offsets.card*offsets.card) := by
  classical
  unfold primeSieve_offsetDifferenceProduct
  rw [pow_mul, ← prod_const (s := offsets)]
  apply prod_le_prod
  intro a _
  let F := offsets.filter fun b => a < b
  change F.prod (fun b => b-a) ≤ W^offsets.card
  have inside : F.prod (fun b => b-a) ≤ F.prod (fun _ => W) := by
    apply prod_le_prod
    intro b hb
    exact (Nat.sub_le _ _).trans (hOffsets b (mem_filter.mp hb).1)
  rw [prod_const] at inside
  exact inside.trans (Nat.pow_le_pow_right hW (card_filter_le _ _))

theorem primeSieve_badPrimesBound {y W : ℕ} (hW : 1 ≤ W) (offsets : Finset ℕ)
    (hOffsets : ∀ a ∈ offsets, a ≤ W) (R : ℕ) (hR : offsets.card ≤ R) (K : ℕ) :
    (∏ p ∈ Nat.primesLE y \ primeSieve_goodPrimes y offsets, primeSieveEulerFactor p)^K ≤
      (((2 : ℝ)^K)^(2^K : ℕ) * ((2*R).factorial : ℕ)) * (W : ℝ)^(R*R) := by
  classical
  let bad := Nat.primesLE y \ primeSieve_goodPrimes y offsets
  let delta := (2*R).factorial * primeSieve_offsetDifferenceProduct offsets
  have hdelta : 0 < delta := Nat.mul_pos (Nat.factorial_pos _) (primeSieve_offsetDifferenceProduct_pos _)
  have prime (p : ℕ) (hp : p ∈ bad) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have divides (p : ℕ) (hp : p ∈ bad) : p ∣ delta := by
    obtain ⟨hpy,hp'⟩ := mem_sdiff.mp hp
    by_cases small : p ≤ 2 * offsets.card
    · have pd := Nat.dvd_factorial (prime p hp).pos (small.trans (Nat.mul_le_mul_left _ hR))
      exact pd.trans (dvd_mul_right _ _)
    · have hd : p ∣ primeSieve_offsetDifferenceProduct offsets := by
        by_contra h
        apply hp'
        exact mem_filter.mpr ⟨hpy,not_le.mp small,h⟩
      exact hd.trans (dvd_mul_left _ _)
  have hb := primeSieve_exceptional_product hdelta prime divides K
  refine hb.trans ?_
  have hSize : primeSieve_offsetDifferenceProduct offsets ≤ W^(R*R) :=
    (primeSieve_offsetProduct_le hW offsets hOffsets).trans
      (Nat.pow_le_pow_right hW (Nat.mul_le_mul hR hR))
  push_cast [delta]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hSize
