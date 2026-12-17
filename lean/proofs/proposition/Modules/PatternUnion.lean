import CountingReduction
import UniformExceptional
import TupleUpperBound

open Finset

noncomputable def primePatternCountSet (X : ℕ) (offsets : Finset ℕ) : Finset ℕ := by
  classical
  exact (range X).filter fun x => ∀ a ∈ offsets, (x+a).Prime

theorem primePattern_union_bound {ι : Type*} {W r X : ℕ}
    (choices : Finset ι) (offsets : ι → Finset ℕ) {B : ℝ}
    (sizes : ∀ i ∈ choices, (offsets i).card = r)
    (widths : ∀ i ∈ choices, offsets i ⊆ range (W+1))
    (bound : ∀ O : Finset ℕ, O.card = r → O ⊆ range (W+1) →
      ((primePatternCountSet X O).card : ℝ) ≤ B) :
    ((choices.biUnion (fun i => primePatternCountSet X (offsets i))).card : ℝ) ≤
      (choices.card : ℝ)*B := by
  classical
  have hcard := card_biUnion_le (s := choices) (t := fun i => primePatternCountSet X (offsets i))
  calc
    _ ≤ ∑ i ∈ choices, ((primePatternCountSet X (offsets i)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _i ∈ choices, B := sum_le_sum (fun i hi => bound _ (sizes i hi) (widths i hi))
    _ = _ := by simp

theorem erdos852_badStarts_uniform {X W : ℕ} (B3 B4 B5 : ℝ)
    (nn3 : 0 ≤ B3) (nn4 : 0 ≤ B4) (nn5 : 0 ≤ B5)
    (bound : ∀ O : Finset ℕ, O ⊆ range (W+1) →
      (O.card = 3 ∨ O.card = 4 ∨ O.card = 5) →
      ((primePatternCountSet X O).card : ℝ) ≤
        if O.card = 3 then B3 else if O.card = 4 then B4 else B5) :
    ((erdos852PatternStarts (Nat.nth Nat.Prime) W (range X)).card : ℝ) ≤
      ((W : ℝ)+1)^3*B5 + 2*((W : ℝ)+1)^2*B4 + ((W : ℝ)+1)*B3 := by
  classical
  let V := range (W+1)
  let O (a b q : ℕ) : Finset ℕ := {0,a,a+q,b,b+q}
  let valid (a b q : ℕ) := a < b ∧ b+q ≤ W ∧ 0 < q ∧ a+q ≤ b
  have width {a b q : ℕ} (h : valid a b q) : O a b q ⊆ V := by
    obtain ⟨ha,hb,hq,hab⟩ := h
    intro x hx
    simp only [O,mem_insert,mem_singleton] at hx
    apply mem_range.mpr
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  let I5 := (V ×ˢ (V ×ˢ V)).filter fun t =>
    valid t.1 t.2.1 t.2.2 ∧ t.1 ≠ 0 ∧ t.1+t.2.2 ≠ t.2.1
  let I4a := (V ×ˢ V).filter fun t => valid 0 t.1 t.2 ∧ t.2 ≠ t.1
  let I4b := (V ×ˢ V).filter fun t => valid t.1 (t.1+t.2) t.2 ∧ t.1 ≠ 0
  let I3 := V.filter fun q => valid 0 q q
  let U5 := I5.biUnion fun t => primePatternCountSet X (O t.1 t.2.1 t.2.2)
  let U4a := I4a.biUnion fun t => primePatternCountSet X (O 0 t.1 t.2)
  let U4b := I4b.biUnion fun t => primePatternCountSet X (O t.1 (t.1+t.2) t.2)
  let U3 := I3.biUnion fun q => primePatternCountSet X (O 0 q q)
  have upper5 : (U5.card : ℝ) ≤ ((W : ℝ)+1)^3*B5 := by
    have hI : (I5.card : ℝ) ≤ ((W : ℝ)+1)^3 := by
      have h := card_le_card (filter_subset (fun t => valid t.1 t.2.1 t.2.2 ∧ t.1 ≠ 0 ∧ t.1+t.2.2 ≠ t.2.1) (V ×ˢ (V ×ˢ V)))
      have h' : I5.card ≤ (W+1)*((W+1)*(W+1)) := by
        simpa only [card_product,card_range,V] using h
      exact_mod_cast (show I5.card ≤ (W+1)^3 by simpa [pow_succ,mul_assoc] using h')
    have sizes (t : ℕ × (ℕ × ℕ)) (ht : t ∈ I5) : (O t.1 t.2.1 t.2.2).card = 5 := by
      obtain ⟨⟨ha,hb,hq,ho⟩,h0,he⟩ := (mem_filter.mp ht).2
      dsimp only [O]
      rw [erdos852_pattern_card _ _ _ ha hq ho]
      simp [h0,he]
    apply (primePattern_union_bound I5 _ sizes (fun t ht => width (mem_filter.mp ht).2.1) ?_).trans
      (mul_le_mul_of_nonneg_right hI nn5)
    intro T hT hV
    simpa [hT] using bound T hV (Or.inr (Or.inr hT))
  have cardFour {I : Finset (ℕ × ℕ)} (h : I ⊆ V ×ˢ V) :
      (I.card : ℝ) ≤ ((W : ℝ)+1)^2 := by
    have h' := card_le_card h
    rw [card_product,show V.card = W+1 by simp [V]] at h'
    exact_mod_cast (show I.card ≤ (W+1)^2 by simpa [pow_two] using h')
  have upper4a : (U4a.card : ℝ) ≤ ((W : ℝ)+1)^2*B4 := by
    have sizes (t : ℕ × ℕ) (ht : t ∈ I4a) : (O 0 t.1 t.2).card = 4 := by
      obtain ⟨⟨ha,hb,hq,ho⟩,he⟩ := (mem_filter.mp ht).2
      dsimp only [O]
      rw [erdos852_pattern_card _ _ _ ha hq ho]
      simp [he]
    apply (primePattern_union_bound I4a _ sizes (fun t ht => width (mem_filter.mp ht).2.1) ?_).trans
      (mul_le_mul_of_nonneg_right (cardFour (filter_subset _ _)) nn4)
    intro T hT hV
    simpa [hT] using bound T hV (Or.inr (Or.inl hT))
  have upper4b : (U4b.card : ℝ) ≤ ((W : ℝ)+1)^2*B4 := by
    have sizes (t : ℕ × ℕ) (ht : t ∈ I4b) : (O t.1 (t.1+t.2) t.2).card = 4 := by
      obtain ⟨⟨ha,hb,hq,ho⟩,he⟩ := (mem_filter.mp ht).2
      dsimp only [O]
      rw [erdos852_pattern_card _ _ _ ha hq ho]
      simp [he]
    apply (primePattern_union_bound I4b _ sizes (fun t ht => width (mem_filter.mp ht).2.1) ?_).trans
      (mul_le_mul_of_nonneg_right (cardFour (filter_subset _ _)) nn4)
    intro T hT hV
    simpa [hT] using bound T hV (Or.inr (Or.inl hT))
  have upper3 : (U3.card : ℝ) ≤ ((W : ℝ)+1)*B3 := by
    have hI : (I3.card : ℝ) ≤ (W : ℝ)+1 := by
      have h := card_le_card (filter_subset (fun q => valid 0 q q) V)
      rw [show V.card = W+1 by simp [V]] at h
      exact_mod_cast h
    have sizes (q : ℕ) (hq : q ∈ I3) : (O 0 q q).card = 3 := by
      obtain ⟨ha,hb,hq,ho⟩ := (mem_filter.mp hq).2
      dsimp only [O]
      rw [erdos852_pattern_card _ _ _ ha hq ho]
      simp
    apply (primePattern_union_bound I3 _ sizes (fun q hq => width (mem_filter.mp hq).2) ?_).trans
      (mul_le_mul_of_nonneg_right hI nn3)
    intro T hT hV
    simpa [hT] using bound T hV (Or.inl hT)
  have cover : erdos852PatternStarts (Nat.nth Nat.Prime) W (range X) ⊆ U5 ∪ U4a ∪ U4b ∪ U3 := by
    intro x hx
    obtain ⟨hx,a,b,q,hab,hW,hq,ho,hpat⟩ := mem_filter.mp hx
    have hA : a ∈ V := mem_range.mpr (by omega)
    have hB : b ∈ V := mem_range.mpr (by omega)
    have hQ : q ∈ V := mem_range.mpr (by omega)
    have primes : x ∈ primePatternCountSet X (O a b q) :=
      mem_filter.mpr ⟨hx,erdos852_prime_pattern_is_prime hpat⟩
    simp only [mem_union]
    by_cases ha : a = 0
    · subst a
      by_cases hb : q = b
      · subst b
        exact Or.inr (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hQ,hab,hW,hq,ho⟩,primes⟩)
      · exact Or.inl (Or.inl (Or.inr (mem_biUnion.mpr
          ⟨(b,q),mem_filter.mpr ⟨mem_product.mpr ⟨hB,hQ⟩,⟨hab,hW,hq,ho⟩,hb⟩,primes⟩)))
    · by_cases hb : a+q = b
      · subst b
        exact Or.inl (Or.inr (mem_biUnion.mpr
          ⟨(a,q),mem_filter.mpr ⟨mem_product.mpr ⟨hA,hQ⟩,⟨hab,hW,hq,ho⟩,ha⟩,primes⟩))
      · exact Or.inl (Or.inl (Or.inl (mem_biUnion.mpr
          ⟨(a,b,q),mem_filter.mpr ⟨mem_product.mpr ⟨hA,mem_product.mpr ⟨hB,hQ⟩⟩,
            ⟨hab,hW,hq,ho⟩,ha,hb⟩,primes⟩)))
  have hCount : (erdos852PatternStarts (Nat.nth Nat.Prime) W (range X)).card ≤
      U5.card + U4a.card + U4b.card + U3.card := by
    refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _
  have hCount' : ((erdos852PatternStarts (Nat.nth Nat.Prime) W (range X)).card : ℝ) ≤
      (U5.card : ℝ) + U4a.card + U4b.card + U3.card := by exact_mod_cast hCount
  linarith only [hCount',upper3,upper4a,upper4b,upper5]
