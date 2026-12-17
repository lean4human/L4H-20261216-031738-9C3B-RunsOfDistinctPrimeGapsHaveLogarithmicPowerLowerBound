import ShortBlocks

noncomputable def erdos852PatternStarts (p : ℕ → ℕ) (y : ℕ) (bases : Finset ℕ) : Finset ℕ := by
  classical
  exact bases.filter fun m => ∃ a b q : ℕ, a < b ∧ b+q ≤ y ∧ 0 < q ∧ a+q ≤ b ∧
    erdos852PrimePattern p m {0,a,a+q,b,b+q}

theorem erdos852_good_run_of_counts (p : ℕ → ℕ) (mono : StrictMono p) (m h y : ℕ)
    (hm : h ≤ m) (longBound badBound : ℕ)
    (spanLimit : h * (p m - p 0) < (longBound+1)*(y+1))
    (patternLimit : (erdos852PatternStarts p y (Finset.range (p m+1))).card ≤ badBound)
    (enough : longBound + badBound < m-h+1) :
    ∃ n ∈ Finset.range (m-h+1), erdos852Short p n h y ∧
      Set.InjOn (erdos852Gap p) (Set.Ico n (n+h)) := by
  classical
  let indices := Finset.range (m-h+1)
  let long := indices.filter fun n => y < p (n+h)-p n
  let short := indices.filter fun n => erdos852Short p n h y
  let bad := short.filter fun n => ¬ Set.InjOn (erdos852Gap p) (Set.Ico n (n+h))
  have countLong : long.card ≤ longBound := by
    have hm' := erdos852_long_block_count p mono.monotone m h y hm
    by_contra! hlt
    have hp := Nat.mul_le_mul_right (y+1) (Nat.succ_le_of_lt hlt)
    change (longBound+1)*(y+1) ≤ long.card * (y+1) at hp
    change long.card * (y+1) ≤ h * (p m - p 0) at hm'
    exact (not_lt_of_ge (hp.trans hm')) spanLimit
  have countBad : bad.card ≤ badBound := by
    have hs : bad.image p ⊆ erdos852PatternStarts p y (Finset.range (p m+1)) := by
      intro v hv
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hn',hbad⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn0,hs⟩ := Finset.mem_filter.mp hn'
      have nlt := Finset.mem_range.mp hn0
      have hnm : n ≤ m := by omega
      unfold erdos852PatternStarts
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (mono.monotone hnm)),
        erdos852_repeated_offsets p mono hs hbad⟩
    have hc := (Finset.card_le_card hs).trans patternLimit
    rwa [Finset.card_image_of_injective _ mono.injective] at hc
  have partition : short.card + long.card = m-h+1 := by
    have h := Finset.card_filter_add_card_filter_not (s := indices) (fun n => erdos852Short p n h y)
    simpa only [erdos852Short,not_le,Finset.card_range,short,long,indices] using h
  have notAll : ¬ ∀ n ∈ short, ¬ Set.InjOn (erdos852Gap p) (Set.Ico n (n+h)) := by
    intro allBad
    have hEq : bad = short := Finset.filter_true_of_mem allBad
    rw [hEq] at countBad
    omega
  push Not at notAll
  obtain ⟨n,hn,hgood⟩ := notAll
  exact ⟨n,(Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2,hgood⟩

theorem erdos852_prime_pattern_is_prime {m : ℕ} {offsets : Finset ℕ}
    (witness : erdos852PrimePattern (Nat.nth Nat.Prime) m offsets) :
    ∀ a ∈ offsets, (m+a).Prime := by
  intro a ha
  obtain ⟨i,hi⟩ := witness a ha
  exact hi ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
