import CollisionWitness

theorem erdos852_gap_sum (p : ℕ → ℕ) (mono : Monotone p) (a h : ℕ) :
    (∑ j ∈ Finset.range h, erdos852Gap p (a+j)) = p (a+h) - p a := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ,ih]
    have ha : p a ≤ p (a+h) := mono (by omega)
    have hb : p (a+h) ≤ p (a+(h+1)) := mono (by omega)
    unfold erdos852Gap
    rw [show a+h+1 = a+(h+1) by omega]
    omega

theorem erdos852_total_span (p : ℕ → ℕ) (mono : Monotone p) (m h : ℕ) (hm : h ≤ m) :
    (∑ n ∈ Finset.range (m-h+1), (p (n+h)-p n)) ≤ h * (p m - p 0) := by
  calc
    _ = ∑ n ∈ Finset.range (m-h+1), ∑ j ∈ Finset.range h, erdos852Gap p (n+j) := by
      simp_rw [erdos852_gap_sum p mono]
    _ = ∑ j ∈ Finset.range h, ∑ n ∈ Finset.range (m-h+1), erdos852Gap p (n+j) :=
      Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range h, (p m - p 0) := by
      apply Finset.sum_le_sum
      intro j hj
      have hle : (Finset.range (m-h+1)).image (· + j) ⊆ Finset.range m := by
        intro a ha
        obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha
        have hj := Finset.mem_range.mp hj
        have hn := Finset.mem_range.mp hn
        exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (· + j) (Finset.range (m-h+1) : Set ℕ) :=
        by
          intro a ha b hb hab
          exact Nat.add_right_cancel hab
      rw [← Finset.sum_image hinj]
      have bound := Finset.sum_le_sum_of_subset (f := erdos852Gap p) hle
      have total := erdos852_gap_sum p mono 0 m
      simp only [Nat.zero_add] at total
      rwa [total] at bound
    _ = _ := by simp

theorem erdos852_long_block_count (p : ℕ → ℕ) (mono : Monotone p) (m h y : ℕ) (hm : h ≤ m) :
    ((Finset.range (m-h+1)).filter fun n => y < p (n+h)-p n).card * (y+1) ≤
      h * (p m - p 0) := by
  let long := (Finset.range (m-h+1)).filter fun n => y < p (n+h)-p n
  have hs : long ⊆ Finset.range (m-h+1) := Finset.filter_subset _ _
  calc
    _ = ∑ _n ∈ long, (y+1) := by simp [long]
    _ ≤ ∑ n ∈ long, (p (n+h)-p n) := by
      apply Finset.sum_le_sum
      exact fun n hn => Nat.succ_le_of_lt (Finset.mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Finset.range (m-h+1), (p (n+h)-p n) := Finset.sum_le_sum_of_subset hs
    _ ≤ _ := erdos852_total_span p mono m h hm
