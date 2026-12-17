import Mathlib.Tactic

open Finset

theorem primeSieve_block_residue_card {m r : ℕ} (hm : 0 < m) (hr : r < m) (q : ℕ) :
    ((range (m*q)).filter (fun n => n % m = r)).card = q := by
  classical
  let f (k : ℕ) := m*k+r
  have hdiv (k : ℕ) : f k / m = k := by
    dsimp [f]
    rw [Nat.mul_add_div hm]
    simp [Nat.div_eq_of_lt hr]
  have hmod (k : ℕ) : f k % m = r := by
    simp [f, Nat.add_mod, Nat.mod_eq_of_lt hr]
  have he : (range (m*q)).filter (fun n => n % m = r) = (range q).image f := by
    ext n
    constructor
    · intro hn
      obtain ⟨hlt, hrs⟩ := mem_filter.mp hn
      have hlt' := mem_range.mp hlt
      have hkey : n / m < q := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hlt')
      have hn' := Nat.mod_add_div n m
      exact mem_image.mpr ⟨n/m, mem_range.mpr hkey, by simpa [f, Nat.add_comm, hrs] using hn'⟩
    · intro hn
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
      have hk' := mem_range.mp hk
      have hlt : m*k+r < m*q := by
        have step := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hk')
        rw [Nat.mul_succ] at step
        omega
      exact mem_filter.mpr ⟨mem_range.mpr hlt, hmod _⟩
  rw [he, card_image_of_injective, card_range]
  intro i j h
  exact (hdiv i).symm.trans ((congrArg (fun n => n/m) h).trans (hdiv j))

theorem primeSieve_residue_count_error {m r : ℕ} (hm : 0 < m) (hr : r < m) (X : ℕ) :
    |(((range X).filter fun n => n % m = r).card : ℝ) - (X : ℝ)/m| ≤ 1 := by
  classical
  let q := X/m
  let c := ((range X).filter fun n => n % m = r).card
  have low : m*q ≤ X := Nat.mul_div_le X m
  have high : X ≤ m*(q+1) := by
    unfold q
    have h := Nat.mod_add_div X m
    have h' := Nat.mod_lt X hm
    rw [Nat.mul_succ]
    omega
  have cLow : q ≤ c := by
    rw [← primeSieve_block_residue_card hm hr q]
    apply card_le_card
    exact filter_subset_filter _ (range_mono low)
  have cHigh : c ≤ q+1 := by
    rw [← primeSieve_block_residue_card hm hr (q+1)]
    apply card_le_card
    exact filter_subset_filter _ (range_mono high)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have qLow : (q : ℝ) ≤ (X : ℝ)/m :=
    (le_div_iff₀ hm').mpr (by exact_mod_cast (Nat.mul_comm m q ▸ low : q*m ≤ X))
  have qHigh : (X : ℝ)/m ≤ (q : ℝ)+1 :=
    (div_le_iff₀ hm').mpr (by
      have le' : X ≤ (q+1)*m := by simpa only [Nat.mul_comm] using high
      exact_mod_cast le')
  apply abs_le.mpr
  have hLow : (q : ℝ) ≤ c := by exact_mod_cast cLow
  have hHigh : (c : ℝ) ≤ (q : ℝ)+1 := by exact_mod_cast cHigh
  change -(1 : ℝ) ≤ (c : ℝ) - (X : ℝ)/m ∧ (c : ℝ) - (X : ℝ)/m ≤ 1
  constructor <;> linarith

theorem primeSieve_residue_set_error {m : ℕ} (hm : 0 < m)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r < m) (X : ℕ) :
    |(((range X).filter fun n => n % m ∈ R).card : ℝ) - (X : ℝ) * (R.card : ℝ)/m| ≤
      (R.card : ℝ) := by
  classical
  let C := (range X).filter fun n => n % m ∈ R
  let fiber (r : ℕ) := (range X).filter fun n => n % m = r
  have hcard : C.card = ∑ r ∈ R, (fiber r).card := by
    rw [card_eq_sum_card_fiberwise (s := C) (t := R) (f := fun n => n % m)
      (fun n hn => (mem_filter.mp hn).2)]
    apply sum_congr rfl
    intro r hr
    congr 1
    ext n
    simp only [C,fiber,mem_filter,and_assoc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.2 ▸ hr,h.2⟩⟩
  have hDiff :
      (C.card : ℝ) - (X : ℝ) * (R.card : ℝ)/m =
        ∑ r ∈ R, (((fiber r).card : ℝ)-(X : ℝ)/m) := by
    rw [hcard, Nat.cast_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  change |(C.card : ℝ) - (X : ℝ) * (R.card : ℝ)/m| ≤ (R.card : ℝ)
  rw [hDiff]
  calc
    _ ≤ ∑ r ∈ R, |((fiber r).card : ℝ)-(X : ℝ)/m| := by
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) :=
      sum_le_sum (fun r hr => primeSieve_residue_count_error hm (hR r hr) X)
    _ = _ := by simp
