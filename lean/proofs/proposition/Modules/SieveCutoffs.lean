import UniformTuple

theorem primeSieve_choose_cutoffs {x : ℝ} (hx : 0 < x) (hL : 200 ≤ Real.log x) :
    ∃ y z : ℕ,
      1 ≤ y ∧ 1 < z ∧ Real.log x/600 ≤ Real.log ((y : ℝ)+1) ∧
      40 * Real.log y ≤ Real.log z ∧
      (y : ℝ)+1+(z : ℝ)^6 ≤ 3*x^(1/2 : ℝ) := by
  let L := Real.log x
  let y := ⌊Real.exp (L/600)⌋₊
  let z := ⌊Real.exp (L/12)⌋₊
  have Lpos : 0 < L := by linarith
  have yLow : 1 ≤ y :=
    (Nat.le_floor_iff (Real.exp_nonneg _)).mpr (by
      exact_mod_cast Real.one_le_exp (show 0 ≤ L/600 by positivity))
  have zLarge : Real.exp (L/13) + 1 ≤ Real.exp (L/12) := by
    have he : 1 ≤ Real.exp (L/13) := Real.one_le_exp (by positivity)
    have ht : (2 : ℝ) ≤ Real.exp (L/156) := by
      have h := Real.add_one_le_exp (L/156)
      linarith
    calc
      _ ≤ Real.exp (L/13) * 2 := by linarith
      _ ≤ Real.exp (L/13) * Real.exp (L/156) :=
        mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hZ : Real.exp (L/13) ≤ (z : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.exp (L/12))
    linarith
  have zLow : 1 < z := by
    have hExpGt : 1 < Real.exp (L/13) := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by positivity)
    have h := hExpGt.trans_le hZ
    exact_mod_cast h
  have yLog : L/600 ≤ Real.log ((y : ℝ)+1) := by
    have he := Nat.lt_floor_add_one (Real.exp (L/600))
    have h := Real.log_le_log (Real.exp_pos _) he.le
    rwa [Real.log_exp] at h
  have yUp : (y : ℝ) ≤ Real.exp (L/600) := Nat.floor_le (Real.exp_nonneg _)
  have zUp : (z : ℝ) ≤ Real.exp (L/12) := Nat.floor_le (Real.exp_nonneg _)
  have zBin : (z : ℝ)^6 ≤ Real.exp (L/2) := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg z : (0 : ℝ) ≤ z) zUp 6
    rw [← Real.exp_nat_mul] at hp
    exact hp.trans_eq (by congr 1; ring)
  have yBin : (y : ℝ) ≤ Real.exp (L/2) :=
    yUp.trans (Real.exp_le_exp.mpr (by linarith))
  have oneBin : 1 ≤ Real.exp (L/2) := Real.one_le_exp (by positivity)
  have hExp : Real.exp (L/2) = x^(1/2 : ℝ) := by
    rw [Real.rpow_def_of_pos hx]
    congr 1
    dsimp [L]
    ring
  have yLogUp : Real.log y ≤ L/600 := by
    have h := Real.log_le_log (by exact_mod_cast yLow : (0 : ℝ) < y) yUp
    rwa [Real.log_exp] at h
  have zLog : L/13 ≤ Real.log z := by
    have h := Real.log_le_log (Real.exp_pos _) hZ
    rwa [Real.log_exp] at h
  refine ⟨y,z,yLow,zLow,yLog,by linarith,?_⟩
  linarith only [zBin,yBin,oneBin,hExp]
