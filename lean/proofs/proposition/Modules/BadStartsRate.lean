import SieveCutoffs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter Asymptotics

theorem erdos852_bad_rate_fixed {X W : ℕ} {A : ℝ} (hx : 0 < X)
    (hL : 200 ≤ Real.log (X : ℝ)) (hW : 1 ≤ W) (hA : 1 ≤ A)
    (width : (W : ℝ)+1 ≤ A*(Real.log (X : ℝ))^(11/10 : ℝ))
    (width2 : (W : ℝ) ≤ (Real.log (X : ℝ))^2) :
    let L := Real.log (X : ℝ)
    ((erdos852PatternStarts (Nat.nth Nat.Prime) W (range X)).card : ℝ) ≤
      (12*A^3) * ((X : ℝ)^(1/2 : ℝ)*L^4) +
      (8*(600*primePatternC)^5*A^3) * ((X : ℝ)/L^(7/5 : ℝ)) := by
  let L := Real.log (X : ℝ)
  let x := (X : ℝ)
  let C := 2*(600*primePatternC)^5
  let B (r : ℕ) := 3*x^(1/2 : ℝ) + C*(x * L^(1/4 : ℝ) / L^r)
  have xPos : 0 < x := by dsimp [x]; exact_mod_cast hx
  have L1 : 1 ≤ L := by linarith
  have Lpos : 0 < L := by linarith
  have Cnn : 0 ≤ C := by
    have h : 0 ≤ primePatternC := zero_le_one.trans primePatternC_ge_one
    unfold C
    positivity
  have xnn := xPos.le
  have Lnn := Lpos.le
  have Bnn (r : ℕ) : 0 ≤ B r := by unfold B; positivity
  obtain ⟨y,z,hy,hz,hylog,hlevel,cutoff⟩ := primeSieve_choose_cutoffs xPos hL
  have oneBound (O : Finset ℕ) (hO : O ⊆ range (W+1))
      (size : O.card = 3 ∨ O.card = 4 ∨ O.card = 5) :
      ((primePatternCountSet X O).card : ℝ) ≤
        if O.card = 3 then B 3 else if O.card = 4 then B 4 else B 5 := by
    have h := primePattern_uniform_bound (X := X) L1 hW width2 hy hz hylog hlevel O hO
      (by omega) (by omega)
    have hB : ((primePatternCountSet X O).card : ℝ) ≤ B O.card := by
      change _ ≤ 3*x^(1/2 : ℝ) + C*(x * L^(1/4 : ℝ) / L^O.card)
      change _ ≤ (y : ℝ)+1+(z : ℝ)^6 + C*(x * L^(1/4 : ℝ) / L^O.card) at h
      exact h.trans (add_le_add_left cutoff _)
    rcases size with hh | hh | hh <;> simpa [hh] using hB
  have hbad := erdos852_badStarts_uniform (B 3) (B 4) (B 5) (Bnn _) (Bnn _) (Bnn _) oneBound
  have part (k : ℕ) (hk : k ≤ 3) :
      ((W : ℝ)+1)^k * B (k+2) ≤
        (3*A^3)*(x^(1/2 : ℝ)*L^4) + C*A^3*(x/L^(7/5 : ℝ)) := by
    let e := (11/10 : ℝ)*(k : ℝ)
    have hwidth : ((W : ℝ)+1)^k ≤ A^3*L^e := by
      have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (W : ℝ)+1) width k
      rw [mul_pow,← Real.rpow_natCast (L^((11:ℝ)/10)) k,← Real.rpow_mul Lpos.le] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hk) (by positivity))
    have kle : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    have hEp : L^e ≤ L^4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le L1 (by dsimp [e]; linarith)
    have hStep : L^e * L^(1/4 : ℝ) * L^(7/5 : ℝ) ≤ L^(k+2) := by
      rw [← Real.rpow_add Lpos,← Real.rpow_add Lpos,← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le L1
      push_cast
      dsimp [e]
      linarith
    have inv : L^e * L^(1/4 : ℝ) / L^(k+2) ≤ (L^(7/5 : ℝ))⁻¹ := by
      rw [inv_eq_one_div,div_le_div_iff₀ (pow_pos Lpos _) (Real.rpow_pos_of_pos Lpos _),one_mul]
      exact hStep
    have first : A^3*L^e * (3*x^(1/2 : ℝ)) ≤ (3*A^3)*(x^(1/2 : ℝ)*L^4) := by
      have h := mul_le_mul_of_nonneg_left hEp (by positivity : 0 ≤ 3*A^3*x^(1/2 : ℝ))
      convert h using 1 <;> ring
    have second : A^3*L^e * (C*(x*L^(1/4 : ℝ)/L^(k+2))) ≤ C*A^3*(x/L^(7/5 : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left inv (by positivity : 0 ≤ C*A^3*x)
      convert h using 1 <;> simp only [div_eq_mul_inv] <;> ring
    refine (mul_le_mul_of_nonneg_right hwidth (Bnn _)).trans ?_
    dsimp only [B]
    rw [mul_add]
    exact add_le_add first second
  have h3 := part 1 (by decide)
  have h4 := part 2 (by decide)
  have h5 := part 3 (by decide)
  simp only [pow_one] at h3
  change _ ≤ (12*A^3)*(x^(1/2 : ℝ)*L^4) + (8*(600*primePatternC)^5*A^3)*(x/L^(7/5 : ℝ))
  dsimp only [C] at h3 h4 h5
  linarith only [hbad,h3,h4,h5]

theorem erdos852_bad_rate_eventually {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℕ, 1 ≤ W →
      (W : ℝ)+1 ≤ A*(Real.log (X : ℝ))^(11/10 : ℝ) →
      (W : ℝ) ≤ (Real.log (X : ℝ))^2 →
      ((erdos852PatternStarts (Nat.nth Nat.Prime) W (range X)).card : ℝ) ≤
        ε*((X : ℝ)/Real.log (X : ℝ)) := by
  let C₁ := 12*A^3
  let C₂ := 8*(600*primePatternC)^5*A^3
  have hApos : 0 < A := by linarith
  have hC : 0 < primePatternC := zero_lt_one.trans_le primePatternC_ge_one
  have c₁Pos : 0 < C₁ := by dsimp [C₁]; positivity
  have c₂Pos : 0 < C₂ := by dsimp [C₂]; positivity
  have tCast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tCast
  have tLogPow : Tendsto (fun X : ℕ => (Real.log (X : ℝ))^(2/5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).comp tLog
  have logPower : ∀ᶠ X : ℕ in atTop, 2*C₂/ε ≤ (Real.log (X : ℝ))^(2/5 : ℝ) :=
    tLogPow.eventually (eventually_ge_atTop _)
  have errorTerm := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (by norm_num : (0 : ℝ) < 1/2)).def (show 0 < ε/(2*C₁) by positivity)
  have errorTermNat := tCast.eventually errorTerm
  filter_upwards [eventually_gt_atTop (0 : ℕ),tLog.eventually (eventually_ge_atTop 200),
    logPower,errorTermNat] with X hX hL hsmall herr
  let L := Real.log (X : ℝ)
  let x := (X : ℝ)
  have Lpos : 0 < L := by linarith
  have hLnonneg : 0 ≤ L := Lpos.le
  have xPos : 0 < x := by dsimp [x]; exact_mod_cast hX
  intro W hW hwidth hwidth2
  have hbad := erdos852_bad_rate_fixed hX hL hW hA hwidth hwidth2
  change _ ≤ C₁*(x^(1/2 : ℝ)*L^4) + C₂*(x/L^(7/5 : ℝ)) at hbad
  change 2*C₂/ε ≤ L^(2/5 : ℝ) at hsmall
  change ‖L^(5:ℝ)‖ ≤ (ε/(2*C₁))*‖x^(1/2 : ℝ)‖ at herr
  have herr' : L^5 ≤ (ε/(2*C₁))*x^(1/2 : ℝ) := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ L^(5:ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ x^(1/2 : ℝ))] at herr
    simpa only [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using herr
  have hfirst : C₁*(x^(1/2 : ℝ)*L^4) ≤ ε/2*(x/L) := by
    have h := mul_le_mul_of_nonneg_left herr' (show 0 ≤ 2*C₁*x^(1/2 : ℝ) by positivity)
    have hxpow : (x^(1/2 : ℝ))^2 = x := by
      rw [← Real.rpow_natCast,← Real.rpow_mul xPos.le]
      norm_num
    have h₁ : 2*C₁*x^(1/2 : ℝ)*((ε/(2*C₁))*x^(1/2 : ℝ)) = ε*x := by
      calc
        _ = ε*(x^(1/2 : ℝ))^2 := by field_simp [c₁Pos.ne']
        _ = _ := by rw [hxpow]
    rw [h₁] at h
    rw [show ε/2*(x/L) = (ε*x)/(2*L) by ring]
    apply (le_div_iff₀ (by positivity : 0 < 2*L)).mpr
    convert h using 1
    ring
  have hsecond : C₂*(x/L^(7/5 : ℝ)) ≤ ε/2*(x/L) := by
    have h := (div_le_iff₀ hε).mp hsmall
    have hLpow : L^(7/5 : ℝ) = L^(2/5 : ℝ)*L := by
      calc
        _ = L^((2/5 : ℝ)+1) := by norm_num
        _ = L^(2/5 : ℝ)*L := by rw [Real.rpow_add Lpos, Real.rpow_one]
    rw [show C₂*(x/L^(7/5 : ℝ)) = (C₂*x)/L^(7/5 : ℝ) by ring,
      show ε/2*(x/L) = (ε*x)/(2*L) by ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ x*L by positivity)
    rw [hLpow]
    convert hh using 1 <;> ring
  exact hbad.trans (by linarith only [hfirst,hsecond])
