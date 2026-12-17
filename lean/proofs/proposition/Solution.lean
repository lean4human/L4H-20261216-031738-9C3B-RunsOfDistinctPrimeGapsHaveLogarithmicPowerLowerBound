-- trureturing-ref: c67f8f160f3b61127279270d3b8217829538dc55
import Target
import CountingReduction
import BadStartsRate
import NthPrimeBound

open Finset Filter Asymptotics

theorem erdos852_of_eventual_counts (c : ℝ) (hc : 0 < c)
    (bounds :
      ∀ᶠ m : ℕ in atTop, ∃ h y longBound badBound : ℕ,
        h ≤ m ∧ 0 < h ∧ (Real.log ((m : ℝ)+1))^c < (h : ℝ) ∧
          h * (Nat.nth Nat.Prime m - Nat.nth Nat.Prime 0) < (longBound+1)*(y+1) ∧
          (erdos852PatternStarts (Nat.nth Nat.Prime) y
            (Finset.range (Nat.nth Nat.Prime m+1))).card ≤ badBound ∧
          longBound + badBound < m-h+1) :
    wishpool_target_prop := by
  refine ⟨c,hc,?_⟩
  obtain ⟨m₀,hm₀⟩ := Filter.eventually_atTop.mp bounds
  filter_upwards [eventually_ge_atTop ((max m₀ 1 : ℕ) : ℝ)] with x hx
  let m := ⌊x⌋₊
  have hxpos : 0 < x := by
    have : (1 : ℝ) ≤ (max m₀ 1 : ℕ) := by exact_mod_cast Nat.le_max_right m₀ 1
    linarith
  have hm : m₀ ≤ m := by
    apply (Nat.le_floor_iff hxpos.le).mpr
    exact (by exact_mod_cast Nat.le_max_left m₀ 1 : (m₀ : ℝ) ≤ (max m₀ 1 : ℕ)).trans hx
  obtain ⟨h,y,L,B,hl,hpos,hbig,h1,h2,h3⟩ := hm₀ m hm
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨n,hn,_,avoid⟩ := erdos852_good_run_of_counts (Nat.nth Nat.Prime) mono m h y hl L B h1 h2 h3
  have hn' := Finset.mem_range.mp hn
  have lt : n < m := by omega
  refine ⟨n,h,lt_of_lt_of_le (by exact_mod_cast lt) (Nat.floor_le hxpos.le),?_ ,avoid⟩
  have hfloor : x < (m : ℝ)+1 := Nat.lt_floor_add_one x
  have log_le := Real.log_le_log hxpos hfloor.le
  exact (Real.rpow_le_rpow (Real.log_nonneg (by
    have : (1 : ℝ) ≤ (max m₀ 1 : ℕ) := by exact_mod_cast Nat.le_max_right m₀ 1
    exact this.trans hx)) log_le hc.le).trans_lt hbig

theorem wishpool_solution : wishpool_target_prop := by
  apply erdos852_of_eventual_counts (1/20 : ℝ) (by norm_num)
  let P := erdos852PrimeConstant
  let A := 16*P+1
  let ε := 1/(8*P)
  let X (m : ℕ) := Nat.nth Nat.Prime m+1
  have hP : 1 ≤ P := erdos852PrimeConstant_ge_one
  have hPpos : 0 < P := by linarith
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hε : 0 < ε := by dsimp [ε]; positivity
  have tX : Tendsto X atTop atTop := erdos852_nth_prime_tendsto
  have tx : Tendsto (fun m => (X m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tX
  have tL : Tendsto (fun m => Real.log (X m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tx
  have tLower : Tendsto (fun m => (Real.log (X m : ℝ))^(1/20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/20)).comp tL
  have tWidth : Tendsto (fun m => (Real.log (X m : ℝ))^(9/10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/10)).comp tL
  have hbound := tx.eventually ((isLittleO_log_rpow_rpow_atTop (11/10 : ℝ)
    (by norm_num : (0 : ℝ) < 1)).def hε)
  have hBad := tX.eventually (erdos852_bad_rate_eventually hA hε)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    tL.eventually (eventually_ge_atTop (200 : ℝ)),
    tLower.eventually (eventually_ge_atTop (2 : ℝ)),
    tWidth.eventually (eventually_ge_atTop A),
    hbound,hBad,erdos852_nth_prime_bound] with m hm logBig lower widthPower hGrowth hBad primeLimit
  let p := Nat.nth Nat.Prime m
  let x := (X m : ℝ)
  let L := Real.log x
  let H := ⌊L^(1/10 : ℝ)⌋₊
  let W := ⌊16*P*(H : ℝ)*L⌋₊
  let B := (erdos852PatternStarts (Nat.nth Nat.Prime) W (range (X m))).card
  have hL : 1 ≤ L := by dsimp only [L,x]; linarith
  have hLpos : 0 < L := by linarith
  have hX : m+1 ≤ X m := by
    have h := Nat.add_two_le_nth_prime m
    dsimp [X]
    omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hX' : (m : ℝ)+1 ≤ x := by
    change (m : ℝ)+1 ≤ (X m : ℝ)
    exact_mod_cast hX
  have hx : 0 < x := by linarith
  have pUpper : x ≤ P*L*(m : ℝ) := by
    simpa only [x,X,Nat.cast_add,Nat.cast_one,L,P] using primeLimit
  have prog : x/L ≤ P*(m : ℝ) := by
    apply (div_le_iff₀ hLpos).mpr
    convert pUpper using 1
    ring
  have hsqrt : (L^(1/20 : ℝ))^2 = L^(1/10 : ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hLpos.le]
    norm_num
  have hLower : L^(1/20 : ℝ) < (H : ℝ) := by
    change 2 ≤ L^(1/20 : ℝ) at lower
    have hLarger : L^(1/20 : ℝ)+1 ≤ L^(1/10 : ℝ) := by
      rw [← hsqrt]
      have hprod : 0 ≤ (L^(1/20 : ℝ))*(L^(1/20 : ℝ)-2) := by positivity
      nlinarith only [lower,hprod]
    have hFloor := Nat.lt_floor_add_one (L^(1/10 : ℝ))
    change L^(1/10 : ℝ) < (H : ℝ)+1 at hFloor
    linarith
  have HposReal : 0 < (H : ℝ) := lt_of_lt_of_le (by positivity) hLower.le
  have Hpos : 0 < H := by exact_mod_cast HposReal
  have hHmax : (H : ℝ) ≤ L^(1/10 : ℝ) := Nat.floor_le (by positivity)
  have growth : L^(11/10 : ℝ) ≤ ε*x := by
    change ‖L^(11/10 : ℝ)‖ ≤ ε*‖x^(1 : ℝ)‖ at hGrowth
    simpa only [Real.norm_eq_abs,Real.rpow_one,abs_of_pos hx,
      abs_of_nonneg (by positivity : 0 ≤ L^(11/10 : ℝ))] using hGrowth
  have hCombine : L^(1/10 : ℝ)*L = L^(11/10 : ℝ) := by
    calc
      _ = L^(1/10 : ℝ)*L^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hLpos]; norm_num
  have HsmallR : (H : ℝ) ≤ (m : ℝ)/8 := by
    have hLsmall : (H : ℝ)*L ≤ ε*x := by
      apply (mul_le_mul_of_nonneg_right hHmax hLpos.le).trans
      rwa [hCombine]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    have hh := mul_le_mul_of_nonneg_left pUpper hε.le
    have hh' : ε * (P*L*(m : ℝ)) = L*((m : ℝ)/8) := by
      dsimp [ε]
      field_simp [hPpos.ne']
    rw [hh'] at hh
    have step := hLsmall.trans hh
    have conv : (H : ℝ)*L = L * (H : ℝ) := mul_comm _ _
    rw [conv] at step
    have := (le_of_mul_le_mul_left step hLpos)
    linarith
  have Hsmall : 8*H ≤ m := by
    have h : (8 : ℝ)*(H : ℝ) ≤ m := by linarith
    exact_mod_cast h
  have hWpre : 1 ≤ 16*P*(H : ℝ)*L := by
    have h16 : (1 : ℝ) ≤ 16*P := by linarith
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast Hpos
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h16 hH1) hL
  have hW : 1 ≤ W := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hWpre)
  have Wup : (W : ℝ) ≤ 16*P*(H : ℝ)*L := Nat.floor_le (by positivity)
  have Wsucc : 16*P*(H : ℝ)*L < (W : ℝ)+1 := Nat.lt_floor_add_one _
  have Wwidth : (W : ℝ)+1 ≤ A*L^(11/10 : ℝ) := by
    have h₁ : (W : ℝ) ≤ (16*P)*L^(11/10 : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHmax hLpos.le)
        (show 0 ≤ 16*P by positivity)
      rw [hCombine] at hh
      exact Wup.trans (by simpa only [mul_assoc] using hh)
    have hpow := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 11/10)
    dsimp only [A]
    linarith only [h₁,hpow,show (16*P+1)*L^(11/10 : ℝ) =
      (16*P)*L^(11/10 : ℝ)+L^(11/10 : ℝ) by ring]
  have Wwidth2 : (W : ℝ) ≤ L^2 := by
    change A ≤ L^(9/10 : ℝ) at widthPower
    have h := mul_le_mul_of_nonneg_right widthPower (by positivity : 0 ≤ L^(11/10 : ℝ))
    rw [← Real.rpow_add hLpos] at h
    have ep : (9/10 : ℝ)+11/10 = (2 : ℕ) := by norm_num
    rw [ep,Real.rpow_natCast] at h
    linarith only [Wwidth,h]
  have bBound : (B : ℝ) ≤ (m : ℝ)/8 := by
    have hxB := hBad W hW Wwidth Wwidth2
    change (B : ℝ) ≤ ε*(x/L) at hxB
    apply hxB.trans ((mul_le_mul_of_nonneg_left prog hε.le).trans_eq ?_)
    dsimp [ε]
    field_simp [hPpos.ne']
  have bBoundNat : 8*B ≤ m := by
    have h : (8 : ℝ)*(B : ℝ) ≤ m := by linarith
    exact_mod_cast h
  refine ⟨H,W,m/8,B,by omega,Hpos,?_,?_,le_rfl,by omega⟩
  · have hLog := Real.log_le_log (by linarith : 0 < (m : ℝ)+1) hX'
    exact (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hLog (by norm_num)).trans_lt hLower
  · have prem : (m : ℝ)/8 < (⌊(m : ℝ)/8⌋₊ : ℝ)+1 := Nat.lt_floor_add_one _
    have divEq : ⌊(m : ℝ)/8⌋₊ = m/8 := by
      change ⌊(m : ℝ)/((8 : ℕ) : ℝ)⌋₊ = m/8
      rw [Nat.floor_div_natCast]
      simp
    rw [divEq] at prem
    have natp : p-Nat.nth Nat.Prime 0 ≤ X m := by dsimp [p,X]; omega
    have hleft : (H : ℝ)*((p-Nat.nth Nat.Prime 0 : ℕ) : ℝ) ≤ (H : ℝ)*x :=
      mul_le_mul_of_nonneg_left (by dsimp [x]; exact_mod_cast natp) HposReal.le
    have hp := mul_le_mul_of_nonneg_left pUpper HposReal.le
    have strong : (H : ℝ)*(P*L*(m : ℝ)) < (((m/8 : ℕ) : ℝ)+1)*((W : ℝ)+1) := by
      have hw := mul_lt_mul_of_pos_left Wsucc (show 0 < (m : ℝ)/8 by linarith)
      have hum := mul_lt_mul_of_pos_right prem (show 0 < (W : ℝ)+1 by positivity)
      have hnon := mul_nonneg (show 0 ≤ (H : ℝ)*(P*L) by positivity) (by positivity : 0 ≤ (m : ℝ))
      nlinarith only [hw,hum,hnon]
    have hcast : (H : ℝ)*((p-Nat.nth Nat.Prime 0 : ℕ) : ℝ) <
        (((m/8 : ℕ) : ℝ)+1)*((W : ℝ)+1) := hleft.trans_lt (hp.trans_lt strong)
    exact_mod_cast hcast
