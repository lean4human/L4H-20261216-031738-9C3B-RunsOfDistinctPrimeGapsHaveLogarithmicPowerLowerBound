import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Asymptotics

noncomputable def erdos852PrimeConstant : ℝ := 8/Real.log 2

theorem erdos852PrimeConstant_ge_one : 1 ≤ erdos852PrimeConstant := by
  have h := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold erdos852PrimeConstant
  apply (le_div_iff₀ h).mpr
  have h' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem erdos852_nth_prime_tendsto :
    Tendsto (fun m : ℕ => Nat.nth Nat.Prime m + 1) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop a] with m hm
  have h := Nat.add_two_le_nth_prime m
  omega

theorem erdos852_nth_prime_bound :
    ∀ᶠ m : ℕ in atTop,
      let x := (Nat.nth Nat.Prime m : ℝ)+1
      x ≤ erdos852PrimeConstant * Real.log x * (m : ℝ) := by
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have tame := Real.isLittleO_log_id_atTop.def (show 0 < Real.log 2/4 by linarith)
  have tc : Tendsto (fun m : ℕ => ((Nat.nth Nat.Prime m+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp erdos852_nth_prime_tendsto
  filter_upwards [eventually_ge_atTop (1 : ℕ),tc.eventually tame] with m hm hlog
  let p := Nat.nth Nat.Prime m
  let x := (p : ℝ)+1
  have p2n : 2 ≤ p := (Nat.prime_nth_prime m).two_le
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast p2n
  have hX : 0 < x := by dsimp [x]; linarith
  have hXp : x ≤ 2*(p : ℝ) := by dsimp [x]; linarith
  have lP : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hL : 0 < Real.log x := Real.log_pos (by dsimp [x]; linarith)
  have hlog' : Real.log x ≤ (Real.log 2/4)*x := by
    change ‖Real.log ((p+1 : ℕ) : ℝ)‖ ≤ _ * ‖((p+1 : ℕ) : ℝ)‖ at hlog
    rw [Nat.cast_add,Nat.cast_one] at hlog
    change ‖Real.log x‖ ≤ _ * ‖x‖ at hlog
    simpa only [Real.norm_eq_abs,abs_of_pos hL,abs_of_pos hX] using hlog
  have small : Real.log x ≤ (p : ℝ)*(Real.log 2/2) :=
    hlog'.trans (by linarith only [mul_le_mul_of_nonneg_left hXp (show 0 ≤ Real.log 2/4 by linarith)])
  have card : Nat.primeCounting p = m+1 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    change Nat.count Nat.Prime (p+1) = m+1
    rw [Nat.count_succ]
    have ep : Nat.Prime p := Nat.prime_nth_prime m
    have hc : Nat.count Nat.Prime p = m := Nat.primeCounting'_nth_eq m
    simp [ep,hc]
  have main := (div_le_iff₀ lP).mp (Chebyshev.pi_ge p)
  rw [card,Nat.cast_add,Nat.cast_one] at main
  have hlogle : Real.log (p : ℝ) ≤ Real.log x :=
    Real.log_le_log (by linarith) (by dsimp [x]; linarith)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlin : (p : ℝ)*(Real.log 2/2) ≤ (2*(m : ℝ))*Real.log x := by
    calc
      _ ≤ ((m : ℝ)+1)*Real.log (p : ℝ) := by
        change  (p : ℝ)*Real.log 2 - Real.log x ≤ ((m : ℝ)+1)*Real.log (p : ℝ) at main
        linarith only [small, main]
      _ ≤ ((m : ℝ)+1)*Real.log x :=
        mul_le_mul_of_nonneg_left hlogle (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL.le
  change x ≤ erdos852PrimeConstant * Real.log x * (m : ℝ)
  unfold erdos852PrimeConstant
  rw [show 8/Real.log 2 * Real.log x * (m : ℝ) =
    (8*Real.log x*(m : ℝ))/Real.log 2 by ring]
  apply (le_div_iff₀ log2).mpr
  have hmultip := mul_le_mul_of_nonneg_right hXp log2.le
  nlinarith only [hmultip,hlin]
