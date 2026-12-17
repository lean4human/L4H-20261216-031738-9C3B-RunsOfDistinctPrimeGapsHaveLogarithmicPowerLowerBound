import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Positivity

open Finset

theorem primeSieve_log_le_euler (y : ℕ) :
    Real.log ((y : ℝ)+1) ≤ ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by simp [mul_inv_rev, mul_comm] }
  have hgeom {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  obtain ⟨_, he⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := f) hgeom (y+1)
  let lift (n : ↥(Icc 1 y)) : (y+1).smoothNumbers :=
    ⟨n, Nat.mem_smoothNumbers'.mpr (by
      intro p hp hpn
      have hle := Nat.le_of_dvd (show 0 < n.val from (mem_Icc.mp n.property).1) hpn
      have hy := (mem_Icc.mp n.property).2
      omega)⟩
  have hinj : Function.Injective lift := by
    intro i j h
    exact Subtype.ext (congrArg (fun v : (y+1).smoothNumbers => v.val) h)
  let B : Finset (y+1).smoothNumbers := univ.image lift
  have hsum : (∑ m ∈ B, f m.val) = ∑ n ∈ Icc 1 y, (n : ℝ)⁻¹ := by
    change (∑ m ∈ univ.image lift, f m.val) = _
    rw [sum_image (fun a _ b _ h => hinj h)]
    change (∑ n : ↥(Icc 1 y), (n.val : ℝ)⁻¹) = _
    rw [← Finset.attach_eq_univ]
    exact Finset.sum_attach (Icc 1 y) (fun n : ℕ => (n : ℝ)⁻¹)
  have hnonneg (n : (y+1).smoothNumbers) : 0 ≤ f n.val := by
    change 0 ≤ (n.val : ℝ)⁻¹
    positivity
  have htsum : (∑ m ∈ B, f m.val) ≤ (∑' m : (y+1).smoothNumbers, f m.val) :=
    he.summable.sum_le_tsum B (fun m _ => hnonneg m)
  rw [he.tsum_eq, hsum] at htsum
  have hlog : Real.log ((y : ℝ)+1) ≤ (harmonic y : ℝ)  := by simpa using log_add_one_le_harmonic y
  rw [harmonic_eq_sum_Icc] at hlog
  push_cast at hlog
  exact hlog.trans (by simpa [f, Nat.primesLE] using htsum)
