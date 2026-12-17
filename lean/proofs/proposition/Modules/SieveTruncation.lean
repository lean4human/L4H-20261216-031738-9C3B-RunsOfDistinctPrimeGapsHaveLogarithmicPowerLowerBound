import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

theorem primeSieve_weighted_subset_moment {α : Type*} [DecidableEq α]
    (S : Finset α) (w c : α → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hc : ∀ i ∈ S, 0 ≤ c i) :
    (∑ T ∈ S.powerset, (∏ i ∈ T, w i) * (∑ i ∈ T, c i)) ≤
      (∏ i ∈ S, (1 + w i)) * (∑ i ∈ S, w i * c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hwa := hw a (mem_insert_self _ _)
    have hca := hc a (mem_insert_self _ _)
    have hwS : ∀ i ∈ S, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
    have hcS : ∀ i ∈ S, 0 ≤ c i := fun i hi => hc i (mem_insert_of_mem hi)
    have haT (T : Finset α) (hT : T ∈ S.powerset) : a ∉ T :=
      fun hat => ha (mem_powerset.mp hT hat)
    let Z := ∏ i ∈ S, (1 + w i)
    let M := ∑ T ∈ S.powerset, (∏ i ∈ T, w i) * (∑ i ∈ T, c i)
    let E := ∑ i ∈ S, w i * c i
    have hZ : 0 ≤ Z := prod_nonneg (fun i hi => by linarith [hwS i hi])
    have expand : (∑ T ∈ S.powerset,
        (∏ i ∈ insert a T, w i) * (∑ i ∈ insert a T, c i)) =
        w a * (c a * Z + M) := by
      calc
        _ = ∑ T ∈ S.powerset, w a *
            (c a * (∏ i ∈ T, w i) + (∏ i ∈ T, w i) * (∑ i ∈ T, c i)) := by
          apply sum_congr rfl
          intro T hT
          rw [prod_insert (haT T hT), sum_insert (haT T hT)]
          ring
        _ = _ := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, ← prod_add_one]
          simp only [Z, M, add_comm]
    have hd : Disjoint S.powerset (S.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT hImg
      obtain ⟨U, _, rfl⟩ := mem_image.mp hImg
      exact haT _ hT (mem_insert_self a U)
    rw [powerset_insert, sum_union hd, sum_image, expand, prod_insert ha, sum_insert ha]
    swap
    · intro T hT U hU equality
      have equal := congrArg (fun K : Finset α => K.erase a) equality
      simpa only [erase_insert (haT _ hT), erase_insert (haT _ hU)] using equal
    change M + w a * (c a * Z + M) ≤ (1 + w a) * Z * (w a * c a + E)
    have step := mul_le_mul_of_nonneg_left (ih hwS hcS) (show 0 ≤ 1 + w a by linarith)
    change (1 + w a) * M ≤ (1 + w a) * (Z * E) at step
    have cross : 0 ≤ w a * w a * c a * Z := by positivity
    nlinarith only [step, cross]

theorem primeSieve_half_weight_below_budget {α : Type*} [DecidableEq α]
    (S : Finset α) (w c : α → ℝ) {B : ℝ} (hB : 0 < B)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, 0 ≤ c i)
    (small : 2 * (∑ i ∈ S, w i * c i) ≤ B) :
    (∏ i ∈ S, (1 + w i)) / 2 ≤
      ∑ T ∈ S.powerset with (∑ i ∈ T, c i) ≤ B, ∏ i ∈ T, w i := by
  classical
  let cost (T : Finset α) := ∑ i ∈ T, c i
  let weight (T : Finset α) := ∏ i ∈ T, w i
  let Z := ∏ i ∈ S, (1 + w i)
  have nonneg (T : Finset α) (hT : T ∈ S.powerset) : 0 ≤ weight T :=
    prod_nonneg fun i hi => hw i (mem_powerset.mp hT hi)
  have hZ : 0 ≤ Z := prod_nonneg fun i hi => by linarith [hw i hi]
  have split :
      (∑ T ∈ S.powerset with cost T ≤ B, weight T) +
        (∑ T ∈ S.powerset with ¬ cost T ≤ B, weight T) = Z := by
    rw [sum_filter_add_sum_filter_not]
    simpa only [Z, weight, add_comm] using (prod_add_one (f := w) S).symm
  have tail : B * (∑ T ∈ S.powerset with ¬ cost T ≤ B, weight T) ≤
      ∑ T ∈ S.powerset, weight T * cost T := by
    rw [mul_sum, sum_filter]
    apply sum_le_sum
    intro T hT
    split_ifs with hn
    · exact mul_nonneg (nonneg T hT) (sum_nonneg fun i hi => hc i (mem_powerset.mp hT hi))
    · exact (mul_comm B (weight T)).le.trans
        (mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hn)) (nonneg T hT))
  have hmoment := primeSieve_weighted_subset_moment S w c hw hc
  change (∑ T ∈ S.powerset, weight T * cost T) ≤ Z * _ at hmoment
  have hbound : Z * (∑ i ∈ S, w i * c i) ≤ B * (Z / 2) := by
    have hh := mul_le_mul_of_nonneg_left small hZ
    nlinarith only [hh]
  have htail := (le_of_mul_le_mul_left (tail.trans (hmoment.trans hbound)) hB)
  change Z / 2 ≤ ∑ T ∈ S.powerset with cost T ≤ B, weight T
  linarith only [split, htail]

theorem primeSieve_half_weight_below_product
    (S : Finset ℕ) (w : ℕ → ℝ) {z : ℕ} (hz : 1 < z)
    (positive : ∀ p ∈ S, 0 < p) (hw : ∀ p ∈ S, 0 ≤ w p)
    (small : 2 * (∑ p ∈ S, w p * Real.log p) ≤ Real.log z) :
    (∏ p ∈ S, (1 + w p)) / 2 ≤
      ∑ T ∈ S.powerset with (∏ p ∈ T, p) ≤ z, ∏ p ∈ T, w p := by
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hc (p : ℕ) (hp : p ∈ S) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast positive p hp)
  have half := primeSieve_half_weight_below_budget S w (fun p => Real.log p) hlog hw hc small
  refine half.trans_eq ?_
  congr 1
  refine filter_congr ?_
  intro T hT
  have hpos (p : ℕ) (hp : p ∈ T) : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (positive p (mem_powerset.mp hT hp))
  have hprod : 0 < (∏ p ∈ T, (p : ℝ)) := prod_pos hpos
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne'), Real.log_le_log_iff hprod (by positivity)]
  rw [← Nat.cast_prod, Nat.cast_le]
