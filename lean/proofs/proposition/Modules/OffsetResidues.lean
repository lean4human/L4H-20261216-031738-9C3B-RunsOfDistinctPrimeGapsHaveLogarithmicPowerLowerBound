import ChineseRemainderCount
import ResidueCount

open Finset

def primeSieve_offsetsResidues (p : ℕ) (offsets : Finset ℕ) : Finset ℕ :=
  offsets.image (fun a : ℕ => (-(a : ZMod p)).val)

theorem primeSieve_residues_below {p : ℕ} (hp : 0 < p) (offsets : Finset ℕ) :
    ∀ r ∈ primeSieve_offsetsResidues p offsets, r < p := by
  let : NeZero p := ⟨hp.ne'⟩
  intro r hr
  obtain ⟨a,_,rfl⟩ := mem_image.mp hr
  exact ZMod.val_lt (-(a : ZMod p))

theorem primeSieve_mod_mem_iff {p : ℕ} (hp : 0 < p) (offsets : Finset ℕ) (x : ℕ) :
    x % p ∈ primeSieve_offsetsResidues p offsets ↔ ∃ a ∈ offsets, p ∣ x+a := by
  let : NeZero p := ⟨hp.ne'⟩
  have hit (a : ℕ) : (-(a : ZMod p)).val = x % p ↔ p ∣ x+a := by
    rw [← ZMod.val_natCast p x, (ZMod.val_injective p).eq_iff, eq_comm,
      eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  simp only [primeSieve_offsetsResidues, mem_image, hit]

noncomputable def primeSieve_offsetDifferenceProduct (offsets : Finset ℕ) : ℕ := by
  classical
  exact offsets.prod fun a => (offsets.filter fun b => a < b).prod fun b => b-a

theorem primeSieve_offsetDifferenceProduct_pos (offsets : Finset ℕ) :
    0 < primeSieve_offsetDifferenceProduct offsets := by
  unfold primeSieve_offsetDifferenceProduct
  apply prod_pos
  intro a _
  exact prod_pos (s := offsets.filter fun b => a < b)
    (f := fun b => b-a) (fun b hb => Nat.sub_pos_of_lt (mem_filter.mp hb).2)

theorem primeSieve_residues_card {p : ℕ} (hp : 0 < p) (offsets : Finset ℕ)
    (good : ¬ p ∣ primeSieve_offsetDifferenceProduct offsets) :
    (primeSieve_offsetsResidues p offsets).card = offsets.card := by
  let : NeZero p := ⟨hp.ne'⟩
  unfold primeSieve_offsetsResidues
  apply card_image_of_injOn
  intro a ha b hb same
  have hcast : (a : ZMod p) = (b : ZMod p) := by
    apply neg_injective
    exact (ZMod.val_injective p) same
  have hmod := (ZMod.natCast_eq_natCast_iff a b p).mp hcast
  by_contra hne
  have addFactor (a b : ℕ) (ha : a ∈ offsets) (hb : b ∈ offsets) (h : a < b)
      (hm : a ≡ b [MOD p]) : p ∣ primeSieve_offsetDifferenceProduct offsets := by
    have hd := (Nat.modEq_iff_dvd' h.le).mp hm
    let row (v : ℕ) := (offsets.filter fun i => v < i).prod fun i => i-v
    have inner : b-a ∣ row a :=
      dvd_prod_of_mem (fun i => i-a) (mem_filter.mpr ⟨hb,h⟩)
    have outer : row a ∣ primeSieve_offsetDifferenceProduct offsets :=
      dvd_prod_of_mem row ha
    exact hd.trans (inner.trans outer)
  exact good (if hl : a < b then addFactor a b ha hb hl hmod
    else addFactor b a hb ha (lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hne)) hmod.symm)

theorem primeSieve_prime_offset_error (S offsets : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime)
    (good : ∀ p ∈ S, ¬ p ∣ primeSieve_offsetDifferenceProduct offsets) (X : ℕ) :
    let m := ∏ p ∈ S, p
    |(((range X).filter fun x => ∀ p ∈ S, ∃ a ∈ offsets, p ∣ x+a).card : ℝ) -
      (X : ℝ) * ((offsets.card : ℕ)^S.card : ℕ) / m| ≤
      (((offsets.card : ℕ)^S.card : ℕ) : ℝ) := by
  classical
  let m := ∏ p ∈ S, p
  let R := (range m).filter fun x => ∀ p ∈ S, x % p ∈ primeSieve_offsetsResidues p offsets
  have hpos : 0 < m := prod_pos (fun p hp => (prime p hp).pos)
  have below (r : ℕ) (hr : r ∈ R) : r < m := mem_range.mp (mem_filter.mp hr).1
  have count : R.card = offsets.card^S.card := by
    change ((range m).filter (fun x => ∀ p ∈ S, x % p ∈ primeSieve_offsetsResidues p offsets)).card = _
    rw [primeSieve_many_crt S prime _ (fun p hp => primeSieve_residues_below (prime p hp).pos offsets)]
    calc
      _ = ∏ _p ∈ S, offsets.card :=
        prod_congr rfl fun p hp => primeSieve_residues_card (prime p hp).pos offsets (good p hp)
      _ = _ := prod_const _
  have hfilter :
      (range X).filter (fun x => ∀ p ∈ S, ∃ a ∈ offsets, p ∣ x+a) =
        (range X).filter (fun x => x % m ∈ R) := by
    apply filter_congr
    intro x _
    simp only [R,mem_filter,mem_range,Nat.mod_lt _ hpos,true_and]
    have reduce (p : ℕ) (hp : p ∈ S) : (x % m) % p = x % p :=
      Nat.mod_mod_of_dvd x (dvd_prod_of_mem (fun v => v) hp)
    constructor
    · intro h p hp
      rw [reduce p hp]
      exact (primeSieve_mod_mem_iff (prime p hp).pos offsets x).mpr (h p hp)
    · intro h p hp
      exact (primeSieve_mod_mem_iff (prime p hp).pos offsets x).mp ((reduce p hp) ▸ h p hp)
  dsimp only
  rw [hfilter, ← count]
  exact primeSieve_residue_set_error hpos R below X
