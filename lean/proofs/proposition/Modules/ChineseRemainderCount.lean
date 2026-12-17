import Mathlib

open Finset

theorem primeSieve_crt_natural {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ((range (m*n)).filter (fun x => P (x % m) ∧ Q (x % n))).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (m*n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  let crt := ZMod.chineseRemainder hc
  let f (x : ℕ) : ℕ × ℕ := (x % m, x % n)
  have map (x : ℕ) : crt (x : ZMod (m*n)) = ((x : ZMod m), (x : ZMod n)) := by
    rw [map_natCast]
    rfl
  rw [← card_product]
  apply card_bij (fun x _ => f x)
  · intro x hx
    obtain ⟨_,hp,hq⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),hp⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn),hq⟩⟩
  · intro x hx y hy he
    have xlt := mem_range.mp (mem_filter.mp hx).1
    have ylt := mem_range.mp (mem_filter.mp hy).1
    have hcast : (x : ZMod (m*n)) = (y : ZMod (m*n)) := by
      apply crt.injective
      rw [map, map]
      apply Prod.ext
      · exact (ZMod.natCast_eq_natCast_iff x y m).mpr (congrArg Prod.fst he)
      · exact (ZMod.natCast_eq_natCast_iff x y n).mpr (congrArg Prod.snd he)
    have hh : x % (m*n) = y % (m*n) := (ZMod.natCast_eq_natCast_iff x y (m*n)).mp hcast
    simpa [Nat.mod_eq_of_lt xlt,Nat.mod_eq_of_lt ylt] using hh
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hal,hpa⟩ := mem_filter.mp ha
    obtain ⟨hbl,hqb⟩ := mem_filter.mp hb
    let x := crt.symm ((a : ZMod m),(b : ZMod n))
    have hh : ((x.val : ZMod m),(x.val : ZMod n)) = ((a : ZMod m),(b : ZMod n)) := by
      rw [← map, ZMod.natCast_zmod_val]
      exact crt.apply_symm_apply _
    have ha' : x.val % m = a := by
      have hm' := (ZMod.natCast_eq_natCast_iff x.val a m).mp (congrArg Prod.fst hh)
      exact (show x.val % m = a % m from hm').trans (Nat.mod_eq_of_lt (mem_range.mp hal))
    have hb' : x.val % n = b := by
      have hn' := (ZMod.natCast_eq_natCast_iff x.val b n).mp (congrArg Prod.snd hh)
      exact (show x.val % n = b % n from hn').trans (Nat.mod_eq_of_lt (mem_range.mp hbl))
    exact ⟨x.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x),ha'.symm ▸ hpa,hb'.symm ▸ hqb⟩,
      Prod.ext ha' hb'⟩

theorem primeSieve_many_crt (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime)
    (R : ℕ → Finset ℕ) (ltMod : ∀ p ∈ S, ∀ r ∈ R p, r < p) :
    let m := ∏ p ∈ S, p
    ((range m).filter (fun x => ∀ p ∈ S, x % p ∈ R p)).card =
      ∏ p ∈ S, (R p).card := by
  classical
  dsimp only
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    let n := ∏ q ∈ S, q
    have hprime := prime p (mem_insert_self _ _)
    have primeS (q : ℕ) (hq : q ∈ S) : q.Prime := prime q (mem_insert_of_mem hq)
    have hcop : p.Coprime n := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hprime (primeS q hq)).mpr (fun he => hps (he ▸ hq))
    have hn : 0 < n := prod_pos (fun q hq => (primeS q hq).pos)
    let P : ℕ → Prop := fun x => x ∈ R p
    let Q : ℕ → Prop := fun x => ∀ q ∈ S, x % q ∈ R q
    have hR : (range p).filter P = R p := by
      ext x
      simp only [P,mem_filter,mem_range]
      exact ⟨And.right, fun hx => ⟨ltMod p (mem_insert_self _ _) x hx,hx⟩⟩
    have predEq (x : ℕ) : (∀ q ∈ insert p S, x % q ∈ R q) ↔
        P (x % p) ∧ Q (x % n) := by
      simp only [forall_mem_insert,P,Q]
      have reduce (q : ℕ) (hq : q ∈ S) : (x % n) % q = x % q :=
        Nat.mod_mod_of_dvd x (dvd_prod_of_mem (fun t => t) hq)
      constructor
      · rintro ⟨hp,hQ⟩
        exact ⟨hp,fun q hq => (reduce q hq).symm ▸ hQ q hq⟩
      · rintro ⟨hp,hQ⟩
        exact ⟨hp,fun q hq => (reduce q hq) ▸ hQ q hq⟩
    have hfilter : (range (p*n)).filter (fun x => ∀ q ∈ insert p S, x % q ∈ R q) =
        (range (p*n)).filter (fun x => P (x % p) ∧ Q (x % n)) :=
      filter_congr (fun x _ => predEq x)
    rw [prod_insert hps,prod_insert hps]
    change ((range (p*n)).filter (fun x => ∀ q ∈ insert p S, x % q ∈ R q)).card =
      (R p).card * ∏ q ∈ S, (R q).card
    rw [hfilter,primeSieve_crt_natural hprime.pos hn hcop,hR]
    congr 1
    exact ih primeS (fun q hq => ltMod q (mem_insert_of_mem hq))
