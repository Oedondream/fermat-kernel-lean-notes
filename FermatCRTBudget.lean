import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Finset.Nat
import FermatKernelReduction

namespace FermatCRTBudget

open Polynomial

private theorem rootFinsetCard {F : Type*} [Field F] (n : ℕ) :
    (nthRootsFinset n (1 : F)).card ≤ n := by
  classical
  rw [nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots n 1)

private theorem reduction {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {a : ZMod p} (h : a ^ e = 1) :
    a ∈ nthRootsFinset ((p - 1).gcd e) 1 := by
  have hp : p.Prime := Fact.out
  have hne : a ≠ 0 := by
    intro hz
    subst a
    rw [zero_pow he.ne'] at h
    exact zero_ne_one h
  apply (mem_nthRootsFinset (Nat.gcd_pos_of_pos_left _ (by have := hp.one_lt; omega)) 1).2
  exact orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (ZMod.orderOf_dvd_card_sub_one hne) (orderOf_dvd_of_pow_eq_one h))

theorem interval_semiprime_budget {r s A : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hco : r.Coprime s) (hA : A ≤ r*s) :
    ((Finset.Ico A (2*A)).filter (fun a : ℕ => a ^ (r*s - 1) % (r*s) = 1)).card ≤
      ((r-1).gcd (s-1))^2 := by
  classical
  let : Fact r.Prime := ⟨hr⟩
  let : Fact s.Prime := ⟨hs⟩
  let e := r*s - 1
  let d := (r-1).gcd (s-1)
  let S := (Finset.Ico A (2*A)).filter (fun a : ℕ => a ^ e % (r*s) = 1)
  let f : ℕ → ZMod r × ZMod s := fun a => (a, a)
  have hr1 : 1 ≤ r := hr.pos
  have hs1 : 1 ≤ s := hs.pos
  have hm : 2 ≤ r*s := by
    simpa using Nat.mul_le_mul hr.two_le hs1
  have he : 0 < e := by dsimp [e]; omega
  have hgR : (r - 1).gcd e = d := FermatKernelReduction.gcd_kernel_left hr1 hs1
  have hgS : (s - 1).gcd e = d := FermatKernelReduction.gcd_kernel_right hr1 hs1
  let C := (nthRootsFinset d (1 : ZMod r)) ×ˢ (nthRootsFinset d (1 : ZMod s))
  have hmod {a : ℕ} (ha : a ∈ S) : a ^ e ≡ 1 [MOD r*s] := by
    have h := (Finset.mem_filter.mp ha).2
    show a ^ e % (r*s) = 1 % (r*s)
    rw [h, Nat.mod_eq_of_lt (show 1 < r*s by omega)]
  have hf : Set.MapsTo f (↑S : Set ℕ) ↑C := by
    intro a ha
    change a ∈ S at ha
    change f a ∈ C
    have h₁ := (hmod ha).of_dvd (Nat.dvd_mul_right r s : r ∣ r*s)
    have h₂ := (hmod ha).of_dvd (Nat.dvd_mul_left s r : s ∣ r*s)
    have H₁ : (a : ZMod r)^e = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2 h₁
    have H₂ : (a : ZMod s)^e = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2 h₂
    apply Finset.mem_product.mpr
    exact ⟨hgR ▸ reduction he H₁, hgS ▸ reduction he H₂⟩
  have hi : (↑S : Set ℕ).InjOn f := by
    intro a ha b hb hab
    change a ∈ S at ha
    change b ∈ S at hb
    have h₁ := (ZMod.natCast_eq_natCast_iff a b r).1 (congrArg Prod.fst hab)
    have h₂ := (ZMod.natCast_eq_natCast_iff a b s).1 (congrArg Prod.snd hab)
    have h₃ := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h₁,h₂⟩
    have ha' := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
    exact FermatKernelReduction.intervalResiduesInjective hA ha'.1 hb'.1 ha'.2 hb'.2 h₃
  change S.card ≤ d^2
  refine (Finset.card_le_card_of_injOn f hf hi).trans ?_
  change ((nthRootsFinset d (1 : ZMod r)) ×ˢ (nthRootsFinset d (1 : ZMod s))).card ≤ d^2
  rw [Finset.card_product, pow_two]
  exact Nat.mul_le_mul (rootFinsetCard d) (rootFinsetCard d)

theorem interval_prime_budget {p A : ℕ} (hp : p.Prime) (hA : A ≤ p) :
    let C := ((Finset.Ico A (2*A)).filter (fun a : ℕ => a ^ (p - 1) % p = 1)).card
    A ≤ C + 1 ∧ C ≤ A := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let S := Finset.Ico A (2*A)
  let good : ℕ → Prop := fun a => a ^ (p-1) % p = 1
  have hp1 := hp.one_lt
  have eq_bad {a : ℕ} (ha : ¬good a) : a % p = 0 := by
    by_contra hz
    have hz' : (a : ZMod p) ≠ 0 := by
      intro h
      apply hz
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).1 h)
    have hh := ZMod.pow_card_sub_one_eq_one hz'
    have hh' : a ^ (p-1) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).1
      (by simpa using hh)
    apply ha
    have hd : 1 % p = 1 := Nat.mod_eq_of_lt hp1
    change a ^ (p-1) % p = 1 % p at hh'
    exact hh'.trans hd
  have hlo : (S.filter fun a => ¬good a).card ≤ 1 := by
    apply Finset.card_le_one_iff.2
    intro a b ha hb
    obtain ⟨haI,haN⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI,hbN⟩ := Finset.mem_filter.mp hb
    have ha' := Finset.mem_Ico.mp haI
    have hb' := Finset.mem_Ico.mp hbI
    exact FermatKernelReduction.intervalResiduesInjective hA ha'.1 hb'.1 ha'.2 hb'.2
      ((eq_bad haN).trans (eq_bad hbN).symm)
  have hc : S.card = A := by
    dsimp [S]
    rw [Nat.card_Ico]
    omega
  have ht : (S.filter good).card + (S.filter fun a => ¬good a).card = A :=
    (Finset.card_filter_add_card_filter_not (s := S) good).trans hc
  change A ≤ (S.filter good).card + 1 ∧ (S.filter good).card ≤ A
  omega

end FermatCRTBudget

#print axioms FermatCRTBudget.interval_semiprime_budget

#print axioms FermatCRTBudget.interval_prime_budget
