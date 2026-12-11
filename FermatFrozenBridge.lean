import Mathlib.Data.Nat.Squarefree
import FermatCRTBudget
import FermatPrimeBudget

namespace FermatFrozenBridge

/-- The frozen roughness predicate rules out a third prime factor; squarefreeness makes
the remaining two factors distinct. -/
theorem rough_shape {m N : ℕ} (hm : 1 < m) (hN : m ≤ N)
    (hsq : Squarefree m) (hrough : N < m.minFac ^ 3) :
    m.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r*s = m := by
  have hm0 : m ≠ 0 := by omega
  have hp := Nat.prod_primeFactorsList hm0
  have hprime (a : ℕ) (ha : a ∈ m.primeFactorsList) := Nat.prime_of_mem_primeFactorsList ha
  have hmin (a : ℕ) (ha : a ∈ m.primeFactorsList) : m.minFac ≤ a :=
    Nat.minFac_le_of_dvd (hprime a ha).two_le (Nat.dvd_of_mem_primeFactorsList ha)
  have hd := hsq.nodup_primeFactorsList
  cases hf : m.primeFactorsList with
  | nil =>
    rw [hf, List.prod_nil] at hp
    omega
  | cons r L =>
    have rp : r.Prime := hprime r (by simp [hf])
    cases L with
    | nil =>
      have hrm : r = m := by simpa [hf] using hp
      exact Or.inl (hrm ▸ rp)
    | cons s U =>
      have sp : s.Prime := hprime s (by simp [hf])
      cases U with
      | nil =>
        have hprod : r*s = m := by simpa [hf] using hp
        have hne : r ≠ s := by simpa [hf] using hd
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨r,s,rp,sp,h,hprod⟩
        · exact Or.inr ⟨s,r,sp,rp,h,by simpa [Nat.mul_comm] using hprod⟩
      | cons t V =>
        have ht : 1 ≤ V.prod := List.one_le_prod_of_one_le fun a ha =>
          (hprime a (by simp [hf, ha])).pos
        have hprod : (r*s*t) * V.prod = m := by
          simpa [hf, Nat.mul_assoc] using hp
        have hle : r*s*t ≤ m := by
          rw [← hprod]
          simpa using Nat.mul_le_mul_left (r*s*t) ht
        have hab : m.minFac ^ 3 ≤ r*s*t := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
          exact Nat.mul_le_mul (Nat.mul_le_mul (hmin r (by simp [hf]))
            (hmin s (by simp [hf]))) (hmin t (by simp [hf]))
        omega

def intervalCount (A m : ℕ) : ℕ :=
  ((Finset.Ico A (2*A)).filter (fun a : ℕ => a ^ (m-1) % m = 1)).card

/-- Local branch bound for exactly the arithmetic predicate of the frozen problem. -/
theorem frozen_local_split {N p A : ℕ} (hN : 27 ≤ N) (hp : p ≤ 2*N/3)
    (hA : A ≤ N-p) (hsq : Squarefree (N-p)) (hrough : N < (N-p).minFac ^ 3) :
    ((N-p).Prime ∧ A ≤ intervalCount A (N-p) + 1 ∧ intervalCount A (N-p) ≤ A) ∨
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r*s = N-p ∧
      intervalCount A (N-p) ≤ ((r-1).gcd (s-1))^2) := by
  have hm : 1 < N-p := by omega
  rcases rough_shape hm (Nat.sub_le _ _) hsq hrough with h | ⟨r,s,hr,hs,hrs,hprod⟩
  · exact Or.inl ⟨h,FermatCRTBudget.interval_prime_budget h hA⟩
  · have hco : r.Coprime s := (Nat.coprime_primes hr hs).2 hrs.ne
    have hA' : A ≤ r*s := hprod ▸ hA
    have hc := FermatCRTBudget.interval_semiprime_budget hr hs hco hA'
    exact Or.inr ⟨r,s,hr,hs,hrs,hprod,by simpa [intervalCount,hprod] using hc⟩

end FermatFrozenBridge

#print axioms FermatFrozenBridge.rough_shape
#print axioms FermatFrozenBridge.frozen_local_split
