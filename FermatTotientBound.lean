import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Ring

namespace FermatTotientBound

private def penalty (n : ℕ) : ℕ := if 2 ∣ n then 2 else 1

private theorem penalty_mul {a b : ℕ} (h : a.Coprime b) :
    penalty (a*b) = penalty a * penalty b := by
  have hd := Nat.prime_two.dvd_mul (m := a) (n := b)
  by_cases ha : 2 ∣ a
  · have hb : ¬ 2 ∣ b := fun hb =>
      (Nat.not_coprime_of_dvd_of_dvd (by decide) ha hb) h
    simp [penalty, hd, ha, hb]
  · by_cases hb : 2 ∣ b <;> simp [penalty, hd, ha, hb]

private theorem prime_power {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    p^n ≤ penalty (p^n) * (p^n).totient^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.totient_prime_pow_succ hp]
  have hpk : 1 ≤ p^k := Nat.pow_pos hp.pos
  have hsq : p^k ≤ (p^k)^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left (p^k) hpk
  by_cases he : p = 2
  · subst p
    have hv : 2 ∣ 2^(k+1) := dvd_pow_self 2 (by omega)
    change 2^(k+1) ≤ penalty (2^(k+1)) * (2^k*(2-1))^2
    simp only [penalty, if_pos hv, Nat.reduceSub, mul_one]
    calc
      2^(k+1) = 2*2^k := by ring
      _ ≤ 2*(2^k)^2 := Nat.mul_le_mul_left 2 hsq
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hv : ¬ 2 ∣ p^(k+1) := fun h =>
      he ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow h)).symm
    have hpp : p ≤ (p-1)^2 := by
      rw [pow_two]
      have hu := Nat.mul_le_mul_right (p-1) (show 2 ≤ p-1 by omega)
      omega
    simp only [penalty, if_neg hv, one_mul]
    calc
      p^(k+1) = p^k*p := pow_succ _ _
      _ ≤ (p^k)^2 * (p-1)^2 := Nat.mul_le_mul hsq hpp
      _ = (p^k*(p-1))^2 := by ring

theorem le_penalty_totient_sq (n : ℕ) : n ≤ penalty n * n.totient^2 := by
  refine Nat.recOnPosPrimePosCoprime (motive := fun a => a ≤ penalty a * a.totient^2)
    (fun _ _ hp hn => prime_power hp hn) (by decide) (by decide) ?_ n
  intro a b _ _ h ha hb
  rw [penalty_mul h, Nat.totient_mul h]
  calc
    a*b ≤ (penalty a * a.totient^2) * (penalty b * b.totient^2) := Nat.mul_le_mul ha hb
    _ = penalty a * penalty b * (a.totient*b.totient)^2 := by ring

/-- Uniform loss used to sum the progression bound over ordered moduli. -/
theorem le_two_totient_sq (n : ℕ) : n ≤ 2*n.totient^2 := by
  refine (le_penalty_totient_sq n).trans (Nat.mul_le_mul_right _ ?_)
  unfold penalty
  split <;> decide

end FermatTotientBound

#print axioms FermatTotientBound.le_two_totient_sq
