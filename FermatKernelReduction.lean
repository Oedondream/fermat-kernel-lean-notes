import Std

namespace FermatKernelReduction

/-- Pure arithmetic core of the cyclic-group root count, independent of primality. -/
theorem gcd_kernel_left {r s : Nat} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Nat.gcd (r - 1) (r * s - 1) = Nat.gcd (r - 1) (s - 1) := by
  have hr' : r - 1 + 1 = r := by omega
  have he : r * s - 1 = (s - 1) + (r - 1) * s := by
    have hh : r * s = (r - 1) * s + s := by
      simpa only [Nat.add_mul, Nat.one_mul] using congrArg (fun x => x * s) hr'.symm
    omega
  rw [he, Nat.gcd_add_mul_left_right]

theorem gcd_kernel_right {r s : Nat} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Nat.gcd (s - 1) (r * s - 1) = Nat.gcd (r - 1) (s - 1) := by
  rw [Nat.mul_comm r s, gcd_kernel_left hs hr, Nat.gcd_comm]

/-- Exact packing by the common divisor d, with the correct multiplicative budget. -/
theorem predecessorPacking {r s N : Nat} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hN : r * s ≤ N) :
    let d := Nat.gcd (r - 1) (s - 1)
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ r = d * a + 1 ∧ s = d * b + 1 ∧
      d ^ 2 * (a * b) ≤ N := by
  dsimp only
  let d := Nat.gcd (r - 1) (s - 1)
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left (r - 1) (s - 1)
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right (r - 1) (s - 1)
  change r - 1 = d * a at ha
  change s - 1 = d * b at hb
  have ha1 : 0 < a := by
    cases a with
    | zero => simp at ha; omega
    | succ a => omega
  have hb1 : 0 < b := by
    cases b with
    | zero => simp at hb; omega
    | succ b => omega
  change ∃ a b : Nat, 0 < a ∧ 0 < b ∧ r = d * a + 1 ∧ s = d * b + 1 ∧ d ^ 2 * (a*b) ≤ N
  refine ⟨a,b,ha1,hb1,by omega,by omega,?_⟩
  calc
    d ^ 2 * (a * b) = (d * a) * (d * b) := by
      simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ r * s := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ N := hN

/-- Three rough factors already exceed the target, without any asymptotics. -/
theorem threeFactorExclusion {m N q r s t : Nat}
    (hm : m ≤ N) (hq : N < q ^ 3) (hr : q ≤ r) (hs : q ≤ s) (ht : q ≤ t)
    (hf : m = r * s * t) : False := by
  have hlow : q ^ 3 ≤ m := by
    rw [hf, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul hr hs) ht
  omega

/-- An interval of length at most the modulus contains no duplicate residue. -/
theorem intervalResiduesInjective {m A x y : Nat}
    (hA : A ≤ m) (hx : A ≤ x) (hy : A ≤ y)
    (hxx : x < 2 * A) (hyy : y < 2 * A)
    (hxy : x % m = y % m) : x = y := by
  have xeq := Nat.mod_add_div x m
  have yeq := Nat.mod_add_div y m
  rcases Nat.lt_trichotomy (x / m) (y / m) with h | h | h
  · have he := Nat.mul_le_mul_left m (show x / m + 1 ≤ y / m by omega)
    rw [Nat.mul_add, Nat.mul_one] at he
    omega
  · rw [h] at xeq
    omega
  · have he := Nat.mul_le_mul_left m (show y / m + 1 ≤ x / m by omega)
    rw [Nat.mul_add, Nat.mul_one] at he
    omega

/-- The sum of squares of the positive d up to D, including D. -/
def divisorSquareBudget : Nat → Nat
  | 0 => 0
  | D + 1 => divisorSquareBudget D + (D + 1) ^ 2

theorem divisorSquareBudget_le_cube (D : Nat) :
    divisorSquareBudget D ≤ D ^ 3 := by
  induction D with
  | zero => decide
  | succ D ih =>
    change divisorSquareBudget D + (D + 1)^2 ≤ (D + 1)^3
    have haux : D^3 + (D + 1)^2 ≤ (D + 1)^3 := by
      rw [Nat.pow_succ (D + 1) 2, Nat.mul_add, Nat.mul_one]
      have hm := Nat.mul_le_mul_right D (Nat.pow_le_pow_left (show D ≤ D+1 by omega) 2)
      rw [← Nat.pow_succ] at hm
      exact Nat.add_le_add_right hm _
    exact Nat.le_trans (Nat.add_le_add_right ih _) haux

end FermatKernelReduction

#print axioms FermatKernelReduction.gcd_kernel_left
#print axioms FermatKernelReduction.gcd_kernel_right
#print axioms FermatKernelReduction.predecessorPacking
#print axioms FermatKernelReduction.threeFactorExclusion
#print axioms FermatKernelReduction.intervalResiduesInjective

#print axioms FermatKernelReduction.divisorSquareBudget_le_cube
