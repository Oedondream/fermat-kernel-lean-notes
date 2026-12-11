import Std

namespace FermatPrimeBudget

/-- The ordered factorization r<s makes the smaller predecessor coordinate strict. -/
theorem ordered_predecessors {d i j : Nat} (h : d*i + 1 < d*j + 1) : i < j := by
  by_cases hij : i < j
  · exact hij
  · have hb := Nat.mul_le_mul_left d (Nat.le_of_not_gt hij)
    omega

/-- An active progression denominator cannot have two parameters below a square-root
cutoff when its factor product is past the cutoff square. -/
theorem tail_on_larger_coordinate {i j K : Nat}
    (hij : i ≤ j) (h : K*K < i*j) : K < j := by
  by_cases hj : K < j
  · exact hj
  · have hj' : j ≤ K := Nat.le_of_not_gt hj
    have hp := Nat.mul_le_mul (Nat.le_trans hij hj') hj'
    omega

/-- If each of R terms contributes A or A−1, the loss is at most R. -/
theorem prime_budget {A : Nat} (values : List Nat)
    (hlo : ∀ a ∈ values, A ≤ a + 1) (hhi : ∀ a ∈ values, a ≤ A) :
    A * values.length ≤ values.sum + values.length ∧
    values.sum ≤ A * values.length := by
  induction values with
  | nil => simp
  | cons a t ind =>
    have ha := hlo a (by simp)
    have hb := hhi a (by simp)
    obtain ⟨hlt, hut⟩ := ind (fun b hb => hlo b (by simp [hb]))
      (fun b hb => hhi b (by simp [hb]))
    rw [List.length_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Attach a bound for the composite part to the two-sided prime estimate. -/
theorem total_budget {A C E : Nat} (values : List Nat)
    (hlo : ∀ a ∈ values, A ≤ a + 1) (hhi : ∀ a ∈ values, a ≤ A) (hc : C ≤ E) :
    A * values.length ≤ values.sum + C + values.length ∧
    values.sum + C ≤ A * values.length + E := by
  obtain ⟨hl, hu⟩ := prime_budget values hlo hhi
  omega

/-- Every prime complement in the exact central window is above the cubic roughness
threshold for N ≥ 27. This proof deliberately uses the natural-number endpoints. -/
theorem central_complement_rough {N p : Nat}
    (hN : 27 ≤ N) (hp : p ≤ 2*N/3) : N < (N-p)^3 := by
  let m := N-p
  have hm : N ≤ 3*m := by dsimp [m]; omega
  have hm9 : 9 ≤ m := by omega
  have hsq : 81 ≤ m*m := by
    simpa using Nat.mul_le_mul hm9 hm9
  have hcube : 81*m ≤ m^3 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    exact Nat.mul_le_mul_right m hsq
  change N < m^3
  omega

end FermatPrimeBudget

#print axioms FermatPrimeBudget.ordered_predecessors
#print axioms FermatPrimeBudget.tail_on_larger_coordinate
#print axioms FermatPrimeBudget.prime_budget
#print axioms FermatPrimeBudget.total_budget

#print axioms FermatPrimeBudget.central_complement_rough
