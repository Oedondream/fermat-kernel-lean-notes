import FermatLogSaving
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace FermatExceptionalSet
open FermatExactFrozen FermatGlobalBudget

noncomputable def failed (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (fun N => ¬ 81*N^3 < (frozenCount N)^2)

/-- A finite mean-square estimate controls the number of failures, not their
absence. The hypothesis separates the weighted count from the prime-power loss. -/
theorem failed_count_le_moment (S : Finset ℕ) (W M L : ℕ → ℝ) {U c : ℝ}
    (hU : 0 ≤ U) (hc : 0 ≤ c)
    (hN : ∀ N ∈ S, 27 ≤ N)
    (hcut : ∀ N ∈ S, (20:ℝ) < (N:ℝ)^(2/3:ℝ))
    (hL : ∀ N ∈ S, 0 ≤ L N)
    (hmain : ∀ N ∈ S, c*U ≤ M N)
    (hpower : ∀ N ∈ S, W N ≤ L N*(centralPairs N).card + c*U/4)
    (hscale : ∀ N ∈ S, L N*(10*(N:ℝ)^(5/6:ℝ)) ≤ c*U/4) :
    ((failed S).card:ℝ)*(c*U/2)^2 ≤ ∑ N ∈ S, (W N-M N)^2 := by
  classical
  have hpoint {N : ℕ} (hp : N ∈ failed S) :
      (c*U/2)^2 ≤ (W N-M N)^2 := by
    have hnp : N ∈ S ∧ ¬ 81*N^3 < (frozenCount N)^2 := by
      simpa only [failed, Finset.mem_filter] using hp
    obtain ⟨hmem,hfail⟩ := hnp
    have hR : ((centralPairs N).card:ℝ) < 10*(N:ℝ)^(5/6:ℝ) := by
      by_contra! hh
      apply hfail
      exact FermatLogSaving.threshold_from_central_margin (hN N hmem) (by norm_num : (0:ℝ)<1)
        (by norm_num; exact hcut N hmem) (by norm_num; exact hh)
    have hWR := (mul_le_mul_of_nonneg_left hR.le (hL N hmem)).trans (hscale N hmem)
    have hb : c*U/2 ≤ M N-W N := by linarith [hWR,hmain N hmem,hpower N hmem]
    have hn : 0 ≤ c*U/2 := by positivity
    have hh := pow_le_pow_left₀ hn hb 2
    rw [show W N-M N = -(M N-W N) by ring, neg_sq]
    exact hh
  calc
    _ = ∑ _N ∈ failed S, (c*U/2)^2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ N ∈ failed S, (W N-M N)^2 := Finset.sum_le_sum fun _ hp => hpoint hp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun N _ _ => sq_nonneg (W N-M N))

end FermatExceptionalSet

#print axioms FermatExceptionalSet.failed_count_le_moment
