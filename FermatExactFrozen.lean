import FermatGlobalBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace FermatExactFrozen
open FermatGlobalBudget

noncomputable def A (N : ℕ) : ℕ := ⌊Real.rpow (N : ℝ) (2/3 : ℝ)⌋₊
noncomputable def frozenCount (N : ℕ) : ℕ := T N (A N)

theorem frozen_count_matches (N : ℕ) : (by
    classical
    exact
      frozenCount N =
        ∑ p ∈ ((Finset.Icc (N / 3) (2 * N / 3)).filter (fun p : ℕ =>
          let m := N - p
          p.Prime ∧ Squarefree m ∧ N < m.minFac ^ (3 : ℕ))),
          ((Finset.Ico (⌊Real.rpow (N : ℝ) (2 / 3 : ℝ)⌋₊)
            (2 * ⌊Real.rpow (N : ℝ) (2 / 3 : ℝ)⌋₊)).filter (fun a : ℕ =>
              let m := N - p
              (a ^ (m - 1)) % m = 1)).card) := rfl

theorem frozenA_le_third {N : ℕ} (hN : 27 ≤ N) : 3*A N ≤ N := by
  let x : ℝ := (N : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg N
  have hx27 : 27 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hpow : (x ^ (2/3 : ℝ))^3 = x^2 := by
    calc
      (x ^ (2 / 3 : ℝ)) ^ 3 = (x ^ (2/3 : ℝ)) ^ ((3 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = x ^ ((2/3 : ℝ)*((3 : ℕ) : ℝ)) := (Real.rpow_mul hx _ _).symm
      _ = x^2 := by
        rw [show (2/3 : ℝ)*((3 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_two]
  have hc : x^2 ≤ (x / 3)^3 := by
    calc
      x^2 = x^2 * 1 := by ring
      _ ≤ x^2*(x/27) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
      _ = (x/3)^3 := by ring
  have hh : x ^ (2/3 : ℝ) ≤ x/3 := by
    by_contra! hh
    have ht := pow_lt_pow_left₀ hh (show 0 ≤ x/3 by positivity) (by decide : (3 : ℕ) ≠ 0)
    rw [hpow] at ht
    exact (not_lt_of_ge hc) ht
  have hf : ((A N : ℕ) : ℝ) ≤ x ^ (2/3 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hx _)
  have hr : 3 * ((A N : ℕ) : ℝ) ≤ (N : ℝ) := by
    change 3 * ((A N : ℕ) : ℝ) ≤ x
    linarith
  exact_mod_cast hr

/-- Both estimates for the exact frozen count, with the original floor and cutoff. -/
theorem exact_frozen_bounds {N : ℕ} (hN : 27 ≤ N) :
    (A N-1)*(centralPairs N).card ≤ frozenCount N ∧
    frozenCount N ≤ A N*(centralPairs N).card + ∑ x ∈ packedSet N, x.1^2 :=
  finite_global_budget hN (frozenA_le_third hN)

theorem threshold_of_central_bound {N : ℕ} (hN : 27 ≤ N)
    (h : 81*N^3 < ((A N-1)*(centralPairs N).card)^2) :
    81*N^3 < (frozenCount N)^2 :=
  lt_of_lt_of_le h (Nat.pow_le_pow_left (exact_frozen_bounds hN).1 2)

theorem threshold_necessary {N : ℕ} (hN : 27 ≤ N)
    (h : 81*N^3 < (frozenCount N)^2) :
    81*N^3 < (A N*(centralPairs N).card + ∑ x ∈ packedSet N, x.1^2)^2 :=
  lt_of_lt_of_le h (Nat.pow_le_pow_left (exact_frozen_bounds hN).2 2)

end FermatExactFrozen

#print axioms FermatExactFrozen.frozenA_le_third
#print axioms FermatExactFrozen.exact_frozen_bounds
#print axioms FermatExactFrozen.threshold_of_central_bound
#print axioms FermatExactFrozen.threshold_necessary

#print axioms FermatExactFrozen.frozen_count_matches
