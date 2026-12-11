import FermatPowerTail
import FermatPackedFibers
import FermatTotientBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace FermatAnalyticSums
open FermatPowerTail FermatPackedFibers

theorem sum_fibers (N : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ ij ∈ fibers N, f ij) = ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Ioc i N, f (i,j) := by
  unfold fibers
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  have he : (Finset.Icc 1 N).filter (fun j => i < j) = Finset.Ioc i N := by
    ext j
    have h1 := (Finset.mem_Icc.mp hi).1
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [he]

theorem totient_ratio_le {i : ℕ} (hi : 0 < i) :
    (i : ℝ) / (i.totient : ℝ) ≤ 2 * Real.sqrt (i : ℝ) := by
  have hp : 0 < (i.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hi
  have hb : (i : ℝ) ≤ 2*(i.totient : ℝ)^2 := by
    exact_mod_cast FermatTotientBound.le_two_totient_sq i
  have hs := Real.sq_sqrt (Nat.cast_nonneg i : (0:ℝ) ≤ (i:ℝ))
  have hsr : Real.sqrt (i : ℝ) ≤ 2*(i.totient : ℝ) := by
    by_contra! hh
    have h2 := pow_lt_pow_left₀ hh (show 0 ≤ 2*(i.totient : ℝ) by positivity)
      (by decide : (2:ℕ) ≠ 0)
    nlinarith [sq_nonneg (i.totient : ℝ)]
  apply (div_le_iff₀ hp).2
  have hm := mul_le_mul_of_nonneg_left hsr (Real.sqrt_nonneg (i : ℝ))
  nlinarith

theorem ordered_weight_bound (N : ℕ) :
    (∑ ij ∈ fibers N, ((ij.1 : ℝ)/(ij.1.totient : ℝ))*mass ij.1*mass ij.2) ≤ 12 := by
  rw [sum_fibers]
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 N, 4 * mass i := by
      apply Finset.sum_le_sum
      intro i hi
      have hip : 0 < i := (Finset.mem_Icc.mp hi).1
      have hrt : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hip)
      have hcoef : 0 ≤ ((i : ℝ)/(i.totient : ℝ))*mass i := by
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mass_nonneg _)
      simp only [← Finset.mul_sum]
      calc
        _ ≤ ((i : ℝ)/(i.totient : ℝ))*mass i*(2 * invRoot i) :=
          mul_le_mul_of_nonneg_left (finite_tail hip) hcoef
        _ ≤ (2*Real.sqrt (i : ℝ))*mass i*(2*invRoot i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (totient_ratio_le hip)
            (mass_nonneg i)) (mul_nonneg (by norm_num) (invRoot_nonneg i))
        _ = 4*mass i := by
          unfold invRoot
          field_simp [hrt.ne'] <;> ring
    _ = 4*(∑ i ∈ Finset.Icc 1 N, mass i) := (Finset.mul_sum ..).symm
    _ ≤ 12 := by linarith [finite_total N]

theorem ordered_tail_bound {B N : ℕ} (hB : 0 < B) :
    (∑ ij ∈ fibers N, if B < ij.2 then mass ij.1*mass ij.2 else 0) ≤ 6*invRoot B := by
  rw [sum_fibers]
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 N, mass i * (2*invRoot B) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter]
      have hsub : (Finset.Ioc i N).filter (fun j => B < j) ⊆ Finset.Ioc B N := by
        intro j hj
        obtain ⟨hji,hBj⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_Ioc.mpr ⟨hBj,(Finset.mem_Ioc.mp hji).2⟩
      calc
        _ ≤ ∑ j ∈ Finset.Ioc B N, mass i*mass j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ => mul_nonneg (mass_nonneg i) (mass_nonneg j))
        _ = mass i * ∑ j ∈ Finset.Ioc B N, mass j := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (finite_tail hB) (mass_nonneg i)
    _ = (∑ i ∈ Finset.Icc 1 N, mass i) * (2*invRoot B) := (Finset.sum_mul ..).symm
    _ ≤ 6*invRoot B := by
      have h := mul_le_mul_of_nonneg_right (finite_total N)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (invRoot_nonneg B))
      linarith

end FermatAnalyticSums

#print axioms FermatAnalyticSums.ordered_weight_bound
#print axioms FermatAnalyticSums.ordered_tail_bound
