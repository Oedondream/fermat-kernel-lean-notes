import FermatExactFrozen
import Mathlib.Data.Nat.Sqrt

open scoped BigOperators
namespace FermatPackedFibers
open FermatGlobalBudget

def fibers (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun ij => ij.1 < ij.2)

def radius (N : ℕ) (ij : ℕ × ℕ) : ℕ := (N / (ij.1*ij.2)).sqrt

def progression (N : ℕ) (ij : ℕ × ℕ) : Finset ℕ :=
  (Finset.Icc 2 (ij.1*radius N ij+1)).filter
    (fun q => q.Prime ∧ q % ij.1 = 1 % ij.1)

private theorem factor_coordinates {N : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ packedSet N) :
    x.2 ∈ fibers N ∧ 0 < x.1 ∧ x.1^2 * (x.2.1*x.2.2) ≤ N ∧
      (x.1*x.2.1+1).Prime := by
  simp only [packedSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
  exact ⟨by simpa [fibers, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    using And.intro hx.1.2 hx.2.1, hx.1.1.1, hx.2.2⟩

private theorem mem_fiber_radius {N : ℕ} {ij : ℕ × ℕ}
    (hij : ij ∈ fibers N) {x : ℕ × ℕ × ℕ}
    (hx : x ∈ (packedSet N).filter (fun x => x.2 = ij)) : x.1 ≤ radius N ij := by
  have hpair := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
  have hi : 0 < ij.1 := (Finset.mem_Icc.mp hpair.1).1
  have hj : 0 < ij.2 := (Finset.mem_Icc.mp hpair.2).1
  have hx' := Finset.mem_filter.mp hx
  have hcoord := (factor_coordinates hx'.1).2.2.1
  rw [hx'.2] at hcoord
  exact Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le (Nat.mul_pos hi hj)).2 hcoord)

private theorem fiber_bound {N : ℕ} {ij : ℕ × ℕ} (hij : ij ∈ fibers N) :
    (∑ x ∈ (packedSet N).filter (fun x => x.2 = ij), x.1^2) ≤
      (progression N ij).card * (radius N ij)^2 := by
  let S := (packedSet N).filter (fun x => x.2 = ij)
  have hpair := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
  have hi : 0 < ij.1 := (Finset.mem_Icc.mp hpair.1).1
  have hr {x : ℕ × ℕ × ℕ} (hx : x ∈ S) := mem_fiber_radius hij hx
  have hcard : S.card ≤ (progression N ij).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ × ℕ × ℕ => ij.1*x.1+1)
    · intro x hx
      change x ∈ S at hx
      have hx' := Finset.mem_filter.mp hx
      obtain ⟨_,hpos,_,hprime⟩ := factor_coordinates hx'.1
      have hh : 1 ≤ ij.1*x.1 := Nat.mul_pos hi hpos
      have hup := Nat.mul_le_mul_left ij.1 (hr hx)
      unfold progression
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mul_add_mod_self_left]
      exact ⟨⟨by omega, by omega⟩,by simpa [hx'.2, Nat.mul_comm] using hprime,trivial⟩
    · intro x hx y hy hxy
      change x ∈ S at hx
      change y ∈ S at hy
      change ij.1*x.1+1 = ij.1*y.1+1 at hxy
      have hd : x.1 = y.1 := Nat.mul_left_cancel hi (by omega)
      exact Prod.ext hd ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  calc
    _ ≤ ∑ x ∈ S, (radius N ij)^2 :=
      Finset.sum_le_sum fun x hx => Nat.pow_le_pow_left (hr hx) 2
    _ = S.card * (radius N ij)^2 := Finset.sum_const_nat fun _ _ => rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

private theorem fiber_cube_bound {N : ℕ} {ij : ℕ × ℕ} (hij : ij ∈ fibers N) :
    (∑ x ∈ (packedSet N).filter (fun x => x.2 = ij), x.1^2) ≤ (radius N ij)^3 := by
  let S := (packedSet N).filter (fun x => x.2 = ij)
  let D := radius N ij
  have hcard : S.card ≤ D := by
    calc
      S.card ≤ (Finset.Icc 1 D).card := by
        apply Finset.card_le_card_of_injOn (fun x : ℕ × ℕ × ℕ => x.1)
        · intro x hx
          change x ∈ S at hx
          change x.1 ∈ Finset.Icc 1 D
          exact Finset.mem_Icc.mpr
            ⟨(factor_coordinates (Finset.mem_filter.mp hx).1).2.1,mem_fiber_radius hij hx⟩
        · intro x hx y hy hxy
          change x ∈ S at hx
          change y ∈ S at hy
          exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      _ = D := by simp [Nat.card_Icc]
  calc
    _ ≤ ∑ _x ∈ S, D^2 :=
      Finset.sum_le_sum fun _ hx => Nat.pow_le_pow_left (mem_fiber_radius hij hx) 2
    _ = S.card * D^2 := Finset.sum_const_nat fun _ _ => rfl
    _ ≤ D * D^2 := Nat.mul_le_mul_right (D^2) hcard
    _ = D^3 := by rw [Nat.mul_comm D (D^2)]; exact (Nat.pow_succ D 2).symm

def analyticBudget (N : ℕ) : ℕ :=
  ∑ ij ∈ fibers N, min ((progression N ij).card * (radius N ij)^2) ((radius N ij)^3)

/-- Reduction of the entire semiprime budget to a finite sum of ordinary
prime-in-progression counts with prescribed moduli and cutoffs. -/
theorem packed_le_progression_sum (N : ℕ) :
    (∑ x ∈ packedSet N, x.1^2) ≤
      ∑ ij ∈ fibers N, (progression N ij).card * (radius N ij)^2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := fibers N)
    (fun x hx => (factor_coordinates hx).1) (fun x => x.1^2)]
  exact Finset.sum_le_sum fun _ hij => fiber_bound hij

theorem packed_le_analyticBudget (N : ℕ) :
    (∑ x ∈ packedSet N, x.1^2) ≤ analyticBudget N := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := fibers N)
    (fun x hx => (factor_coordinates hx).1) (fun x => x.1^2)]
  exact Finset.sum_le_sum fun _ hij => le_min (fiber_bound hij) (fiber_cube_bound hij)

theorem frozen_le_prime_and_analyticBudget {N : ℕ} (hN : 27 ≤ N) :
    FermatExactFrozen.frozenCount N ≤
      FermatExactFrozen.A N * (centralPairs N).card + analyticBudget N :=
  (FermatExactFrozen.exact_frozen_bounds hN).2.trans
    (Nat.add_le_add_left (packed_le_analyticBudget N) _)

end FermatPackedFibers

#print axioms FermatPackedFibers.packed_le_progression_sum

#print axioms FermatPackedFibers.frozen_le_prime_and_analyticBudget
