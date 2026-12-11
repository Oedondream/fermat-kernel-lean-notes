import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace FermatPowerTail

noncomputable def invRoot (n : ℕ) : ℝ := (Real.sqrt (n : ℝ))⁻¹
noncomputable def mass (n : ℕ) : ℝ := ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹

theorem invRoot_nonneg (n : ℕ) : 0 ≤ invRoot n :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n := by
  unfold mass
  exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

theorem mass_step {k : ℕ} (hk : 0 < k) :
    mass (k+1) ≤ 2*(invRoot k - invRoot (k+1)) := by
  let a := Real.sqrt (k : ℝ)
  let b := Real.sqrt ((k+1 : ℕ) : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ k))
  have hb : 0 < b := ha.trans_le hab
  have ha2 : a^2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb2 : b^2 = ((k+1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hdiff : (b-a)*(b+a)=1 := by
    push_cast at hb2
    nlinarith
  have hc : a*(b+a) ≤ 2*b^2 := by
    have h1 := mul_le_mul_of_nonneg_right hab ha.le
    have h2 := mul_le_mul_of_nonneg_right hab hb.le
    nlinarith
  have hkey : a ≤ 2*b^2*(b-a) := by
    calc
      a = (b-a)*(a*(b+a)) := by
        rw [show (b-a)*(a*(b+a)) = a*((b-a)*(b+a)) by ring, hdiff, mul_one]
      _ ≤ (b-a)*(2*b^2) := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hab)
      _ = _ := by ring
  change (((k+1 : ℕ) : ℝ)*b)⁻¹ ≤ 2*(a⁻¹-b⁻¹)
  rw [← hb2]
  field_simp [ha.ne', hb.ne']
  nlinarith [hkey]

theorem finite_tail_sharp {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ j ∈ Finset.Ioc a b, mass j) ≤ 2 * (invRoot a - invRoot b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hh : a ≤ b
    · have hI : Finset.Ioc a (b+1) = insert (b+1) (Finset.Ioc a b) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_Ioc]
        omega
      have hn : b+1 ∉ Finset.Ioc a b := by simp
      rw [hI,Finset.sum_insert hn]
      have h1 := ih hh
      have h2 := mass_step (show 0 < b by omega)
      linarith
    · have he : a = b+1 := by omega
      simp [he]

theorem finite_tail {a b : ℕ} (ha : 0 < a) :
    (∑ j ∈ Finset.Ioc a b, mass j) ≤ 2 * invRoot a := by
  by_cases hab : a ≤ b
  · have := finite_tail_sharp ha hab
    linarith [invRoot_nonneg b]
  · have he : Finset.Ioc a b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro z hz
      have hh := Finset.mem_Ioc.mp hz
      omega
    rw [he,Finset.sum_empty]
    exact mul_nonneg (by norm_num) (invRoot_nonneg _)

theorem finite_total (b : ℕ) : (∑ j ∈ Finset.Icc 1 b, mass j) ≤ 3 := by
  by_cases hb : 1 ≤ b
  · have hI : Finset.Icc 1 b = insert 1 (Finset.Ioc 1 b) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hI,Finset.sum_insert (by simp)]
    have ht := finite_tail (a := 1) (b := b) (by decide)
    norm_num [mass,invRoot] at ht ⊢
    linarith
  · have hb0 : b = 0 := by omega
    simp [hb0]

end FermatPowerTail

#print axioms FermatPowerTail.finite_tail
#print axioms FermatPowerTail.finite_total
