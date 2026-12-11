import FermatFrozenBridge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace FermatGlobalBudget
open FermatFrozenBridge

noncomputable def eligible (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (N/3) (2*N/3)).filter
    (fun p => p.Prime ∧ Squarefree (N-p) ∧ N < (N-p).minFac^3)

noncomputable def centralPairs (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (N/3) (2*N/3)).filter (fun p => p.Prime ∧ (N-p).Prime)

noncomputable def compositeInputs (N : ℕ) : Finset ℕ := by
  classical
  exact (eligible N).filter (fun p => ¬(N-p).Prime)

noncomputable def T (N A : ℕ) : ℕ :=
  ∑ p ∈ eligible N, intervalCount A (N-p)

def packedSet (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N))).filter
    (fun x => x.2.1 < x.2.2 ∧ x.1^2 * (x.2.1*x.2.2) ≤ N ∧
      (x.1*x.2.1+1).Prime)

def recover (x : ℕ × ℕ × ℕ) : ℕ := (x.1*x.2.1+1)*(x.1*x.2.2+1)

private theorem eligible_prime_eq (N : ℕ) (hN : 27 ≤ N) :
    ((eligible N).filter fun p => (N-p).Prime) = centralPairs N := by
  classical
  ext p
  simp only [eligible, centralPairs, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp,hp',_,_⟩,hq⟩
    exact ⟨hp,hp',hq⟩
  · rintro ⟨hp,hp',hq⟩
    have hr := FermatPrimeBudget.central_complement_rough hN (Finset.mem_Icc.mp hp).2
    exact ⟨⟨hp,hp',hq.prime.squarefree,by simpa [hq.minFac_eq] using hr⟩,hq⟩

private theorem composite_pack {N A p : ℕ} (hN : 27 ≤ N) (hA : 3*A ≤ N)
    (hp : p ∈ compositeInputs N) :
    ∃ x ∈ packedSet N, recover x = N-p ∧ intervalCount A (N-p) ≤ x.1^2 := by
  classical
  have hp' : (p ∈ Finset.Icc (N/3) (2*N/3) ∧ p.Prime ∧
      Squarefree (N-p) ∧ N < (N-p).minFac^3) ∧ ¬(N-p).Prime := by
    simpa only [compositeInputs, eligible, Finset.mem_filter] using hp
  obtain ⟨⟨hI,_,hsq,hrough⟩,hnp⟩ := hp'
  have hpc := (Finset.mem_Icc.mp hI).2
  have hAA : A ≤ N-p := by omega
  rcases frozen_local_split hN hpc hAA hsq hrough with h | ⟨r,s,hr,hs,hrs,hprod,hb⟩
  · exact (hnp h.1).elim
  let d := (r-1).gcd (s-1)
  have hprodN : r*s ≤ N := by rw [hprod]; exact Nat.sub_le _ _
  obtain ⟨i,j,hi,hj,eri,esj,hbudget⟩ :=
    FermatKernelReduction.predecessorPacking hr.two_le hs.two_le hprodN
  change r = d*i+1 at eri
  change s = d*j+1 at esj
  change d^2*(i*j) ≤ N at hbudget
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by have := hr.two_le; omega)
  have hrd : d ≤ d*i := by simpa using Nat.mul_le_mul_left d hi
  have hri : i ≤ d*i := by simpa using Nat.mul_le_mul_right i hd
  have hsj : j ≤ d*j := by simpa using Nat.mul_le_mul_right j hd
  have hrN : r ≤ N := (by simpa using Nat.mul_le_mul_left r hs.pos : r ≤ r*s).trans hprodN
  have hsN : s ≤ N := (by simpa using Nat.mul_le_mul_right s hr.pos : s ≤ r*s).trans hprodN
  have hij : i < j := FermatPrimeBudget.ordered_predecessors (d := d) (by simpa only [← eri, ← esj] using hrs)
  refine ⟨(d,i,j),?_,?_,hb⟩
  · simp only [packedSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hd,by omega⟩,⟨hi,by omega⟩,⟨hj,by omega⟩⟩,hij,hbudget,eri ▸ hr⟩
  · simpa only [recover, ← eri, ← esj] using hprod

/-- Exact finite assembly: the only unestimated error is the explicit weighted
sum over the smaller-factor-prime progressions. A can be the frozen floor once
its elementary constraint 3A≤N has been verified. -/
theorem finite_global_budget {N A : ℕ} (hN : 27 ≤ N) (hA : 3*A ≤ N) :
    (A-1) * (centralPairs N).card ≤ T N A ∧
    T N A ≤ A*(centralPairs N).card + ∑ x ∈ packedSet N, x.1^2 := by
  classical
  have hsplit : T N A =
      (∑ p ∈ centralPairs N, intervalCount A (N-p)) +
      (∑ p ∈ compositeInputs N, intervalCount A (N-p)) := by
    unfold T
    rw [← Finset.sum_filter_add_sum_filter_not (eligible N) (fun p => (N-p).Prime),
      eligible_prime_eq N hN]
    rfl
  have hprime (p : ℕ) (hp : p ∈ centralPairs N) :
      A-1 ≤ intervalCount A (N-p) ∧ intervalCount A (N-p) ≤ A := by
    obtain ⟨hI,_,hp'⟩ := Finset.mem_filter.mp hp
    have hpc := (Finset.mem_Icc.mp hI).2
    have hAA : A ≤ N-p := by omega
    have hh := FermatCRTBudget.interval_prime_budget hp' hAA
    change A ≤ intervalCount A (N-p) + 1 ∧ intervalCount A (N-p) ≤ A at hh
    omega
  have hlo : (A-1) * (centralPairs N).card ≤ ∑ p ∈ centralPairs N, intervalCount A (N-p) := by
    rw [Nat.mul_comm (A-1), ← Finset.sum_const_nat (s := centralPairs N)
      (f := fun _ => A-1) (fun _ _ => rfl)]
    exact Finset.sum_le_sum fun p hp => (hprime p hp).1
  have hhi : (∑ p ∈ centralPairs N, intervalCount A (N-p)) ≤ A*(centralPairs N).card := by
    rw [Nat.mul_comm A, ← Finset.sum_const_nat (s := centralPairs N)
      (f := fun _ => A) (fun _ _ => rfl)]
    exact Finset.sum_le_sum fun p hp => (hprime p hp).2
  choose z hz using fun p hp => composite_pack hN hA (p := p) hp
  let f : ℕ → ℕ × ℕ × ℕ :=
    fun p => if hp : p ∈ compositeInputs N then z p hp else (0,0,0)
  have hf {p : ℕ} (hp : p ∈ compositeInputs N) : f p ∈ packedSet N ∧
      recover (f p) = N-p ∧ intervalCount A (N-p) ≤ (f p).1^2 := by
    simpa only [f, dite_eq_left hp] using hz p hp
  have hs : (∑ p ∈ compositeInputs N, intervalCount A (N-p)) ≤
      ∑ x ∈ packedSet N, x.1^2 := by
    apply Finset.sum_le_sum_of_injOn f
    · intro x hx y hy hxy
      change x ∈ compositeInputs N at hx
      change y ∈ compositeInputs N at hy
      have hxx := (hf hx).2.1
      have hyy := (hf hy).2.1
      have hcx : x ≤ 2*N/3 := ((Finset.mem_Icc.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2)
      have hcy : y ≤ 2*N/3 := ((Finset.mem_Icc.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2)
      rw [hxy, hyy] at hxx
      omega
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact (hf hp).1
    · intro p hp
      exact (hf hp).2.2
    · intro x _ _
      exact Nat.zero_le _
  rw [hsplit]
  omega

end FermatGlobalBudget

#print axioms FermatGlobalBudget.finite_global_budget
