import FermatExceptionalSet
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Sqrt

open scoped BigOperators
namespace FermatVonMangoldtBridge
open FermatGlobalBudget ArithmeticFunction

noncomputable def powers (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N+1)).filter (fun p => IsPrimePow p ∧ ¬p.Prime)

noncomputable def weighted (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, vonMangoldt p * vonMangoldt (N-p)

/-- Replacing the weighted sum by the true central-pair count costs at most
two copies of the proper prime-power count. S is any subwindow of the exact central cut. -/
theorem weighted_le_primes_and_powers {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc (N/3) (2*N/3)) :
    weighted N S ≤ (Real.log (N:ℝ))^2 *
      ((centralPairs N).card + 2*(powers N).card : ℝ) := by
  classical
  let a : ℕ → ℝ := fun p => if p ∈ centralPairs N then 1 else 0
  let b : ℕ → ℝ := fun p => if p ∈ powers N then 1 else 0
  let c : ℕ → ℝ := fun p => if N-p ∈ powers N then 1 else 0
  let L : ℝ := (Real.log (N:ℝ))^2
  have ha (p : ℕ) : 0 ≤ a p := by unfold a; split <;> norm_num
  have hb (p : ℕ) : 0 ≤ b p := by unfold b; split <;> norm_num
  have hc (p : ℕ) : 0 ≤ c p := by unfold c; split <;> norm_num
  have hL : 0 ≤ L := sq_nonneg _
  have hloc {p : ℕ} (hp : p ∈ S) : p ≤ N := by
    have h := (Finset.mem_Icc.mp (hS hp)).2
    omega
  have hbound {p : ℕ} (hp : p ∈ S) :
      vonMangoldt p * vonMangoldt (N-p) ≤ L := by
    have h1 := vonMangoldt_le_log (n := p)
    have h2 := vonMangoldt_le_log (n := N-p)
    have hn := vonMangoldt_nonneg (n := p)
    have hn' := vonMangoldt_nonneg (n := N-p)
    by_cases hp0 : p = 0
    · subst p
      simp [L]
      positivity
    by_cases hq0 : N-p = 0
    · rw [hq0]
      simp [L]
      positivity
    have hpR : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
    have hqR : 0 < (N-p:ℕ) := Nat.pos_of_ne_zero hq0
    have hqRR : 0 < ((N-p:ℕ):ℝ) := by exact_mod_cast hqR
    have hh1 : Real.log (p:ℝ) ≤ Real.log (N:ℝ) :=
      Real.log_le_log hpR (by exact_mod_cast hloc hp)
    have hh2 : Real.log ((N-p:ℕ):ℝ) ≤ Real.log (N:ℝ) :=
      Real.log_le_log hqRR (by exact_mod_cast Nat.sub_le N p)
    exact (mul_le_mul (h1.trans hh1) (h2.trans hh2) hn' (hn.trans (h1.trans hh1))).trans_eq
      (pow_two _).symm
  have hpwise {p : ℕ} (hp : p ∈ S) :
      vonMangoldt p * vonMangoldt (N-p) ≤ L*(a p+b p+c p) := by
    by_cases hpp : IsPrimePow p
    · by_cases hqp : IsPrimePow (N-p)
      · have he : 1 ≤ a p + b p + c p := by
          by_cases hpp' : p.Prime
          · by_cases hqp' : (N-p).Prime
            · have : p ∈ centralPairs N := Finset.mem_filter.mpr ⟨hS hp,hpp',hqp'⟩
              simp only [a, ite_eq_left this]
              linarith [hb p,hc p]
            · have : N-p ∈ powers N := by
                simp only [powers,Finset.mem_filter,Finset.mem_range]
                exact ⟨by omega,hqp,hqp'⟩
              simp only [c,ite_eq_left this]
              linarith [ha p,hb p]
          · have : p ∈ powers N := by
              simp only [powers,Finset.mem_filter,Finset.mem_range]
              exact ⟨by have := hloc hp; omega,hpp,hpp'⟩
            simp only [b,ite_eq_left this]
            linarith [ha p,hc p]
        exact (hbound hp).trans (by simpa using mul_le_mul_of_nonneg_left he hL)
      · rw [vonMangoldt_eq_zero_iff.2 hqp,mul_zero]
        exact mul_nonneg hL (by linarith [ha p,hb p,hc p])
    · rw [vonMangoldt_eq_zero_iff.2 hpp,zero_mul]
      exact mul_nonneg hL (by linarith [ha p,hb p,hc p])
  have hsa : (∑ p ∈ S, a p) ≤ (centralPairs N).card := by
    unfold a
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (show S.filter (fun p => p ∈ centralPairs N) ⊆
      centralPairs N from fun p hp => (Finset.mem_filter.mp hp).2)
  have hsb : (∑ p ∈ S, b p) ≤ (powers N).card := by
    unfold b
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (show S.filter (fun p => p ∈ powers N) ⊆
      powers N from fun p hp => (Finset.mem_filter.mp hp).2)
  have hsc : (∑ p ∈ S, c p) ≤ (powers N).card := by
    unfold c
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card_of_injOn (fun p : ℕ => N-p)
      (by intro p hp; exact (Finset.mem_filter.mp hp).2)
      (by intro p hp q hq hpq
          have h1 := hloc (Finset.mem_filter.mp hp).1
          have h2 := hloc (Finset.mem_filter.mp hq).1
          change N-p = N-q at hpq
          omega)
  unfold weighted
  calc
    _ ≤ ∑ p ∈ S, L*(a p+b p+c p) := Finset.sum_le_sum fun _ hp => hpwise hp
    _ = L*((∑ p ∈ S, a p)+(∑ p ∈ S, b p)+(∑ p ∈ S, c p)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hL

/-- There are at most floor(sqrt N)*floor(log₂ N) nonprime prime powers up
to N. The bound counts all allowable bases and exponents, not just prime bases. -/
theorem powers_card_le (N : ℕ) : (powers N).card ≤ N.sqrt * Nat.log 2 N := by
  classical
  have hw (n : ℕ) (hn : n ∈ powers N) :
      ∃ x : ℕ × ℕ, x ∈ ((Finset.Icc 1 N.sqrt) ×ˢ (Finset.Icc 1 (Nat.log 2 N))) ∧
        n = x.1^x.2 := by
    have hn' : n < N+1 ∧ IsPrimePow n ∧ ¬n.Prime := by
      simpa only [powers, Finset.mem_filter, Finset.mem_range] using hn
    obtain ⟨hnl,hpow,hnp⟩ := hn'
    obtain ⟨k,hk,hk1,p,_,he,hp⟩ := (isPrimePow_nat_iff_bounded_log n).1 hpow
    have hk2 : 2 ≤ k := by
      by_contra! h
      have hf : k = 1 := by omega
      rw [hf,pow_one] at he
      exact hnp (he.symm ▸ hp)
    have hps : p ≤ N.sqrt := Nat.le_sqrt'.2 <|
      (Nat.pow_le_pow_right hp.pos hk2).trans (he ▸ (by omega : n ≤ N))
    have hkl : k ≤ Nat.log 2 N := hk.trans (Nat.log_mono_right (by omega))
    exact ⟨(p,k),Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hp.pos,hps⟩,
      Finset.mem_Icc.2 ⟨hk1,hkl⟩⟩,he⟩
  choose f hf using hw
  let g : ℕ → ℕ × ℕ := fun n => if h : n ∈ powers N then f n h else (0,0)
  have hg {n : ℕ} (hn : n ∈ powers N) :
      g n ∈ ((Finset.Icc 1 N.sqrt) ×ˢ (Finset.Icc 1 (Nat.log 2 N))) ∧
        n = (g n).1^(g n).2 := by
    simpa only [g,dite_eq_left hn] using hf n hn
  calc
    _ ≤ ((Finset.Icc 1 N.sqrt) ×ˢ (Finset.Icc 1 (Nat.log 2 N))).card := by
      apply Finset.card_le_card_of_injOn g
      · intro n hn
        exact (hg hn).1
      · intro x hx y hy he
        exact (hg hx).2.trans (he ▸ (hg hy).2.symm)
    _ = _ := by simp [Finset.card_product,Nat.card_Icc]

theorem weighted_le_explicit {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc (N/3) (2*N/3)) :
    weighted N S ≤ (Real.log (N:ℝ))^2 *
      ((centralPairs N).card + 2*(N.sqrt:ℝ)*(Nat.log 2 N:ℝ)) := by
  have h : ((powers N).card:ℝ) ≤ (N.sqrt:ℝ)*(Nat.log 2 N:ℝ) :=
    by exact_mod_cast powers_card_le N
  exact (weighted_le_primes_and_powers hS).trans
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

theorem centered_window_subset {N U : ℕ} (hU : 6*U ≤ N) :
    Finset.Icc (N/2-U) (N/2+U) ⊆ Finset.Icc (N/3) (2*N/3) := by
  intro p hp
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hp
  have hp1 : N/3 ≤ p := by omega
  have hp2 : p ≤ 2*N/3 := by omega
  exact Finset.mem_Icc.mpr ⟨hp1,hp2⟩

/-- A binary Goldbach mean-square theorem with an exceptional budget E implies
the same bound on failures of the exact frozen Fermat inequality. -/
theorem exception_bound_of_weighted_moment (S : Finset ℕ) (windows : ℕ → Finset ℕ)
    (M : ℕ → ℝ) {U c E : ℝ} (hU : 0 < U) (hc : 0 < c)
    (hN : ∀ N ∈ S, 27 ≤ N)
    (hcut : ∀ N ∈ S, (20:ℝ) < (N:ℝ)^(2/3:ℝ))
    (hw : ∀ N ∈ S, windows N ⊆ Finset.Icc (N/3) (2*N/3))
    (hmain : ∀ N ∈ S, c*U ≤ M N)
    (hpower : ∀ N ∈ S,
      (Real.log (N:ℝ))^2 * (2*(N.sqrt:ℝ)*(Nat.log 2 N:ℝ)) ≤ c*U/4)
    (hscale : ∀ N ∈ S,
      (Real.log (N:ℝ))^2 * (10*(N:ℝ)^(5/6:ℝ)) ≤ c*U/4)
    (hmoment : (∑ N ∈ S, (weighted N (windows N)-M N)^2) ≤ E*(c*U/2)^2) :
    ((FermatExceptionalSet.failed S).card:ℝ) ≤ E := by
  have h := FermatExceptionalSet.failed_count_le_moment S (fun N => weighted N (windows N))
    M (fun N => (Real.log (N:ℝ))^2) hU.le hc.le hN hcut (fun _ _ => sq_nonneg _)
    hmain (fun N hmem => by
      have hh := weighted_le_explicit (hw N hmem)
      rw [mul_add] at hh
      exact hh.trans (add_le_add le_rfl (hpower N hmem))) hscale
  have hp : 0 < (c*U/2)^2 := by positivity
  exact (mul_le_mul_iff_of_pos_right hp).mp (h.trans hmoment)

end FermatVonMangoldtBridge

#print axioms FermatVonMangoldtBridge.weighted_le_primes_and_powers

#print axioms FermatVonMangoldtBridge.powers_card_le
#print axioms FermatVonMangoldtBridge.weighted_le_explicit

#print axioms FermatVonMangoldtBridge.centered_window_subset
#print axioms FermatVonMangoldtBridge.exception_bound_of_weighted_moment
