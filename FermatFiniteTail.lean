import FermatLogSaving

open scoped BigOperators
namespace FermatFiniteTail
open FermatGlobalBudget FermatExactFrozen

def goldbachCentral (N : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
  p+q=N ∧ N/3 ≤ p ∧ p ≤ 2*N/3

noncomputable def passes (N : ℕ) : Prop := 81*N^3 < (frozenCount N)^2
def eventual : Prop := ∃ N0 : ℕ, 12 ≤ N0 ∧ ∀ N, N0 ≤ N → Even N → passes N

/-- A finite failure at any scale is not a refutation of an eventual threshold. -/
theorem not_eventual_iff_unbounded :
    ¬ eventual ↔ ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ Even N ∧ ¬ passes N := by
  classical
  constructor
  · intro h B
    by_contra! hn
    apply h
    exact ⟨max 12 B, le_max_left .., fun N hN hE =>
      hn N ((le_max_right ..).trans hN) hE⟩
  · rintro h ⟨N0,_,hgood⟩
    obtain ⟨N,hN,hE,hbad⟩ := h N0
    exact hbad (hgood N hN hE)

private theorem cubed_to_A {N a : ℕ} (h : a^3 ≤ N^2) : a ≤ A N := by
  let x : ℝ := (N : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hpow : (x^(2/3:ℝ))^3 = x^2 := by
    calc
      (x^(2/3:ℝ))^3 = (x^(2/3:ℝ))^((3:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ = x^((2/3:ℝ)*((3:ℕ):ℝ)) := (Real.rpow_mul hx _ _).symm
      _ = x^2 := by rw [show (2/3:ℝ)*((3:ℕ):ℝ)=2 by norm_num, Real.rpow_two]
  have hr : (a:ℝ)^3 ≤ x^2 := by dsimp [x]; exact_mod_cast h
  have ha : (a:ℝ) ≤ x^(2/3:ℝ) := by
    by_contra! hb
    have hc := pow_lt_pow_left₀ hb (Real.rpow_nonneg hx _)
      (by decide : (3:ℕ) ≠ 0)
    rw [hpow] at hc
    exact (not_le_of_gt hc) hr
  exact Nat.le_floor ha

/-- A purely integer finite certificate suffices: provide distinct genuine
central prime witnesses, and any integer a with a³≤N². No semiprime sum
or evaluation of a real-valued power is needed to verify its size criterion. -/
theorem passes_of_prime_certificate {N a : ℕ} {P : Finset ℕ} (hN : 27 ≤ N)
    (hA : a^3 ≤ N^2)
    (hp : ∀ p ∈ P, N/3 ≤ p ∧ p ≤ 2*N/3 ∧ p.Prime ∧ (N-p).Prime)
    (hcheck : 81*N^3 < ((a-1)*P.card)^2) :
    passes N := by
  have hsub : P ⊆ centralPairs N := by
    intro p hm
    obtain ⟨hl,hu,hprime,hq⟩ := hp p hm
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hl,hu⟩,hprime,hq⟩
  have hm := Nat.mul_le_mul (Nat.sub_le_sub_right (cubed_to_A hA) 1)
    (Finset.card_le_card hsub)
  exact threshold_of_central_bound hN
    (hcheck.trans_le (Nat.pow_le_pow_left hm 2))

/-- Exactly what a bounded list of certificates plus an analytic tail covers.
The tail assumption is still pointwise, not a density-one assertion. -/
theorem covers_tail_from_certificates
    {lo hi : ℕ} (hlo : 27 ≤ lo) (_hhi : lo ≤ hi)
    (hfinite : ∀ N, lo ≤ N → N < hi → Even N →
      ∃ (a : ℕ) (P : Finset ℕ), a^3 ≤ N^2 ∧
        (∀ p ∈ P, N/3 ≤ p ∧ p ≤ 2*N/3 ∧ p.Prime ∧ (N-p).Prime) ∧
        81*N^3 < ((a-1)*P.card)^2)
    (htail : ∀ N, hi ≤ N → Even N →
      81*N^3 < ((A N-1)*(centralPairs N).card)^2) :
    ∀ N, lo ≤ N → Even N → passes N := by
  intro N hN hEven
  by_cases hlt : N < hi
  · obtain ⟨a,P,ha,hp,hc⟩ := hfinite N hN hlt hEven
    exact passes_of_prime_certificate (hlo.trans hN) ha hp hc
  · exact threshold_of_central_bound (hlo.trans hN) (htail N (le_of_not_gt hlt) hEven)

/-- Large successful targets have genuine central Goldbach witnesses, not
just a large count of composite residues. -/
theorem passes_implies_central_at_explicit_log {N : ℕ}
    (hBT : FermatLogSaving.BrunTitchmarshPrefix)
    (hN : 256 ≤ N) (hL : 60 ≤ Real.log (N:ℝ)) (h : passes N) :
    goldbachCentral N := by
  have hp := FermatLogSaving.threshold_forces_central_pairs hBT hN h
  have hpos : 0 < Real.log (N:ℝ) := by linarith
  have hq : 480 / Real.log (N:ℝ) ≤ 8 := (div_le_iff₀ hpos).2 (by linarith)
  have hx : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < ((centralPairs N).card:ℝ) := by
    refine lt_trans ?_ hp
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos hx _)
  have hRn : 0 < (centralPairs N).card := by exact_mod_cast hR
  obtain ⟨p,hp'⟩ := Finset.card_pos.mp hRn
  obtain ⟨hi,hpP,hqP⟩ := Finset.mem_filter.mp hp'
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  exact ⟨p,N-p,hpP,hqP,by omega,hl,hu⟩

/-- A fixed margin above 9 on the central count proves the eventual statement.
The check uses only the exact prime part and does not need Brun–Titchmarsh. -/
theorem eventual_of_fixed_margin {δ : ℝ} (hδ : 0 < δ) {B : ℕ}
    (h : ∀ N, B ≤ N → Even N →
      (9+δ)*(N:ℝ)^(5/6:ℝ) ≤ (centralPairs N).card) : eventual := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(9+δ)/δ)
  refine ⟨max 27 (max B (K^2)), by omega, ?_⟩
  intro N hN hEven
  have hN27 : 27 ≤ N := by omega
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNK : K^2 ≤ N := by omega
  have hKsq : (K:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast hNK
  have hKroot : (K:ℝ) ≤ Real.sqrt (N:ℝ) := by
    have hh := Real.sqrt_le_sqrt hKsq
    rwa [Real.sqrt_sq (Nat.cast_nonneg K)] at hh
  have hKpow : (K:ℝ) ≤ (N:ℝ)^(2/3:ℝ) := hKroot.trans (by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hcut : 2*(9+δ) < δ*(N:ℝ)^(2/3:ℝ) :=
    (by simpa [mul_comm] using (div_lt_iff₀ hδ).1 (hK.trans_le hKpow))
  exact FermatLogSaving.threshold_from_central_margin hN27 hδ hcut (h N (by omega) hEven)

/-- To refute the eventual statement via the central count, one must exhibit
arbitrarily large targets. A fixed margin below 9 on such a subsequence suffices. -/
theorem not_eventual_of_unbounded_fixed_deficit {δ : ℝ} (hδ : 0 < δ)
    (hBT : FermatLogSaving.BrunTitchmarshPrefix)
    (h : ∀ B : ℕ, ∃ N, B ≤ N ∧ Even N ∧
      ((centralPairs N).card:ℝ) ≤ (9-δ)*(N:ℝ)^(5/6:ℝ)) :
    ¬ eventual := by
  obtain ⟨K,hK⟩ := exists_nat_ge (Real.exp (480/δ))
  apply not_eventual_iff_unbounded.2
  intro B
  obtain ⟨N,hN,hEven,hR⟩ := h (max 256 (max B K))
  refine ⟨N,by omega,hEven,?_⟩
  intro hpass
  have hx : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hKle : (K:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show K ≤ N by omega)
  have hr := Real.log_le_log (Real.exp_pos _) (hK.trans hKle)
  rw [Real.log_exp] at hr
  have hlog : 0 < Real.log (N:ℝ) := (div_pos (by norm_num : (0:ℝ)<480) hδ).trans_le hr
  have hq : 480 / Real.log (N:ℝ) ≤ δ := (div_le_iff₀ hlog).2
    (by simpa [mul_comm] using (div_le_iff₀ hδ).1 hr)
  have hpos := Real.rpow_nonneg hx.le (5/6:ℝ)
  have hh := FermatLogSaving.threshold_forces_central_pairs hBT (show 256 ≤ N by omega) hpass
  have hcontrast := mul_le_mul_of_nonneg_right (show 9-δ ≤ 9-480/Real.log (N:ℝ) by linarith) hpos
  exact (not_le_of_gt hh) (hR.trans hcontrast)

end FermatFiniteTail

#print axioms FermatFiniteTail.not_eventual_iff_unbounded
#print axioms FermatFiniteTail.passes_of_prime_certificate
#print axioms FermatFiniteTail.covers_tail_from_certificates
#print axioms FermatFiniteTail.passes_implies_central_at_explicit_log

#print axioms FermatFiniteTail.eventual_of_fixed_margin
#print axioms FermatFiniteTail.not_eventual_of_unbounded_fixed_deficit
