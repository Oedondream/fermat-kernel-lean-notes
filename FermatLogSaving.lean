import FermatRadius

open scoped BigOperators
namespace FermatLogSaving
open FermatPowerTail FermatPackedFibers FermatRadius FermatAnalyticSums

/-- The exact interface of the upstream Montgomery–Vaughan prefix theorem. -/
def BrunTitchmarshPrefix : Prop := ∀ x q a : ℕ, 1 ≤ q → q < x → Nat.Coprime a q →
  ((((Finset.Icc 2 x).filter (fun p : ℕ => Nat.Prime p ∧ p % q = a % q)).card : ℝ)
    ≤ 2 * (x : ℝ) / ((Nat.totient q : ℝ) * Real.log ((x : ℝ) / (q : ℝ))))

private theorem small_progression {N : ℕ} {ij : ℕ × ℕ} (hbt : BrunTitchmarshPrefix)
    (hN : 256 ≤ N) (hi : 0 < ij.1) (hj : 0 < ij.2)
    (hsmall : ij.1 * ij.2 ≤ N.sqrt) :
    ((progression N ij).card : ℝ) ≤
      (32/Real.log (N:ℝ))*((ij.1:ℝ)/(ij.1.totient:ℝ))*(radius N ij:ℝ) := by
  let i : ℕ := ij.1
  let d : ℕ := radius N ij
  let L : ℝ := Real.log (N:ℝ)
  have hi1 : 1 ≤ i := hi
  obtain ⟨hd, hlog⟩ := log_radius_small_product hN hi hj hsmall
  change 2 ≤ d at hd
  change L / 8 ≤ Real.log (d:ℝ) at hlog
  have hh : i < i*d+1 := by
    have hnat := Nat.mul_le_mul_left i (show 1 ≤ d by omega)
    omega
  have hiR : 0 < (i:ℝ) := by exact_mod_cast hi1
  have hdR : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hp : 0 < (i.totient:ℝ) := by exact_mod_cast Nat.totient_pos.2 hi1
  have hXpos : 0 < ((i*d+1 : ℕ):ℝ) := by positivity
  have hXcast : ((i*d+1 : ℕ):ℝ) = (i:ℝ)*(d:ℝ)+1 := by push_cast; rfl
  have hr : (d:ℝ) ≤ ((i*d+1 : ℕ):ℝ) / (i:ℝ) := by
    rw [hXcast]
    apply (le_div_iff₀ hiR).2
    nlinarith
  have hlr : L/8 ≤ Real.log (((i*d+1 : ℕ):ℝ)/(i:ℝ)) :=
    hlog.trans ((Real.log_le_log_iff (by linarith) (div_pos hXpos hiR)).2 hr)
  have hden : (i.totient:ℝ) * (L/8) ≤
      (i.totient:ℝ) * Real.log (((i*d+1 : ℕ):ℝ)/(i:ℝ)) :=
    mul_le_mul_of_nonneg_left hlr hp.le
  have hdenp : 0 < (i.totient:ℝ) * (L/8) := mul_pos hp (by positivity)
  have hx2 : 2 * ((i*d+1 : ℕ):ℝ) ≤ 4*(i:ℝ)*(d:ℝ) := by
    rw [hXcast]
    have hiR1 : (1:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi1
    have he := mul_le_mul hiR1 (show (1:ℝ) ≤ (d:ℝ) by linarith)
      (by norm_num : (0:ℝ) ≤ 1) hiR.le
    nlinarith
  change ((progression N ij).card : ℝ) ≤ (32/L)*((i:ℝ)/(i.totient:ℝ))*(d:ℝ)
  calc
    _ ≤ 2 * ((i*d+1 : ℕ):ℝ) /
        ((i.totient:ℝ) * Real.log (((i*d+1 : ℕ):ℝ)/(i:ℝ))) :=
      hbt (i*d+1) i 1 hi1 hh (Nat.coprime_one_left i)
    _ ≤ (4*(i:ℝ)*(d:ℝ)) / ((i.totient:ℝ) * Real.log (((i*d+1 : ℕ):ℝ)/(i:ℝ))) :=
      div_le_div_of_nonneg_right hx2 (hdenp.le.trans hden)
    _ ≤ (4*(i:ℝ)*(d:ℝ)) / ((i.totient:ℝ)*(L/8)) :=
      div_le_div_of_nonneg_left (by positivity) hdenp hden
    _ = _ := by field_simp [hL.ne',hp.ne']; ring

/-- Explicit analytic upper bound, parameterized only by the standard upstream
Brun–Titchmarsh statement (no additional prime distribution hypothesis). -/
theorem analytic_budget_explicit {N : ℕ} (hbt : BrunTitchmarshPrefix) (hN : 256 ≤ N) :
    (analyticBudget N : ℝ) ≤
      scale N * (384/Real.log (N:ℝ) + 6*invRoot (N.sqrt.sqrt)) := by
  let L := Real.log (N:ℝ)
  let B := N.sqrt.sqrt
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hcoeff : 0 ≤ 32 / L := by positivity
  have hB : 0 < B := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  let G : ℕ × ℕ → ℝ := fun ij =>
    ((ij.1:ℝ)/(ij.1.totient:ℝ))*mass ij.1*mass ij.2
  let H : ℕ × ℕ → ℝ := fun ij => if B < ij.2 then mass ij.1*mass ij.2 else 0
  have hG (ij : ℕ × ℕ) : 0 ≤ G ij := by
    dsimp [G]
    exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mass_nonneg _)) (mass_nonneg _)
  have hH (ij : ℕ × ℕ) : 0 ≤ H ij := by
    unfold H
    split
    · exact mul_nonneg (mass_nonneg _) (mass_nonneg _)
    · exact le_rfl
  have hpwise {ij : ℕ × ℕ} (hij : ij ∈ fibers N) :
      ((min ((progression N ij).card * (radius N ij)^2) ((radius N ij)^3) : ℕ) : ℝ) ≤
        scale N * ((32/L)*G ij + H ij) := by
    obtain ⟨hp, horder⟩ := Finset.mem_filter.mp hij
    have hpair := Finset.mem_product.mp hp
    have hi : 0 < ij.1 := (Finset.mem_Icc.mp hpair.1).1
    have hj : 0 < ij.2 := (Finset.mem_Icc.mp hpair.2).1
    have hcube := cube_le_mass (N := N) hi hj
    by_cases hs : ij.1*ij.2 ≤ N.sqrt
    · have hcard := small_progression hbt hN hi hj hs
      have hfactor : 0 ≤ (32/L)*((ij.1:ℝ)/(ij.1.totient:ℝ)) :=
        mul_nonneg hcoeff (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hD : 0 ≤ (radius N ij : ℝ)^2 := sq_nonneg _
      calc
        _ ≤ (((progression N ij).card * (radius N ij)^2 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (min_le_left _ _)
        _ = ((progression N ij).card:ℝ)*(radius N ij:ℝ)^2 := by push_cast; rfl
        _ ≤ ((32/L)*((ij.1:ℝ)/(ij.1.totient:ℝ))*(radius N ij:ℝ))*(radius N ij:ℝ)^2 :=
          mul_le_mul_of_nonneg_right hcard hD
        _ = ((32/L)*((ij.1:ℝ)/(ij.1.totient:ℝ)))*(radius N ij:ℝ)^3 := by ring
        _ ≤ ((32/L)*((ij.1:ℝ)/(ij.1.totient:ℝ)))*(scale N*mass ij.1*mass ij.2) :=
          mul_le_mul_of_nonneg_left hcube hfactor
        _ = scale N*((32/L)*G ij) := by unfold G; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hH ij)) (scale_nonneg N)
    · have hbig : B < ij.2 := by
        by_contra! hc
        have hs' : ij.1*ij.2 ≤ B*B :=
          Nat.mul_le_mul (horder.le.trans hc) hc
        exact hs (hs'.trans (Nat.sqrt_le N.sqrt))
      have hHeq : H ij = mass ij.1*mass ij.2 := by simp [H,hbig]
      calc
        _ ≤ (((radius N ij)^3 : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
        _ = (radius N ij:ℝ)^3 := by push_cast; rfl
        _ ≤ scale N*mass ij.1*mass ij.2 := hcube
        _ = scale N*H ij := by rw [hHeq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (mul_nonneg hcoeff (hG ij))) (scale_nonneg N)
  unfold analyticBudget
  simp only [Nat.cast_sum]
  calc
    _ ≤ ∑ ij ∈ fibers N, scale N*((32/L)*G ij+H ij) :=
      Finset.sum_le_sum fun _ hij => hpwise hij
    _ = scale N*((32/L)*(∑ ij ∈ fibers N, G ij) + ∑ ij ∈ fibers N, H ij) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ scale N*((32/L)*12 + 6*invRoot B) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (ordered_weight_bound N) hcoeff)
          (ordered_tail_bound hB)) (scale_nonneg N)
    _ = _ := by change scale N*((32/L)*12 + 6*invRoot B) = scale N*(384/L+6*invRoot B); ring

private theorem tail_absorbed {N : ℕ} (hN : 256 ≤ N) :
    6*invRoot (N.sqrt.sqrt) ≤ 96 / Real.log (N:ℝ) := by
  let B := N.sqrt.sqrt
  let x : ℝ := (N:ℝ)
  let u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hx1 : 1 < x := by dsimp [x]; exact_mod_cast (show 1 < N by omega)
  have hx : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hss : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.2 hs
  have hu : 0 < u := Real.sqrt_pos.2 hss
  have hB : 0 < B := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have hBr : 0 < (B:ℝ) := by exact_mod_cast hB
  have hb := Real.sqrt_pos.2 hBr
  have hlt : N < (B+1)^4 := by
    calc
      N < (N.sqrt+1)^2 := Nat.lt_succ_sqrt' N
      _ ≤ ((B+1)^2)^2 := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' N.sqrt) 2
      _ = _ := by ring
  have hreal : x ≤ ((B:ℝ)+1)^4 := by dsimp [x]; exact_mod_cast hlt.le
  have hroot := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hreal)
  rw [show ((B:ℝ)+1)^4 = (((B:ℝ)+1)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (B:ℝ)+1)] at hroot
  have hroot2 : Real.sqrt (Real.sqrt x) ≤ (2:ℝ)*B := by
    have hbone : (1:ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hule : u ≤ 2*Real.sqrt (B:ℝ) := by
    calc
      u ≤ Real.sqrt ((2:ℝ)*B) := Real.sqrt_le_sqrt hroot2
      _ ≤ Real.sqrt (4*(B:ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by norm_num) hBr.le)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
        rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hlog_eq : Real.log u = Real.log x / 8 := by
    unfold u
    rw [Real.log_sqrt hss.le, Real.log_sqrt hs.le, Real.log_sqrt hx.le]
    ring
  have hlog := Real.log_le_sub_one_of_pos hu
  have hLp : 0 < Real.log x := Real.log_pos hx1
  have hterm : (1:ℝ) / Real.sqrt (B:ℝ) ≤ 2/u := by
    apply (div_le_div_iff₀ hb hu).2
    linarith
  change 6 * invRoot B ≤ 96 / Real.log x
  calc
    _ = 6*(1/Real.sqrt (B:ℝ)) := by rw [invRoot,one_div]
    _ ≤ 6*(2/u) := mul_le_mul_of_nonneg_left hterm (by norm_num)
    _ = 12/u := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ hu hLp).2
      linarith

/-- The entire half-prime error has an explicit logarithmic saving. -/
theorem analytic_budget_logarithmic {N : ℕ} (hbt : BrunTitchmarshPrefix) (hN : 256 ≤ N) :
    (analyticBudget N : ℝ) ≤ 480 * scale N / Real.log (N:ℝ) := by
  calc
    _ ≤ scale N*(384/Real.log (N:ℝ)+6*invRoot (N.sqrt.sqrt)) :=
      analytic_budget_explicit hbt hN
    _ ≤ scale N*(384/Real.log (N:ℝ)+96/Real.log (N:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (tail_absorbed hN)) (scale_nonneg N)
    _ = _ := by ring

/-- Analytic bound on the exact frozen count, in terms of the genuine ordered
central prime representations. -/
theorem frozen_bound_explicit {N : ℕ} (hbt : BrunTitchmarshPrefix) (hN : 256 ≤ N) :
    (FermatExactFrozen.frozenCount N : ℝ) ≤
      (FermatExactFrozen.A N : ℝ) * (FermatGlobalBudget.centralPairs N).card +
      scale N * (384/Real.log (N:ℝ) + 6*invRoot (N.sqrt.sqrt)) := by
  have hn : 27 ≤ N := by omega
  have h := frozen_le_prime_and_analyticBudget hn
  exact (by exact_mod_cast h :
    (FermatExactFrozen.frozenCount N : ℝ) ≤
      (FermatExactFrozen.A N : ℝ) * (FermatGlobalBudget.centralPairs N).card +
        (analyticBudget N : ℝ)).trans
    (add_le_add le_rfl (analytic_budget_explicit hbt hN))

/-- Necessary quantitative central-pair bound for the exact frozen inequality. -/
theorem threshold_forces_prime_mass {N : ℕ} (hbt : BrunTitchmarshPrefix) (hN : 256 ≤ N)
    (h : 81*N^3 < (FermatExactFrozen.frozenCount N)^2) :
    scale N * (9-(384/Real.log (N:ℝ)+6*invRoot (N.sqrt.sqrt))) <
      (FermatExactFrozen.A N : ℝ) * (FermatGlobalBudget.centralPairs N).card := by
  have hs : (scale N)^2 = (N:ℝ)^3 := by
    unfold scale
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hh : (81:ℝ)*(N:ℝ)^3 < (FermatExactFrozen.frozenCount N:ℝ)^2 := by exact_mod_cast h
  have hT : 9*scale N < (FermatExactFrozen.frozenCount N:ℝ) := by
    by_contra! hbad
    have hb := pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ) ≤
      (FermatExactFrozen.frozenCount N:ℝ)) hbad 2
    rw [mul_pow, hs] at hb
    norm_num at hb
    exact (not_le_of_gt hh) hb
  have hbound := frozen_bound_explicit hbt hN
  nlinarith only [hT,hbound]

/-- The frozen inequality forces this explicit central Goldbach pair count. -/
theorem threshold_forces_central_pairs {N : ℕ} (hbt : BrunTitchmarshPrefix) (hN : 256 ≤ N)
    (h : 81*N^3 < (FermatExactFrozen.frozenCount N)^2) :
    (9-480/Real.log (N:ℝ))*(N:ℝ)^(5/6:ℝ) < (FermatGlobalBudget.centralPairs N).card := by
  let x : ℝ := (N:ℝ)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < N by omega)
  have hp : 0 < x^(2/3:ℝ) := Real.rpow_pos_of_pos hx _
  have hs : scale N = x^(2/3:ℝ)*x^(5/6:ℝ) := by
    unfold scale
    change x * Real.sqrt x = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, show (2/3:ℝ)+(5/6:ℝ)=1+1/2 by norm_num,
      Real.rpow_add hx, Real.rpow_one]
  have hA : (FermatExactFrozen.A N : ℝ) ≤ x^(2/3:ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hx.le _)
  have htail := tail_absorbed hN
  have hfac : 9-480/Real.log x ≤ 9-(384/Real.log x + 6*invRoot (N.sqrt.sqrt)) := by
    change 6*invRoot (N.sqrt.sqrt) ≤ 96/Real.log x at htail
    have he : 480/Real.log x = 384/Real.log x + 96/Real.log x := by ring
    linarith
  have hh : scale N * (9-480/Real.log x) <
      x^(2/3:ℝ) * (FermatGlobalBudget.centralPairs N).card :=
    ((mul_le_mul_of_nonneg_left hfac (scale_nonneg N)).trans_lt
      (threshold_forces_prime_mass hbt hN h)).trans_le
      (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  rw [hs] at hh
  apply (mul_lt_mul_iff_of_pos_left hp).mp
  convert hh using 1 <;> ring

/-- A fixed positive margin above the central-pair threshold suffices, once the
explicit floor loss is dominated. This direction needs no sieve hypothesis. -/
theorem threshold_from_central_margin {N : ℕ} {δ : ℝ} (hN : 27 ≤ N) (hδ : 0 < δ)
    (hcut : 2*(9+δ) < δ*(N:ℝ)^(2/3:ℝ))
    (hR : (9+δ)*(N:ℝ)^(5/6:ℝ) ≤ (FermatGlobalBudget.centralPairs N).card) :
    81*N^3 < (FermatExactFrozen.frozenCount N)^2 := by
  let x : ℝ := (N:ℝ)
  let y := x^(2/3:ℝ)
  let z := x^(5/6:ℝ)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < N by omega)
  have hz : 0 < z := Real.rpow_pos_of_pos hx _
  change 2*(9+δ) < δ*y at hcut
  change (9+δ)*z ≤ (FermatGlobalBudget.centralPairs N).card at hR
  have hy : 2 < y := by
    by_contra! hn
    have hg := mul_le_mul_of_nonneg_left hn hδ.le
    linarith
  have hA : 1 ≤ FermatExactFrozen.A N := (Nat.one_le_floor_iff _).2 (by linarith : 1 ≤ y)
  have hf : y < (FermatExactFrozen.A N:ℝ)+1 := Nat.lt_floor_add_one y
  have ha : y-2 ≤ ((FermatExactFrozen.A N-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hA, Nat.cast_one]
    linarith
  have hscale : scale N = y*z := by
    unfold scale y z
    change x*Real.sqrt x = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, show (2/3:ℝ)+(5/6:ℝ)=1+1/2 by norm_num,
      Real.rpow_add hx, Real.rpow_one]
  have hmul : 9*y < (y-2)*(9+δ) := by nlinarith only [hcut]
  have hprime : 9 * scale N <
      ((FermatExactFrozen.A N-1:ℕ):ℝ) * (FermatGlobalBudget.centralPairs N).card := by
    calc
      _ = (9*y)*z := by rw [hscale]; ring
      _ < ((y-2)*(9+δ))*z := mul_lt_mul_of_pos_right hmul hz
      _ = (y-2)*((9+δ)*z) := by ring
      _ ≤ (y-2)*(FermatGlobalBudget.centralPairs N).card :=
        mul_le_mul_of_nonneg_left hR (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
  have hT : 9*scale N < (FermatExactFrozen.frozenCount N:ℝ) := hprime.trans_le
    (by exact_mod_cast (FermatExactFrozen.exact_frozen_bounds hN).1)
  have hsc : (scale N)^2 = (N:ℝ)^3 := by
    unfold scale
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hh := pow_lt_pow_left₀ hT (mul_nonneg (by norm_num) (scale_nonneg N))
    (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, hsc] at hh
  norm_num at hh
  exact_mod_cast hh

end FermatLogSaving

#print axioms FermatLogSaving.analytic_budget_explicit

#print axioms FermatLogSaving.frozen_bound_explicit
#print axioms FermatLogSaving.threshold_forces_prime_mass

#print axioms FermatLogSaving.analytic_budget_logarithmic

#print axioms FermatLogSaving.threshold_forces_central_pairs

#print axioms FermatLogSaving.threshold_from_central_margin
