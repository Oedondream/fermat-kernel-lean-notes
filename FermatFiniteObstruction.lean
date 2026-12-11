import FermatFiniteTail

open scoped BigOperators
namespace FermatFiniteObstruction
open FermatExactFrozen FermatGlobalBudget FermatFiniteTail FermatRadius FermatFrozenBridge

/-- An upper bound valid without making any prime-distribution hypothesis:
each eligible p contributes at most the length A of the base interval. -/
theorem frozenCount_le_trivial (N : ℕ) :
    frozenCount N ≤ A N * (eligible N).card := by
  unfold frozenCount T intervalCount
  calc
    _ ≤ ∑ _p ∈ eligible N, A N := Finset.sum_le_sum (fun p _ => by
      have h := Finset.card_filter_le (s := Finset.Ico (A N) (2*A N))
        (p := fun a : ℕ => a ^ ((N-p)-1) % (N-p) = 1)
      rw [Nat.card_Ico] at h
      omega)
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]

theorem eligible_card_le_window (N : ℕ) :
    (eligible N).card ≤ N/3+2 := by
  have hsub : eligible N ⊆ Finset.Icc (N/3) (2*N/3) := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hh := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hh
  omega

/-- Except for p=2 (which is below the window here), p is odd. Dividing p by
2 is therefore injective and halves the length of the allowed input interval. -/
theorem eligible_card_le_half_window {N : ℕ} (hN : 12 ≤ N) :
    (eligible N).card ≤ N/6+2 := by
  have hdata {p : ℕ} (hp : p ∈ eligible N) :
      p % 2 = 1 ∧ N/3 ≤ p ∧ p ≤ 2*N/3 := by
    obtain ⟨hi,hp',_,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact ⟨hp'.eq_two_or_odd.resolve_left (by omega),hl,hu⟩
  have hh : (eligible N).card ≤ (Finset.Icc (N/6) (N/3)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => p/2)
    · intro p hp
      obtain ⟨_,hl,hu⟩ := hdata hp
      change p/2 ∈ Finset.Icc (N/6) (N/3)
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro p hp q hq he
      have hp1 := (hdata hp).1
      have hq1 := (hdata hq).1
      change p/2 = q/2 at he
      omega
  rw [Nat.card_Icc] at hh
  omega

/-- Using both 2 and 3 as a trivial wheel gives two admissible
residues per block of six, for every prime p in a window starting above 3. -/
theorem eligible_card_le_six_wheel {N : ℕ} (hN : 12 ≤ N) :
    (eligible N).card ≤ 2*(N/18+2) := by
  let S := (Finset.Icc (N/18) (N/9)) ×ˢ ({1,5} : Finset ℕ)
  have hres {p : ℕ} (hp : p ∈ eligible N) :
      p % 6 = 1 ∨ p % 6 = 5 := by
    obtain ⟨hi,hprime,_,_⟩ := Finset.mem_filter.mp hp
    have hmin := (Finset.mem_Icc.mp hi).1
    have h2 : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
    have h3 : p % 3 ≠ 0 := by
      intro hz
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
      have he : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hprime).1 hd
      omega
    have h2' : (p%6)%2=1 := by
      rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]
    have h3' : (p%6)%3 ≠ 0 := by
      rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
    omega
  have hh : (eligible N).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => (p/6,p%6))
    · intro p hp
      have hi := (Finset.mem_filter.mp hp).1
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      change (p/6,p%6) ∈ S
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      simpa using hres hp
    · intro p _ q _ h
      have hh1 : p/6 = q/6 := congrArg Prod.fst h
      have hh2 : p%6 = q%6 := congrArg Prod.snd h
      omega
  have hsc : S.card = 2 * ((N/9)+1-(N/18)) := by
    simp [S, Finset.card_product, Nat.card_Icc, Nat.mul_comm,
      show (1:ℕ) ≠ 5 by decide]
  rw [hsc] at hh
  omega

private def mod30Residues : Finset ℕ := {1,7,11,13,17,19,23,29}

theorem eligible_card_le_thirty_wheel {N : ℕ} (hN : 18 ≤ N) :
    (eligible N).card ≤ 8*(N/90+2) := by
  let S := (Finset.Icc (N/90) (N/45)) ×ˢ mod30Residues
  have hres {p : ℕ} (hp : p ∈ eligible N) :
      p % 30 ∈ mod30Residues := by
    obtain ⟨hi,hprime,_,_⟩ := Finset.mem_filter.mp hp
    have hmin := (Finset.mem_Icc.mp hi).1
    have h2 : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
    have hnon {q : ℕ} (hq : q.Prime) (hq5 : q ≤ 5) : p % q ≠ 0 := by
      intro hz
      have hd : q ∣ p := Nat.dvd_of_mod_eq_zero hz
      have he : q = p := (Nat.prime_dvd_prime_iff_eq hq hprime).1 hd
      omega
    have h3 := hnon (show Nat.Prime 3 by decide) (by decide)
    have h5 := hnon (show Nat.Prime 5 by decide) (by decide)
    have h2' : (p%30)%2=1 := by
      rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 30)]
    have h3' : (p%30)%3 ≠ 0 := by
      rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 30)]
    have h5' : (p%30)%5 ≠ 0 := by
      rwa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)]
    have hgrid : ∀ n : Fin 30, n.val % 2 = 1 → n.val % 3 ≠ 0 →
        n.val % 5 ≠ 0 → n.val ∈ mod30Residues := by decide
    exact hgrid ⟨p%30,Nat.mod_lt _ (by decide)⟩ h2' h3' h5'
  have hh : (eligible N).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => (p/30,p%30))
    · intro p hp
      have hi := (Finset.mem_filter.mp hp).1
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      change (p/30,p%30) ∈ S
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hres hp⟩
    · intro p _ q _ h
      have hh1 : p/30 = q/30 := congrArg Prod.fst h
      have hh2 : p%30 = q%30 := congrArg Prod.snd h
      omega
  have hc : mod30Residues.card = 8 := by decide
  have hsc : S.card = 8 * ((N/45)+1-(N/90)) := by
    simp [S, Finset.card_product, Nat.card_Icc, Nat.mul_comm,hc]
  rw [hsc] at hh
  omega

theorem failure_of_linear_cap {N K : ℕ} {c : ℝ}
    (hN : 12 ≤ N) (hK : N ≤ K^6) (hc : 0 ≤ c)
    (hcard : ((eligible N).card:ℝ) ≤ c * (N:ℝ)) (hcap : c * (K:ℝ) ≤ 9) :
    ¬passes N := by
  let x : ℝ := (N:ℝ)
  let u : ℝ := x^(1/6:ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hu : 0 ≤ u := Real.rpow_nonneg hx _
  have hkn : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have hKr : x ≤ (K:ℝ)^6 := by dsimp [x]; exact_mod_cast hK
  have hu6 : u^6 = x := by
    unfold u
    calc
      (x^(1/6:ℝ))^6 = (x^(1/6:ℝ))^((6:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ = x^((1/6:ℝ)*((6:ℕ):ℝ)) := (Real.rpow_mul hx _ _).symm
      _ = x := by rw [show (1/6:ℝ)*((6:ℕ):ℝ)=1 by norm_num, Real.rpow_one]
  have huK : u ≤ K := by
    by_contra! hh
    have hd := pow_lt_pow_left₀ hh hkn (by decide : (6:ℕ) ≠ 0)
    rw [hu6] at hd
    exact (not_le_of_gt hd) hKr
  have hA : (A N:ℝ) ≤ x^(2/3:ℝ) := Nat.floor_le (Real.rpow_nonneg hx _)
  have hAs : x^(2/3:ℝ) = Real.sqrt x * u := by
    unfold u
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (lt_of_lt_of_le (by norm_num) (show (12:ℝ) ≤ x by
      dsimp [x]; exact_mod_cast hN)), show (1/2:ℝ)+(1/6:ℝ)=2/3 by norm_num]
  have hT : (frozenCount N:ℝ) ≤ (A N:ℝ) * (eligible N).card := by
    exact_mod_cast frozenCount_le_trivial N
  have hTc : (frozenCount N:ℝ) ≤ 9 * scale N := by
    calc
      _ ≤ (A N:ℝ) * (eligible N).card := hT
      _ ≤ x^(2/3:ℝ) * (c*x) := mul_le_mul hA hcard (Nat.cast_nonneg _) (Real.rpow_nonneg hx _)
      _ = (c*u)*scale N := by unfold scale; change _ = (c*u)*(x*Real.sqrt x); rw [hAs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left huK hc).trans hcap)
        (scale_nonneg N)
  have hs : (scale N)^2 = (N:ℝ)^3 := by
    unfold scale
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ) ≤ (frozenCount N:ℝ)) hTc 2
  rw [mul_pow,hs] at hh
  have hnat : (frozenCount N)^2 ≤ 81*N^3 := by exact_mod_cast hh
  exact not_lt_of_ge hnat

/-- A whole finite initial range fails provably, without enumerating a single
target. This is consistent with the statement's existential eventual cutoff. -/
theorem fails_through_49_pow_6 {N : ℕ} (hN : 12 ≤ N) (hhi : N ≤ 49^6) : ¬passes N := by
  by_cases hb : 120 ≤ N
  · have he : 6*(eligible N).card ≤ N+12 := by
      have hh := eligible_card_le_half_window hN
      omega
    have her : 6*((eligible N).card:ℝ) ≤ (N:ℝ)+12 := by exact_mod_cast he
    have hbR : (120:ℝ) ≤ (N:ℝ) := by exact_mod_cast hb
    exact failure_of_linear_cap hN hhi (c := 11/60) (by norm_num) (by linarith) (by norm_num)
  · have he : 3*(eligible N).card ≤ N+6 := by
      have hh := eligible_card_le_window N
      omega
    have her : 3*((eligible N).card:ℝ) ≤ (N:ℝ)+6 := by exact_mod_cast he
    have hnR : (12:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have hb18 : N ≤ 18^6 := by omega
    exact failure_of_linear_cap hN hb18 (c := 1/2) (by norm_num) (by linarith) (by norm_num)

/-- The known binary Goldbach existence checks cannot certify this initial
range: the frozen quantitative inequality actually fails throughout it. -/
theorem fails_through_80_pow_6 {N : ℕ} (hN : 12 ≤ N) (hhi : N ≤ 80^6) : ¬passes N := by
  by_cases hb : 2880 ≤ N
  · have he : 9*(eligible N).card ≤ N+36 := by
      have hh := eligible_card_le_six_wheel hN
      omega
    have her : 9*((eligible N).card:ℝ) ≤ (N:ℝ)+36 := by exact_mod_cast he
    have hbR : (2880:ℝ) ≤ (N:ℝ) := by exact_mod_cast hb
    exact failure_of_linear_cap hN hhi (c := 9/80) (by norm_num) (by linarith) (by norm_num)
  · exact fails_through_49_pow_6 hN (by omega)

/-- Every target from 12 through one trillion fails. The proof uses only
the base-interval length and the eight prime residue classes modulo 30. -/
theorem fails_through_one_trillion {N : ℕ} (hN : 12 ≤ N) (hhi : N ≤ 1000000000000) :
    ¬passes N := by
  by_cases hb : 14400 ≤ N
  · have he : 45*(eligible N).card ≤ 4*N+720 := by
      have hh := eligible_card_le_thirty_wheel (show 18 ≤ N by omega)
      omega
    have her : 45*((eligible N).card:ℝ) ≤ 4*(N:ℝ)+720 := by exact_mod_cast he
    have hbR : (14400:ℝ) ≤ (N:ℝ) := by exact_mod_cast hb
    have h100 : N ≤ 100^6 := hhi
    exact failure_of_linear_cap hN h100 (c := 9/100) (by norm_num) (by linarith) (by norm_num)
  · exact fails_through_80_pow_6 hN (by omega)

theorem witness_cutoff_above_one_trillion {N0 : ℕ}
    (h : ∀ N, N0 ≤ N → Even N → passes N) : 1000000000000 < N0 := by
  by_contra! hm
  exact (fails_through_one_trillion (N := 1000000000000) (by decide) (by decide))
    (h _ hm (by decide))

end FermatFiniteObstruction

#print axioms FermatFiniteObstruction.fails_through_49_pow_6

#print axioms FermatFiniteObstruction.fails_through_80_pow_6

#print axioms FermatFiniteObstruction.fails_through_one_trillion

#print axioms FermatFiniteObstruction.witness_cutoff_above_one_trillion
