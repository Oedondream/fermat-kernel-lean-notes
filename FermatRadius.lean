import FermatAnalyticSums

namespace FermatRadius
open FermatPowerTail FermatPackedFibers

noncomputable def scale (N : ℕ) : ℝ := (N : ℝ) * Real.sqrt (N : ℝ)

theorem scale_nonneg (N : ℕ) : 0 ≤ scale N := by unfold scale; positivity

theorem radius_sq_bounds {N : ℕ} {ij : ℕ × ℕ} (hi : 0 < ij.1) (hj : 0 < ij.2) :
    (radius N ij : ℝ)^2 ≤ (N : ℝ)/((ij.1 : ℝ)*(ij.2 : ℝ)) ∧
    (N : ℝ)/((ij.1 : ℝ)*(ij.2 : ℝ)) < ((radius N ij : ℝ)+1)^2 := by
  have hpos := Nat.mul_pos hi hj
  have hlo := (Nat.le_div_iff_mul_le hpos).1 (Nat.sqrt_le' (N/(ij.1*ij.2)))
  have hup := (Nat.div_lt_iff_lt_mul hpos).1 (Nat.lt_succ_sqrt' (N/(ij.1*ij.2)))
  have hp : 0 < (ij.1 : ℝ)*(ij.2 : ℝ) := by exact_mod_cast hpos
  constructor
  · apply (le_div_iff₀ hp).2
    exact_mod_cast hlo
  · apply (div_lt_iff₀ hp).2
    exact_mod_cast hup

theorem cube_le_mass {N : ℕ} {ij : ℕ × ℕ} (hi : 0 < ij.1) (hj : 0 < ij.2) :
    (radius N ij : ℝ)^3 ≤ scale N*mass ij.1*mass ij.2 := by
  let i : ℝ := (ij.1 : ℝ)
  let j : ℝ := (ij.2 : ℝ)
  let D : ℝ := (radius N ij : ℝ)
  have hip : 0 < i := by dsimp [i]; exact_mod_cast hi
  have hjp : 0 < j := by dsimp [j]; exact_mod_cast hj
  have hiS := Real.sqrt_pos.2 hip
  have hjS := Real.sqrt_pos.2 hjp
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hq : 0 ≤ (N : ℝ)/(i*j) := div_nonneg hN (mul_nonneg hip.le hjp.le)
  have hD2 : D^2 ≤ (N : ℝ)/(i*j) := (radius_sq_bounds hi hj).1
  have hD1 : D ≤ Real.sqrt ((N : ℝ)/(i*j)) := by
    have h := Real.sqrt_le_sqrt hD2
    rw [Real.sqrt_sq hD] at h
    exact h
  have hform : Real.sqrt ((N : ℝ)/(i*j)) = Real.sqrt (N : ℝ)/(Real.sqrt i*Real.sqrt j) := by
    rw [Real.sqrt_div hN, Real.sqrt_mul hip.le]
  calc
    D^3 = D^2*D := pow_succ _ _
    _ ≤ ((N : ℝ)/(i*j)) * Real.sqrt ((N : ℝ)/(i*j)) := mul_le_mul hD2 hD1 hD hq
    _ = scale N * mass ij.1 * mass ij.2 := by
      rw [hform]
      change (N : ℝ)/(i*j) * (Real.sqrt (N : ℝ) / (Real.sqrt i*Real.sqrt j)) =
        (N : ℝ)*Real.sqrt (N : ℝ)*(i*Real.sqrt i)⁻¹*(j*Real.sqrt j)⁻¹
      field_simp [hip.ne',hjp.ne',hiS.ne',hjS.ne']
      <;> ring

theorem log_radius_small_product {N : ℕ} {ij : ℕ × ℕ} (hN : 256 ≤ N)
    (hi : 0 < ij.1) (hj : 0 < ij.2) (hsmall : ij.1*ij.2 ≤ N.sqrt) :
    2 ≤ radius N ij ∧ Real.log (N : ℝ) / 8 ≤ Real.log (radius N ij : ℝ) := by
  let x : ℝ := (N : ℝ)
  let D : ℝ := (radius N ij : ℝ)
  let Q : ℝ := (ij.1 : ℝ)*(ij.2 : ℝ)
  have hx : 256 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast Nat.mul_pos hi hj
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have ht : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.2 hs
  have hQs : Q ≤ Real.sqrt x := by
    have hh : (N.sqrt : ℝ)^2 ≤ x := by dsimp [x]; exact_mod_cast Nat.sqrt_le' N
    have hh' := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq (Nat.cast_nonneg _)] at hh'
    exact (by dsimp [Q]; exact_mod_cast hsmall : Q ≤ (N.sqrt : ℝ)).trans hh'
  have hlow : Real.sqrt x ≤ x/Q := by
    apply (le_div_iff₀ hQ).2
    calc
      Real.sqrt x * Q ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left hQs hs.le
      _ = x := Real.mul_self_sqrt hx0.le
  have hup : x/Q < (D+1)^2 := (radius_sq_bounds hi hj).2
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hroot : Real.sqrt (Real.sqrt x) ≤ D+1 := by
    have hh := Real.sqrt_le_sqrt (hlow.trans hup.le)
    rwa [Real.sqrt_sq (by linarith : 0 ≤ D+1)] at hh
  have hfour : 4 ≤ Real.sqrt (Real.sqrt x) := by
    calc
      4 = Real.sqrt (Real.sqrt 256) := by
        rw [show (256:ℝ) = 16^2 by norm_num, Real.sqrt_sq (by norm_num),
          show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ _ := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hx)
  have hD3 : 3 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hbound : Real.sqrt (Real.sqrt x) / 2 ≤ D := by linarith
  have hl := (Real.log_le_log_iff (by positivity : 0 < Real.sqrt (Real.sqrt x) / 2) hDpos).2 hbound
  rw [Real.log_div ht.ne' (by norm_num), Real.log_sqrt hs.le, Real.log_sqrt hx0.le] at hl
  have hlog : 8*Real.log 2 ≤ Real.log x := by
    have hh := (Real.log_le_log_iff (by norm_num : 0 < (2:ℝ)^8) hx0).2
      (by norm_num; exact hx)
    rw [Real.log_pow, Nat.cast_ofNat] at hh
    exact hh
  constructor
  · change 2 ≤ radius N ij
    have hd2 : (2:ℝ) ≤ (radius N ij : ℝ) := by change 2 ≤ D; linarith
    exact_mod_cast hd2
  · change Real.log x / 8 ≤ Real.log D
    linarith

end FermatRadius

#print axioms FermatRadius.cube_le_mass
#print axioms FermatRadius.log_radius_small_product
