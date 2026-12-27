import Case2A0
import Mathlib.Tactic.Linarith

namespace FA1D

/-! ### Case 2 Branch A (`d % 2 = 1 ∨ S_all % 2 = 1`): Modular helper decomposition -/

private theorem c2StarA_dw_sum_eq {dw : ℕ} {P : ℤ} {i : ℕ} (hi : 1 ≤ i) :
    ∑ m ∈ Finset.range i, (if m = 0 then (dw : ℤ) else 0) * P = (dw : ℤ) * P := by
  rw [show Finset.range i = insert 0 (Finset.Ico 1 i) by ext x; simp; omega,
      Finset.sum_insert (by simp)]
  have hz : ∑ m ∈ Finset.Ico 1 i, (if m = 0 then (dw : ℤ) else 0) * P = 0 :=
    Finset.sum_eq_zero fun m hm => by simp [show m ≠ 0 by simp at hm; omega]
  rw [hz]; simp

private theorem c2StarA_dw_Ico_eq {dw : ℕ} {P : ℤ} {i j : ℕ} (hij : i < j) :
    ∑ m ∈ Finset.Ico i j, (if m = 0 then (dw : ℤ) else 0) * P =
    (if i = 0 then (dw : ℤ) else 0) * P := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [show Finset.Ico 0 j = insert 0 (Finset.Ico 1 j) by ext x; simp; omega,
        Finset.sum_insert (by simp)]
    have hz : ∑ m ∈ Finset.Ico 1 j, (if m = 0 then (dw : ℤ) else 0) * P = 0 :=
      Finset.sum_eq_zero fun m hm => by simp [show m ≠ 0 by simp at hm; omega]
    rw [hz]; simp
  · simp only [hi0, ite_false, zero_mul]
    exact Finset.sum_eq_zero fun m hm => by simp [show m ≠ 0 by simp at hm; omega]

private theorem c2StarA_rH_bounds_eq
    {d k h u dw Cabs r0 : ℕ} {P A Ctot A_i C_i rHZ_i : ℤ} {i : ℕ}
    (hd_pos : 1 ≤ d) (hk3 : 3 ≤ k) (hk_odd : k = 2 * h + 1) (_hh_pos : 1 ≤ h)
    (hu_ge : 6 ≤ u) (hhu : h ≤ u) (hdw_lo : (2 * d + 4) * d ≤ dw) (hr0_le : r0 ≤ 2)
    (hP_eq : P = 2 * (k : ℤ) * (u : ℤ) - (h : ℤ))
    (hP_pos : 1 ≤ P) (hP_ge_ku : (k : ℤ) * (u : ℤ) ≤ P)
    (hP_big : (Cabs : ℤ) + 2 * (d : ℤ) * ((k : ℤ) + (h : ℤ) + 1) + 10 < P)
    (hA_pos : 1 ≤ A) (hA_hi : A ≤ (d : ℤ) * (2 * (k : ℤ) + 1))
    (hAi_lo : 0 ≤ A_i) (hAi_hi : A_i ≤ A)
    (hCtot : |Ctot| ≤ (Cabs : ℤ)) (hCi : |C_i| ≤ (Cabs : ℤ))
    (hi1 : 1 ≤ i) (hid : i < d)
    (hd_ri : (d : ℤ) * (rHZ_i - (r0 : ℤ)) =
      ((d : ℤ) - (i : ℤ)) * (dw : ℤ) * P +
      ((d : ℤ) * A_i - (i : ℤ) * A) * (u : ℤ) +
      ((i : ℤ) * Ctot - (d : ℤ) * C_i)) :
    2 ≤ rHZ_i ∧ rHZ_i ≤ ((dw + 3 * d + 2 : ℕ) : ℤ) * P := by
  have hct := abs_le.mp hCtot
  have hpc := abs_le.mp hCi
  have hdw_z : (2 * (d : ℤ) + 4) * (d : ℤ) ≤ (dw : ℤ) := by exact_mod_cast hdw_lo
  have hC_lo : -2 * (d : ℤ) * (Cabs : ℤ) ≤ (i : ℤ) * Ctot - (d : ℤ) * C_i := by
    nlinarith only [hct.1, hpc.2, hi1, hid]
  have hC_hi : (i : ℤ) * Ctot - (d : ℤ) * C_i ≤ 2 * (d : ℤ) * (Cabs : ℤ) := by
    nlinarith only [hct.2, hpc.1, hi1, hid]
  constructor
  · have hpos_m : (dw : ℤ) * P ≤ ((d : ℤ) - (i : ℤ)) * (dw : ℤ) * P := by
      have h1 : (dw : ℤ) ≤ ((d : ℤ) - (i : ℤ)) * (dw : ℤ) := by nlinarith only [hid, hdw_z, hd_pos]
      exact mul_le_mul_of_nonneg_right h1 (by omega)
    have hP_2k : (2 * (k : ℤ) - 1) * (u : ℤ) ≤ P := by
      have : (h : ℤ) ≤ (u : ℤ) := by exact_mod_cast hhu
      linarith [hP_eq]
    have hdwP_tight : ((2 * (d : ℤ) + 4) * (d : ℤ)) * (2 * (k : ℤ) - 1) * (u : ℤ) ≤ (dw : ℤ) * P := by
      calc ((2 * (d : ℤ) + 4) * (d : ℤ)) * (2 * (k : ℤ) - 1) * (u : ℤ)
          = ((2 * (d : ℤ) + 4) * (d : ℤ)) * ((2 * (k : ℤ) - 1) * (u : ℤ)) := by ring
        _ ≤ (dw : ℤ) * P := mul_le_mul hdw_z hP_2k (by nlinarith only [hk3, hu_ge]) (by nlinarith only [hdw_z, hd_pos])
    have hiA_u : (i : ℤ) * A * (u : ℤ) ≤ ((d : ℤ) - 1) * (d : ℤ) * (2 * (k : ℤ) + 1) * (u : ℤ) := by
      have h1 : (i : ℤ) * A ≤ ((d : ℤ) - 1) * ((d : ℤ) * (2 * (k : ℤ) + 1)) :=
        mul_le_mul (by omega) hA_hi (by omega) (by omega)
      have := mul_le_mul_of_nonneg_right h1 (by omega : (0 : ℤ) ≤ u)
      linarith
    have hku_big : 2 * (Cabs : ℤ) + 2 ≤ 4 * (k : ℤ) * (u : ℤ) := by
      have h1 : (Cabs : ℤ) + 10 < P := by nlinarith only [hP_big, hd_pos, hk3]
      linarith [h1, hP_eq]
    have hpos_alg : 4 * (k : ℤ) ≤
        (2 * (d : ℤ) + 4) * (2 * (k : ℤ) - 1) - ((d : ℤ) - 1) * (2 * (k : ℤ) + 1) := by
      nlinarith only [hd_pos, hk3]
    have hdiff_ge : (d : ℤ) * (2 * (Cabs : ℤ) + 2) ≤
        ((2 * (d : ℤ) + 4) * (d : ℤ)) * (2 * (k : ℤ) - 1) * (u : ℤ) -
        ((d : ℤ) - 1) * (d : ℤ) * (2 * (k : ℤ) + 1) * (u : ℤ) := by
      have hmul : (d : ℤ) * (4 * (k : ℤ) * (u : ℤ)) ≤
          (d : ℤ) * (((2 * (d : ℤ) + 4) * (2 * (k : ℤ) - 1) - ((d : ℤ) - 1) * (2 * (k : ℤ) + 1)) * (u : ℤ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpos_alg (by omega)) (by omega)
      have h2 := mul_le_mul_of_nonneg_left hku_big (by omega : (0 : ℤ) ≤ d)
      linarith
    have hpa_nn : 0 ≤ (d : ℤ) * A_i * (u : ℤ) := by positivity
    have hlow : 2 * (d : ℤ) ≤ (d : ℤ) * (rHZ_i - (r0 : ℤ)) := by
      linarith [hd_ri, hpos_m, hdwP_tight, hiA_u, hdiff_ge, hpa_nn, hC_lo]
    nlinarith only [hlow, hd_pos]
  · have hAu_le : A * (u : ℤ) ≤ 3 * (d : ℤ) * P := by
      have h1 : A ≤ 3 * (d : ℤ) * (k : ℤ) := by nlinarith only [hA_hi, hk3, hd_pos]
      calc A * (u : ℤ) ≤ (3 * (d : ℤ) * (k : ℤ)) * (u : ℤ) := mul_le_mul_of_nonneg_right h1 (by omega)
        _ = 3 * (d : ℤ) * ((k : ℤ) * (u : ℤ)) := by ring
        _ ≤ 3 * (d : ℤ) * P := mul_le_mul_of_nonneg_left hP_ge_ku (by omega)
    have h1 : ((d : ℤ) - (i : ℤ)) * (dw : ℤ) * P ≤ (d : ℤ) * (dw : ℤ) * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by omega) (by omega)) (by omega)
    have h2 : ((d : ℤ) * A_i - (i : ℤ) * A) * (u : ℤ) ≤ 3 * (d : ℤ) * (d : ℤ) * P := by
      have hpa_u : A_i * (u : ℤ) ≤ A * (u : ℤ) := mul_le_mul_of_nonneg_right hAi_hi (by omega)
      have hiA_nn : 0 ≤ (i : ℤ) * A * (u : ℤ) := by positivity
      have hd_Au := mul_le_mul_of_nonneg_left (le_trans hpa_u hAu_le) (by omega : (0 : ℤ) ≤ d)
      linarith
    have h3 : (d : ℤ) * (r0 : ℤ) + 2 * (d : ℤ) * (Cabs : ℤ) ≤ 2 * (d : ℤ) * P := by
      have hr : (r0 : ℤ) ≤ 2 := by exact_mod_cast hr0_le
      have hinner : (r0 : ℤ) + 2 * (Cabs : ℤ) ≤ 2 * P := by
        nlinarith only [hP_big, hd_pos, hk3, hr]
      have hmul := mul_le_mul_of_nonneg_left hinner (by omega : (0 : ℤ) ≤ (d : ℤ))
      linarith
    have htot_hi : (d : ℤ) * rHZ_i ≤ (d : ℤ) * ((dw + 3 * d + 2 : ℕ) : ℤ) * P := by
      push_cast; linarith [hd_ri, h1, h2, hC_hi, h3]
    exact le_of_mul_le_mul_left (by linarith [htot_hi] : (d : ℤ) * rHZ_i ≤ (d : ℤ) * (((dw + 3 * d + 2 : ℕ) : ℤ) * P)) (by omega)

private theorem c2StarA_noncoll_core
    {d k h dw Cabs i t : ℕ} {u P A M Ctot Nhalf Aij Cij diff f s_f c_f : ℤ}
    (hd_pos : 1 ≤ d) (hk3 : 3 ≤ k) (hh_pos : 1 ≤ h)
    (ht1 : 1 ≤ t) (htd : t < d)
    (hP_pos : 1 ≤ P) (hP_eq : P = 2 * (k : ℤ) * u - (h : ℤ))
    (hM_eq : M = 2 * (k : ℤ) * (dw : ℤ) + A) (hM_pos : 1 ≤ M)
    (hM_cop : Nat.Coprime M.natAbs d)
    (hNhalf : (d : ℤ) * Nhalf = M * u - ((dw : ℤ) * (h : ℤ) + Ctot))
    (hdiff : diff = (if i = 0 then (dw : ℤ) else 0) * P + Aij * u - Cij - (t : ℤ) * Nhalf)
    (_hA_pos : 1 ≤ A) (hA_hi : A ≤ (d : ℤ) * (2 * (k : ℤ) + 1))
    (hAij_lo : 0 ≤ Aij) (hAij_hi : Aij ≤ A)
    (hCtot : |Ctot| ≤ (Cabs : ℤ)) (hCij : |Cij| ≤ (Cabs : ℤ))
    (hcf_abs : |c_f| ≤ (d : ℤ) * (2 * (k : ℤ) + (h : ℤ)))
    (hfeq : 2 * (k : ℤ) * (d : ℤ) * f = (d : ℤ) * s_f * P + c_f)
    (hP_huge : (d : ℤ) * (d : ℤ) * (2 * (k : ℤ) + 1) * (h : ℤ) +
      4 * (k : ℤ) * (d : ℤ) * (Cabs : ℤ) + (d : ℤ) * (2 * (k : ℤ) + (h : ℤ)) < P) :
    diff % P ≠ f % P := by
  intro hmod
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
  set Qij : ℤ := 2 * (k : ℤ) * (d : ℤ) * (if i = 0 then (dw : ℤ) else 0) + ((d : ℤ) * Aij - (t : ℤ) * M)
  set Rij : ℤ := ((d : ℤ) * Aij - (t : ℤ) * A) * (h : ℤ) +
    2 * (k : ℤ) * ((t : ℤ) * Ctot - (d : ℤ) * Cij)
  have h2kd_eq : 2 * (k : ℤ) * (d : ℤ) * diff = Qij * P + Rij := by
    have h2ku : 2 * (k : ℤ) * u = P + (h : ℤ) := by linarith [hP_eq]
    have hraw : 2 * (k : ℤ) * (d : ℤ) * diff =
        2 * (k : ℤ) * (d : ℤ) * (if i = 0 then (dw : ℤ) else 0) * P +
        ((d : ℤ) * Aij - (t : ℤ) * M) * (2 * (k : ℤ) * u) +
        2 * (k : ℤ) * ((t : ℤ) * ((dw : ℤ) * (h : ℤ) + Ctot) - (d : ℤ) * Cij) := by
      rw [hdiff]
      calc 2 * (k : ℤ) * (d : ℤ) * ((if i = 0 then (dw : ℤ) else 0) * P + Aij * u - Cij - (t : ℤ) * Nhalf)
          = 2 * (k : ℤ) * (d : ℤ) * (if i = 0 then (dw : ℤ) else 0) * P +
            (d : ℤ) * Aij * (2 * (k : ℤ) * u) - 2 * (k : ℤ) * (d : ℤ) * Cij -
            2 * (k : ℤ) * (t : ℤ) * ((d : ℤ) * Nhalf) := by ring
        _ = _ := by rw [hNhalf]; ring
    rw [hraw, h2ku]; dsimp only [Qij, Rij]; rw [hM_eq]; ring
  have hmul_P : (Qij - (d : ℤ) * s_f - 2 * (k : ℤ) * (d : ℤ) * m) * P = c_f - Rij := by
    have := congrArg (fun x : ℤ => 2 * (k : ℤ) * (d : ℤ) * x) hm
    linarith [h2kd_eq, hfeq]
  have h1 : |(d : ℤ) * Aij - (t : ℤ) * A| ≤ (d : ℤ) * A := by
    rw [abs_le]; constructor <;> nlinarith only [hAij_lo, hAij_hi, ht1, htd]
  have h2 : |(t : ℤ) * Ctot - (d : ℤ) * Cij| ≤ 2 * (d : ℤ) * (Cabs : ℤ) := by
    have hct := abs_le.mp hCtot; have hcj := abs_le.mp hCij
    rw [abs_le]; constructor <;> nlinarith only [hct.1, hct.2, hcj.1, hcj.2, ht1, htd]
  have hR_le : |Rij| ≤ (d : ℤ) * A * (h : ℤ) + 4 * (k : ℤ) * (d : ℤ) * (Cabs : ℤ) := by
    dsimp only [Rij]
    calc |((d : ℤ) * Aij - (t : ℤ) * A) * (h : ℤ) + 2 * (k : ℤ) * ((t : ℤ) * Ctot - (d : ℤ) * Cij)|
        ≤ |((d : ℤ) * Aij - (t : ℤ) * A) * (h : ℤ)| + |2 * (k : ℤ) * ((t : ℤ) * Ctot - (d : ℤ) * Cij)| := abs_add_le _ _
      _ = |(d : ℤ) * Aij - (t : ℤ) * A| * (h : ℤ) + 2 * (k : ℤ) * |(t : ℤ) * Ctot - (d : ℤ) * Cij| := by
          have hh0 : (0 : ℤ) ≤ (h : ℤ) := by positivity
          have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
          have hmul_abs : ∀ a b : ℤ, 0 ≤ b → |a * b| = |a| * b := fun a b hb => by
            rcases le_or_gt 0 a with ha | ha
            · rw [abs_of_nonneg (mul_nonneg ha hb), abs_of_nonneg ha]
            · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hb), abs_of_neg ha]; ring
          rw [hmul_abs _ _ hh0, mul_comm (2 * (k : ℤ)) _, hmul_abs _ _ hk0, mul_comm _ (2 * (k : ℤ))]
      _ ≤ _ := by nlinarith only [h1, h2, hk3, hh_pos]
  have hterm1 : (d : ℤ) * A * (h : ℤ) ≤ (d : ℤ) * (d : ℤ) * (2 * (k : ℤ) + 1) * (h : ℤ) := by
    have h1 : (d : ℤ) * A ≤ (d : ℤ) * ((d : ℤ) * (2 * (k : ℤ) + 1)) :=
      mul_le_mul_of_nonneg_left hA_hi (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 (by omega : (0 : ℤ) ≤ (h : ℤ))
    linarith
  have habs_lt : |c_f - Rij| < P := by
    have htri : |c_f - Rij| ≤ |c_f| + |Rij| := by
      calc |c_f - Rij| = |c_f + (-Rij)| := by ring_nf
        _ ≤ |c_f| + |-Rij| := abs_add_le _ _
        _ = |c_f| + |Rij| := by rw [abs_neg]
    linarith [htri, hcf_abs, hR_le, hterm1, hP_huge]
  have hcoeff0 : Qij - (d : ℤ) * s_f - 2 * (k : ℤ) * (d : ℤ) * m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn | hp
    · have : Qij - (d : ℤ) * s_f - 2 * (k : ℤ) * (d : ℤ) * m ≤ -1 := by omega
      nlinarith only [this, (abs_lt.mp habs_lt).1, hmul_P, hP_pos]
    · have : 1 ≤ Qij - (d : ℤ) * s_f - 2 * (k : ℤ) * (d : ℤ) * m := by omega
      nlinarith only [this, (abs_lt.mp habs_lt).2, hmul_P, hP_pos]
  have hd_Q : (d : ℤ) ∣ Qij := ⟨s_f + 2 * (k : ℤ) * m, by linarith⟩
  have hd_tM : (d : ℤ) ∣ (t : ℤ) * M := by
    rw [show (t : ℤ) * M = (d : ℤ) * (2 * (k : ℤ) * (if i = 0 then (dw : ℤ) else 0) + Aij) - Qij by
      dsimp only [Qij]; ring]
    exact dvd_sub (dvd_mul_right _ _) hd_Q
  have hnat_tM : d ∣ t * M.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    push_cast; rw [abs_of_nonneg (by omega : 0 ≤ M)]; exact hd_tM
  exact absurd (Nat.le_of_dvd ht1 (hM_cop.symm.dvd_of_dvd_mul_right hnat_tM)) (by omega)

theorem exists_c2Star_A {c μ ℓ N : ℕ} (hc : 2 ≤ c) (hμ : c < μ) (hℓ : 1 ≤ ℓ)
    (halt : c2StarUseAlt (μ - c) ℓ = true) :
    Nonempty (C2StarParams c μ ℓ N) := by
  set d := μ - c; set q := c - 1; set tTerm := c2TTerm d ℓ; set k := c2K d ℓ; set h := c2H d ℓ
  have hd_pos : 1 ≤ d := by omega
  have hq_pos : 1 ≤ q := by omega
  have hk_odd : k = 2 * h + 1 := c2K_odd d ℓ
  have hk3 : 3 ≤ k := c2K_ge_3 hd_pos hℓ
  have hh_pos : 1 ≤ h := by omega
  set isW3 : ℕ → Bool := c2StarIsW3 d ℓ
  let SOf : ℕ → ℕ := fun j => c2StarSHub d ℓ j
  let LbOf : ℕ → ℕ := fun i => c2StarLbAlt k (isW3 ((i + 1) % d)) (SOf ((i + 1) % d))
  let DOf : ℕ → ℕ := fun i => (c2WalkAlt h (LbOf i) k).2
  let csOf : ℕ → ℤ := fun i =>
    let j := (i + 1) % d
    ((c2StarTargetS (isW3 j) (SOf j) : ℤ) - 2 * ((c2WalkAlt h (LbOf i) k).1 : ℤ)) / (k : ℤ)
  let aOf : ℕ → ℤ := fun i => c2StarAVal k (isW3 ((i + 1) % d)) (SOf ((i + 1) % d))
  let cOf : ℕ → ℤ := fun i => (DOf i : ℤ) + csOf i / 2 + 1
  have hS_ge2 : ∀ j < d, 2 ≤ SOf j := fun j _ => by
    simp only [SOf, c2StarSHub, halt, ite_true]
    split_ifs
    · have : 12 ≤ k * (k + 1) := by nlinarith only [hk3]
      change 2 ≤ 1 + k * (k + 1) / 2
      omega
    · omega
  have hseg_i : ∀ i < d,
      (1 ≤ LbOf i ∧ LbOf i ≤ k) ∧
      (2 * ((c2WalkAlt h (LbOf i) k).1 : ℤ) - (c2StarEb (isW3 ((i + 1) % d)) (SOf ((i + 1) % d)) : ℤ) +
        (c2StarUe (isW3 ((i + 1) % d)) : ℤ) + csOf i * (k : ℤ) = (SOf ((i + 1) % d) : ℤ)) ∧
      ((k : ℤ) * (csOf i + 2 * (DOf i : ℤ)) =
        (SOf ((i + 1) % d) : ℤ) + (c2StarEb (isW3 ((i + 1) % d)) (SOf ((i + 1) % d)) : ℤ) -
        (c2StarUe (isW3 ((i + 1) % d)) : ℤ) - 2 * (k : ℤ) + 2 * (LbOf i : ℤ) * (h : ℤ)) ∧
      (csOf i % 2 = 0) :=
    fun i _ => c2Star_seg_alt_props hh_pos hk_odd (hS_ge2 ((i + 1) % d) (Nat.mod_lt _ hd_pos))
  have hsum_A : ∑ i ∈ Finset.range d, aOf i = ∑ j ∈ Finset.range d, c2StarAVal k (isW3 j) (SOf j) := by
    refine Finset.sum_bij (fun i _ => (i + 1) % d)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hd_pos)) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb heq
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
      by_cases ha1 : a + 1 = d <;> by_cases hb1 : b + 1 = d
      · omega
      · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    · intro j hj; have hj' := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · exact ⟨d - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hd_pos, Nat.mod_self, hj0]⟩
      · exact ⟨j - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj']⟩
  set A := ∑ i ∈ Finset.range d, aOf i
  set Ctot := ∑ i ∈ Finset.range d, cOf i
  have hAj := c2StarA_pos_and_joint_coprime hd_pos hℓ halt
  have hA_pos : 1 ≤ A := by rw [hsum_A]; exact hAj.1
  have hjoint : ∀ p ∈ d.primeFactors, ¬ ((p : ℤ) ∣ (2 * k : ℕ) ∧ (p : ℤ) ∣ A) := by rw [hsum_A]; exact hAj.2
  have ha_lo : ∀ m < d, 0 ≤ aOf m := fun m hm => by
    have hlb : 1 ≤ c2StarLbAlt k (isW3 ((m + 1) % d)) (SOf ((m + 1) % d)) := (hseg_i m hm).1.1
    dsimp only [aOf, c2StarAVal]; unfold c2StarEb c2StarUe
    cases h : isW3 ((m + 1) % d) <;> simp [h] at hlb ⊢ <;> omega
  have hA_hi : A ≤ (d : ℤ) * (2 * (k : ℤ) + 1) := by
    calc ∑ i ∈ Finset.range d, aOf i
        ≤ ∑ _i ∈ Finset.range d, (2 * (k : ℤ) + 1) := Finset.sum_le_sum fun i hi => by
          have hlb : c2StarLbAlt k (isW3 ((i + 1) % d)) (SOf ((i + 1) % d)) ≤ k := (hseg_i i (Finset.mem_range.mp hi)).1.2
          dsimp only [aOf, c2StarAVal]; unfold c2StarEb c2StarUe
          cases h : isW3 ((i + 1) % d) <;> simp [h] at hlb ⊢ <;> omega
      _ = (d : ℤ) * (2 * (k : ℤ) + 1) := by simp
  set dw := coprimeShift d A.natAbs + (2 * d + 4) * d
  have hdw_lo : (2 * d + 4) * d ≤ dw := by omega
  have hdw_ge : 2 ≤ dw := by
    have : 6 * d ≤ (2 * d + 4) * d := by nlinarith only [hd_pos]
    omega
  set M : ℤ := (2 * k : ℕ) * (dw : ℤ) + A
  have hM_pos : 1 ≤ M := by
    have : (0 : ℤ) ≤ ((2 * k : ℕ) : ℤ) * (dw : ℤ) := by positivity
    linarith
  have hM_cop : Nat.Coprime M.natAbs d :=
    coprime_mul_coprimeShift_add (m := d) (a := 2 * k) (r := 2 * d + 4) (b := A) hd_pos hjoint
  obtain ⟨invM, _, hinv_eq⟩ := exists_mod_inv hd_pos hM_cop
  set B_rhs : ℤ := (dw : ℤ) * (h : ℤ) + Ctot
  set u0 : ℕ := ((B_rhs % (d : ℤ)).toNat * invM) % d
  have hu0_mod : (M * (u0 : ℤ) - B_rhs) % (d : ℤ) = 0 := by
    by_cases hd1 : d = 1
    · rw [hd1]; simp
    · rw [ite_eq_right hd1] at hinv_eq
      have hbr_eq := Int.toNat_of_nonneg (Int.emod_nonneg B_rhs (by omega : (d : ℤ) ≠ 0))
      have hinv_z : (M * (invM : ℤ)) % (d : ℤ) = 1 := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hinv_eq
        rw [Int.natCast_emod, Nat.cast_mul, Nat.cast_natAbs, abs_of_nonneg (by omega : 0 ≤ M)] at this
        simpa using this
      have hu0_z : (M * (u0 : ℤ)) % (d : ℤ) = B_rhs % (d : ℤ) := by
        dsimp only [u0]
        rw [Int.mul_emod, Int.natCast_emod, Int.emod_emod, ← Int.mul_emod]
        rw [Nat.cast_mul, hbr_eq]
        rw [show M * (B_rhs % (d : ℤ) * (invM : ℤ)) =
            B_rhs % (d : ℤ) * (M * (invM : ℤ)) by ring]
        rw [Int.mul_emod, hinv_z]; simp
      rw [Int.sub_emod, hu0_z, sub_self, Int.zero_emod]
  let Cabs : ℕ := ∑ i ∈ Finset.range d, (cOf i).natAbs
  let rBig : ℕ := 5 * Cabs + 4 * d * k * h + 4 * d * (k + h + 1) + 2 * d * (dw + 1) + N + 20
  set u := u0 + rBig * d
  have hu_ge : 6 ≤ u := by
    have : 20 ≤ rBig * d := by nlinarith only [hd_pos, show 20 ≤ rBig by omega]
    omega
  set P := c2P true k h u
  have hP_eq_z : (P : ℤ) = 2 * (k : ℤ) * (u : ℤ) - (h : ℤ) := by
    dsimp only [P, c2P]; simp only [Bool.true_eq_false, ite_false]
    zify [show h ≤ 2 * k * u by nlinarith only [hk_odd, hh_pos, hu_ge]]
  have hP_ge_ku : (k : ℤ) * (u : ℤ) ≤ (P : ℤ) := by nlinarith only [hP_eq_z, hk_odd, hh_pos, hu_ge]
  have hP_pos : 1 ≤ P := by
    have : (1 : ℤ) ≤ (k : ℤ) * (u : ℤ) := by nlinarith only [hk3, hu_ge]
    linarith
  have hkd_r : (k : ℤ) * (d : ℤ) * (rBig : ℤ) ≤ (P : ℤ) := by
    have hr_u : (rBig : ℤ) * (d : ℤ) ≤ (u : ℤ) := by exact_mod_cast (show rBig * d ≤ u by omega)
    calc (k : ℤ) * (d : ℤ) * (rBig : ℤ) = (k : ℤ) * ((rBig : ℤ) * (d : ℤ)) := by ring
      _ ≤ (k : ℤ) * (u : ℤ) := mul_le_mul_of_nonneg_left hr_u (by omega)
      _ ≤ (P : ℤ) := hP_ge_ku
  have hP_huge : (d : ℤ) * (d : ℤ) * (2 * (k : ℤ) + 1) * (h : ℤ) +
      4 * (k : ℤ) * (d : ℤ) * (Cabs : ℤ) + (d : ℤ) * (2 * (k : ℤ) + (h : ℤ)) < (P : ℤ) := by
    have hr : 5 * (Cabs : ℤ) + 4 * (d : ℤ) * (k : ℤ) * (h : ℤ) + 4 * (d : ℤ) * ((k : ℤ) + (h : ℤ) + 1) + 20 ≤ (rBig : ℤ) := by
      dsimp only [rBig]; push_cast
      have : (0 : ℤ) ≤ 2 * (d : ℤ) * ((dw : ℤ) + 1) + (N : ℤ) := by positivity
      linarith
    have hkd_mul := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℤ) ≤ (k : ℤ) * (d : ℤ))
    have h3 : (d : ℤ) * (d : ℤ) * (2 * (k : ℤ) + 1) * (h : ℤ) ≤ 4 * (k : ℤ) * (d : ℤ) * ((d : ℤ) * (k : ℤ) * (h : ℤ)) := by
      have : (2 * (k : ℤ) + 1) ≤ 4 * (k : ℤ) * (k : ℤ) := by nlinarith only [hk3]
      calc (d : ℤ) * (d : ℤ) * (2 * (k : ℤ) + 1) * (h : ℤ)
          ≤ (d : ℤ) * (d : ℤ) * (4 * (k : ℤ) * (k : ℤ)) * (h : ℤ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by omega)
        _ = 4 * (k : ℤ) * (d : ℤ) * ((d : ℤ) * (k : ℤ) * (h : ℤ)) := by ring
    have h4 : (d : ℤ) * (2 * (k : ℤ) + (h : ℤ)) ≤ 4 * (k : ℤ) * (d : ℤ) * ((d : ℤ) * ((k : ℤ) + (h : ℤ) + 1)) := by
      have h1 : 2 * (k : ℤ) + (h : ℤ) ≤ 4 * (k : ℤ) * ((k : ℤ) + (h : ℤ) + 1) := by nlinarith only [hk3, hh_pos]
      have h2 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
      calc (d : ℤ) * (2 * (k : ℤ) + (h : ℤ))
          ≤ (d : ℤ) * (4 * (k : ℤ) * ((k : ℤ) + (h : ℤ) + 1)) := mul_le_mul_of_nonneg_left h1 (by omega)
        _ ≤ (d : ℤ) * (d : ℤ) * (4 * (k : ℤ) * ((k : ℤ) + (h : ℤ) + 1)) := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ (d : ℤ) * (4 * (k : ℤ) * ((k : ℤ) + (h : ℤ) + 1)))
            linarith
        _ = 4 * (k : ℤ) * (d : ℤ) * ((d : ℤ) * ((k : ℤ) + (h : ℤ) + 1)) := by ring
    have hpos_kd : (1 : ℤ) ≤ (k : ℤ) * (d : ℤ) := by nlinarith only [hk3, hd_pos]
    have h5 : 4 * (k : ℤ) * (d : ℤ) * (Cabs : ℤ) ≤ (k : ℤ) * (d : ℤ) * (5 * (Cabs : ℤ)) := by
      have : (0 : ℤ) ≤ (k : ℤ) * (d : ℤ) * (Cabs : ℤ) := by positivity
      linarith
    have hkd_exp : (k : ℤ) * (d : ℤ) * (5 * (Cabs : ℤ) + 4 * (d : ℤ) * (k : ℤ) * (h : ℤ) +
        4 * (d : ℤ) * ((k : ℤ) + (h : ℤ) + 1) + 20) =
        (k : ℤ) * (d : ℤ) * (5 * (Cabs : ℤ)) +
        4 * (k : ℤ) * (d : ℤ) * ((d : ℤ) * (k : ℤ) * (h : ℤ)) +
        4 * (k : ℤ) * (d : ℤ) * ((d : ℤ) * ((k : ℤ) + (h : ℤ) + 1)) +
        20 * ((k : ℤ) * (d : ℤ)) := by ring
    linarith [hkd_r, hkd_mul, hkd_exp, h3, h4, h5, hpos_kd]
  have hP_big : (Cabs : ℤ) + 2 * (d : ℤ) * ((k : ℤ) + (h : ℤ) + 1) + 10 < (P : ℤ) := by
    have hr1 : (Cabs : ℤ) + 2 * (d : ℤ) * ((k : ℤ) + (h : ℤ) + 1) + 10 < (rBig : ℤ) := by
      dsimp only [rBig]; push_cast
      have : (0 : ℤ) ≤ 4 * (Cabs : ℤ) + 4 * (d : ℤ) * (k : ℤ) * (h : ℤ) + 2 * (d : ℤ) * ((k : ℤ) + (h : ℤ) + 1) +
          2 * (d : ℤ) * ((dw : ℤ) + 1) + (N : ℤ) := by positivity
      linarith
    have hr2 : (rBig : ℤ) ≤ (k : ℤ) * (d : ℤ) * (rBig : ℤ) := by
      have : (1 : ℤ) ≤ (k : ℤ) * (d : ℤ) := by nlinarith only [hk3, hd_pos]
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℤ) ≤ (rBig : ℤ))
      linarith
    linarith [hr1, hr2, hkd_r]
  have hM_u_dvd : (d : ℤ) ∣ (M * (u : ℤ) - B_rhs) := Int.dvd_of_emod_eq_zero (by
    rw [show M * (u : ℤ) - B_rhs = (M * (u0 : ℤ) - B_rhs) + M * (rBig : ℤ) * (d : ℤ) by dsimp only [u]; push_cast; ring,
        Int.add_mul_emod_self_right, hu0_mod])
  set Nhalf_z : ℤ := (M * (u : ℤ) - B_rhs) / (d : ℤ)
  have hNhalf_eq : (d : ℤ) * Nhalf_z = M * (u : ℤ) - B_rhs := Int.mul_ediv_cancel' hM_u_dvd
  have hC_sub_abs : ∀ s : Finset ℕ, s ⊆ Finset.range d → |∑ m ∈ s, cOf m| ≤ (Cabs : ℤ) := fun s hs => by
    calc |∑ m ∈ s, cOf m| ≤ ∑ m ∈ s, |cOf m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range d, |cOf m| := Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _
      _ = (Cabs : ℤ) := by dsimp only [Cabs]; push_cast; rfl
  have hCtot_abs : |Ctot| ≤ (Cabs : ℤ) := hC_sub_abs _ subset_rfl
  have hNhalf_nn : 0 ≤ Nhalf_z := by
    have hmu : B_rhs ≤ M * (u : ℤ) := by
      have h1 : (dw : ℤ) * (h : ℤ) ≤ (dw : ℤ) * ((k : ℤ) * (u : ℤ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hk_odd, hh_pos, hu_ge]) (by positivity)
      have h2 : Ctot ≤ (Cabs : ℤ) := (abs_le.mp hCtot_abs).2
      have h3 : (Cabs : ℤ) < (k : ℤ) * (u : ℤ) := by
        have hr_u : (rBig : ℤ) ≤ (u : ℤ) := by
          exact_mod_cast (le_trans (Nat.le_mul_of_pos_right rBig hd_pos) (by omega : rBig * d ≤ u))
        have hcr : (Cabs : ℤ) < (rBig : ℤ) := by
          dsimp only [rBig]; push_cast
          have : (0 : ℤ) ≤ 4 * (Cabs : ℤ) + 4 * (d : ℤ) * (k : ℤ) * (h : ℤ) + 4 * (d : ℤ) * ((k : ℤ) + (h : ℤ) + 1) +
              2 * (d : ℤ) * ((dw : ℤ) + 1) + (N : ℤ) := by positivity
          linarith
        have hru : (u : ℤ) ≤ (k : ℤ) * (u : ℤ) := by nlinarith only [hk3, hu_ge]
        linarith
      have h4 : (dw : ℤ) * (k : ℤ) * (u : ℤ) + (k : ℤ) * (u : ℤ) ≤ M * (u : ℤ) := by
        have hM_ge : (dw : ℤ) * (k : ℤ) + (k : ℤ) ≤ M := by
          dsimp only [M]; push_cast
          have hkd : (k : ℤ) ≤ (k : ℤ) * (dw : ℤ) := by nlinarith only [hk3, hdw_ge]
          linarith [hA_pos, hkd]
        have := mul_le_mul_of_nonneg_right hM_ge (by positivity : (0 : ℤ) ≤ (u : ℤ))
        linarith
      linarith
    nlinarith only [hNhalf_eq, hmu, hd_pos]
  set wStar : ℕ := 2 * q + 2 * dw + 3 * d + 20
  set n : ℕ := 2 * wStar * P + 2 * Nhalf_z.toNat + 1
  have hn_z : (n : ℤ) = 2 * (wStar : ℤ) * (P : ℤ) + 2 * Nhalf_z + 1 := by
    have := Int.toNat_of_nonneg hNhalf_nn; dsimp only [n]; push_cast; linarith
  let wOf : ℕ → ℕ := fun i =>
    if d = 1 then wStar + dw - q else if i = 0 then wStar + dw else if i + 1 = d then wStar - q else wStar
  let stepZ : ℕ → ℤ := fun i => (if i = 0 then (dw : ℤ) else 0) * (P : ℤ) + aOf i * (u : ℤ) - cOf i - Nhalf_z
  let rHZ : ℕ → ℤ := fun i => (c2R0 tTerm : ℤ) + ∑ m ∈ Finset.range i, stepZ m
  have hsum_step : ∑ m ∈ Finset.range d, stepZ m = 0 := by
    have htot : ∑ m ∈ Finset.range d, stepZ m = (dw : ℤ) * (P : ℤ) + A * (u : ℤ) - Ctot - (d : ℤ) * Nhalf_z := by
      dsimp only [stepZ]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_mul, c2StarA_dw_sum_eq hd_pos]
    rw [htot, hNhalf_eq]; dsimp only [M, B_rhs]; push_cast; rw [hP_eq_z]; ring
  have hstep_rHZ : ∀ i < d, rHZ ((i + 1) % d) = rHZ i + stepZ i := fun i hi => by
    by_cases hlast : i + 1 = d
    · rw [hlast, Nat.mod_self]; simp only [rHZ, Finset.range_zero, Finset.sum_empty, add_zero]
      linarith [Finset.sum_range_succ stepZ i, hlast ▸ hsum_step]
    · rw [Nat.mod_eq_of_lt (by omega)]; dsimp only [rHZ]; rw [Finset.sum_range_succ]; ring
  have hdiff_rHZ : ∀ i j : ℕ, i ≤ j → rHZ j - rHZ i = ∑ m ∈ Finset.Ico i j, stepZ m := fun i j hij => by
    dsimp only [rHZ]
    have hu_s : Finset.range i ∪ Finset.Ico i j = Finset.range j := by ext x; simp; omega
    have hdj : Disjoint (Finset.range i) (Finset.Ico i j) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
    rw [← hu_s, Finset.sum_union hdj]; ring
  have hrHZ_b : ∀ i, 1 ≤ i → i < d → 2 ≤ rHZ i ∧ rHZ i ≤ ((dw + 3 * d + 2 : ℕ) : ℤ) * (P : ℤ) := fun i hi1 hid => by
    have hri : rHZ i - (c2R0 tTerm : ℤ) = (dw : ℤ) * (P : ℤ) + (∑ m ∈ Finset.range i, aOf m) * (u : ℤ) -
        (∑ m ∈ Finset.range i, cOf m) - (i : ℤ) * Nhalf_z := by
      dsimp only [rHZ, stepZ]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_mul, c2StarA_dw_sum_eq hi1]; ring
    have hd_nh : (d : ℤ) * Nhalf_z = (dw : ℤ) * (P : ℤ) + A * (u : ℤ) - Ctot := by
      rw [hNhalf_eq]; dsimp only [M, B_rhs]; push_cast; rw [hP_eq_z]; ring
    have hd_ri : (d : ℤ) * (rHZ i - (c2R0 tTerm : ℤ)) =
        ((d : ℤ) - (i : ℤ)) * (dw : ℤ) * (P : ℤ) +
        ((d : ℤ) * (∑ m ∈ Finset.range i, aOf m) - (i : ℤ) * A) * (u : ℤ) +
        ((i : ℤ) * Ctot - (d : ℤ) * (∑ m ∈ Finset.range i, cOf m)) := by
      calc (d : ℤ) * (rHZ i - (c2R0 tTerm : ℤ))
          = (d : ℤ) * (dw : ℤ) * (P : ℤ) + (d : ℤ) * (∑ m ∈ Finset.range i, aOf m) * (u : ℤ) -
            (d : ℤ) * (∑ m ∈ Finset.range i, cOf m) - (i : ℤ) * ((d : ℤ) * Nhalf_z) := by rw [hri]; ring
        _ = _ := by rw [hd_nh]; ring
    have hsub : Finset.range i ⊆ Finset.range d := fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
    exact c2StarA_rH_bounds_eq hd_pos hk3 hk_odd hh_pos hu_ge
      (by have : h ≤ 4 * d * (k + h + 1) := by nlinarith only [hd_pos, hk3, hh_pos]
          have : rBig ≤ rBig * d := Nat.le_mul_of_pos_right rBig hd_pos
          omega)
      hdw_lo (by unfold c2R0; split_ifs <;> omega)
      hP_eq_z (by omega) hP_ge_ku hP_big hA_pos hA_hi
      (Finset.sum_nonneg fun m hm => ha_lo m (by have := Finset.mem_range.mp hm; omega))
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ha_lo m (Finset.mem_range.mp hm))
      hCtot_abs (hC_sub_abs _ hsub) hi1 hid hd_ri
  let rH : ℕ → ℕ := fun i => (rHZ i).toNat
  have hrH_eq_z : ∀ i < d, (rH i : ℤ) = rHZ i := fun i hi => Int.toNat_of_nonneg (by
    by_cases h0 : i = 0
    · subst h0; simp [rHZ]
    · have := (hrHZ_b i (by omega) hi).1; omega)
  have hnc_wrap : ∀ i j : ℕ, i < j → j < d → ∀ f s_f c_f : ℤ,
      |c_f| ≤ (d : ℤ) * (2 * (k : ℤ) + (h : ℤ)) →
      2 * (k : ℤ) * (d : ℤ) * f = (d : ℤ) * s_f * (P : ℤ) + c_f →
      ((rH j : ℤ) - (rH i : ℤ)) % (P : ℤ) ≠ f % (P : ℤ) := fun i j hij hjd f s_f c_f hcf hfeq => by
    have hd_ij : (rH j : ℤ) - (rH i : ℤ) = (if i = 0 then (dw : ℤ) else 0) * (P : ℤ) +
        (∑ m ∈ Finset.Ico i j, aOf m) * (u : ℤ) - (∑ m ∈ Finset.Ico i j, cOf m) - ((j - i : ℕ) : ℤ) * Nhalf_z := by
      rw [hrH_eq_z j hjd, hrH_eq_z i (by omega), hdiff_rHZ i j (le_of_lt hij)]; dsimp only [stepZ]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [Finset.sum_mul, c2StarA_dw_Ico_eq hij]
    have hsub : Finset.Ico i j ⊆ Finset.range d := fun x hx => by simp at hx ⊢; omega
    exact c2StarA_noncoll_core hd_pos hk3 hh_pos (by omega) (by omega) (by omega) hP_eq_z
      (by dsimp only [M]; push_cast; ring) hM_pos hM_cop hNhalf_eq hd_ij hA_pos hA_hi
      (Finset.sum_nonneg fun m hm => ha_lo m (by simp at hm; omega))
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ha_lo m (Finset.mem_range.mp hm))
      hCtot_abs (hC_sub_abs _ hsub) hcf hfeq hP_huge
  refine ⟨{
    d := d, q := q, tTerm := tTerm, k := k, h := h, useAlt := true,
    u := u, n := n, wStar := wStar, dw := dw,
    isW3 := isW3, LBase := LbOf, wOf := wOf, cSeg := csOf, rH := rH,
    hd_eq := rfl, hq_eq := rfl, hd_pos := hd_pos, hq_pos := hq_pos,
    ht_eq := rfl, hk_eq := rfl, hh_eq := rfl, huse_eq := halt.symm,
    hu_ge := hu_ge, hdw_ge := hdw_ge, hwStar_eq := rfl, hwOf_eq := fun _ _ => rfl,
    hisW3_0 := (by simp [isW3, c2StarIsW3]),
    hisW3_all_odd := fun hc => Bool.noConfusion hc,
    hL_lo := fun i hi => (hseg_i i hi).1.1,
    hL_hi := fun i hi => (hseg_i i hi).1.2,
    hseg_id := fun i hi => (hseg_i i hi).2,
    hn_odd := (by dsimp only [n]; rw [mul_assoc]; omega),
    hrH_0 := by have := hrH_eq_z 0 hd_pos; simp [rHZ] at this; exact_mod_cast this,
    hrH_ge2 := fun i h1 h2 => by have := hrH_eq_z i h2; have := (hrHZ_b i h1 h2).1; omega,
    hn_seg := fun i hi => by
      dsimp only; set j := (i + 1) % d; set Li := LbOf i + wOf i * k
      have hw := c2WalkAlt_add_mul_k h (LbOf i) (wOf i) k (by omega) (le_of_eq hk_odd)
      rw [← hk_odd] at hw
      have hD_eq : (c2WalkAlt h Li k).2 = DOf i + wOf i * h := by simpa [Li, DOf] using congrArg Prod.snd hw
      have hsc_z : (c2StepCut true k u : ℤ) = 2 * (P : ℤ) := by
        exact_mod_cast c2StepCut_eq_two_mul_P (useAlt := true) hk_odd (by omega : 1 ≤ u)
      have hstep_eq : (rH j : ℤ) = (rH i : ℤ) + stepZ i := by
        rw [hrH_eq_z j (Nat.mod_lt _ hd_pos), hrH_eq_z i hi]; exact hstep_rHZ i hi
      have h2c : 2 * cOf i = 2 * (DOf i : ℤ) + csOf i + 2 := by
        have := (hseg_i i hi).2.2.2; dsimp only [cOf]; omega
      have h4L : 4 * (Li : ℤ) * (u : ℤ) - 2 * ((c2WalkAlt h Li k).2 : ℤ) =
          4 * (LbOf i : ℤ) * (u : ℤ) - 2 * (DOf i : ℤ) + 2 * (wOf i : ℤ) * (P : ℤ) := by
        rw [hD_eq]; dsimp only [Li]; push_cast; rw [hP_eq_z]; ring
      have hw_sum : 2 * (wOf i : ℤ) * (P : ℤ) + (if j = 0 then ((q * c2StepCut true k u : ℕ) : ℤ) else 0) =
          2 * (wStar : ℤ) * (P : ℤ) + 2 * (if i = 0 then (dw : ℤ) else 0) * (P : ℤ) := by
        dsimp only [wOf]
        by_cases hd1 : d = 1
        · have hi0 : i = 0 := by omega
          have hj0 : j = 0 := by dsimp only [j]; rw [hi0, hd1]
          rw [ite_eq_left hd1, ite_eq_left hj0, ite_eq_left hi0]
          have : q ≤ wStar + dw := by dsimp only [wStar]; omega
          rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_mul, hsc_z]; ring
        · by_cases hi0 : i = 0
          · have hjne : j ≠ 0 := by dsimp only [j]; rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            rw [ite_eq_right hd1, ite_eq_left hi0, ite_eq_right hjne, ite_eq_left hi0]; push_cast; ring
          · by_cases hlast : i + 1 = d
            · have hj0 : j = 0 := by dsimp only [j]; rw [hlast, Nat.mod_self]
              rw [ite_eq_right hd1, ite_eq_right hi0, ite_eq_left hlast, ite_eq_left hj0, ite_eq_right hi0]
              have : q ≤ wStar := by dsimp only [wStar]; omega
              rw [Nat.cast_sub this, Nat.cast_mul, hsc_z]; ring
            · have hjne : j ≠ 0 := by dsimp only [j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [ite_eq_right hd1, ite_eq_right hi0, ite_eq_right hlast, ite_eq_right hjne, ite_eq_right hi0]; push_cast; ring
      have ha_eq : 2 * aOf i = 4 * (LbOf i : ℤ) - 2 * (c2StarEb (isW3 j) (SOf j) : ℤ) + 2 * (c2StarUe (isW3 j) : ℤ) := by
        dsimp only [aOf, c2StarAVal]; ring
      have ha_u : 2 * aOf i * (u : ℤ) = (4 * (LbOf i : ℤ) - 2 * (c2StarEb (isW3 j) (SOf j) : ℤ) + 2 * (c2StarUe (isW3 j) : ℤ)) * (u : ℤ) := by
        rw [ha_eq]
      dsimp only [stepZ] at hstep_eq
      change 2 * (rH i : ℤ) + (4 * (Li : ℤ) - 2 * (c2StarEb (isW3 j) (SOf j) : ℤ) + 2 * (c2StarUe (isW3 j) : ℤ)) * (u : ℤ) -
          2 * ((c2WalkAlt h Li k).2 : ℤ) - csOf i - 1 +
          (if j = 0 then ((q * c2StepCut true k u : ℕ) : ℤ) else 0) = (n : ℤ) + 2 * (rH j : ℤ)
      linarith [hstep_eq, h2c, h4L, hw_sum, ha_u, hn_z],
    hnoncoll := fun i j hij hjd => ⟨
      hnc_wrap i j hij hjd 0 0 0 (by positivity) (by ring),
      hnc_wrap i j hij hjd (u : ℤ) 1 ((d : ℤ) * (h : ℤ))
        (by rw [abs_of_nonneg (by positivity)]; nlinarith only [hk3, hd_pos]) (by rw [hP_eq_z]; ring),
      hnc_wrap i j hij hjd ((u : ℤ) - 1) 1 ((d : ℤ) * ((h : ℤ) - 2 * (k : ℤ)))
        (by rw [abs_le]; constructor <;> nlinarith only [hk3, hh_pos, hd_pos]) (by rw [hP_eq_z]; ring),
      hnc_wrap i j hij hjd (-(u : ℤ)) (-1) (-(d : ℤ) * (h : ℤ))
        (by rw [abs_le]; constructor <;> nlinarith only [hk3, hh_pos, hd_pos]) (by rw [hP_eq_z]; ring),
      hnc_wrap i j hij hjd (1 - (u : ℤ)) (-1) ((d : ℤ) * (2 * (k : ℤ) - (h : ℤ)))
        (by rw [abs_of_nonneg (by nlinarith only [hk_odd, hh_pos, hd_pos])]; nlinarith only [hh_pos, hd_pos]) (by rw [hP_eq_z]; ring)⟩,
    hn_sep := fun i hi => by
      have hri_hi : (rH i : ℤ) ≤ ((dw + 3 * d + 2 : ℕ) : ℤ) * (P : ℤ) := by
        rw [hrH_eq_z i hi]
        by_cases h0 : i = 0
        · subst h0; simp only [rHZ, Finset.range_zero, Finset.sum_empty, add_zero]
          have : (c2R0 tTerm : ℤ) ≤ 2 := by unfold c2R0; split_ifs <;> omega
          push_cast; nlinarith only [this, hdw_ge, hP_pos, hd_pos]
        · exact (hrHZ_b i (by omega) hi).2
      have hsc_z : (c2StepCut true k u : ℤ) = 2 * (P : ℤ) := by
        exact_mod_cast c2StepCut_eq_two_mul_P (useAlt := true) hk_odd (by omega : 1 ≤ u)
      have hw_z : (wStar : ℤ) = 2 * (q : ℤ) + 2 * (dw : ℤ) + 3 * (d : ℤ) + 20 := by
        dsimp only [wStar]; push_cast; ring
      have : ((rH i + (wStar + dw + 2) * P + q * c2StepCut true k u + 2 : ℕ) : ℤ) < (n : ℤ) := by
        push_cast; push_cast at hri_hi; rw [hsc_z, hn_z]; nlinarith only [hri_hi, hw_z, hNhalf_nn, hP_pos, hd_pos, hq_pos, hdw_ge]
      exact_mod_cast this,
    hN_le := by
      have h1 : N ≤ n := by
        have hku : k * u ≤ P := by exact_mod_cast hP_ge_ku
        have hr_u : rBig ≤ u := le_trans (Nat.le_mul_of_pos_right rBig hd_pos) (by omega)
        have hN_u : N ≤ u := le_trans (by dsimp only [rBig]; omega) hr_u
        have hu_P : u ≤ P := le_trans (Nat.le_mul_of_pos_left u (by omega)) hku
        have hP_n : P ≤ n := by
          have : 1 * P ≤ 2 * wStar * P := Nat.mul_le_mul_right P (by omega)
          dsimp only [n]; omega
        exact le_trans hN_u (le_trans hu_P hP_n)
      have h2 : n ≤ lauVertCount k n d := by
        unfold lauVertCount
        have hd_n : d ≤ n := by
          have : d ≤ 2 * wStar * P := Nat.le_trans (by dsimp only [wStar]; omega) (Nat.le_mul_of_pos_right _ hP_pos)
          dsimp only [n]; omega
        have : 3 * n ≤ (2 * n - 1) * k := by nlinarith only [hk3, show n ≤ 2 * n - 1 by dsimp only [n]; omega]
        omega
      exact le_trans h1 h2 }⟩

end FA1D
