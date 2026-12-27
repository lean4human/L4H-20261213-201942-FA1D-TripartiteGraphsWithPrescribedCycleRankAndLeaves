import Case2A1
import Mathlib.Tactic.Linarith

namespace FA1D

/-! ### Case 2 Branch B (`d % 2 = 0 ∧ S_all % 2 = 0`): Zigzag tree and `exists_c2StarParams` -/

theorem c2Star_k_ge_d_add_3 {d ℓ : ℕ} (hde : d % 2 = 0) (hse : c2SAll d ℓ % 2 = 0) (hℓ : 1 ≤ ℓ) :
    d + 3 ≤ c2K d ℓ := by
  have hk_ge : d + 1 ≤ c2K d ℓ := c2K_ge_d_add_1 hℓ
  have hk_odd : c2K d ℓ % 2 = 1 := by rw [c2K_odd]; omega
  have hne : c2K d ℓ ≠ d + 1 := by
    intro heq
    have h1 := two_mul_sum_Icc_nat (c2K d ℓ)
    have h2 := two_mul_sum_Icc_nat d
    have h3 := c2SAll_eq_sum d ℓ
    have h2s : 2 * c2SAll d ℓ = c2K d ℓ * (c2K d ℓ + 1) + d * (d + 1) := by omega
    rw [heq] at h2s
    have hsq : c2SAll d ℓ = (d + 1) * (d + 1) := by nlinarith only [h2s]
    have hodd_sq : ((d + 1) * (d + 1)) % 2 = 1 := by
      rw [Nat.mul_mod, show (d + 1) % 2 = 1 by omega]
    omega
  omega

theorem c2ZigZ_bijection {d : ℕ} (hd4 : 4 ≤ d) (hde : d % 2 = 0) :
    let m := d / 2 - 1
    (∀ r < m, c2ZigZ d r % 2 = 1 ∧ 3 ≤ c2ZigZ d r ∧ c2ZigZ d r ≤ d - 1 ∧ c2ZigInv d (c2ZigZ d r) = r) ∧
    (∀ i, i % 2 = 1 → 3 ≤ i → i ≤ d - 1 → c2ZigInv d i < m ∧ c2ZigZ d (c2ZigInv d i) = i) := by
  dsimp only
  constructor
  · intro r hr
    unfold c2ZigZ c2ZigInv
    split_ifs <;> omega
  · intro i hi1 hi2 hi3
    unfold c2ZigZ c2ZigInv
    split_ifs <;> omega

theorem c2StarInitHub_lt {d ℓ i : ℕ} (hd : 1 ≤ d) : c2StarInitHub d ℓ i < d := by
  unfold c2StarInitHub
  by_cases h1 : c2StarUseAlt d ℓ = true ∨ d ≤ 2
  · rw [ite_eq_left h1]; exact hd
  · rw [ite_eq_right h1]
    push Not at h1
    have hd3 : 3 ≤ d := by omega
    have hde : d % 2 = 0 := by
      have hf : c2StarUseAlt d ℓ = false := by cases h : c2StarUseAlt d ℓ <;> simp_all
      unfold c2StarUseAlt at hf; simp at hf; omega
    have hd4 : 4 ≤ d := by omega
    split_ifs with h2 h3
    · omega
    · have hb := (c2ZigZ_bijection hd4 hde).1 (c2ZigInv d i + 1) h3.2.2.2
      omega
    · exact hd

theorem c2StarSHubEven_props {d j : ℕ} (hd : 2 ≤ d) (hde : d % 2 = 0) (hj1 : 1 ≤ j) (hjd : j < d) :
    2 ≤ c2StarSHubEven d j ∧ c2StarSHubEven d j ≤ d + 4 ∧ c2StarSHubEven d j % 2 = 0 := by
  unfold c2StarSHubEven
  split_ifs <;> omega

theorem c2StarSAll_ge_even {d ℓ : ℕ} (_hd : 2 ≤ d) (hde : d % 2 = 0) (hse : c2SAll d ℓ % 2 = 0) (hℓ : 1 ≤ ℓ) :
    d * (d + 4) + 6 ≤ c2SAll d ℓ := by
  have hk3 : d + 3 ≤ c2K d ℓ := c2Star_k_ge_d_add_3 hde hse hℓ
  have h1 := two_mul_sum_Icc_nat (c2K d ℓ)
  have h2 := two_mul_sum_Icc_nat d
  have h3 := c2SAll_eq_sum d ℓ
  have h2s : 2 * c2SAll d ℓ = c2K d ℓ * (c2K d ℓ + 1) + d * (d + 1) := by omega
  have hkk : (d + 3) * (d + 4) ≤ c2K d ℓ * (c2K d ℓ + 1) := Nat.mul_le_mul hk3 (by omega)
  nlinarith only [h2s, hkk, _hd]

theorem c2StarSHub_even_sum_Ico_le {d : ℕ} (hd : 2 ≤ d) (hde : d % 2 = 0) :
    ∑ m ∈ Finset.Ico 1 d, c2StarSHubEven d m ≤ (d - 1) * (d + 4) := by
  calc ∑ m ∈ Finset.Ico 1 d, c2StarSHubEven d m
      ≤ ∑ _m ∈ Finset.Ico 1 d, (d + 4) := Finset.sum_le_sum fun m hm => by
        simp only [Finset.mem_Ico] at hm
        exact (c2StarSHubEven_props hd hde hm.1 hm.2).2.1
    _ = (d - 1) * (d + 4) := by simp [Nat.card_Ico]

theorem c2StarSHub_even_sum_Ico_even {d : ℕ} (hd : 2 ≤ d) (hde : d % 2 = 0) :
    (∑ m ∈ Finset.Ico 1 d, c2StarSHubEven d m) % 2 = 0 := by
  have hdiv : 2 ∣ ∑ m ∈ Finset.Ico 1 d, c2StarSHubEven d m :=
    Finset.dvd_sum fun m hm => by
      simp only [Finset.mem_Ico] at hm
      exact Nat.dvd_of_mod_eq_zero (c2StarSHubEven_props hd hde hm.1 hm.2).2.2
  exact Nat.mod_eq_zero_of_dvd hdiv

theorem c2StarSHub_even_props {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (hnot : c2StarUseAlt d ℓ = false) :
    2 ≤ d ∧ d % 2 = 0 ∧ c2SAll d ℓ % 2 = 0 ∧
    (∀ j, 1 ≤ j → j < d → 2 ≤ c2StarSHub d ℓ j ∧ c2StarSHub d ℓ j ≤ d + 4 ∧ c2StarSHub d ℓ j % 2 = 0) ∧
    d * (d + 4) + 6 ≤ c2SAll d ℓ ∧
    2 ≤ c2StarSHub d ℓ 0 ∧ c2StarSHub d ℓ 0 % 2 = 0 ∧
    ∑ j ∈ Finset.range d, c2StarSHub d ℓ j = c2SAll d ℓ := by
  have hpar : d % 2 = 0 ∧ c2SAll d ℓ % 2 = 0 := by
    unfold c2StarUseAlt at hnot; simp at hnot; omega
  have hd2 : 2 ≤ d := by omega
  have hSge := c2StarSAll_ge_even hd2 hpar.1 hpar.2 hℓ
  have hIco_le := c2StarSHub_even_sum_Ico_le hd2 hpar.1
  have hIco_ev := c2StarSHub_even_sum_Ico_even hd2 hpar.1
  have hle_S : ∑ m ∈ Finset.Ico 1 d, c2StarSHubEven d m ≤ c2SAll d ℓ := by
    have : (d - 1) * (d + 4) ≤ d * (d + 4) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨hd2, hpar.1, hpar.2, ?_, hSge, ?_, ?_, ?_⟩
  · intro j hj1 hjd
    simp only [c2StarSHub, hnot, Bool.false_eq_true, ite_false, show j ≠ 0 by omega]
    exact c2StarSHubEven_props hd2 hpar.1 hj1 hjd
  · simp only [c2StarSHub, hnot, Bool.false_eq_true, ite_false, ite_true]
    have : (d - 1) * (d + 4) + (d + 4) = d * (d + 4) := by
      have : (d - 1) + 1 = d := by omega
      calc (d - 1) * (d + 4) + (d + 4) = ((d - 1) + 1) * (d + 4) := by ring
        _ = d * (d + 4) := by rw [this]
    omega
  · simp only [c2StarSHub, hnot, Bool.false_eq_true, ite_false, ite_true]
    omega
  · rw [show Finset.range d = insert 0 (Finset.Ico 1 d) by ext x; simp; omega, Finset.sum_insert (by simp)]
    have hrest : ∑ x ∈ Finset.Ico 1 d, c2StarSHub d ℓ x = ∑ x ∈ Finset.Ico 1 d, c2StarSHubEven d x :=
      Finset.sum_congr rfl fun x hx => by
        simp only [Finset.mem_Ico] at hx
        simp only [c2StarSHub, hnot, Bool.false_eq_true, ite_false, show x ≠ 0 by omega]
    rw [hrest]
    simp only [c2StarSHub, hnot, Bool.false_eq_true, ite_false, ite_true]
    omega

theorem c2StarSHub_sum_eq {d ℓ j : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (hjd : j < d) :
    (j + 1) + ∑ a ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = j), a =
    c2StarSHub d ℓ j := by
  by_cases halt : c2StarUseAlt d ℓ = true
  · by_cases hj0 : j = 0
    · subst hj0
      have hf : (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = 0) = Finset.Icc 1 (c2K d ℓ) := by
        ext a; simp [c2StarInitHub, halt]
      rw [hf]; simp only [c2StarSHub, halt, ite_true]
      have h2k := two_mul_sum_Icc_nat (c2K d ℓ)
      omega
    · have hf : (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = j) = ∅ := by
        ext a; simp [c2StarInitHub, halt, Ne.symm hj0]
      rw [hf, Finset.sum_empty, add_zero]
      simp [c2StarSHub, halt, hj0]
  · have hnot : c2StarUseAlt d ℓ = false := by cases h : c2StarUseAlt d ℓ <;> simp_all
    have hprops := c2StarSHub_even_props hd hℓ hnot
    have hd2 : 2 ≤ d := hprops.1
    have hde : d % 2 = 0 := hprops.2.1
    have hk_ge : d + 3 ≤ c2K d ℓ := c2Star_k_ge_d_add_3 hde hprops.2.2.1 hℓ
    have hpos_j : ∀ j', 1 ≤ j' → j' < d →
        (j' + 1) + ∑ a ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = j'), a =
        c2StarSHub d ℓ j' := by
      intro j' hj1 hj'd
      simp only [c2StarSHub, hnot, Bool.false_eq_true, ite_false, show j' ≠ 0 by omega]
      by_cases hd_eq2 : d = 2
      · subst hd_eq2
        have hj'1 : j' = 1 := by omega
        subst hj'1
        have hf : (Finset.Icc 1 (c2K 2 ℓ)).filter (fun a => c2StarInitHub 2 ℓ a = 1) = ∅ := by
          ext a; simp [c2StarInitHub]
        rw [hf, Finset.sum_empty]; simp [c2StarSHubEven]
      · have hd4 : 4 ≤ d := by omega
        have hbij := c2ZigZ_bijection hd4 hde
        by_cases hjo : j' % 2 = 1
        · have hf : (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = j') = ∅ := by
            ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
            intro _ hh
            unfold c2StarInitHub at hh
            rw [ite_eq_right (by simp [hnot]; omega : ¬ (c2StarUseAlt d ℓ = true ∨ d ≤ 2))] at hh
            split_ifs at hh with h1 h2
            · omega
            · have hz := (hbij.1 (c2ZigInv d a + 1) h2.2.2.2).1; omega
            · omega
          rw [hf, Finset.sum_empty]; simp [c2StarSHubEven, hjo]
        · have hje : j' % 2 = 0 := by omega
          by_cases hj2 : j' = 2
          · subst hj2
            have hf : (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = 2) = {d + 1} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
              constructor
              · intro ⟨_, hh⟩
                unfold c2StarInitHub at hh
                rw [ite_eq_right (by simp [hnot]; omega : ¬ (c2StarUseAlt d ℓ = true ∨ d ≤ 2))] at hh
                split_ifs at hh with h1 h2
                · exact h1
                · have hinv := hbij.1 (c2ZigInv d a + 1) h2.2.2.2
                  have hz3 : c2ZigZ d (c2ZigInv d a + 1) = 3 := by omega
                  have h0 : c2ZigInv d a + 1 = 0 := by
                    unfold c2ZigZ at hz3; split_ifs at hz3 <;> omega
                  omega
              · rintro rfl
                exact ⟨⟨by omega, by omega⟩, by unfold c2StarInitHub; simp [hnot]; omega⟩
            rw [hf, Finset.sum_singleton]; simp [c2StarSHubEven]; omega
          · have hj4 : 4 ≤ j' := by omega
            have hjp_b := hbij.2 (j' + 1) (by omega) (by omega) (by omega)
            set r := c2ZigInv d (j' + 1)
            have hr_pos : 1 ≤ r := by
              by_contra hr0
              have hr_z : r = 0 := by omega
              have hz : c2ZigZ d 0 = j' + 1 := by rw [← hr_z]; exact hjp_b.2
              simp [c2ZigZ] at hz; omega
            have hrm : r < d / 2 - 1 := hjp_b.1
            set a0 := c2ZigZ d (r - 1)
            have ha0_b := hbij.1 (r - 1) (by omega)
            have hf : (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = j') = {a0} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
              constructor
              · intro ⟨_, hh⟩
                unfold c2StarInitHub at hh
                rw [ite_eq_right (by simp [hnot]; omega : ¬ (c2StarUseAlt d ℓ = true ∨ d ≤ 2))] at hh
                split_ifs at hh with h1 h2
                · omega
                · have hzeq : c2ZigZ d (c2ZigInv d a + 1) = j' + 1 := by omega
                  have hia : c2ZigInv d a + 1 = r := by
                    have := (hbij.1 (c2ZigInv d a + 1) h2.2.2.2).2.2.2
                    rw [hzeq] at this; exact this.symm
                  have hinv_a := (hbij.2 a h2.1 h2.2.1 h2.2.2.1).2
                  have : c2ZigInv d a = r - 1 := by omega
                  rw [this] at hinv_a; exact hinv_a.symm
                · omega
              · rintro rfl
                refine ⟨⟨by omega, by omega⟩, ?_⟩
                unfold c2StarInitHub
                rw [ite_eq_right (by simp [hnot]; omega : ¬ (c2StarUseAlt d ℓ = true ∨ d ≤ 2))]
                have hcond : a0 % 2 = 1 ∧ 3 ≤ a0 ∧ a0 ≤ d - 1 ∧ c2ZigInv d a0 + 1 < d / 2 - 1 := by
                  rw [ha0_b.2.2.2]; exact ⟨ha0_b.1, ha0_b.2.1, ha0_b.2.2.1, by omega⟩
                rw [ite_eq_right (by omega : a0 ≠ d + 1), ite_eq_left hcond, ha0_b.2.2.2,
                    Nat.sub_add_cancel hr_pos, hjp_b.2]
                omega
            rw [hf, Finset.sum_singleton]
            simp only [c2StarSHubEven, hje, hj2, ite_false]
            have hz_r : c2ZigZ d r = j' + 1 := hjp_b.2
            dsimp only [a0]
            by_cases hro : r % 2 = 1
            · have hre : (r - 1) % 2 = 0 := by omega
              rw [show c2ZigInv d (j' + 1) = r from rfl]
              unfold c2ZigZ at hz_r ⊢; simp [hro, hre] at hz_r ⊢; omega
            · have hre : r % 2 = 0 := by omega
              have hrmo : (r - 1) % 2 = 1 := by omega
              rw [show c2ZigInv d (j' + 1) = r from rfl]
              unfold c2ZigZ at hz_r ⊢; simp [hre, hrmo] at hz_r ⊢; omega
    by_cases hj0 : j = 0
    · subst hj0
      have htot_lhs : ∑ j' ∈ Finset.range d,
          ((j' + 1) + ∑ a ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = j'), a) =
          c2SAll d ℓ := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ j' ∈ Finset.range d, (j' + 1) = ∑ i ∈ Finset.Icc 1 d, i := by
          refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
          · intro x hx; simp at hx ⊢; omega
          · intro a _ b _ h; omega
          · intro y hy; simp at hy; exact ⟨y - 1, by simp; omega, by omega⟩
          · intro _ _; rfl
        have h2 : ∑ j' ∈ Finset.range d,
            ∑ a ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = j'), a =
            ∑ a ∈ Finset.Icc 1 (c2K d ℓ), a := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 (c2K d ℓ)) (t := Finset.range d)
            (g := fun a => c2StarInitHub d ℓ a) (fun a _ => Finset.mem_range.mpr (c2StarInitHub_lt hd))]
        rw [h1, h2, c2SAll_eq_sum]; omega
      have hsplit : ∑ j' ∈ Finset.range d,
          ((j' + 1) + ∑ a ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = j'), a) =
          (1 + ∑ a ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2StarInitHub d ℓ a = 0), a) +
          ∑ j' ∈ Finset.Ico 1 d, c2StarSHub d ℓ j' := by
        rw [show Finset.range d = insert 0 (Finset.Ico 1 d) by ext x; simp; omega, Finset.sum_insert (by simp)]
        congr 1
        exact Finset.sum_congr rfl fun j' hj' => by
          simp only [Finset.mem_Ico] at hj'; exact hpos_j j' hj'.1 hj'.2
      have hS_split : c2StarSHub d ℓ 0 + ∑ j' ∈ Finset.Ico 1 d, c2StarSHub d ℓ j' = c2SAll d ℓ := by
        rw [← hprops.2.2.2.2.2.2.2, show Finset.range d = insert 0 (Finset.Ico 1 d) by ext x; simp; omega,
            Finset.sum_insert (by simp)]
      omega
    · exact hpos_j j (by omega) hjd

/-! ### Branch B arithmetic helper and existence theorem -/

private theorem c2StarB_dw_sum_eq {dw : ℕ} {P : ℤ} {i : ℕ} (hi : 1 ≤ i) :
    ∑ m ∈ Finset.range i, (if m = 0 then (dw : ℤ) else 0) * P = (dw : ℤ) * P := by
  rw [show Finset.range i = insert 0 (Finset.Ico 1 i) by ext x; simp; omega, Finset.sum_insert (by simp)]
  have hz : ∑ m ∈ Finset.Ico 1 i, (if m = 0 then (dw : ℤ) else 0) * P = 0 :=
    Finset.sum_eq_zero fun m hm => by simp [show m ≠ 0 by simp at hm; omega]
  rw [hz]; simp

private theorem c2StarB_dw_Ico_eq {dw : ℕ} {P : ℤ} {i j : ℕ} (hij : i < j) :
    ∑ m ∈ Finset.Ico i j, (if m = 0 then (dw : ℤ) else 0) * P =
    (if i = 0 then (dw : ℤ) else 0) * P := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [show Finset.Ico 0 j = insert 0 (Finset.Ico 1 j) by ext x; simp; omega, Finset.sum_insert (by simp)]
    have hz : ∑ m ∈ Finset.Ico 1 j, (if m = 0 then (dw : ℤ) else 0) * P = 0 :=
      Finset.sum_eq_zero fun m hm => by simp [show m ≠ 0 by simp at hm; omega]
    rw [hz]; simp
  · simp only [hi0, ite_false, zero_mul]
    exact Finset.sum_eq_zero fun m hm => by simp [show m ≠ 0 by simp at hm; omega]

theorem exists_c2Star_B {c μ ℓ N : ℕ} (hc : 2 ≤ c) (hμ : c < μ) (hℓ : 1 ≤ ℓ)
    (hnot : c2StarUseAlt (μ - c) ℓ = false) :
    Nonempty (C2StarParams c μ ℓ N) := by
  set d := μ - c; set q := c - 1; set tTerm := c2TTerm d ℓ; set k := c2K d ℓ; set h := c2H d ℓ
  have hd_pos : 1 ≤ d := by omega
  have hq_pos : 1 ≤ q := by omega
  have hprops := c2StarSHub_even_props hd_pos hℓ hnot
  have hd2 : 2 ≤ d := hprops.1
  have hde : d % 2 = 0 := hprops.2.1
  have hse : c2SAll d ℓ % 2 = 0 := hprops.2.2.1
  have hk_odd : k = 2 * h + 1 := c2K_odd d ℓ
  have hk3 : 3 ≤ k := c2K_ge_3 hd_pos hℓ
  have hh_pos : 1 ≤ h := by omega
  let SOf : ℕ → ℕ := fun j => c2StarSHub d ℓ j
  have hS_pos_b : ∀ j, 1 ≤ j → j < d → 2 ≤ SOf j ∧ SOf j ≤ d + 4 ∧ SOf j % 2 = 0 := hprops.2.2.2.1
  have hS_ge2 : ∀ j < d, 2 ≤ SOf j := fun j hj => by
    by_cases h0 : j = 0
    · subst h0; exact hprops.2.2.2.2.2.1
    · exact (hS_pos_b j (by omega) hj).1
  have hS_even : ∀ j < d, SOf j % 2 = 0 := fun j hj => by
    by_cases h0 : j = 0
    · subst h0; exact hprops.2.2.2.2.2.2.1
    · exact (hS_pos_b j (by omega) hj).2.2
  have hS_sum : ∑ j ∈ Finset.range d, SOf j = c2SAll d ℓ := hprops.2.2.2.2.2.2.2
  have hS_sum_shift : ∑ i ∈ Finset.range d, SOf ((i + 1) % d) = c2SAll d ℓ := by
    rw [← hS_sum]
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
  let LbOf : ℕ → ℕ := fun i => c2LBaseOdd k (SOf ((i + 1) % d))
  let BOf : ℕ → ℕ := fun i => (c2WalkOdd h (LbOf i - 1) k).2
  let csOf : ℕ → ℤ := fun i => ((SOf ((i + 1) % d) : ℤ) - 2 * ((c2WalkOdd h (LbOf i - 1) k).1 : ℤ) - 1) / (k : ℤ)
  let cOf : ℕ → ℤ := fun i => (2 * (BOf i : ℤ) - csOf i - 1) / 2
  have hseg_i : ∀ i < d,
      (2 ≤ LbOf i ∧ LbOf i ≤ k + 1) ∧
      (2 * ((c2WalkOdd h (LbOf i - 1) k).1 : ℤ) + 1 + csOf i * (k : ℤ) = (SOf ((i + 1) % d) : ℤ)) ∧
      ((k : ℤ) * (2 * (BOf i : ℤ) - csOf i) - 2 * (LbOf i : ℤ) * ((h : ℤ) + 1) = (k : ℤ) - (SOf ((i + 1) % d) : ℤ)) ∧
      (csOf i % 2 = 1) := by
    intro i _
    have hlt := Nat.mod_lt (i + 1) hd_pos
    have hex := c2_seg_odd_exact (S := SOf ((i + 1) % d)) hh_pos hk_odd (hS_ge2 _ hlt)
    have hodd : csOf i % 2 = 1 := by
      have hiff := hex.2.2
      have hse_i := hS_even _ hlt
      have hne0 : csOf i % 2 ≠ 0 := by
        intro hz
        have h1 : SOf ((i + 1) % d) % 2 = 1 := hiff.mp hz
        omega
      omega
    exact ⟨c2LBaseOdd_bounds hk3, hex.1, hex.2.1, hodd⟩
  have h2c_eq : ∀ i < d, 2 * cOf i + 1 = 2 * (BOf i : ℤ) - csOf i := fun i hi => by
    have := (hseg_i i hi).2.2.2; dsimp only [cOf]; omega
  set A : ℤ := ∑ i ∈ Finset.range d, (LbOf i : ℤ)
  set Ctot : ℤ := ∑ i ∈ Finset.range d, cOf i
  have hA_lo : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hA_hi : A ≤ (d : ℤ) * ((k : ℤ) + 1) := by
    calc ∑ i ∈ Finset.range d, (LbOf i : ℤ)
        ≤ ∑ _i ∈ Finset.range d, ((k : ℤ) + 1) := Finset.sum_le_sum fun i hi => by
          have := (hseg_i i (Finset.mem_range.mp hi)).1.2; exact_mod_cast this
      _ = (d : ℤ) * ((k : ℤ) + 1) := by simp
  set u0 := coprimeShift d (h + 1)
  have hP0_cop : Nat.Coprime (k * u0 + (h + 1)) d := by
    have hj : ∀ p ∈ d.primeFactors, ¬ ((p : ℤ) ∣ (k : ℤ) ∧ (p : ℤ) ∣ ((h + 1 : ℕ) : ℤ)) := by
      intro p hpm ⟨hpk, hph⟩
      have h1 : (p : ℤ) ∣ 1 := by
        have := dvd_sub (dvd_mul_of_dvd_right hph 2) hpk
        have heq : 2 * ((h + 1 : ℕ) : ℤ) - (k : ℤ) = 1 := by omega
        rwa [heq] at this
      exact absurd (Int.natCast_dvd_natCast.mp h1) (Nat.prime_of_mem_primeFactors hpm).not_dvd_one
    have hc0 := coprime_mul_coprimeShift_add (m := d) (a := k) (r := 0) (b := ((h + 1 : ℕ) : ℤ)) hd_pos hj
    have heq_n : ((k : ℤ) * ((coprimeShift d (((h + 1 : ℕ) : ℤ).natAbs) + 0 * d : ℕ) : ℤ) + ((h + 1 : ℕ) : ℤ)).natAbs =
        k * u0 + (h + 1) := by
      have : (k : ℤ) * ((coprimeShift d (((h + 1 : ℕ) : ℤ).natAbs) + 0 * d : ℕ) : ℤ) + ((h + 1 : ℕ) : ℤ) =
          ((k * u0 + (h + 1) : ℕ) : ℤ) := by
        rw [Int.natAbs_natCast]; dsimp only [u0]; push_cast; ring
      rw [this, Int.natAbs_natCast]
    rwa [heq_n] at hc0
  obtain ⟨invP0, _, hinv_eq⟩ := exists_mod_inv hd_pos hP0_cop
  set P0 : ℕ := k * u0 + (h + 1)
  set dw0 : ℕ := ((-(A * (u0 : ℤ) + Ctot)) % (d : ℤ)).toNat * invP0 % d
  set dw : ℕ := dw0 + (2 * d + 4) * d
  have hdw_lo : (2 * d + 4) * d ≤ dw := by omega
  have hdw_ge : 2 ≤ dw := by
    have : 6 * d ≤ (2 * d + 4) * d := by nlinarith only [hd_pos]
    omega
  set rBig : ℕ := d * c2SAll d ℓ + 4 * k * d + 2 * d * (dw + 1) + N + 20
  set u := u0 + rBig * d
  have hu_ge : 6 ≤ u := by
    have : 20 ≤ rBig * d := by nlinarith only [hd_pos, show 20 ≤ rBig by omega]
    omega
  set P := c2P false k h u
  have hP_eq_z : (P : ℤ) = (k : ℤ) * (u : ℤ) + (h : ℤ) + 1 := by
    dsimp only [P, c2P]; simp
  have hP_pos : 1 ≤ P := by
    have : (1 : ℤ) ≤ (k : ℤ) * (u : ℤ) := by nlinarith only [hk3, hu_ge]
    linarith [hP_eq_z]
  have hP_gt_dS : (d : ℤ) * (c2SAll d ℓ : ℤ) < (P : ℤ) := by
    have hr_u : (rBig : ℤ) ≤ (u : ℤ) := by
      exact_mod_cast le_trans (Nat.le_mul_of_pos_right rBig hd_pos) (by omega : rBig * d ≤ u)
    have hr_dS : (d : ℤ) * (c2SAll d ℓ : ℤ) < (rBig : ℤ) := by
      dsimp only [rBig]; push_cast
      have : (0 : ℤ) ≤ 4 * (k : ℤ) * (d : ℤ) + 2 * (d : ℤ) * ((dw : ℤ) + 1) + (N : ℤ) := by positivity
      linarith
    have hu_P : (u : ℤ) ≤ (P : ℤ) := by nlinarith only [hP_eq_z, hk3, hu_ge]
    linarith
  have hP_gt_4kd : 4 * (k : ℤ) * (d : ℤ) < (P : ℤ) := by
    have hr_u : (rBig : ℤ) ≤ (u : ℤ) := by
      exact_mod_cast le_trans (Nat.le_mul_of_pos_right rBig hd_pos) (by omega : rBig * d ≤ u)
    have hr_4 : 4 * (k : ℤ) * (d : ℤ) < (rBig : ℤ) := by
      dsimp only [rBig]; push_cast
      have : (0 : ℤ) ≤ (d : ℤ) * (c2SAll d ℓ : ℤ) + 2 * (d : ℤ) * ((dw : ℤ) + 1) + (N : ℤ) := by positivity
      linarith
    have hu_P : (u : ℤ) ≤ (P : ℤ) := by nlinarith only [hP_eq_z, hk3, hu_ge]
    linarith
  have hnum_dvd : (d : ℤ) ∣ ((dw : ℤ) * (P : ℤ) + A * (u : ℤ) + Ctot) := by
    apply Int.dvd_of_emod_eq_zero
    have hinv_z : ((P0 : ℤ) * (invP0 : ℤ)) % (d : ℤ) = 1 := by
      rw [ite_eq_right (by omega : d ≠ 1)] at hinv_eq
      have := congrArg (fun x : ℕ => (x : ℤ)) hinv_eq
      rw [Int.natCast_emod, Nat.cast_mul] at this
      simpa [P0] using this
    have hdw0_mul : ((dw0 : ℤ) * (P0 : ℤ)) % (d : ℤ) = (-(A * (u0 : ℤ) + Ctot)) % (d : ℤ) := by
      have hbr := Int.toNat_of_nonneg (Int.emod_nonneg (-(A * (u0 : ℤ) + Ctot)) (by omega : (d : ℤ) ≠ 0))
      dsimp only [dw0]
      rw [Int.mul_emod, Int.natCast_emod, Int.emod_emod, ← Int.mul_emod, Nat.cast_mul, hbr]
      rw [show (-(A * (u0 : ℤ) + Ctot)) % (d : ℤ) * (invP0 : ℤ) * (P0 : ℤ) =
          (-(A * (u0 : ℤ) + Ctot)) % (d : ℤ) * ((P0 : ℤ) * (invP0 : ℤ)) by ring]
      rw [Int.mul_emod, hinv_z]; simp
    have h1 : (dw : ℤ) * (P : ℤ) + A * (u : ℤ) + Ctot =
        ((dw0 : ℤ) * (P0 : ℤ) + A * (u0 : ℤ) + Ctot) +
        (((2 * (d : ℤ) + 4) * (P : ℤ) + (dw0 : ℤ) * (k : ℤ) * (rBig : ℤ) + A * (rBig : ℤ))) * (d : ℤ) := by
      have hP_sub : (P : ℤ) = (P0 : ℤ) + (k : ℤ) * (rBig : ℤ) * (d : ℤ) := by
        rw [hP_eq_z, show (P0 : ℤ) = (k : ℤ) * (u0 : ℤ) + (h : ℤ) + 1 by dsimp only [P0]; push_cast; ring]
        dsimp only [u]; push_cast; ring
      have hu_sub : (u : ℤ) = (u0 : ℤ) + (rBig : ℤ) * (d : ℤ) := by dsimp only [u]; push_cast; ring
      have hdw_sub : (dw : ℤ) = (dw0 : ℤ) + (2 * (d : ℤ) + 4) * (d : ℤ) := by dsimp only [dw]; push_cast; ring
      calc (dw : ℤ) * (P : ℤ) + A * (u : ℤ) + Ctot
          = (dw0 : ℤ) * (P : ℤ) + (2 * (d : ℤ) + 4) * (d : ℤ) * (P : ℤ) + A * (u : ℤ) + Ctot := by rw [hdw_sub]; ring
        _ = (dw0 : ℤ) * ((P0 : ℤ) + (k : ℤ) * (rBig : ℤ) * (d : ℤ)) +
            (2 * (d : ℤ) + 4) * (d : ℤ) * (P : ℤ) +
            A * ((u0 : ℤ) + (rBig : ℤ) * (d : ℤ)) + Ctot := by rw [hP_sub, hu_sub]
        _ = _ := by ring
    rw [h1, Int.add_mul_emod_self_right,
        show (dw0 : ℤ) * (P0 : ℤ) + A * (u0 : ℤ) + Ctot = (dw0 : ℤ) * (P0 : ℤ) - (-(A * (u0 : ℤ) + Ctot)) by ring,
        Int.sub_emod, hdw0_mul, sub_self, Int.zero_emod]
  set Nhalf_z : ℤ := ((dw : ℤ) * (P : ℤ) + A * (u : ℤ) + Ctot) / (d : ℤ)
  have hNhalf_eq : (d : ℤ) * Nhalf_z = (dw : ℤ) * (P : ℤ) + A * (u : ℤ) + Ctot := Int.mul_ediv_cancel' hnum_dvd
  have hseg_lin : ∀ m < d, 2 * (k : ℤ) * ((LbOf m : ℤ) * (u : ℤ) + cOf m) =
      2 * (LbOf m : ℤ) * (P : ℤ) - (SOf ((m + 1) % d) : ℤ) := fun m hm => by
    have hseg := (hseg_i m hm).2.2.1
    have h2c := h2c_eq m hm
    have h2k_c : (k : ℤ) * (2 * cOf m) = (k : ℤ) * (2 * (BOf m : ℤ) - csOf m) - (k : ℤ) := by
      have := congrArg (fun x : ℤ => (k : ℤ) * x) h2c; linarith
    have h2k_P : 2 * (LbOf m : ℤ) * (k : ℤ) * (u : ℤ) + 2 * (LbOf m : ℤ) * ((h : ℤ) + 1) =
        2 * (LbOf m : ℤ) * (P : ℤ) := by rw [hP_eq_z]; ring
    linarith [hseg, h2k_c, h2k_P]
  have h2kd_nh : 2 * (k : ℤ) * (d : ℤ) * Nhalf_z =
      (2 * (k : ℤ) * (dw : ℤ) + 2 * A) * (P : ℤ) - (c2SAll d ℓ : ℤ) := by
    have hsum_lin : ∑ m ∈ Finset.range d, 2 * (k : ℤ) * ((LbOf m : ℤ) * (u : ℤ) + cOf m) =
        ∑ m ∈ Finset.range d, (2 * (LbOf m : ℤ) * (P : ℤ) - (SOf ((m + 1) % d) : ℤ)) :=
      Finset.sum_congr rfl fun m hm => hseg_lin m (Finset.mem_range.mp hm)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_lin
    have hSS : ∑ m ∈ Finset.range d, (SOf ((m + 1) % d) : ℤ) = (c2SAll d ℓ : ℤ) := by exact_mod_cast hS_sum_shift
    rw [hSS] at hsum_lin
    calc 2 * (k : ℤ) * (d : ℤ) * Nhalf_z
        = 2 * (k : ℤ) * (dw : ℤ) * (P : ℤ) + 2 * (k : ℤ) * (A * (u : ℤ) + Ctot) := by rw [mul_assoc, hNhalf_eq]; ring
      _ = _ := by linarith [hsum_lin]
  have hNhalf_nn : 0 ≤ Nhalf_z := by
    have h1 : (c2SAll d ℓ : ℤ) < (P : ℤ) := by nlinarith only [hP_gt_dS, hd_pos]
    have h2 : (P : ℤ) ≤ (2 * (k : ℤ) * (dw : ℤ) + 2 * A) * (P : ℤ) := by
      have : (1 : ℤ) ≤ 2 * (k : ℤ) * (dw : ℤ) + 2 * A := by nlinarith only [hk3, hdw_ge, hA_lo]
      have := mul_le_mul_of_nonneg_right this (by omega : (0 : ℤ) ≤ (P : ℤ))
      linarith
    have hpos : 0 < 2 * (k : ℤ) * (d : ℤ) * Nhalf_z := by linarith [h2kd_nh, h1, h2]
    have hkd_pos : 0 < 2 * (k : ℤ) * (d : ℤ) := by positivity
    exact le_of_lt ((mul_pos_iff_of_pos_left hkd_pos).mp hpos)
  set wStar : ℕ := 2 * q + 2 * dw + 3 * d + 20
  set n : ℕ := 2 * wStar * P + 2 * Nhalf_z.toNat + 1
  have hn_z : (n : ℤ) = 2 * (wStar : ℤ) * (P : ℤ) + 2 * Nhalf_z + 1 := by
    have := Int.toNat_of_nonneg hNhalf_nn; dsimp only [n]; push_cast; linarith
  let wOf : ℕ → ℕ := fun i =>
    if i = 0 then wStar + dw else if i + 1 = d then wStar - q else wStar
  let stepZ : ℕ → ℤ := fun i => (if i = 0 then (dw : ℤ) else 0) * (P : ℤ) + (LbOf i : ℤ) * (u : ℤ) + cOf i - Nhalf_z
  let rHZ : ℕ → ℤ := fun i => (c2R0 tTerm : ℤ) + ∑ m ∈ Finset.range i, stepZ m
  have hsum_step : ∑ m ∈ Finset.range d, stepZ m = 0 := by
    have htot : ∑ m ∈ Finset.range d, stepZ m = (dw : ℤ) * (P : ℤ) + A * (u : ℤ) + Ctot - (d : ℤ) * Nhalf_z := by
      dsimp only [stepZ]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_mul, c2StarB_dw_sum_eq hd_pos]
    linarith [htot, hNhalf_eq]
  have hstep_rHZ : ∀ i < d, rHZ ((i + 1) % d) = rHZ i + stepZ i := fun i hi => by
    by_cases hlast : i + 1 = d
    · rw [hlast, Nat.mod_self]; simp only [rHZ, Finset.range_zero, Finset.sum_empty, add_zero]
      linarith [Finset.sum_range_succ stepZ i, hlast ▸ hsum_step]
    · rw [Nat.mod_eq_of_lt (by omega)]; dsimp only [rHZ]; rw [Finset.sum_range_succ]; ring
  have hdiff_eq : ∀ i j : ℕ, i < j → j < d →
      2 * (k : ℤ) * (d : ℤ) * (rHZ j - rHZ i) =
      (2 * (k : ℤ) * (d : ℤ) * (if i = 0 then (dw : ℤ) else 0) +
       2 * (d : ℤ) * (∑ m ∈ Finset.Ico i j, (LbOf m : ℤ)) -
       ((j - i : ℕ) : ℤ) * (2 * (k : ℤ) * (dw : ℤ) + 2 * A)) * (P : ℤ) +
      (((j - i : ℕ) : ℤ) * (c2SAll d ℓ : ℤ) - (d : ℤ) * ∑ m ∈ Finset.Ico i j, (SOf ((m + 1) % d) : ℤ)) := by
    intro i j hij hjd
    have hd_ij : rHZ j - rHZ i = (if i = 0 then (dw : ℤ) else 0) * (P : ℤ) +
        ∑ m ∈ Finset.Ico i j, ((LbOf m : ℤ) * (u : ℤ) + cOf m) - ((j - i : ℕ) : ℤ) * Nhalf_z := by
      have hu_s : Finset.range i ∪ Finset.Ico i j = Finset.range j := by ext x; simp; omega
      have hdj : Disjoint (Finset.range i) (Finset.Ico i j) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
      dsimp only [rHZ]
      rw [← hu_s, Finset.sum_union hdj]; simp only [add_sub_add_left_eq_sub, add_sub_cancel_left]
      dsimp only [stepZ]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [c2StarB_dw_Ico_eq hij]
      ring
    have hsum_Ico : 2 * (k : ℤ) * ∑ m ∈ Finset.Ico i j, ((LbOf m : ℤ) * (u : ℤ) + cOf m) =
        2 * (∑ m ∈ Finset.Ico i j, (LbOf m : ℤ)) * (P : ℤ) - ∑ m ∈ Finset.Ico i j, (SOf ((m + 1) % d) : ℤ) := by
      have h := Finset.sum_congr (s₁ := Finset.Ico i j) (s₂ := Finset.Ico i j) rfl fun m hm =>
        hseg_lin m (by have := Finset.mem_Ico.mp hm; omega)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
      exact h
    calc 2 * (k : ℤ) * (d : ℤ) * (rHZ j - rHZ i)
        = 2 * (k : ℤ) * (d : ℤ) * (if i = 0 then (dw : ℤ) else 0) * (P : ℤ) +
          (d : ℤ) * (2 * (k : ℤ) * ∑ m ∈ Finset.Ico i j, ((LbOf m : ℤ) * (u : ℤ) + cOf m)) -
          ((j - i : ℕ) : ℤ) * (2 * (k : ℤ) * (d : ℤ) * Nhalf_z) := by rw [hd_ij]; ring
      _ = _ := by rw [hsum_Ico, h2kd_nh]; ring
  have hR_bounds : ∀ i j : ℕ, i < j → j < d →
      let R : ℤ := ((j - i : ℕ) : ℤ) * (c2SAll d ℓ : ℤ) - (d : ℤ) * ∑ m ∈ Finset.Ico i j, (SOf ((m + 1) % d) : ℤ)
      0 < R ∧ R < (P : ℤ) := fun i j hij hjd => by
    dsimp only
    have hsum_hi : ∑ m ∈ Finset.Ico i j, (SOf ((m + 1) % d) : ℤ) ≤ ((j - i : ℕ) : ℤ) * ((d : ℤ) + 4) := by
      calc ∑ m ∈ Finset.Ico i j, (SOf ((m + 1) % d) : ℤ)
          ≤ ∑ _m ∈ Finset.Ico i j, ((d : ℤ) + 4) := Finset.sum_le_sum fun m hm => by
            simp only [Finset.mem_Ico] at hm
            have hm1 : 1 ≤ m + 1 := by omega
            have hmd : m + 1 < d := by omega
            rw [Nat.mod_eq_of_lt hmd]
            exact_mod_cast (hS_pos_b (m + 1) hm1 hmd).2.1
        _ = ((j - i : ℕ) : ℤ) * ((d : ℤ) + 4) := by simp [Nat.card_Ico]
    have hSbig : (d : ℤ) * ((d : ℤ) + 4) + 6 ≤ (c2SAll d ℓ : ℤ) := by exact_mod_cast hprops.2.2.2.2.1
    have hlo : 0 < ((j - i : ℕ) : ℤ) * (c2SAll d ℓ : ℤ) - (d : ℤ) * ∑ m ∈ Finset.Ico i j, (SOf ((m + 1) % d) : ℤ) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_hi (by omega : (0 : ℤ) ≤ (d : ℤ))
      have h2 := mul_le_mul_of_nonneg_left hSbig (by omega : (0 : ℤ) ≤ ((j - i : ℕ) : ℤ))
      linarith [show (1 : ℤ) ≤ ((j - i : ℕ) : ℤ) by omega]
    have hhi : ((j - i : ℕ) : ℤ) * (c2SAll d ℓ : ℤ) - (d : ℤ) * ∑ m ∈ Finset.Ico i j, (SOf ((m + 1) % d) : ℤ) < (P : ℤ) := by
      have hnn : 0 ≤ (d : ℤ) * ∑ m ∈ Finset.Ico i j, (SOf ((m + 1) % d) : ℤ) :=
        mul_nonneg (by omega) (Finset.sum_nonneg fun _ _ => by positivity)
      have hlt : ((j - i : ℕ) : ℤ) * (c2SAll d ℓ : ℤ) ≤ (d : ℤ) * (c2SAll d ℓ : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      linarith [hnn, hlt, hP_gt_dS]
    exact ⟨hlo, hhi⟩
  have hrHZ_b : ∀ i, 1 ≤ i → i < d → 2 ≤ rHZ i ∧ rHZ i ≤ ((dw + 3 * d + 2 : ℕ) : ℤ) * (P : ℤ) := fun i hi1 hid => by
    have heq := hdiff_eq 0 i (by omega) hid
    have hRb := hR_bounds 0 i (by omega) hid
    have hr0_b : 0 ≤ (c2R0 tTerm : ℤ) ∧ (c2R0 tTerm : ℤ) ≤ 2 := by unfold c2R0; split_ifs <;> omega
    have hAi_lo : 0 ≤ ∑ m ∈ Finset.Ico 0 i, (LbOf m : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have hAi_hi : ∑ m ∈ Finset.Ico 0 i, (LbOf m : ℤ) ≤ A :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp at hx ⊢; omega) fun _ _ _ => by positivity
    set Q0 := 2 * (k : ℤ) * (d : ℤ) * (dw : ℤ) + 2 * (d : ℤ) * (∑ m ∈ Finset.Ico 0 i, (LbOf m : ℤ)) -
      (i : ℤ) * (2 * (k : ℤ) * (dw : ℤ) + 2 * A)
    have heq' : 2 * (k : ℤ) * (d : ℤ) * (rHZ i - (c2R0 tTerm : ℤ)) =
        Q0 * (P : ℤ) + ((i : ℤ) * (c2SAll d ℓ : ℤ) - (d : ℤ) * ∑ m ∈ Finset.Ico 0 i, (SOf ((m + 1) % d) : ℤ)) := by
      have hr0_eq : rHZ 0 = (c2R0 tTerm : ℤ) := by simp [rHZ]
      rw [hr0_eq] at heq; simpa [Q0] using heq
    constructor
    · have hQ_ge : 2 * (k : ℤ) * (d : ℤ) ≤ Q0 := by
        have hdw_z : (2 * (d : ℤ) + 4) * (d : ℤ) ≤ (dw : ℤ) := by exact_mod_cast hdw_lo
        have h1 : 2 * (k : ℤ) * (dw : ℤ) ≤ ((d : ℤ) - (i : ℤ)) * (2 * (k : ℤ) * (dw : ℤ)) :=
          le_mul_of_one_le_left (by positivity) (by omega)
        have h2 : 2 * (i : ℤ) * A ≤ 2 * (d : ℤ) * (d : ℤ) * ((k : ℤ) + 1) := by
          have ha1 := mul_le_mul_of_nonneg_left hA_hi (by positivity : (0 : ℤ) ≤ 2 * (i : ℤ))
          have ha2 : 2 * (i : ℤ) * ((d : ℤ) * ((k : ℤ) + 1)) ≤ 2 * (d : ℤ) * ((d : ℤ) * ((k : ℤ) + 1)) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          linarith
        have h3 : 2 * (k : ℤ) * (d : ℤ) + 2 * (d : ℤ) * (d : ℤ) * ((k : ℤ) + 1) ≤ 2 * (k : ℤ) * (dw : ℤ) := by
          have hmul := mul_le_mul_of_nonneg_left hdw_z (by positivity : (0 : ℤ) ≤ 2 * (k : ℤ))
          have hinner : 2 * (k : ℤ) + 2 * (d : ℤ) * ((k : ℤ) + 1) ≤ 2 * (k : ℤ) * (2 * (d : ℤ) + 4) := by
            nlinarith only [hd_pos, hk3]
          have hdm := mul_le_mul_of_nonneg_right hinner (by positivity : (0 : ℤ) ≤ (d : ℤ))
          linarith
        have h4 : 0 ≤ 2 * (d : ℤ) * (∑ m ∈ Finset.Ico 0 i, (LbOf m : ℤ)) := by positivity
        dsimp only [Q0]; linarith
      have hQP : 2 * (k : ℤ) * (d : ℤ) * (P : ℤ) ≤ Q0 * (P : ℤ) :=
        mul_le_mul_of_nonneg_right hQ_ge (by omega)
      have h4kd : 4 * (k : ℤ) * (d : ℤ) ≤ 2 * (k : ℤ) * (d : ℤ) * (P : ℤ) := by
        have h2P : (2 : ℤ) ≤ (P : ℤ) := by nlinarith only [hP_eq_z, hk3, hu_ge]
        have hm := mul_le_mul_of_nonneg_left h2P (by positivity : (0 : ℤ) ≤ 2 * (k : ℤ) * (d : ℤ))
        linarith
      have hRb0 : 0 < (i : ℤ) * (c2SAll d ℓ : ℤ) - (d : ℤ) * ∑ m ∈ Finset.Ico 0 i, (SOf ((m + 1) % d) : ℤ) := by
        simpa using hRb.1
      have hlow : 4 * (k : ℤ) * (d : ℤ) ≤ 2 * (k : ℤ) * (d : ℤ) * (rHZ i - (c2R0 tTerm : ℤ)) := by
        linarith [heq', hRb0, hQP, h4kd]
      have := le_of_mul_le_mul_left (by linarith [hlow] : (2 * (k : ℤ) * (d : ℤ)) * 2 ≤ (2 * (k : ℤ) * (d : ℤ)) * (rHZ i - (c2R0 tTerm : ℤ))) (by positivity)
      omega
    · have hQ_le : Q0 ≤ 2 * (k : ℤ) * (d : ℤ) * ((dw + 2 * d : ℕ) : ℤ) := by
        have h1 : 2 * (d : ℤ) * (∑ m ∈ Finset.Ico 0 i, (LbOf m : ℤ)) ≤ 2 * (d : ℤ) * A :=
          mul_le_mul_of_nonneg_left hAi_hi (by omega)
        have h2 : 2 * (d : ℤ) * A ≤ 2 * (k : ℤ) * (d : ℤ) * (2 * (d : ℤ)) := by
          have ha := mul_le_mul_of_nonneg_left hA_hi (by positivity : (0 : ℤ) ≤ 2 * (d : ℤ))
          have hk1 : (k : ℤ) + 1 ≤ 2 * (k : ℤ) := by omega
          have hb := mul_le_mul_of_nonneg_left hk1 (by positivity : (0 : ℤ) ≤ 2 * (d : ℤ) * (d : ℤ))
          linarith
        have h3 : 0 ≤ (i : ℤ) * (2 * (k : ℤ) * (dw : ℤ) + 2 * A) := by positivity
        dsimp only [Q0]; push_cast; linarith
      have hQP : Q0 * (P : ℤ) ≤ 2 * (k : ℤ) * (d : ℤ) * ((dw + 2 * d : ℕ) : ℤ) * (P : ℤ) :=
        mul_le_mul_of_nonneg_right hQ_le (by omega)
      have hRb1 : (i : ℤ) * (c2SAll d ℓ : ℤ) - (d : ℤ) * ∑ m ∈ Finset.Ico 0 i, (SOf ((m + 1) % d) : ℤ) < (P : ℤ) := by
        simpa using hRb.2
      have hR_le : ((i : ℤ) * (c2SAll d ℓ : ℤ) - (d : ℤ) * ∑ m ∈ Finset.Ico 0 i, (SOf ((m + 1) % d) : ℤ)) ≤
          2 * (k : ℤ) * (d : ℤ) * (P : ℤ) := by
        have : (P : ℤ) ≤ 2 * (k : ℤ) * (d : ℤ) * (P : ℤ) :=
          le_mul_of_one_le_left (by omega) (by nlinarith only [hk3, hd_pos])
        linarith [hRb1, this]
      have hr0_le : 2 * (k : ℤ) * (d : ℤ) * (c2R0 tTerm : ℤ) ≤ 2 * (k : ℤ) * (d : ℤ) * (P : ℤ) := by
        have : (c2R0 tTerm : ℤ) ≤ (P : ℤ) := by linarith [hr0_b.2, hP_gt_4kd, show (2 : ℤ) ≤ 4 * (k : ℤ) * (d : ℤ) by nlinarith only [hk3, hd_pos]]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have htot : 2 * (k : ℤ) * (d : ℤ) * rHZ i ≤
          (2 * (k : ℤ) * (d : ℤ)) * (((dw + 3 * d + 2 : ℕ) : ℤ) * (P : ℤ)) := by
        have hdd : ((dw + 2 * d : ℕ) : ℤ) + 2 ≤ ((dw + 3 * d + 2 : ℕ) : ℤ) := by push_cast; omega
        have := mul_le_mul_of_nonneg_left hdd (by positivity : (0 : ℤ) ≤ 2 * (k : ℤ) * (d : ℤ) * (P : ℤ))
        linarith [heq', hQP, hR_le, hr0_le, this]
      exact le_of_mul_le_mul_left htot (by positivity)
  let rH : ℕ → ℕ := fun i => (rHZ i).toNat
  have hrH_eq_z : ∀ i < d, (rH i : ℤ) = rHZ i := fun i hi => Int.toNat_of_nonneg (by
    by_cases h0 : i = 0
    · subst h0; simp [rHZ]
    · have := (hrHZ_b i (by omega) hi).1; omega)
  refine ⟨{
    d := d, q := q, tTerm := tTerm, k := k, h := h, useAlt := false,
    u := u, n := n, wStar := wStar, dw := dw,
    isW3 := fun _ => true, LBase := LbOf, wOf := wOf, cSeg := csOf, rH := rH,
    hd_eq := rfl, hq_eq := rfl, hd_pos := hd_pos, hq_pos := hq_pos,
    ht_eq := rfl, hk_eq := rfl, hh_eq := rfl, huse_eq := hnot.symm,
    hu_ge := hu_ge, hdw_ge := hdw_ge, hwStar_eq := rfl,
    hwOf_eq := fun i _ => by dsimp only [wOf]; rw [ite_eq_right (by omega : d ≠ 1)],
    hisW3_0 := rfl,
    hisW3_all_odd := fun _ _ _ => rfl,
    hL_lo := fun i hi => (hseg_i i hi).1.1,
    hL_hi := fun i hi => (hseg_i i hi).1.2,
    hseg_id := fun i hi => (hseg_i i hi).2,
    hn_odd := (by dsimp only [n]; rw [mul_assoc]; omega),
    hrH_0 := (by have := hrH_eq_z 0 hd_pos; simp [rHZ] at this; exact_mod_cast this),
    hrH_ge2 := fun i h1 h2 => (by have := hrH_eq_z i h2; have := (hrHZ_b i h1 h2).1; omega),
    hn_seg := fun i hi => by
      dsimp only; set j := (i + 1) % d; set Li := LbOf i + wOf i * k
      have hw := c2WalkOdd_add_mul_k h (LbOf i - 1) (wOf i) k (by omega) (le_of_eq hk_odd)
      rw [← hk_odd] at hw
      have hsub_eq : Li - 1 = (LbOf i - 1) + wOf i * k := by
        have := (hseg_i i hi).1.1; dsimp only [Li]; omega
      have hB_eq : (c2WalkOdd h (Li - 1) k).2 = BOf i + wOf i * (h + 1) := by
        rw [hsub_eq]; simpa [BOf] using congrArg Prod.snd hw
      have hsc_z : (c2StepCut false k u : ℤ) = 2 * (P : ℤ) := by
        exact_mod_cast c2StepCut_eq_two_mul_P (useAlt := false) hk_odd (by omega : 1 ≤ u)
      have hstep_eq : (rH j : ℤ) = (rH i : ℤ) + stepZ i := by
        rw [hrH_eq_z j (Nat.mod_lt _ hd_pos), hrH_eq_z i hi]; exact hstep_rHZ i hi
      have h2L : 2 * (Li : ℤ) * (u : ℤ) + 2 * ((c2WalkOdd h (Li - 1) k).2 : ℤ) =
          2 * (LbOf i : ℤ) * (u : ℤ) + 2 * (BOf i : ℤ) + 2 * (wOf i : ℤ) * (P : ℤ) := by
        rw [hB_eq]; dsimp only [Li]; push_cast; rw [hP_eq_z]; ring
      have hw_sum : 2 * (wOf i : ℤ) * (P : ℤ) + (if j = 0 then ((q * c2StepCut false k u : ℕ) : ℤ) else 0) =
          2 * (wStar : ℤ) * (P : ℤ) + 2 * (if i = 0 then (dw : ℤ) else 0) * (P : ℤ) := by
        dsimp only [wOf]
        by_cases hi0 : i = 0
        · have hjne : j ≠ 0 := by dsimp only [j]; rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          rw [ite_eq_left hi0, ite_eq_right hjne, ite_eq_left hi0]; push_cast; ring
        · by_cases hlast : i + 1 = d
          · have hj0 : j = 0 := by dsimp only [j]; rw [hlast, Nat.mod_self]
            rw [ite_eq_right hi0, ite_eq_left hlast, ite_eq_left hj0, ite_eq_right hi0]
            have : q ≤ wStar := by dsimp only [wStar]; omega
            rw [Nat.cast_sub this, Nat.cast_mul, hsc_z]; ring
          · have hjne : j ≠ 0 := by dsimp only [j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [ite_eq_right hi0, ite_eq_right hlast, ite_eq_right hjne, ite_eq_right hi0]; push_cast; ring
      have h2c := h2c_eq i hi
      dsimp only [stepZ] at hstep_eq
      change 2 * (rH i : ℤ) + 2 * (Li : ℤ) * (u : ℤ) + 2 * ((c2WalkOdd h (Li - 1) k).2 : ℤ) - csOf i +
          (if j = 0 then ((q * c2StepCut false k u : ℕ) : ℤ) else 0) = (n : ℤ) + 2 * (rH j : ℤ)
      linarith [hstep_eq, h2L, hw_sum, h2c, hn_z],
    hnoncoll := fun i j hij hjd => by
      dsimp only
      intro hmod
      obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hmod
      rw [hrH_eq_z j hjd, hrH_eq_z i (by omega)] at hm
      have heq := hdiff_eq i j hij hjd
      have hRb := hR_bounds i j hij hjd
      have hdvd_R : (P : ℤ) ∣ (((j - i : ℕ) : ℤ) * (c2SAll d ℓ : ℤ) -
          (d : ℤ) * ∑ m ∈ Finset.Ico i j, (SOf ((m + 1) % d) : ℤ)) := by
        refine ⟨2 * (k : ℤ) * (d : ℤ) * m -
          (2 * (k : ℤ) * (d : ℤ) * (if i = 0 then (dw : ℤ) else 0) +
           2 * (d : ℤ) * (∑ m ∈ Finset.Ico i j, (LbOf m : ℤ)) -
           ((j - i : ℕ) : ℤ) * (2 * (k : ℤ) * (dw : ℤ) + 2 * A)), ?_⟩
        have h1 : 2 * (k : ℤ) * (d : ℤ) * (rHZ j - rHZ i) = (P : ℤ) * (2 * (k : ℤ) * (d : ℤ) * m) := by
          rw [hm]; ring
        rw [mul_sub]; linarith [heq, h1]
      have hle := Int.le_of_dvd hRb.1 hdvd_R
      omega,
    hn_sep := fun i hi => by
      have hri_hi : (rH i : ℤ) ≤ ((dw + 3 * d + 2 : ℕ) : ℤ) * (P : ℤ) := by
        rw [hrH_eq_z i hi]
        by_cases h0 : i = 0
        · subst h0; simp only [rHZ, Finset.range_zero, Finset.sum_empty, add_zero]
          have : (c2R0 tTerm : ℤ) ≤ 2 := by unfold c2R0; split_ifs <;> omega
          push_cast; nlinarith only [this, hdw_ge, hP_pos, hd_pos]
        · exact (hrHZ_b i (by omega) hi).2
      have hsc_z : (c2StepCut false k u : ℤ) = 2 * (P : ℤ) := by
        exact_mod_cast c2StepCut_eq_two_mul_P (useAlt := false) hk_odd (by omega : 1 ≤ u)
      have hw_z : (wStar : ℤ) = 2 * (q : ℤ) + 2 * (dw : ℤ) + 3 * (d : ℤ) + 20 := by
        dsimp only [wStar]; push_cast; ring
      have : ((rH i + (wStar + dw + 2) * P + q * c2StepCut false k u + 2 : ℕ) : ℤ) < (n : ℤ) := by
        push_cast; push_cast at hri_hi; rw [hsc_z, hn_z]; nlinarith only [hri_hi, hw_z, hNhalf_nn, hP_pos, hd_pos, hq_pos, hdw_ge]
      exact_mod_cast this,
    hN_le := by
      have h1 : N ≤ n := by
        have hr_u : rBig ≤ u := le_trans (Nat.le_mul_of_pos_right rBig hd_pos) (by omega)
        have hN_u : N ≤ u := le_trans (by dsimp only [rBig]; omega) hr_u
        have hu_P : u ≤ P := by
          have : (u : ℤ) ≤ (P : ℤ) := by nlinarith only [hP_eq_z, hk3, hu_ge]
          exact_mod_cast this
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

theorem exists_c2StarParams {c μ ℓ N : ℕ} (hc : 2 ≤ c) (hμ : c < μ) (hℓ : 1 ≤ ℓ) :
    Nonempty (C2StarParams c μ ℓ N) := by
  by_cases halt : c2StarUseAlt (μ - c) ℓ = true
  · exact exists_c2Star_A hc hμ hℓ halt
  · exact exists_c2Star_B hc hμ hℓ (by cases h : c2StarUseAlt (μ - c) ℓ <;> simp_all)

end FA1D
