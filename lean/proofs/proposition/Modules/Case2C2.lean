import Case2C2a

namespace FA1D

private theorem c2StarG_weightOf_loopB_step_base {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i idx : ℕ} (hi : i < P.d) (hidx1 : 1 ≤ idx) (hidx2 : idx < c2StarLoopBSegLen P i) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk)
      (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2
      (c2StarLoopBSeg_vp P hℓ hi hidx2)
    ((c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x : ℤ) =
      (if (c2StarLoopBSegCoord P i idx).2 % 2 = 1 then (c2StarW1 P : ℤ) else (c2StarW2 P : ℤ)) +
      (lauVLab P.k P.n (c2StarLoopBSegCoord P i (idx - 1)).1 (c2StarLoopBSegCoord P i (idx - 1)).2 : ℤ) -
      (lauVLab P.k P.n (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2 : ℤ) := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hb := c2StarLoopB_r_lt_top P hℓ hi hidx1 hidx2
  have hvp := c2StarLoopBSeg_vp P hℓ hi hidx2
  have hnot_hub : ∀ j < P.d, c2StarHubKey P j ≠ c2StarLoopBSegCoord P i idx := by
    intro j hj heq
    by_cases hji : j = i
    · subst hji
      have hs := congrArg Prod.snd heq; unfold c2StarHubKey at hs
      split_ifs at hs with ht
      · have hqp : 1 ≤ P.q * c2StepCut P.useAlt P.k P.u := by have := P.hq_pos; have := c2Star_step_ge P hℓ; nlinarith
        unfold c2StarRTop at hb; omega
      · have := hb.2.1 ht; omega
    · rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact c2StarLoopBSeg_coord_disj P hℓ (idx₁ := 0) (idx₂ := idx) hj hi hlt (by have := c2StarLoopBSegLen_ge_2 P hj; omega) hidx2 heq
      · exact c2StarLoopBSeg_coord_disj P hℓ (idx₁ := idx) (idx₂ := 0) hi hj hgt hidx2 (by have := c2StarLoopBSegLen_ge_2 P hj; omega) heq.symm
  have hnot_cut : ¬ ((c2StarLoopBSegCoord P i idx).1 = 1 ∧ ∃ b < P.q, (c2StarLoopBSegCoord P i idx).2 = 2 * c2StarRTop P (b + 1) - 1) := by
    rintro ⟨_, b, hb', hpos⟩
    have : c2StarRTop P P.q ≤ c2StarRTop P (b + 1) := by
      unfold c2StarRTop; have := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show b + 1 ≤ P.q by omega); omega
    omega
  have hnot_leaf : ¬ (P.d + 1 ≤ (c2StarLoopBSegCoord P i idx).1 ∧ (c2StarLoopBSegCoord P i idx).1 ≤ P.d + ℓ ∧ (c2StarLoopBSegCoord P i idx).2 = 2 * P.n - 1) := by
    rintro ⟨_, _, hpos⟩
    have hqp : 1 ≤ P.q * c2StepCut P.useAlt P.k P.u := by have := P.hq_pos; have := c2Star_step_ge P hℓ; nlinarith
    unfold c2StarRTop at hb; omega
  have hrw := c2StarG_reg_weight P hℓ (c2StarPerm P hℓ) (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2 hvp hnot_hub hnot_cut hnot_leaf
  dsimp only at hrw
  have hperm := c2StarPerm_loopB_step P hℓ hi (idx := idx - 1) (by omega)
  have hidx_eq : idx = (idx - 1) + 1 := by omega
  have hperm' : c2StarPerm P hℓ
      (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2 hvp) =
      mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopBSegCoord P i (idx - 1)).1 (c2StarLoopBSegCoord P i (idx - 1)).2
        (c2StarLoopBSeg_vp P hℓ hi (by omega)) := by
    have heqv : mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2 hvp =
        mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopBSegCoord P i (idx - 1 + 1)).1 (c2StarLoopBSegCoord P i (idx - 1 + 1)).2
          (c2StarLoopBSeg_vp P hℓ hi (by omega)) :=
      Fin.ext (by
        have hce : c2StarLoopBSegCoord P i idx = c2StarLoopBSegCoord P i (idx - 1 + 1) := by rw [← hidx_eq]
        change lauIdx P.k P.n P.d (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2 = lauIdx P.k P.n P.d (c2StarLoopBSegCoord P i (idx - 1 + 1)).1 (c2StarLoopBSegCoord P i (idx - 1 + 1)).2
        rw [hce])
    rw [heqv]; exact hperm
  rw [hperm'] at hrw; dsimp only [mkLauV] at hrw
  have hu_m := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk)
    (i := (c2StarLoopBSegCoord P i (idx - 1)).1) (pos := (c2StarLoopBSegCoord P i (idx - 1)).2)
    (c2StarLoopBSeg_vp P hℓ hi (by omega))
  rw [hu_m] at hrw
  dsimp only [mkLauV]; exact hrw

private theorem c2Star_loopB_prev_vlab {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i idx : ℕ} (hi : i < P.d) (hidx1 : 1 ≤ idx) (hidx2 : idx < c2StarLoopBSegLen P i) :
    (lauVLab P.k P.n (c2StarLoopBSegCoord P i (idx - 1)).1 (c2StarLoopBSegCoord P i (idx - 1)).2 : ℤ) =
      if P.useAlt = false then
        ((4 * (P.n : ℤ) - 2 * ((P.rH i : ℤ) + ((idx - 1 : ℕ) : ℤ) * (P.u : ℤ) + ((c2WalkOdd P.h (idx - 1) P.k).2 : ℤ)) - 1) * (P.k : ℤ) + 1 - 2 * ((c2WalkOdd P.h (idx - 1) P.k).1 : ℤ))
      else if (idx - 1) % 2 = 0 then
        ((4 * (P.n : ℤ) - 2 * ((P.rH i : ℤ) + 2 * (((idx - 1) / 2 : ℕ) : ℤ) * (P.u : ℤ) - ((c2WalkAlt P.h ((idx - 1) / 2) P.k).2 : ℤ)) - 1) * (P.k : ℤ) + 1 - 2 * ((c2WalkAlt P.h ((idx - 1) / 2) P.k).1 : ℤ))
      else
        ((4 * (P.n : ℤ) - 2 * ((P.rH i : ℤ) + (2 * (((idx - 1) / 2 : ℕ) : ℤ) + 1) * (P.u : ℤ) - ((c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).2 : ℤ)) - 1) * (P.k : ℤ) + 2 - 2 * ((c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).1 : ℤ)) := by
  have hn10 := c2Star_n_ge_10 P hℓ
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hlt_top := c2Star_rH_lt_top P hℓ hi le_rfl
  by_cases h1 : idx = 1
  · subst h1
    change (lauVLab P.k P.n (c2StarHubKey P i).1 (c2StarHubKey P i).2 : ℤ) = _
    rw [lauVLab_hub_eq P hℓ hi]
    have hr_le : P.rH i ≤ P.n := by unfold c2StarRTop at hlt_top; omega
    have hge_v0 : 2 * P.rH i * P.k ≤ (4 * P.n - 1) * P.k + 1 := by
      have := Nat.mul_le_mul_right P.k (show 2 * P.rH i ≤ 4 * P.n - 1 by omega); omega
    have hge_v1 : 2 * P.k ≤ (4 * P.n - 1) * P.k + 1 - 2 * P.rH i * P.k := by
      have := Nat.mul_le_mul_right P.k (show 2 * P.rH i + 2 ≤ 4 * P.n - 1 by omega)
      exact Nat.le_sub_of_add_le (by nlinarith only [this])
    cases P.useAlt <;> simp only [ite_true, Bool.true_eq_false, ite_false, Nat.sub_self, Nat.zero_div, Nat.zero_mod, c2WalkOdd, c2WalkAlt, Nat.cast_zero, mul_zero, zero_mul, add_zero, sub_zero] <;>
      (zify [hge_v1, hge_v0, show 1 ≤ 4 * P.n by omega]; ring)
  · have hprev_pos : 1 ≤ idx - 1 := by omega
    have hbp := c2StarLoopB_r_lt_top P hℓ hi hprev_pos (by omega)
    unfold c2StarLoopBSegCoord; rw [ite_eq_right (by omega : idx - 1 ≠ 0)]
    cases hua : P.useAlt
    · simp only [ite_true]
      have hlo_p : 1 ≤ P.rH i + (idx - 1) * P.u + (c2WalkOdd P.h (idx - 1) P.k).2 := by nlinarith only [hprev_pos, hu]
      have hhi_p : P.rH i + (idx - 1) * P.u + (c2WalkOdd P.h (idx - 1) P.k).2 ≤ P.n - 1 := by
        unfold c2StarLoopBSegCoord at hbp; simp only [ite_eq_right (by omega : idx - 1 ≠ 0), hua, ite_true] at hbp
        unfold c2StarRTop at hbp; omega
      rw [lauVLab_odd P.k P.n _ _ hlo_p hhi_p]
      have hs_p : 2 * (c2WalkOdd P.h (idx - 1) P.k).1 ≤ (4 * P.n - 2 * (P.rH i + (idx - 1) * P.u + (c2WalkOdd P.h (idx - 1) P.k).2) - 1) * P.k + 1 := by
        have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (P.rH i + (idx - 1) * P.u + (c2WalkOdd P.h (idx - 1) P.k).2) - 1 by omega)
        have hwb := c2WalkOdd_bounds P.h (idx - 1) P.k (by omega) (by omega); nlinarith only [this, hwb.2, hk_odd]
      have hsub0 : 2 * (P.rH i + (idx - 1) * P.u + (c2WalkOdd P.h (idx - 1) P.k).2) ≤ 4 * P.n := by omega
      have hsub1 : 1 ≤ 4 * P.n - 2 * (P.rH i + (idx - 1) * P.u + (c2WalkOdd P.h (idx - 1) P.k).2) := by omega
      zify [hs_p, hsub1, hsub0]
    · simp only [Bool.true_eq_false, ite_false]
      by_cases he : (idx - 1) % 2 = 0
      · simp only [ite_eq_left he]
        have hd := c2WalkAlt_D_le P.h ((idx - 1) / 2) P.k
        have hpos_d : 1 ≤ (idx - 1) / 2 := by omega
        have hsub : (c2WalkAlt P.h ((idx - 1) / 2) P.k).2 ≤ 2 * ((idx - 1) / 2) * P.u := by nlinarith only [hd, hu, hpos_d]
        have hlo_p : 1 ≤ P.rH i + 2 * ((idx - 1) / 2) * P.u - (c2WalkAlt P.h ((idx - 1) / 2) P.k).2 := by
          have : (c2WalkAlt P.h ((idx - 1) / 2) P.k).2 < 2 * ((idx - 1) / 2) * P.u := by nlinarith only [hd, hu, hpos_d]
          omega
        have hhi_p : P.rH i + 2 * ((idx - 1) / 2) * P.u - (c2WalkAlt P.h ((idx - 1) / 2) P.k).2 ≤ P.n - 1 := by
          unfold c2StarLoopBSegCoord at hbp; simp only [ite_eq_right (by omega : idx - 1 ≠ 0), hua, Bool.true_eq_false, ite_false, ite_eq_left he] at hbp
          unfold c2StarRTop at hbp; omega
        rw [lauVLab_odd P.k P.n _ _ hlo_p hhi_p]
        have hs_p : 2 * (c2WalkAlt P.h ((idx - 1) / 2) P.k).1 ≤ (4 * P.n - 2 * (P.rH i + 2 * ((idx - 1) / 2) * P.u - (c2WalkAlt P.h ((idx - 1) / 2) P.k).2) - 1) * P.k + 1 := by
          have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (P.rH i + 2 * ((idx - 1) / 2) * P.u - (c2WalkAlt P.h ((idx - 1) / 2) P.k).2) - 1 by omega)
          have hwb := c2WalkAlt_bounds P.h ((idx - 1) / 2) P.k (by omega) (by omega); nlinarith only [this, hwb.2, hk_odd]
        have hsub0 : 2 * (P.rH i + 2 * ((idx - 1) / 2) * P.u - (c2WalkAlt P.h ((idx - 1) / 2) P.k).2) ≤ 4 * P.n := by omega
        have hsub1 : 1 ≤ 4 * P.n - 2 * (P.rH i + 2 * ((idx - 1) / 2) * P.u - (c2WalkAlt P.h ((idx - 1) / 2) P.k).2) := by omega
        zify [hs_p, hsub1, hsub0, hsub, show (c2WalkAlt P.h ((idx - 1) / 2) P.k).2 ≤ P.rH i + 2 * ((idx - 1) / 2) * P.u by omega]
      · simp only [ite_eq_right he]
        have hd := c2WalkAlt_D_le P.h ((idx - 1) / 2 + 1) P.k
        have hsub : (c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).2 ≤ (2 * ((idx - 1) / 2) + 1) * P.u := by
          nlinarith only [hd, hu, Nat.zero_le ((idx - 1) / 2)]
        have hlo_p : 1 ≤ P.rH i + (2 * ((idx - 1) / 2) + 1) * P.u - (c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).2 := by
          have : (c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).2 < (2 * ((idx - 1) / 2) + 1) * P.u := by
            nlinarith only [hd, hu, Nat.zero_le ((idx - 1) / 2)]
          omega
        have hhi_p : P.rH i + (2 * ((idx - 1) / 2) + 1) * P.u - (c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).2 ≤ P.n - 1 := by
          unfold c2StarLoopBSegCoord at hbp; simp only [ite_eq_right (by omega : idx - 1 ≠ 0), hua, Bool.true_eq_false, ite_false, ite_eq_right he] at hbp
          unfold c2StarRTop at hbp; omega
        rw [lauVLab_even P.k P.n _ _ hlo_p hhi_p]
        have hs_p : 2 * (c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).1 ≤ (4 * P.n - 2 * (P.rH i + (2 * ((idx - 1) / 2) + 1) * P.u - (c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).2) - 1) * P.k + 2 := by
          have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (P.rH i + (2 * ((idx - 1) / 2) + 1) * P.u - (c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).2) - 1 by omega)
          have hwb := c2WalkAlt_bounds P.h ((idx - 1) / 2 + 1) P.k (by omega) (by omega); nlinarith only [this, hwb.2, hk_odd]
        have hsub0 : 2 * (P.rH i + (2 * ((idx - 1) / 2) + 1) * P.u - (c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).2) ≤ 4 * P.n := by omega
        have hsub1 : 1 ≤ 4 * P.n - 2 * (P.rH i + (2 * ((idx - 1) / 2) + 1) * P.u - (c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).2) := by omega
        zify [hs_p, hsub1, hsub0, hsub, show (c2WalkAlt P.h ((idx - 1) / 2 + 1) P.k).2 ≤ P.rH i + (2 * ((idx - 1) / 2) + 1) * P.u by omega]

private theorem c2StarG_weightOf_loopB_step_odd {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (hua : P.useAlt = false)
    {i idx : ℕ} (hi : i < P.d) (hidx1 : 1 ≤ idx) (hidx2 : idx < c2StarLoopBSegLen P i) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk)
      (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2
      (c2StarLoopBSeg_vp P hℓ hi hidx2)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x = c2StarW3 P := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hb := c2StarLoopB_r_lt_top P hℓ hi hidx1 hidx2
  have hno0 : ¬ (i = 0 ∧ P.tTerm = 1 ∧ idx = 0) := fun h => by have := h.2.2; omega
  have hpo : (c2StarLoopBSegCoord P i idx).2 % 2 = 1 := by
    have := c2StarLoopBSegCoord_snd_parity P hi hno0; simp only [hua, ite_true] at this; exact this
  have hbase := c2StarG_weightOf_loopB_step_base P hℓ hi hidx1 hidx2
  have hprev := c2Star_loopB_prev_vlab P hℓ hi hidx1 hidx2
  simp only [hua, ite_true] at hprev
  apply Int.natCast_inj.mp
  rw [hbase, ite_eq_left hpo, hprev]
  unfold c2StarW3; rw [hua]; simp only [ite_true]
  have hc1 : c2StarLoopBSegCoord P i idx =
      ((c2WalkOdd P.h idx P.k).1, 2 * (P.rH i + idx * P.u + (c2WalkOdd P.h idx P.k).2) - 1) := by
    unfold c2StarLoopBSegCoord; simp only [ite_eq_right (by omega : idx ≠ 0), hua, ite_true]
  have hlo1 : 1 ≤ P.rH i + idx * P.u + (c2WalkOdd P.h idx P.k).2 := by nlinarith only [hidx1, hu]
  have hhi1 : P.rH i + idx * P.u + (c2WalkOdd P.h idx P.k).2 ≤ P.n - 1 := by
    rw [hc1] at hb; unfold c2StarRTop at hb; omega
  rw [hc1, lauVLab_odd P.k P.n _ _ hlo1 hhi1]
  have hs1 : 2 * (c2WalkOdd P.h idx P.k).1 ≤ (4 * P.n - 2 * (P.rH i + idx * P.u + (c2WalkOdd P.h idx P.k).2) - 1) * P.k + 1 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (P.rH i + idx * P.u + (c2WalkOdd P.h idx P.k).2) - 1 by omega)
    have hwb := c2WalkOdd_bounds P.h idx P.k (by omega) (by omega); nlinarith only [this, hwb.2, hk_odd]
  have hsub0 : 2 * (P.rH i + idx * P.u + (c2WalkOdd P.h idx P.k).2) ≤ 4 * P.n := by omega
  have hsub1 : 1 ≤ 4 * P.n - 2 * (P.rH i + idx * P.u + (c2WalkOdd P.h idx P.k).2) := by omega
  have hidx_eq : idx = (idx - 1) + 1 := by omega
  have hb0 := c2WalkOdd_bounds P.h (idx - 1) P.k (by omega) (by omega)
  have hst_p := c2SuccPath_step_odd hb0.1 hb0.2
  have hw_step : c2WalkOdd P.h idx P.k = c2WalkOdd P.h ((idx - 1) + 1) P.k := by rw [← hidx_eq]
  have hp_step : (c2WalkOdd P.h idx P.k).1 = c2SuccPath P.h (c2WalkOdd P.h (idx - 1) P.k).1 :=
    congrArg Prod.fst hw_step
  have hd_step : (c2WalkOdd P.h idx P.k).2 = (c2WalkOdd P.h (idx - 1) P.k).2 + c2Bias P.h (c2SuccPath P.h (c2WalkOdd P.h (idx - 1) P.k).1) :=
    congrArg Prod.snd hw_step
  have hk_z : (P.k : ℤ) = 2 * (P.h : ℤ) + 1 := by omega
  have hstz : ((c2WalkOdd P.h idx P.k).1 : ℤ) + (P.k : ℤ) * ((c2WalkOdd P.h idx P.k).2 : ℤ) =
      ((c2WalkOdd P.h (idx - 1) P.k).1 : ℤ) + (P.k : ℤ) * ((c2WalkOdd P.h (idx - 1) P.k).2 : ℤ) + ((P.h : ℤ) + 1) := by
    rw [hp_step, hd_step]; rw [← hk_odd] at hst_p
    have hst_p' : ((c2SuccPath P.h (c2WalkOdd P.h (idx - 1) P.k).1 : ℕ) : ℤ) + (P.k : ℤ) * (c2Bias P.h (c2SuccPath P.h (c2WalkOdd P.h (idx - 1) P.k).1) : ℤ) =
        ((c2WalkOdd P.h (idx - 1) P.k).1 : ℤ) + ((P.h : ℤ) + 1) := by exact_mod_cast hst_p
    push_cast; linarith
  have hmul_u : (idx : ℤ) * (P.u : ℤ) = ((idx - 1 : ℕ) : ℤ) * (P.u : ℤ) + (P.u : ℤ) := by
    rw [show (idx : ℤ) = ((idx - 1 : ℕ) : ℤ) + 1 by omega]; ring
  unfold c2StarW1; zify [hs1, hsub1, hsub0]
  nlinarith only [hstz, hmul_u, hk_z]

private theorem c2StarG_weightOf_loopB_step_alt_even {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (hua : P.useAlt = true)
    {i idx : ℕ} (hi : i < P.d) (hidx1 : 1 ≤ idx) (hidx2 : idx < c2StarLoopBSegLen P i)
    (he : idx % 2 = 0) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk)
      (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2
      (c2StarLoopBSeg_vp P hℓ hi hidx2)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x = c2StarW3 P := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hb := c2StarLoopB_r_lt_top P hℓ hi hidx1 hidx2
  have hno0 : ¬ (i = 0 ∧ P.tTerm = 1 ∧ idx = 0) := fun h => by have := h.2.2; omega
  have hpo : (c2StarLoopBSegCoord P i idx).2 % 2 = 1 := by
    have := c2StarLoopBSegCoord_snd_parity P hi hno0; simp only [hua, Bool.true_eq_false, ite_false] at this; omega
  have hbase := c2StarG_weightOf_loopB_step_base P hℓ hi hidx1 hidx2
  have hprev := c2Star_loopB_prev_vlab P hℓ hi hidx1 hidx2
  simp only [hua, Bool.true_eq_false, ite_false, ite_eq_right (by omega : ¬ (idx - 1) % 2 = 0)] at hprev
  apply Int.natCast_inj.mp
  rw [hbase, ite_eq_left hpo, hprev]
  unfold c2StarW3; rw [hua]; simp only [Bool.true_eq_false, ite_false]
  have hc1 : c2StarLoopBSegCoord P i idx =
      ((c2WalkAlt P.h (idx / 2) P.k).1, 2 * (P.rH i + 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2) - 1) := by
    unfold c2StarLoopBSegCoord; simp only [ite_eq_right (by omega : idx ≠ 0), hua, Bool.true_eq_false, ite_false, ite_eq_left he]
  have hd := c2WalkAlt_D_le P.h (idx / 2) P.k
  have hpos_d : 1 ≤ idx / 2 := by omega
  have hsub1 : (c2WalkAlt P.h (idx / 2) P.k).2 ≤ 2 * (idx / 2) * P.u := by nlinarith only [hd, hu, hpos_d]
  have hlo1 : 1 ≤ P.rH i + 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2 := by
    have : (c2WalkAlt P.h (idx / 2) P.k).2 < 2 * (idx / 2) * P.u := by nlinarith only [hd, hu, hpos_d]
    omega
  have hhi1 : P.rH i + 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2 ≤ P.n - 1 := by
    rw [hc1] at hb; unfold c2StarRTop at hb; omega
  rw [hc1, lauVLab_odd P.k P.n _ _ hlo1 hhi1]
  have hs1 : 2 * (c2WalkAlt P.h (idx / 2) P.k).1 ≤ (4 * P.n - 2 * (P.rH i + 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2) - 1) * P.k + 1 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (P.rH i + 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2) - 1 by omega)
    have hwb := c2WalkAlt_bounds P.h (idx / 2) P.k (by omega) (by omega); nlinarith only [this, hwb.2, hk_odd]
  have hsub0_ae : 2 * (P.rH i + 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2) ≤ 4 * P.n := by omega
  have hsub1_ae : 1 ≤ 4 * P.n - 2 * (P.rH i + 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2) := by omega
  have hidx_d : (idx - 1) / 2 + 1 = idx / 2 := by omega
  have hdiv_z : 2 * ((↑(idx - 1) : ℤ) / 2) + 1 = 2 * ((↑idx : ℤ) / 2) - 1 := by omega
  rw [hidx_d]
  unfold c2StarW1; zify [hs1, hsub1_ae, hsub0_ae, hsub1, show (c2WalkAlt P.h (idx / 2) P.k).2 ≤ P.rH i + 2 * (idx / 2) * P.u by omega]
  rw [hdiv_z]; ring

private theorem c2StarG_weightOf_loopB_step_alt_odd {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (hua : P.useAlt = true)
    {i idx : ℕ} (hi : i < P.d) (hidx1 : 1 ≤ idx) (hidx2 : idx < c2StarLoopBSegLen P i)
    (he : idx % 2 ≠ 0) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk)
      (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2
      (c2StarLoopBSeg_vp P hℓ hi hidx2)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x = c2StarW3 P := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hb := c2StarLoopB_r_lt_top P hℓ hi hidx1 hidx2
  have hno0 : ¬ (i = 0 ∧ P.tTerm = 1 ∧ idx = 0) := fun h => by have := h.2.2; omega
  have hpe : (c2StarLoopBSegCoord P i idx).2 % 2 ≠ 1 := by
    have := c2StarLoopBSegCoord_snd_parity P hi hno0; simp only [hua, Bool.true_eq_false, ite_false] at this; omega
  have hbase := c2StarG_weightOf_loopB_step_base P hℓ hi hidx1 hidx2
  have hprev := c2Star_loopB_prev_vlab P hℓ hi hidx1 hidx2
  simp only [hua, Bool.true_eq_false, ite_false, ite_eq_left (by omega : (idx - 1) % 2 = 0)] at hprev
  apply Int.natCast_inj.mp
  rw [hbase, ite_eq_right hpe, hprev]
  unfold c2StarW3; rw [hua]; simp only [Bool.true_eq_false, ite_false]
  have hc1 : c2StarLoopBSegCoord P i idx =
      ((c2WalkAlt P.h (idx / 2 + 1) P.k).1, 2 * (P.rH i + (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2)) := by
    unfold c2StarLoopBSegCoord; simp only [ite_eq_right (by omega : idx ≠ 0), hua, Bool.true_eq_false, ite_false, ite_eq_right he]
  have hd := c2WalkAlt_D_le P.h (idx / 2 + 1) P.k
  have hsub1 : (c2WalkAlt P.h (idx / 2 + 1) P.k).2 ≤ (2 * (idx / 2) + 1) * P.u := by
    nlinarith only [hd, hu, Nat.zero_le (idx / 2)]
  have hlo1 : 1 ≤ P.rH i + (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2 := by
    have : (c2WalkAlt P.h (idx / 2 + 1) P.k).2 < (2 * (idx / 2) + 1) * P.u := by
      nlinarith only [hd, hu, Nat.zero_le (idx / 2)]
    omega
  have hhi1 : P.rH i + (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2 ≤ P.n - 1 := by
    rw [hc1] at hb; unfold c2StarRTop at hb; omega
  rw [hc1, lauVLab_even P.k P.n _ _ hlo1 hhi1]
  have hs1 : 2 * (c2WalkAlt P.h (idx / 2 + 1) P.k).1 ≤ (4 * P.n - 2 * (P.rH i + (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2) - 1) * P.k + 2 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (P.rH i + (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2) - 1 by omega)
    have hwb := c2WalkAlt_bounds P.h (idx / 2 + 1) P.k (by omega) (by omega); nlinarith only [this, hwb.2, hk_odd]
  have hb0 := c2WalkAlt_bounds P.h (idx / 2) P.k (by omega) (by omega)
  have hst_p := c2SuccPath_step_alt hb0.1 hb0.2
  have hp_step : (c2WalkAlt P.h (idx / 2 + 1) P.k).1 = c2SuccPath P.h (c2WalkAlt P.h (idx / 2) P.k).1 := rfl
  rw [← hp_step] at hst_p
  have hk_z : (P.k : ℤ) = 2 * (P.h : ℤ) + 1 := by omega
  have hstz : ((c2WalkAlt P.h (idx / 2 + 1) P.k).1 : ℤ) - (P.k : ℤ) * (c2EBias P.h (c2WalkAlt P.h (idx / 2 + 1) P.k).1 : ℤ) =
      ((c2WalkAlt P.h (idx / 2) P.k).1 : ℤ) - (P.h : ℤ) := by
    rw [← hk_odd] at hst_p; exact hst_p
  have hD_step : ((c2WalkAlt P.h (idx / 2 + 1) P.k).2 : ℤ) =
      ((c2WalkAlt P.h (idx / 2) P.k).2 : ℤ) + (c2EBias P.h (c2WalkAlt P.h (idx / 2 + 1) P.k).1 : ℤ) := by
    change (((c2WalkAlt P.h (idx / 2) P.k).2 + c2EBias P.h (c2SuccPath P.h (c2WalkAlt P.h (idx / 2) P.k).1) : ℕ) : ℤ) = _
    rw [← hp_step]; push_cast; rfl
  have hidx_d : (idx - 1) / 2 = idx / 2 := by omega
  rw [hidx_d]
  unfold c2StarW2; rw [lauW2_eq_W1_add P.k P.n (by omega)]
  have hsub0_a : 2 * (P.rH i + (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2) ≤ 4 * P.n := by omega
  have hsub1_a : 1 ≤ 4 * P.n - 2 * (P.rH i + (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2) := by omega
  zify [hs1, hsub1_a, hsub0_a, hsub1, show (c2WalkAlt P.h (idx / 2 + 1) P.k).2 ≤ P.rH i + (2 * (idx / 2) + 1) * P.u by omega]
  nlinarith only [hstz, hD_step, hk_z]

/-- Every non-hub vertex in `loopB` (`idx ≥ 1`) has weight `c2StarW3 P`. -/
theorem c2StarG_weightOf_loopB_step {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i idx : ℕ} (hi : i < P.d) (hidx1 : 1 ≤ idx) (hidx2 : idx < c2StarLoopBSegLen P i) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk)
      (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2
      (c2StarLoopBSeg_vp P hℓ hi hidx2)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x = c2StarW3 P := by
  cases hua : P.useAlt
  · exact c2StarG_weightOf_loopB_step_odd P hℓ hua hi hidx1 hidx2
  · by_cases he : idx % 2 = 0
    · exact c2StarG_weightOf_loopB_step_alt_even P hℓ hua hi hidx1 hidx2 he
    · exact c2StarG_weightOf_loopB_step_alt_odd P hℓ hua hi hidx1 hidx2 he

end FA1D
