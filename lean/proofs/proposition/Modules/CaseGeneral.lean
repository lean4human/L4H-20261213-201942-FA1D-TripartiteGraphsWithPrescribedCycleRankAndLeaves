import Case2D

namespace FA1D

/-! ### Case 2 (`c ≥ 2, μ > c, ℓ ≥ 1`): Proper 3-coloring and `case_general` -/

theorem c2StarG_weight_adj {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (e : Fin (lauEdgeCount P.k P.n)) :
    let G := c2StarG P hℓ (c2StarPerm P hℓ)
    G.weightOf (G.eu e) ≠ G.weightOf (G.ev e) := by
  dsimp only
  set G := c2StarG P hℓ (c2StarPerm P hℓ)
  have hn := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hu := P.hu_ge
  have hst := c2Star_step_ge P hℓ
  have hst_eq := c2Star_step_eq P
  have hw_d := c2StarW_distinct P hℓ
  have he_b := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
  have hup := c2Star_heu_prop P hℓ e
  have hvp := c2Star_hev_prop P hℓ e
  have heu_eq : G.eu e = mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup := rfl
  have hev_eq : G.ev e = mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 hvp := rfl
  have hnot_1_in_AB : ∀ i (vp : LauVertProp P.k P.n P.d (i, 1)),
      (∀ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) i 1 vp ∉ c2StarLoopACycle P hℓ a) ∧
      mkLauV (by omega) (Nat.le_of_lt hdk) i 1 vp ∉ c2StarLoopB P hℓ := by
    intro i vp
    refine ⟨?_, ?_⟩
    · intro a hmem
      obtain ⟨a0, ha0, idx, hidx, hcoord⟩ := (c2StarG_coord_mem_loopA P hℓ vp).mp ⟨a, hmem⟩
      have hs := congrArg Prod.snd hcoord; dsimp only at hs
      have hb := (c2Star_loopA_bounds_n P hℓ ha0 hidx).1
      have hlt_n := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl
      omega
    · intro hmem
      obtain ⟨j, hj, idx, hidx, hcoord⟩ := (c2StarG_coord_mem_loopB P hℓ vp).mp hmem
      have hs := congrArg Prod.snd hcoord; dsimp only at hs
      by_cases h0 : idx = 0
      · subst h0; unfold c2StarLoopBSegCoord c2StarHubKey at hs; simp only [ite_true] at hs
        split_ifs at hs with ht
        · omega
        · have := c2Star_rH_pos P hj ht; omega
      · have hb := c2StarLoopB_r_lt_top P hℓ hj (by omega) hidx
        unfold c2StarLoopBSegCoord at hs; rw [ite_eq_right h0] at hs
        cases hua_b : P.useAlt
        · simp only [hua_b, ite_true] at hs
          have hpos_i : 1 ≤ idx := Nat.pos_of_ne_zero h0
          have : 2 ≤ idx * P.u := by nlinarith only [hpos_i, hu]
          omega
        · simp only [hua_b, Bool.true_eq_false, ite_false] at hs
          split_ifs at hs
          · have h1 := c2WalkAlt_D_le P.h (idx / 2) P.k
            have h2 : (c2WalkAlt P.h (idx / 2) P.k).2 + 2 ≤ 2 * (idx / 2) * P.u := by nlinarith only [h1, hu, show 1 ≤ idx / 2 by omega]
            omega
          · have h1 := c2WalkAlt_D_le P.h (idx / 2 + 1) P.k
            have h2 : (c2WalkAlt P.h (idx / 2 + 1) P.k).2 + 2 ≤ (2 * (idx / 2) + 1) * P.u := by nlinarith only [h1, hu, Nat.zero_le (idx / 2)]
            omega
  have hnot_even_gap : ∀ i pos (vp : LauVertProp P.k P.n P.d (i, pos)),
      pos = 2 * P.n - 2 ∨ (∃ a < P.q, pos = 2 * c2StarRTop P a - 2) →
      (∀ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) i pos vp ∉ c2StarLoopACycle P hℓ a) ∧
      mkLauV (by omega) (Nat.le_of_lt hdk) i pos vp ∉ c2StarLoopB P hℓ :=
    fun i pos vp hc => c2Star_not_even_gap P hℓ i pos vp hc
  rw [heu_eq, hev_eq]
  by_cases h1 : (lauEUnidx P.k P.n e.val).2 = 1
  · have hnc : c2StarIsCut P (lauEUnidx P.k P.n e.val) = false := by
      cases hc : c2StarIsCut P _
      · rfl
      · obtain ⟨a, ha, hp⟩ := (c2Star_isCut_iff P hℓ he_b.2.2.2.1).mp hc
        have hlt := c2Star_rH_lt_top P hℓ P.hd_pos ha; have := congrArg Prod.snd hp; dsimp only at this; omega
    have hu_c : c2StarEUCoord P e = c2StarHubKey P (c2StarInitHub P.d ℓ (lauEUnidx P.k P.n e.val).1) := by
      unfold c2StarEUCoord; dsimp only; rw [ite_eq_left h1]
    have hv_c : c2StarEVCoord P e = ((lauEUnidx P.k P.n e.val).1, 1) := by
      unfold c2StarEVCoord; dsimp only; rw [hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]
      exact Prod.ext rfl h1
    have hj_lt := c2StarInitHub_lt (d := P.d) (ℓ := ℓ) (i := (lauEUnidx P.k P.n e.val).1) P.hd_pos
    have hwu : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup) = c2StarW3 P := by
      have heq : mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup =
          mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P (c2StarInitHub P.d ℓ (lauEUnidx P.k P.n e.val).1)).1
            (c2StarHubKey P (c2StarInitHub P.d ℓ (lauEUnidx P.k P.n e.val).1)).2 (c2Star_hubKey_vp P hℓ hj_lt) :=
        Fin.ext (by change lauIdx P.k P.n P.d (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 = lauIdx P.k P.n P.d (c2StarHubKey P _).1 (c2StarHubKey P _).2; rw [hu_c])
      rw [heq, c2StarG_weightOf_hub P hℓ hj_lt]
      cases hua : P.useAlt
      · rw [P.hisW3_all_odd hua _ hj_lt]; rfl
      · have h0 : c2StarInitHub P.d ℓ (lauEUnidx P.k P.n e.val).1 = 0 := by
          unfold c2StarInitHub; rw [ite_eq_left (Or.inl (by rw [← P.huse_eq, hua]))]
        rw [h0, P.hisW3_0]; rfl
    have hvp1 : LauVertProp P.k P.n P.d ((lauEUnidx P.k P.n e.val).1, 1) := by rwa [← hv_c]
    have hnot := hnot_1_in_AB (lauEUnidx P.k P.n e.val).1 hvp1
    have hwv : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 hvp) = c2StarW1 P := by
      have heq : mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 hvp =
          mkLauV (by omega) (Nat.le_of_lt hdk) (lauEUnidx P.k P.n e.val).1 1 hvp1 :=
        Fin.ext (by change lauIdx P.k P.n P.d (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 = lauIdx P.k P.n P.d (lauEUnidx P.k P.n e.val).1 1; rw [hv_c])
      rw [heq, c2StarG_weightOf_outside P hℓ hvp1 hnot.1 hnot.2]; rfl
    rw [hwu, hwv]; exact hw_d.2.1.symm
  · have hu_c : c2StarEUCoord P e = ((lauEUnidx P.k P.n e.val).1, (lauEUnidx P.k P.n e.val).2 - 1) := by
      unfold c2StarEUCoord; dsimp only; rw [ite_eq_right h1]
    have hu_c2 : (c2StarEUCoord P e).2 = (lauEUnidx P.k P.n e.val).2 - 1 := congrArg Prod.snd hu_c
    by_cases hcut : c2StarIsCut P (lauEUnidx P.k P.n e.val) = true
    · obtain ⟨a0, ha0, hpeq⟩ := (c2Star_isCut_iff P hℓ he_b.2.2.2.1).mp hcut
      have hidx := c2Star_cut_idx P hℓ ha0
      have hlt_a := c2Star_rH_lt_top P hℓ P.hd_pos ha0
      have hpeq2 : (lauEUnidx P.k P.n e.val).2 = 2 * c2StarRTop P a0 - 1 := congrArg Prod.snd hpeq
      have hu_ev : (c2StarEUCoord P e).2 % 2 = 0 := by rw [hu_c2, hpeq2]; omega
      have hnot : (∀ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup ∉ c2StarLoopACycle P hℓ a) ∧
          mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup ∉ c2StarLoopB P hℓ := by
        by_cases ha_eq : a0 < P.q
        · exact hnot_even_gap (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup
            (Or.inr ⟨a0, ha_eq, by rw [hu_c2, hpeq2]; omega⟩)
        · have hqeq : a0 = P.q := by omega
          refine ⟨?_, ?_⟩
          · intro a hmem
            obtain ⟨a', ha', idx, hidx', hcoord⟩ := (c2StarG_coord_mem_loopA P hℓ hup).mp ⟨a, hmem⟩
            have hb := (c2Star_loopA_bounds_n P hℓ ha' hidx').1
            have hs : (c2StarLoopACoord P a' idx).2 = (c2StarEUCoord P e).2 := congrArg Prod.snd hcoord
            rw [hu_c2, hpeq2, hqeq] at hs
            have hq_pos : 1 ≤ c2StarRTop P P.q := by rw [← hqeq]; omega
            omega
          · intro hmem
            obtain ⟨j, hj, idx, hidx, hcoord⟩ := (c2StarG_coord_mem_loopB P hℓ hup).mp hmem
            have hs : (c2StarLoopBSegCoord P j idx).2 = (c2StarEUCoord P e).2 := congrArg Prod.snd hcoord
            rw [hu_c2, hpeq2, hqeq] at hs
            by_cases h0 : idx = 0
            · subst h0; unfold c2StarLoopBSegCoord c2StarHubKey at hs; simp only [ite_true] at hs
              have hlt_j := c2Star_rH_lt_top P hℓ hj le_rfl
              split_ifs at hs with ht
              · omega
              · have := c2Star_rH_pos P hj ht; omega
            · have hb := c2StarLoopB_r_lt_top_strong P hℓ hj (by omega) hidx; omega
      have hwu : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup) = c2StarW2 P := by
        have hw := c2StarG_weightOf_outside P hℓ hup hnot.1 hnot.2
        change G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup) =
          (if (c2StarEUCoord P e).2 % 2 = 1 then c2StarW1 P else c2StarW2 P) at hw
        rw [hw, ite_eq_right (by omega)]
      have hwv : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 hvp) = c2StarW3 P := by
        by_cases haq : a0 < P.q
        · have hv_c : c2StarEVCoord P e = (1, 2 * c2StarRTop P (a0 + 1) - 1) := by
            unfold c2StarEVCoord; dsimp only; rw [ite_eq_left hcut, hpeq2, hidx, ite_eq_left haq]
          have h0_lt : 0 < c2StarLoopALen P := by unfold c2StarLoopALen; have := c2Star_k_ge_3 P hℓ; split_ifs <;> omega
          have hw := c2StarG_weightOf_loopA P hℓ ⟨a0, haq⟩ 0 h0_lt
          have hc0 : c2StarLoopACoord P a0 0 = (1, 2 * c2StarRTop P (a0 + 1) - 1) := by
            unfold c2StarLoopACoord; cases P.useAlt <;> simp [c2WalkOdd, c2WalkAlt]
          have heq_v : mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 hvp =
              mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopACoord P a0 0).1 (c2StarLoopACoord P a0 0).2
                (c2StarLoopA_vp P hℓ haq h0_lt) :=
            Fin.ext (by change lauIdx P.k P.n P.d (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 = lauIdx P.k P.n P.d (c2StarLoopACoord P a0 0).1 (c2StarLoopACoord P a0 0).2; rw [hv_c, hc0])
          rw [heq_v]; exact hw
        · have hv_c : c2StarEVCoord P e = c2StarHubKey P 0 := by
            unfold c2StarEVCoord; dsimp only; rw [ite_eq_left hcut, hpeq2, hidx, ite_eq_right haq]
          have hw := c2StarG_weightOf_hub P hℓ P.hd_pos
          rw [P.hisW3_0] at hw
          have heq_v : mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 hvp =
              mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P 0).1 (c2StarHubKey P 0).2 (c2Star_hubKey_vp P hℓ P.hd_pos) :=
            Fin.ext (by change lauIdx P.k P.n P.d (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 = lauIdx P.k P.n P.d (c2StarHubKey P 0).1 (c2StarHubKey P 0).2; rw [hv_c])
          rw [heq_v]; simpa using hw
      rw [hwu, hwv]; exact hw_d.2.2
    · by_cases hdisc : (lauEUnidx P.k P.n e.val).2 = 2 * P.n - 1 ∧ 2 ≤ (lauEUnidx P.k P.n e.val).1 ∧ (lauEUnidx P.k P.n e.val).1 ≤ P.d
      · have hnot := hnot_even_gap (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup
          (Or.inl (by rw [hu_c2, hdisc.1]; omega))
        have hwu : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup) = c2StarW2 P := by
          have hw := c2StarG_weightOf_outside P hℓ hup hnot.1 hnot.2
          change G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup) =
            (if (c2StarEUCoord P e).2 % 2 = 1 then c2StarW1 P else c2StarW2 P) at hw
          rw [hw, ite_eq_right (by rw [hu_c2, hdisc.1]; omega)]
        have hv_c : c2StarEVCoord P e = c2StarHubKey P ((lauEUnidx P.k P.n e.val).1 - 1) := by
          unfold c2StarEVCoord; dsimp only; rw [ite_eq_right hcut, ite_eq_left hdisc]
        have hj_disc : (lauEUnidx P.k P.n e.val).1 - 1 < P.d := by omega
        have hw := c2StarG_weightOf_hub P hℓ hj_disc
        have hwv : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 hvp) =
            if P.isW3 ((lauEUnidx P.k P.n e.val).1 - 1) then c2StarW3 P else c2StarW1 P := by
          have heq_v : mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 hvp =
              mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P ((lauEUnidx P.k P.n e.val).1 - 1)).1
                (c2StarHubKey P ((lauEUnidx P.k P.n e.val).1 - 1)).2 (c2Star_hubKey_vp P hℓ hj_disc) :=
            Fin.ext (by change lauIdx P.k P.n P.d (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 = lauIdx P.k P.n P.d (c2StarHubKey P _).1 (c2StarHubKey P _).2; rw [hv_c])
          rw [heq_v]; exact hw
        rw [hwu, hwv]; split_ifs
        · exact hw_d.2.2
        · exact hw_d.1.symm
      · have hv_c : c2StarEVCoord P e = lauEUnidx P.k P.n e.val := by
          unfold c2StarEVCoord; dsimp only; rw [ite_eq_right hcut, ite_eq_right hdisc]
        have hfst_uv : (c2StarEUCoord P e).1 = (c2StarEVCoord P e).1 := by rw [hu_c, hv_c]
        have hsnd_uv : (c2StarEUCoord P e).2 + 1 = (c2StarEVCoord P e).2 := by rw [hu_c2, hv_c]; omega
        cases hua : P.useAlt
        · have hall_odd_A : ∀ a idx, a < P.q → idx < c2StarLoopALen P → (c2StarLoopACoord P a idx).2 % 2 = 1 := by
            intro a idx ha hi; unfold c2StarLoopACoord; simp only [hua, ite_true]
            have := c2Star_rH_lt_top P hℓ P.hd_pos (show a + 1 ≤ P.q by omega); omega
          have hall_odd_B : ∀ j idx, j < P.d → idx < c2StarLoopBSegLen P j → (c2StarLoopBSegCoord P j idx).2 % 2 = 1 := by
            intro j idx hj hi
            by_cases ht : j = 0 ∧ P.tTerm = 1 ∧ idx = 0
            · rcases ht with ⟨rfl, ht1, rfl⟩; unfold c2StarLoopBSegCoord c2StarHubKey; simp [ht1]; omega
            · have := c2StarLoopBSegCoord_snd_parity P hj ht; simp only [hua, ite_true] at this; exact this
          have hpar_not : ∀ (x : ℕ × ℕ) (vp : LauVertProp P.k P.n P.d x), x.2 % 2 = 0 →
              G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp) = c2StarW2 P := by
            intro x vp hpe
            have hnA : ∀ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp ∉ c2StarLoopACycle P hℓ a := by
              intro a hm; obtain ⟨a0, ha0, idx, hidx, hc⟩ := (c2StarG_coord_mem_loopA P hℓ vp).mp ⟨a, hm⟩
              have := hall_odd_A a0 idx ha0 hidx; rw [hc] at this; omega
            have hnB : mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp ∉ c2StarLoopB P hℓ := by
              intro hm; obtain ⟨j, hj, idx, hidx, hc⟩ := (c2StarG_coord_mem_loopB P hℓ vp).mp hm
              have := hall_odd_B j idx hj hidx; rw [hc] at this; omega
            have hw := c2StarG_weightOf_outside P hℓ vp hnA hnB
            dsimp only at hw; change G.weightOf _ = _ at hw; rw [hw, ite_eq_right (by omega)]
          have hw_odd : ∀ (x : ℕ × ℕ) (vp : LauVertProp P.k P.n P.d x), x.2 % 2 = 1 →
              G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp) = c2StarW1 P ∨
              G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp) = c2StarW3 P := by
            intro x vp hpo
            rcases c2StarG_weight_mem P hℓ (mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp) with h | h | h
            · exact Or.inl h
            · exfalso
              by_cases hA : ∃ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp ∈ c2StarLoopACycle P hℓ a
              · obtain ⟨a, ha, idx, hidx, hc⟩ := (c2StarG_coord_mem_loopA P hℓ vp).mp hA
                have hw := c2StarG_weightOf_loopA P hℓ ⟨a, ha⟩ idx hidx
                have hc1 : (c2StarLoopACoord P a idx).1 = x.1 := congrArg Prod.fst hc
                have hc2 : (c2StarLoopACoord P a idx).2 = x.2 := congrArg Prod.snd hc
                have : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp) = c2StarW3 P := by
                  have heq_v : mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp =
                      mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopACoord P a idx).1 (c2StarLoopACoord P a idx).2 (c2StarLoopA_vp P hℓ ha hidx) :=
                    Fin.ext (by change lauIdx P.k P.n P.d x.1 x.2 = lauIdx P.k P.n P.d (c2StarLoopACoord P a idx).1 (c2StarLoopACoord P a idx).2; rw [hc1, hc2])
                  rw [heq_v]; exact hw
                exact hw_d.2.2 (h.symm.trans this)
              · by_cases hB : mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp ∈ c2StarLoopB P hℓ
                · obtain ⟨j, hj, idx, hidx, hc⟩ := (c2StarG_coord_mem_loopB P hℓ vp).mp hB
                  have hc1 : (c2StarLoopBSegCoord P j idx).1 = x.1 := congrArg Prod.fst hc
                  have hc2 : (c2StarLoopBSegCoord P j idx).2 = x.2 := congrArg Prod.snd hc
                  by_cases h0 : idx = 0
                  · subst h0; have hw := c2StarG_weightOf_hub P hℓ hj; rw [P.hisW3_all_odd hua j hj] at hw
                    have : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp) = c2StarW3 P := by
                      have heq_v : mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp =
                          mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj) :=
                        Fin.ext (by change lauIdx P.k P.n P.d x.1 x.2 = lauIdx P.k P.n P.d (c2StarLoopBSegCoord P j 0).1 (c2StarLoopBSegCoord P j 0).2; rw [← hc1, ← hc2])
                      rw [heq_v]; simpa using hw
                    exact hw_d.2.2 (h.symm.trans this)
                  · have hw := c2StarG_weightOf_loopB_step P hℓ hj (by omega) hidx
                    have : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp) = c2StarW3 P := by
                      have heq_v : mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vp =
                          mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopBSegCoord P j idx).1 (c2StarLoopBSegCoord P j idx).2 (c2StarLoopBSeg_vp P hℓ hj hidx) :=
                        Fin.ext (by change lauIdx P.k P.n P.d x.1 x.2 = lauIdx P.k P.n P.d (c2StarLoopBSegCoord P j idx).1 (c2StarLoopBSegCoord P j idx).2; rw [hc1, hc2])
                      rw [heq_v]; exact hw
                    exact hw_d.2.2 (h.symm.trans this)
                · push Not at hA
                  have hw := c2StarG_weightOf_outside P hℓ vp hA hB
                  dsimp only at hw; change G.weightOf _ = _ at hw; rw [ite_eq_left hpo] at hw; exact hw_d.1 (hw.symm.trans h)
            · exact Or.inr h
          by_cases hpu : (c2StarEUCoord P e).2 % 2 = 0
          · rw [hpar_not _ hup hpu]
            rcases hw_odd _ hvp (by omega) with h | h <;> rw [h]
            · exact hw_d.1.symm
            · exact hw_d.2.2
          · rw [hpar_not _ hvp (by omega)]
            rcases hw_odd _ hup (by omega) with h | h <;> rw [h]
            · exact hw_d.1
            · exact hw_d.2.2.symm
        · have hnot_both :
              ¬ ((∃ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup ∈ c2StarLoopACycle P hℓ a) ∨
                 mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 hup ∈ c2StarLoopB P hℓ) ∨
              ¬ ((∃ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 hvp ∈ c2StarLoopACycle P hℓ a) ∨
                 mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 hvp ∈ c2StarLoopB P hℓ) := by
            by_contra hboth; push Not at hboth
            rcases hboth.1 with hAu | hBu <;> rcases hboth.2 with hAv | hBv
            · obtain ⟨a1, ha1, i1, hi1, hc1⟩ := (c2StarG_coord_mem_loopA P hℓ hup).mp hAu
              obtain ⟨a2, ha2, i2, hi2, hc2⟩ := (c2StarG_coord_mem_loopA P hℓ hvp).mp hAv
              exact c2Star_loopA_no_adj P hℓ hua ha1 ha2 hi1 hi2 (by rw [hc1, hc2]; exact hfst_uv) (Or.inl (by rw [hc1, hc2]; exact hsnd_uv))
            · obtain ⟨a1, ha1, i1, hi1, hc1⟩ := (c2StarG_coord_mem_loopA P hℓ hup).mp hAu
              obtain ⟨j2, hj2, i2, hi2, hc2⟩ := (c2StarG_coord_mem_loopB P hℓ hvp).mp hBv
              have bA := c2Star_loopA_bounds_n P hℓ ha1 hi1
              have hs1 : (c2StarLoopACoord P a1 i1).2 = (c2StarEUCoord P e).2 := congrArg Prod.snd hc1
              have hs2 : (c2StarLoopBSegCoord P j2 i2).2 = (c2StarEVCoord P e).2 := congrArg Prod.snd hc2
              by_cases h0 : i2 = 0
              · subst h0; unfold c2StarLoopBSegCoord c2StarHubKey at hs2; simp only [ite_true] at hs2
                have hlt2 := c2Star_rH_lt_top P hℓ hj2 le_rfl
                have hP_pos : 1 ≤ c2P P.useAlt P.k P.h P.u := by have := c2Star_P_ge P hℓ; have := c2Star_k_ge_3 P hℓ; nlinarith
                have hlt2' : P.rH j2 + (P.wStar + P.dw + 2) * c2P P.useAlt P.k P.h P.u + 2 < c2StarRTop P P.q := hlt2
                split_ifs at hs2 <;> omega
              · have bB := c2StarLoopB_r_lt_top_strong P hℓ hj2 (by omega) hi2; omega
            · obtain ⟨j1, hj1, i1, hi1, hc1⟩ := (c2StarG_coord_mem_loopB P hℓ hup).mp hBu
              obtain ⟨a2, ha2, i2, hi2, hc2⟩ := (c2StarG_coord_mem_loopA P hℓ hvp).mp hAv
              have bA := c2Star_loopA_bounds_n P hℓ ha2 hi2
              have hs1 : (c2StarLoopBSegCoord P j1 i1).2 = (c2StarEUCoord P e).2 := congrArg Prod.snd hc1
              have hs2 : (c2StarLoopACoord P a2 i2).2 = (c2StarEVCoord P e).2 := congrArg Prod.snd hc2
              by_cases h0 : i1 = 0
              · subst h0; unfold c2StarLoopBSegCoord c2StarHubKey at hs1; simp only [ite_true] at hs1
                have hlt1 := c2Star_rH_lt_top P hℓ hj1 le_rfl
                have hP_pos : 1 ≤ c2P P.useAlt P.k P.h P.u := by have := c2Star_P_ge P hℓ; have := c2Star_k_ge_3 P hℓ; nlinarith
                have hlt1' : P.rH j1 + (P.wStar + P.dw + 2) * c2P P.useAlt P.k P.h P.u + 2 < c2StarRTop P P.q := hlt1
                split_ifs at hs1 <;> omega
              · have bB := c2StarLoopB_r_lt_top_strong P hℓ hj1 (by omega) hi1; omega
            · obtain ⟨j1, hj1, i1, hi1, hc1⟩ := (c2StarG_coord_mem_loopB P hℓ hup).mp hBu
              obtain ⟨j2, hj2, i2, hi2, hc2⟩ := (c2StarG_coord_mem_loopB P hℓ hvp).mp hBv
              exact c2Star_loopB_no_adj P hℓ hua hj1 hj2 hi1 hi2 (by rw [hc1, hc2]; exact hfst_uv) (Or.inl (by rw [hc1, hc2]; exact hsnd_uv))
          have hsep_pair : ∀ (x y : ℕ × ℕ) (vx : LauVertProp P.k P.n P.d x) (vy : LauVertProp P.k P.n P.d y),
              (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2) →
              (∀ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vx ∉ c2StarLoopACycle P hℓ a) →
              mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vx ∉ c2StarLoopB P hℓ →
              G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) x.1 x.2 vx) ≠
              G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) y.1 y.2 vy) := by
            intro x y vx vy hdiff hxA hxB
            have hwx := c2StarG_weightOf_outside P hℓ vx hxA hxB
            dsimp only at hwx; change G.weightOf _ = _ at hwx; rw [hwx]
            by_cases hyA : ∃ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) y.1 y.2 vy ∈ c2StarLoopACycle P hℓ a
            · obtain ⟨a, ha, idx, hidx, hcoord⟩ := (c2StarG_coord_mem_loopA P hℓ vy).mp hyA
              have hw := c2StarG_weightOf_loopA P hℓ ⟨a, ha⟩ idx hidx
              have hc1 : (c2StarLoopACoord P a idx).1 = y.1 := congrArg Prod.fst hcoord
              have hc2 : (c2StarLoopACoord P a idx).2 = y.2 := congrArg Prod.snd hcoord
              have : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) y.1 y.2 vy) = c2StarW3 P := by
                have heq_v : mkLauV (by omega) (Nat.le_of_lt hdk) y.1 y.2 vy =
                    mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopACoord P a idx).1 (c2StarLoopACoord P a idx).2 (c2StarLoopA_vp P hℓ ha hidx) :=
                  Fin.ext (by change lauIdx P.k P.n P.d y.1 y.2 = lauIdx P.k P.n P.d (c2StarLoopACoord P a idx).1 (c2StarLoopACoord P a idx).2; rw [hc1, hc2])
                rw [heq_v]; exact hw
              rw [this]; split_ifs
              · exact hw_d.2.1
              · exact hw_d.2.2
            · by_cases hyB : mkLauV (by omega) (Nat.le_of_lt hdk) y.1 y.2 vy ∈ c2StarLoopB P hℓ
              · obtain ⟨j, hj, idx, hidx, hcoord⟩ := (c2StarG_coord_mem_loopB P hℓ vy).mp hyB
                have hc1 : (c2StarLoopBSegCoord P j idx).1 = y.1 := congrArg Prod.fst hcoord
                have hc2 : (c2StarLoopBSegCoord P j idx).2 = y.2 := congrArg Prod.snd hcoord
                by_cases h0 : idx = 0
                · subst h0
                  have hw := c2StarG_weightOf_hub P hℓ hj
                  have hve : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) y.1 y.2 vy) =
                      if P.isW3 j then c2StarW3 P else c2StarW1 P := by
                    have heq_v : mkLauV (by omega) (Nat.le_of_lt hdk) y.1 y.2 vy =
                        mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj) :=
                      Fin.ext (by change lauIdx P.k P.n P.d y.1 y.2 = lauIdx P.k P.n P.d (c2StarLoopBSegCoord P j 0).1 (c2StarLoopBSegCoord P j 0).2; rw [← hc1, ← hc2])
                    rw [heq_v]; exact hw
                  rw [hve]
                  have hypo : y.2 % 2 = 1 := by
                    have hs := hc2; unfold c2StarLoopBSegCoord c2StarHubKey at hs; simp only [ite_true] at hs
                    split_ifs at hs with ht
                    · omega
                    · have := c2Star_rH_pos P hj ht; omega
                  rw [ite_eq_right (by omega : ¬ x.2 % 2 = 1)]
                  split_ifs
                  · exact hw_d.2.2
                  · exact hw_d.1.symm
                · have hw := c2StarG_weightOf_loopB_step P hℓ hj (by omega) hidx
                  have : G.weightOf (mkLauV (by omega) (Nat.le_of_lt hdk) y.1 y.2 vy) = c2StarW3 P := by
                    have heq_v : mkLauV (by omega) (Nat.le_of_lt hdk) y.1 y.2 vy =
                        mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopBSegCoord P j idx).1 (c2StarLoopBSegCoord P j idx).2 (c2StarLoopBSeg_vp P hℓ hj hidx) :=
                      Fin.ext (by change lauIdx P.k P.n P.d y.1 y.2 = lauIdx P.k P.n P.d (c2StarLoopBSegCoord P j idx).1 (c2StarLoopBSegCoord P j idx).2; rw [hc1, hc2])
                    rw [heq_v]; exact hw
                  rw [this]; split_ifs
                  · exact hw_d.2.1
                  · exact hw_d.2.2
              · push Not at hyA
                have hwy := c2StarG_weightOf_outside P hℓ vy hyA hyB
                dsimp only at hwy; change G.weightOf _ = _ at hwy; rw [hwy]
                split_ifs with h1 h2
                · omega
                · exact hw_d.1
                · exact hw_d.1.symm
                · omega
          rcases hnot_both with hnu | hnv
          · push Not at hnu; exact hsep_pair _ _ hup hvp (Or.inl hsnd_uv) hnu.1 hnu.2
          · push Not at hnv; exact (hsep_pair _ _ hvp hup (Or.inr hsnd_uv) hnv.1 hnv.2).symm

/-- Full Case 2 (`c ≥ 2, c < μ, ℓ ≥ 1`): infinite family of tripartite graphs with prescribed `c, μ, ℓ`. -/
theorem case_general (c μ ℓ N : ℕ) (hc : 2 ≤ c) (hμ : c < μ) (hℓ : 1 ≤ ℓ) :
    ∃ (p : ℕ) (G : SimpleGraph (Fin p)),
      N ≤ p ∧
      Nat.card G.ConnectedComponent = c ∧
      Nat.card G.edgeSet + c = p + μ ∧
      Nat.card {v : Fin p // Nat.card {w : Fin p // G.Adj v w} = 1} = ℓ ∧
      G.chromaticNumber = 3 ∧
      (let Labeling := (Fin p ⊕ G.edgeSet) ≃ Set.Icc (1 : ℕ) (p + Nat.card G.edgeSet)
       let weight : Labeling → Fin p → ℕ := fun h v => by
         classical
         letI : Fintype G.edgeSet := Fintype.ofFinite _
         exact (h (Sum.inl v)).val +
           Finset.sum
             ((Finset.univ : Finset G.edgeSet).filter (fun e => e.val ∈ G.incidenceSet v))
             (fun e => (h (Sum.inr e)).val)
       let colorCount : Labeling → ℕ := fun h => Nat.card (Set.range (weight h))
       let admissible : Labeling → Prop := fun h =>
         ∀ u v, G.Adj u v → weight h u ≠ weight h v
       (∃ h : Labeling, admissible h ∧ colorCount h = 3) ∧
         (∀ h : Labeling, admissible h → 3 ≤ colorCount h)) := by
  obtain ⟨P⟩ := exists_c2StarParams (N := N) hc hμ hℓ
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hk3 := c2Star_k_ge_3 P hℓ
  have hw_d := c2StarW_distinct P hℓ
  set G := c2StarG P hℓ (c2StarPerm P hℓ)
  have hlo_v : ∀ x, 1 ≤ G.hv x := fun x => by
    have hx := lauIdx_unidx (by omega : 2 ≤ P.n) (Nat.le_of_lt hdk) (c2StarPerm P hℓ x).isLt
    exact Nat.le_trans (by omega : 1 ≤ (2 * P.n - 1) * P.k + 1)
      (lauVLab_bounds (by omega) (by omega) (Nat.le_of_lt hdk) hx.1).1
  have hhi_v : ∀ x, G.hv x ≤ lauVertCount P.k P.n P.d + lauEdgeCount P.k P.n := fun x => by
    have hx := lauIdx_unidx (by omega : 2 ≤ P.n) (Nat.le_of_lt hdk) (c2StarPerm P hℓ x).isLt
    exact (lauVLab_bounds (by omega) (by omega) (Nat.le_of_lt hdk) hx.1).2
  have hlo_e : ∀ e, 1 ≤ G.he e := fun e => by
    have h := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
    exact (lauELab_bounds (by omega) (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1
  have hhi_e : ∀ e, G.he e ≤ lauVertCount P.k P.n P.d + lauEdgeCount P.k P.n := fun e => by
    have h := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
    have h1 := (lauELab_bounds (by omega) (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2
    have h2 := lauTotalCount_eq P.k P.n P.d (Nat.le_trans (Nat.le_of_lt hdk) (Nat.le_mul_of_pos_left _ (by omega)))
    have h3 : (2 * P.n - 1) * P.k + P.d ≤ (4 * P.n - 2) * P.k := by
      have hd_le : P.d ≤ (2 * P.n - 1) * P.k := Nat.le_trans (Nat.le_of_lt hdk) (Nat.le_mul_of_pos_left _ (by omega))
      have hdbl : (2 * P.n - 1) * P.k + (2 * P.n - 1) * P.k = (4 * P.n - 2) * P.k := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    change lauELab P.k P.n _ _ ≤ lauTotalCount P.k P.n P.d; rw [h2]; omega
  have hinj_lab := lau_perm_labeling_inj (by omega : 1 ≤ P.k) (by omega : 2 ≤ P.n) (Nat.le_of_lt hdk) (c2StarPerm P hℓ)
  have hx1 : ∃ x, G.weightOf x = c2StarW1 P := by
    have hik : P.d + 1 ≤ P.k := by omega
    have hvp := c2Star_vp P hℓ (P.d + 1) (2 * P.n - 1) (by omega) hik (by omega) (by rw [ite_eq_right (by omega)])
    have hnotA : ∀ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) (P.d + 1) (2 * P.n - 1) hvp ∉ c2StarLoopACycle P hℓ a := by
      intro a hm; obtain ⟨a0, ha0, idx, hidx, hc⟩ := (c2StarG_coord_mem_loopA P hℓ hvp).mp ⟨a, hm⟩
      have hhi := (c2Star_loopA_bounds_n P hℓ ha0 hidx).2
      have hs := congrArg Prod.snd hc; dsimp only at hs; omega
    have hnotB : mkLauV (by omega) (Nat.le_of_lt hdk) (P.d + 1) (2 * P.n - 1) hvp ∉ c2StarLoopB P hℓ := by
      intro hm; obtain ⟨j, hj, idx, hidx, hc⟩ := (c2StarG_coord_mem_loopB P hℓ hvp).mp hm
      have hs := congrArg Prod.snd hc; dsimp only at hs
      by_cases h0 : idx = 0
      · subst h0; unfold c2StarLoopBSegCoord c2StarHubKey at hc; simp only [ite_true] at hc
        split_ifs at hc with ht
        · have hf := congrArg Prod.fst hc; dsimp only at hf
          have hk_t : P.k = P.d + ℓ + P.tTerm := by rw [P.hk_eq, P.ht_eq]; rfl
          have ht_le : P.tTerm ≤ 1 := by rw [P.ht_eq]; unfold c2TTerm; split_ifs <;> omega
          omega
        · have hlt := c2Star_rH_lt_top P hℓ hj le_rfl; unfold c2StarRTop at hlt
          have := congrArg Prod.snd hc; dsimp only at this; omega
      · have hlt := (c2StarLoopB_r_lt_top P hℓ hj (by omega) hidx).1
        have htop_le : c2StarRTop P P.q ≤ P.n := Nat.sub_le _ _
        omega
    exact ⟨_, by rw [c2StarG_weightOf_outside P hℓ hvp hnotA hnotB]; simp [show (2 * P.n - 1) % 2 = 1 by omega]⟩
  have hx2 : ∃ x, G.weightOf x = c2StarW2 P := by
    have hik : P.d + 1 ≤ P.k := by omega
    have hvp := c2Star_vp P hℓ (P.d + 1) (2 * P.n - 2) (by omega) hik (by omega) (by rw [ite_eq_right (by omega)]; omega)
    have hnot := c2Star_not_even_gap P hℓ (P.d + 1) (2 * P.n - 2) hvp (Or.inl rfl)
    exact ⟨_, by rw [c2StarG_weightOf_outside P hℓ hvp hnot.1 hnot.2, ite_eq_right (by omega)]⟩
  have hx3 : ∃ x, G.weightOf x = c2StarW3 P :=
    ⟨mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P 0).1 (c2StarHubKey P 0).2 (c2Star_hubKey_vp P hℓ P.hd_pos),
      by rw [c2StarG_weightOf_hub P hℓ P.hd_pos, P.hisW3_0]; rfl⟩
  obtain ⟨r, cyc, hCyc⟩ := c2StarG_odd_cycle P hℓ (c2StarPerm P hℓ)
  refine ⟨lauVertCount P.k P.n P.d, G.toSimpleGraph, P.hN_le,
    c2StarG_comp_card P hℓ (c2StarPerm P hℓ),
    by rw [G.card_edgeSet]; exact c2StarG_rank P hℓ,
    c2StarG_leaf_card P hℓ (c2StarPerm P hℓ),
    G.chromaticNumber_eq_three cyc hCyc (c2StarW1 P) (c2StarW2 P) (c2StarW3 P)
      hw_d.1 hw_d.2.1 hw_d.2.2 (c2StarG_weight_mem P hℓ) (c2StarG_weight_adj P hℓ), ?_⟩
  dsimp only
  constructor
  · obtain ⟨h, hvl, hel⟩ := G.mkLabeling_exists hlo_v hhi_v hlo_e hhi_e hinj_lab
    have hweq : ∀ x, (by
        classical
        letI : Fintype G.toSimpleGraph.edgeSet := Fintype.ofFinite _
        exact (h (Sum.inl x)).val +
          Finset.sum
            ((Finset.univ : Finset G.toSimpleGraph.edgeSet).filter
              (fun e => e.val ∈ G.toSimpleGraph.incidenceSet x))
            (fun e => (h (Sum.inr e)).val)) = G.weightOf x :=
      fun x => G.weight_match h hvl hel x
    refine ⟨h, ?_, ?_⟩
    · rintro u v ⟨e, he⟩
      rw [hweq u, hweq v]
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact c2StarG_weight_adj P hℓ e
      · rw [← h1, ← h2]; exact (c2StarG_weight_adj P hℓ e).symm
    · have hr : Set.range (fun x => (by
          classical
          letI : Fintype G.toSimpleGraph.edgeSet := Fintype.ofFinite _
          exact (h (Sum.inl x)).val +
            Finset.sum
              ((Finset.univ : Finset G.toSimpleGraph.edgeSet).filter
                (fun e => e.val ∈ G.toSimpleGraph.incidenceSet x))
              (fun e => (h (Sum.inr e)).val))) = Set.range G.weightOf := by
        congr 1; funext x; exact hweq x
      rw [hr]
      exact ExplicitGraph.card_range_three G.weightOf (c2StarW1 P) (c2StarW2 P) (c2StarW3 P)
        hw_d.1 hw_d.2.1 hw_d.2.2 (c2StarG_weight_mem P hℓ) hx1 hx2 hx3
  · intro h hadm
    exact G.three_le_colorCount_of_odd_cycle cyc hCyc _ hadm

end FA1D
