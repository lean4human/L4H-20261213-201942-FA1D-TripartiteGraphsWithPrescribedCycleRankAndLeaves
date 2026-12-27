import Case2C0

namespace FA1D

/-! ### Case 2 permutation: `loopB` assembly, `Nodup`, disjointness, and action lemmas -/

theorem c2StarLoopB_r_lt_top_strong {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i idx : ℕ} (hi : i < P.d) (hidx1 : 1 ≤ idx) (hidx2 : idx < c2StarLoopBSegLen P i) :
    (c2StarLoopBSegCoord P i idx).2 + 4 < 2 * c2StarRTop P P.q - 1 := by
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hlt_top := c2Star_rH_lt_top P hℓ hi le_rfl
  have hw := P.hwOf_eq i hi
  have hw_le : P.wOf i ≤ P.wStar + P.dw := by rw [hw]; split_ifs <;> omega
  have hL_hi := P.hL_hi i hi
  unfold c2StarLoopBSegLen at hidx2; dsimp only at hidx2
  unfold c2StarLoopBSegCoord
  rw [ite_eq_right (by omega : idx ≠ 0)]
  cases hua : P.useAlt
  · simp only [hua, ite_true] at hidx2 hlt_top hL_hi ⊢
    have hL_bound : idx ≤ P.wOf i * P.k + P.k := by omega
    have h_add : idx * P.u + (c2WalkOdd P.h idx P.k).2 < (P.wStar + P.dw + 2) * c2P false P.k P.h P.u := by
      have hw_eq : c2P false P.k P.h P.u = P.k * P.u + P.h + 1 := rfl
      have h1 : idx * P.u ≤ (P.wStar + P.dw + 1) * (P.k * P.u) := by
        have := Nat.mul_le_mul_right P.u (show idx ≤ (P.wStar + P.dw + 1) * P.k by nlinarith only [hL_bound, hw_le])
        nlinarith only [this]
      have h2 : (c2WalkOdd P.h idx P.k).2 ≤ (P.wStar + P.dw + 1) * (P.h + 1) + (P.h + 1) := by
        have hwa := c2WalkOdd_add_mul_k P.h (idx % P.k) (idx / P.k) P.k (by omega) (by omega)
        rw [← hk_odd] at hwa
        have hdiv_eq : idx % P.k + idx / P.k * P.k = idx := by rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod idx P.k
        rw [hdiv_eq] at hwa
        have hBq : (c2WalkOdd P.h idx P.k).2 = (c2WalkOdd P.h (idx % P.k) P.k).2 + idx / P.k * (P.h + 1) :=
          congrArg Prod.snd hwa
        have hq_le : idx / P.k ≤ P.wStar + P.dw + 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith only [hL_bound, hw_le, hk3]
        have hr_le : (c2WalkOdd P.h (idx % P.k) P.k).2 ≤ P.h + 1 := by
          have hi_r := c2WalkOdd_inv P.h (idx % P.k) P.k (by omega) (by omega)
          have hb_r := c2WalkOdd_bounds P.h (idx % P.k) P.k (by omega) (by omega)
          have hmod_lt : idx % P.k < P.k := Nat.mod_lt _ (by omega)
          nlinarith only [hi_r, hb_r.1, hmod_lt, hk_odd]
        rw [hBq]; nlinarith only [hq_le, hr_le]
      rw [hw_eq]; nlinarith only [h1, h2, hk_odd, hk3, hu]
    omega
  · simp only [hua, Bool.true_eq_false, ite_false] at hidx2 hlt_top hL_hi ⊢
    have hPv : c2P true P.k P.h P.u = 2 * P.k * P.u - P.h := rfl
    have hbound : ∀ t, t ≤ P.LBase i + P.wOf i * P.k →
        2 * t * P.u - (c2WalkAlt P.h t P.k).2 < (P.wStar + P.dw + 2) * c2P true P.k P.h P.u := by
      intro t ht_le
      have hwa := c2WalkAlt_add_mul_k P.h (t % P.k) (t / P.k) P.k (by omega) (by omega)
      rw [← hk_odd] at hwa
      have hdiv_eq : t % P.k + t / P.k * P.k = t := by rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod t P.k
      rw [hdiv_eq] at hwa
      have hDq : (c2WalkAlt P.h t P.k).2 = (c2WalkAlt P.h (t % P.k) P.k).2 + t / P.k * P.h :=
        congrArg Prod.snd hwa
      have hq_le : t / P.k ≤ P.wStar + P.dw + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith only [ht_le, hL_hi, hw_le, hk3]
      have ht_split : 2 * t * P.u = t / P.k * (2 * P.k * P.u) + 2 * (t % P.k) * P.u := by
        have := Nat.div_add_mod t P.k; nlinarith only [this]
      have hstep_sub : t / P.k * (2 * P.k * P.u) - t / P.k * P.h = t / P.k * c2P true P.k P.h P.u := by
        rw [hPv]; have h1 : P.h ≤ 2 * P.k * P.u := by nlinarith only [hk_odd, hu]
        zify [h1, show t / P.k * P.h ≤ t / P.k * (2 * P.k * P.u) by exact Nat.mul_le_mul_left _ h1]; ring
      have hmod_lt : t % P.k < P.k := Nat.mod_lt _ (by omega)
      have hD_le_t : (c2WalkAlt P.h (t % P.k) P.k).2 ≤ t % P.k := c2WalkAlt_D_le P.h (t % P.k) P.k
      have hDk_k : (c2WalkAlt P.h P.k P.k).2 = P.h := by
        have hi_k := c2WalkAlt_inv P.h P.k P.k (by omega) (by omega)
        have hb_k := c2WalkAlt_bounds P.h P.k P.k (by omega) (by omega)
        rw [← hk_odd] at hi_k
        have hdiff : ((c2WalkAlt P.h P.k P.k).1 : ℤ) - (P.k : ℤ) =
            (P.k : ℤ) * (((c2WalkAlt P.h P.k P.k).2 : ℤ) - (P.h : ℤ)) := by linarith
        by_contra hne
        have hne' : ((c2WalkAlt P.h P.k P.k).2 : ℤ) - (P.h : ℤ) ≠ 0 := by omega
        rcases lt_or_gt_of_ne hne' with hn | hp
        · nlinarith only [hdiff, hb_k.1, hb_k.2, hk_odd, hk3, show ((c2WalkAlt P.h P.k P.k).2 : ℤ) - (P.h : ℤ) ≤ -1 by omega]
        · nlinarith only [hdiff, hb_k.1, hb_k.2, hk_odd, hk3, show 1 ≤ ((c2WalkAlt P.h P.k P.k).2 : ℤ) - (P.h : ℤ) by omega]
      have hD_gap_k : ∀ s₁ s₂, s₁ ≤ s₂ → (c2WalkAlt P.h s₂ P.k).2 ≤ (c2WalkAlt P.h s₁ P.k).2 + (s₂ - s₁) := by
        intro s₁ s₂ hle; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
        induction m with
        | zero => simp
        | succ m ih =>
          have hst_m : (c2WalkAlt P.h (s₁ + m + 1) P.k).2 ≤ (c2WalkAlt P.h (s₁ + m) P.k).2 + 1 := by
            simp only [c2WalkAlt]; unfold c2EBias; split_ifs <;> omega
          have := ih (by omega); rw [show s₁ + (m + 1) = s₁ + m + 1 by omega]; omega
      have hgap_r : P.h ≤ (c2WalkAlt P.h (t % P.k) P.k).2 + (P.k - t % P.k) := by
        simpa [hDk_k] using hD_gap_k (t % P.k) P.k (Nat.le_of_lt hmod_lt)
      have h1_P : P.h + 1 ≤ 2 * P.k * P.u := by nlinarith only [hk_odd, hk3, hu]
      have h2_P : 2 * (t % P.k) * P.u - (c2WalkAlt P.h (t % P.k) P.k).2 < c2P true P.k P.h P.u := by
        rw [hPv]
        have h_rem : (P.k - t % P.k) + 1 ≤ 2 * (P.k - t % P.k) * P.u := by
          nlinarith only [hu, show 1 ≤ P.k - t % P.k by omega]
        have h_sum : 2 * (t % P.k) * P.u + 2 * (P.k - t % P.k) * P.u = 2 * P.k * P.u := by
          have : t % P.k + (P.k - t % P.k) = P.k := by omega
          nlinarith only [this]
        have hsub_r : (c2WalkAlt P.h (t % P.k) P.k).2 ≤ 2 * (t % P.k) * P.u := by
          nlinarith only [hD_le_t, hu, Nat.zero_le (t % P.k)]
        omega
      rw [ht_split, hDq]
      have hsub1 : t / P.k * P.h ≤ t / P.k * (2 * P.k * P.u) := Nat.mul_le_mul_left _ (by nlinarith only [hk_odd, hu])
      have hsub2 : (c2WalkAlt P.h (t % P.k) P.k).2 ≤ 2 * (t % P.k) * P.u := by nlinarith only [hD_le_t, hu, Nat.zero_le (t % P.k)]
      have hlin : (t / P.k * (2 * P.k * P.u) + 2 * (t % P.k) * P.u) - ((c2WalkAlt P.h (t % P.k) P.k).2 + t / P.k * P.h) =
          (t / P.k * (2 * P.k * P.u) - t / P.k * P.h) + (2 * (t % P.k) * P.u - (c2WalkAlt P.h (t % P.k) P.k).2) := by omega
      rw [hlin, hstep_sub]; nlinarith only [hq_le, h2_P]
    by_cases he : idx % 2 = 0
    · rw [ite_eq_left he]
      have hb := hbound (idx / 2) (by omega)
      have hpos_r : 0 < 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2 := by
        have := c2WalkAlt_D_le P.h (idx / 2) P.k
        have hpos_d : 1 ≤ idx / 2 := by omega
        exact Nat.sub_pos_of_lt (by nlinarith only [this, hu, hpos_d])
      omega
    · rw [ite_eq_right he]
      have hb := hbound (idx / 2 + 1) (by omega)
      have hle_b : (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2 ≤
          2 * (idx / 2 + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2 := by
        have : (2 * (idx / 2) + 1) * P.u ≤ 2 * (idx / 2 + 1) * P.u := by nlinarith
        omega
      omega

def c2StarLoopBSeg {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (i : Fin P.d) : List (Fin (lauVertCount P.k P.n P.d)) :=
  List.ofFn fun idx : Fin (c2StarLoopBSegLen P i.val) =>
    mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
      (c2StarLoopBSegCoord P i.val idx.val).1 (c2StarLoopBSegCoord P i.val idx.val).2
      (c2StarLoopBSeg_vp P hℓ i.isLt idx.isLt)

theorem c2StarLoopBSeg_length {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) (i : Fin P.d) :
    (c2StarLoopBSeg P hℓ i).length = c2StarLoopBSegLen P i.val := by
  simp [c2StarLoopBSeg]

def c2StarLoopB {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    List (Fin (lauVertCount P.k P.n P.d)) :=
  (List.ofFn (c2StarLoopBSeg P hℓ)).flatten

theorem c2StarLoopBSeg_nodup {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (i : Fin P.d) : (c2StarLoopBSeg P hℓ i).Nodup := by
  have hn := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  unfold c2StarLoopBSeg; rw [List.nodup_ofFn]
  intro a b heq
  have hu := congrArg (lauUnidx P.k P.n P.d) (congrArg Fin.val heq)
  dsimp only [mkLauV] at hu
  have ha_u := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := (c2StarLoopBSegCoord P i.val a.val).1) (pos := (c2StarLoopBSegCoord P i.val a.val).2) (c2StarLoopBSeg_vp P hℓ i.isLt a.isLt)
  have hb_u := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := (c2StarLoopBSegCoord P i.val b.val).1) (pos := (c2StarLoopBSegCoord P i.val b.val).2) (c2StarLoopBSeg_vp P hℓ i.isLt b.isLt)
  rw [ha_u, hb_u] at hu
  have hs := congrArg Prod.snd hu; dsimp only at hs
  by_contra hne
  have hpair : ∀ x y : ℕ, x < y → y < c2StarLoopBSegLen P i.val →
      (c2StarLoopBSegCoord P i.val x).2 ≠ (c2StarLoopBSegCoord P i.val y).2 := by
    intro x y hxy hy
    by_cases hx0 : x = 0
    · subst hx0
      have hb := c2StarLoopB_r_lt_top P hℓ i.isLt (by omega) hy
      have hc0 : (c2StarLoopBSegCoord P i.val 0).2 = (c2StarHubKey P i.val).2 := rfl
      rw [hc0]
      by_cases ht : i.val = 0 ∧ P.tTerm = 1
      · unfold c2StarHubKey; rw [ite_eq_left ht]
        have hqp : 1 ≤ P.q * c2StepCut P.useAlt P.k P.u := by
          have := P.hq_pos; have := c2Star_step_ge P hℓ; nlinarith
        unfold c2StarRTop at hb; omega
      · unfold c2StarHubKey; rw [ite_eq_right ht]
        exact ne_of_lt (hb.2.1 ht)
    · exact ne_of_lt (c2StarLoopB_r_strictMono P hℓ i.isLt (by omega) hxy)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hpair a.val b.val hlt b.isLt hs
  · exact hpair b.val a.val hgt a.isLt hs.symm

theorem c2StarLoopBSegCoord_snd_parity {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N)
    {i idx : ℕ} (hi : i < P.d) (hnot : ¬ (i = 0 ∧ P.tTerm = 1 ∧ idx = 0)) :
    (c2StarLoopBSegCoord P i idx).2 % 2 = if P.useAlt = false then 1 else (idx + 1) % 2 := by
  have hu := P.hu_ge
  by_cases h0 : idx = 0
  · subst h0
    have hnt : ¬ (i = 0 ∧ P.tTerm = 1) := fun h => hnot ⟨h.1, h.2, rfl⟩
    unfold c2StarLoopBSegCoord c2StarHubKey; simp only [ite_true, ite_eq_right hnt]
    have := c2Star_rH_pos P hi hnt
    cases P.useAlt <;> simp <;> omega
  · unfold c2StarLoopBSegCoord; rw [ite_eq_right h0]
    cases P.useAlt
    · simp only [ite_true]
      have : 1 ≤ idx * P.u := by nlinarith only [Nat.pos_of_ne_zero h0, hu]
      omega
    · simp only [Bool.true_eq_false, ite_false]
      by_cases he : idx % 2 = 0
      · rw [ite_eq_left he]
        have hd := c2WalkAlt_D_le P.h (idx / 2) P.k
        have : 1 ≤ idx / 2 := by omega
        have : (c2WalkAlt P.h (idx / 2) P.k).2 < 2 * (idx / 2) * P.u := by nlinarith only [hd, hu, this]
        omega
      · rw [ite_eq_right he]; omega

theorem c2StarLoopBSeg_coord_disj {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i₁ i₂ idx₁ idx₂ : ℕ} (h1 : i₁ < P.d) (h2 : i₂ < P.d) (hlt : i₁ < i₂)
    (hi₁ : idx₁ < c2StarLoopBSegLen P i₁) (hi₂ : idx₂ < c2StarLoopBSegLen P i₂) :
    c2StarLoopBSegCoord P i₁ idx₁ ≠ c2StarLoopBSegCoord P i₂ idx₂ := by
  intro heq
  by_cases h00 : idx₁ = 0 ∧ idx₂ = 0
  · rw [h00.1, h00.2] at heq
    exact absurd (c2Star_hubKey_inj P hℓ h1 h2 heq) (by omega)
  · have hno2 : ¬ (i₂ = 0 ∧ P.tTerm = 1 ∧ idx₂ = 0) := by omega
    have hno1 : ¬ (i₁ = 0 ∧ P.tTerm = 1 ∧ idx₁ = 0) := by
      rintro ⟨rfl, ht1, rfl⟩
      have hidx2_pos : 1 ≤ idx₂ := by omega
      have hb2 := c2StarLoopB_r_lt_top P hℓ h2 hidx2_pos hi₂
      have hs := congrArg Prod.snd heq
      have h00_eq : (c2StarLoopBSegCoord P 0 0).2 = 2 * P.n - 1 := by
        unfold c2StarLoopBSegCoord c2StarHubKey; simp [ht1]
      rw [h00_eq] at hs
      have hqp : 1 ≤ P.q * c2StepCut P.useAlt P.k P.u := by
        have := P.hq_pos; have := c2Star_step_ge P hℓ; nlinarith
      unfold c2StarRTop at hb2
      omega
    have hc1 := c2StarLoopB_congr P hℓ h1 hi₁
    have hc2 := c2StarLoopB_congr P hℓ h2 hi₂
    dsimp only at hc1 hc2
    rw [ite_eq_right hno1] at hc1
    rw [ite_eq_right hno2, ← heq] at hc2
    have hcop := c2Star_coprime_k_P P hℓ
    set Pv : ℕ := c2P P.useAlt P.k P.h P.u
    have hPv_pos : 0 < (Pv : ℤ) := by
      have := c2Star_P_ge P hℓ; have := c2Star_k_ge_3 P hℓ; have := P.hu_ge
      dsimp only [Pv]; nlinarith
    have hnc := P.hnoncoll i₁ i₂ hlt h2
    have hdvd_contr : ∀ m : ℤ,
        (P.k : ℤ) * ((P.rH i₂ : ℤ) - (P.rH i₁ : ℤ)) = m * (Pv : ℤ) →
        ((P.rH i₂ : ℤ) - (P.rH i₁ : ℤ)) % (Pv : ℤ) = 0 := by
      intro m hmul
      have hdvd_nat : Pv ∣ P.k * ((P.rH i₂ : ℤ) - (P.rH i₁ : ℤ)).natAbs := by
        have h1 : (Pv : ℤ) ∣ (P.k : ℤ) * ((P.rH i₂ : ℤ) - (P.rH i₁ : ℤ)) := ⟨m, by linarith⟩
        have h2 := Int.natCast_dvd.mp h1
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h2
      exact Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr (hcop.symm.dvd_of_dvd_mul_left hdvd_nat))
    cases hua : P.useAlt
    · simp only [hua, ite_true] at hc1 hc2 hnc
      have hsub : (P.k : ℤ) * ((P.rH i₂ : ℤ) - (P.rH i₁ : ℤ)) =
          ((idx₁ : ℤ) - (idx₂ : ℤ)) * (Pv : ℤ) := by
        dsimp only [Pv]; rw [hua]; linarith
      have h0 := hdvd_contr _ hsub; dsimp only [Pv] at h0; rw [hua] at h0
      exact hnc h0
    · simp only [hua, Bool.true_eq_false, ite_false] at hc1 hc2 hnc
      have hp1 := c2StarLoopBSegCoord_snd_parity P h1 hno1
      have hp2 := c2StarLoopBSegCoord_snd_parity P h2 hno2
      rw [hua, heq] at hp1; rw [hua] at hp2
      simp only [Bool.true_eq_false, ite_false] at hp1 hp2
      have hmod_eq : idx₁ % 2 = idx₂ % 2 := by rw [hp1] at hp2; omega
      by_cases he : idx₁ % 2 = 0
      · have he2 : idx₂ % 2 = 0 := by omega
        rw [ite_eq_left he] at hc1; rw [ite_eq_left he2] at hc2
        have hsub : (P.k : ℤ) * ((P.rH i₂ : ℤ) - (P.rH i₁ : ℤ)) =
            (((idx₁ / 2 : ℕ) : ℤ) - ((idx₂ / 2 : ℕ) : ℤ)) * (Pv : ℤ) := by
          dsimp only [Pv]; rw [hua]; linarith
        have h0 := hdvd_contr _ hsub; dsimp only [Pv] at h0; rw [hua] at h0
        exact hnc.1 h0
      · have he2 : idx₂ % 2 ≠ 0 := by omega
        rw [ite_eq_right he] at hc1; rw [ite_eq_right he2] at hc2
        have hidx_diff : (idx₁ : ℤ) - (idx₂ : ℤ) = 2 * (((idx₁ / 2 : ℕ) : ℤ) - ((idx₂ / 2 : ℕ) : ℤ)) := by omega
        have hsub2 : 2 * (P.k : ℤ) * ((P.rH i₂ : ℤ) - (P.rH i₁ : ℤ)) =
            2 * (((idx₁ / 2 : ℕ) : ℤ) - ((idx₂ / 2 : ℕ) : ℤ)) * (Pv : ℤ) := by
          dsimp only [Pv]; rw [hua]; nlinarith only [hc1, hc2, hidx_diff]
        have hsub : (P.k : ℤ) * ((P.rH i₂ : ℤ) - (P.rH i₁ : ℤ)) =
            (((idx₁ / 2 : ℕ) : ℤ) - ((idx₂ / 2 : ℕ) : ℤ)) * (Pv : ℤ) := by linarith
        have h0 := hdvd_contr _ hsub; dsimp only [Pv] at h0; rw [hua] at h0
        exact hnc.1 h0

theorem c2StarLoopB_nodup {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    (c2StarLoopB P hℓ).Nodup := by
  have hn := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  unfold c2StarLoopB
  rw [List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro L hL
    rw [List.mem_ofFn] at hL
    obtain ⟨i, rfl⟩ := hL
    exact c2StarLoopBSeg_nodup P hℓ i
  · rw [List.pairwise_ofFn]
    intro i₁ i₂ hlt x hx1 hx2
    rw [c2StarLoopBSeg, List.mem_ofFn] at hx1 hx2
    obtain ⟨a₁, rfl⟩ := hx1; obtain ⟨a₂, heq⟩ := hx2
    have hu := congrArg (lauUnidx P.k P.n P.d) (congrArg Fin.val heq)
    dsimp only [mkLauV] at hu
    have h1_u := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := (c2StarLoopBSegCoord P i₁.val a₁.val).1) (pos := (c2StarLoopBSegCoord P i₁.val a₁.val).2) (c2StarLoopBSeg_vp P hℓ i₁.isLt a₁.isLt)
    have h2_u := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := (c2StarLoopBSegCoord P i₂.val a₂.val).1) (pos := (c2StarLoopBSegCoord P i₂.val a₂.val).2) (c2StarLoopBSeg_vp P hℓ i₂.isLt a₂.isLt)
    rw [h1_u, h2_u] at hu
    exact c2StarLoopBSeg_coord_disj P hℓ i₁.isLt i₂.isLt hlt a₁.isLt a₂.isLt hu.symm

theorem c2StarLoopA_disj_loopB {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {a : Fin P.q} {x : Fin (lauVertCount P.k P.n P.d)}
    (hA : x ∈ c2StarLoopACycle P hℓ a) : x ∉ c2StarLoopB P hℓ := by
  have hn := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hst := c2Star_step_eq P
  intro hB
  rw [c2StarLoopACycle, List.mem_ofFn] at hA
  obtain ⟨ia, rfl⟩ := hA
  rw [c2StarLoopB, List.mem_flatten] at hB
  obtain ⟨L, hL, hxB⟩ := hB
  rw [List.mem_ofFn] at hL
  obtain ⟨i, rfl⟩ := hL
  rw [c2StarLoopBSeg, List.mem_ofFn] at hxB
  obtain ⟨ib, heq⟩ := hxB
  have hu := congrArg (lauUnidx P.k P.n P.d) (congrArg Fin.val heq)
  dsimp only [mkLauV] at hu
  have h1_u := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := (c2StarLoopACoord P a.val ia.val).1) (pos := (c2StarLoopACoord P a.val ia.val).2) (c2StarLoopA_vp P hℓ a.isLt ia.isLt)
  have h2_u := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := (c2StarLoopBSegCoord P i.val ib.val).1) (pos := (c2StarLoopBSegCoord P i.val ib.val).2) (c2StarLoopBSeg_vp P hℓ i.isLt ib.isLt)
  rw [h1_u, h2_u] at hu
  have hs := congrArg Prod.snd hu; dsimp only at hs
  have hba := c2StarLoopA_r_band P hℓ a.isLt ia.isLt
  have hrtop_lo : c2StarRTop P P.q ≤ c2StarRTop P (a.val + 1) := by
    unfold c2StarRTop
    have := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show a.val + 1 ≤ P.q by omega); omega
  have hrtop_hi : c2StarRTop P (a.val + 1) + c2P P.useAlt P.k P.h P.u ≤ P.n := by
    unfold c2StarRTop
    have h1 : (a.val + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
    have h3 : c2P P.useAlt P.k P.h P.u ≤ (a.val + 1) * c2StepCut P.useAlt P.k P.u := by
      have : 1 * c2StepCut P.useAlt P.k P.u ≤ (a.val + 1) * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hP_pos : 1 ≤ c2P P.useAlt P.k P.h P.u := by
    have := c2Star_P_ge P hℓ; have := c2Star_k_ge_3 P hℓ; have := P.hu_ge; nlinarith
  by_cases h0 : ib.val = 0
  · rw [h0] at hs
    unfold c2StarLoopBSegCoord c2StarHubKey at hs; simp only [ite_true] at hs
    have hlt_n := c2Star_rH_lt_top P hℓ i.isLt le_rfl
    split_ifs at hs <;> omega
  · have hbb := c2StarLoopB_r_lt_top P hℓ i.isLt (by omega) ib.isLt
    omega

/-- Prefix offset of segment `i` inside `c2StarLoopB`. -/
def c2StarLoopBOff {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, c2StarLoopBSegLen P j

theorem c2StarLoopB_length {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    (c2StarLoopB P hℓ).length = c2StarLoopBOff P P.d := by
  have hsum_ofFn : ∀ {m : ℕ} (f : ℕ → ℕ), (List.ofFn (fun j : Fin m => f j.val)).sum = ∑ j ∈ Finset.range m, f j := by
    intro m; induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [List.ofFn_succ, List.sum_cons, Finset.sum_range_succ', Nat.add_comm]
      exact congrArg (· + f 0) (ih (fun j => f (j + 1)))
  unfold c2StarLoopB c2StarLoopBOff
  rw [List.length_flatten, List.map_ofFn]
  simpa [Function.comp_def, c2StarLoopBSeg_length] using hsum_ofFn (c2StarLoopBSegLen P)

theorem c2StarLoopBOff_succ {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (i : ℕ) :
    c2StarLoopBOff P (i + 1) = c2StarLoopBOff P i + c2StarLoopBSegLen P i := by
  unfold c2StarLoopBOff; exact Finset.sum_range_succ _ i

theorem c2StarLoopBOff_lt {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N)
    {i idx : ℕ} (hi : i < P.d) (hidx : idx < c2StarLoopBSegLen P i) :
    c2StarLoopBOff P i + idx < c2StarLoopBOff P P.d := by
  have h1 : c2StarLoopBOff P i + idx < c2StarLoopBOff P (i + 1) := by rw [c2StarLoopBOff_succ]; omega
  have h2 : c2StarLoopBOff P (i + 1) ≤ c2StarLoopBOff P P.d := by
    unfold c2StarLoopBOff
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  omega

theorem c2StarLoopB_getElem_eq {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i idx : ℕ} (hi : i < P.d) (hidx : idx < c2StarLoopBSegLen P i) :
    (c2StarLoopB P hℓ)[c2StarLoopBOff P i + idx]'(by rw [c2StarLoopB_length P hℓ]; exact c2StarLoopBOff_lt P hi hidx) =
      mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2
        (c2StarLoopBSeg_vp P hℓ hi hidx) := by
  have hflat : ∀ (L : List (List (Fin (lauVertCount P.k P.n P.d)))) (k idx' : ℕ)
      (hk : k < L.length) (hidx' : idx' < L[k].length),
      L.flatten[((L.take k).map List.length).sum + idx']'(by
        have hlen := congrArg List.length (List.take_append_drop k L).symm
        rw [List.length_flatten]
        have hs : (L.map List.length) = (L.take k).map List.length ++ (L.drop k).map List.length := by
          rw [← List.map_append, List.take_append_drop]
        rw [hs, List.sum_append]
        have hd : L.drop k = L[k] :: L.drop (k + 1) := List.drop_eq_getElem_cons hk
        rw [hd, List.map_cons, List.sum_cons]
        omega) = L[k][idx']'hidx' := by
    intro L k idx' hk hidx'
    have hsplit : L = L.take k ++ L[k] :: L.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
    have heq_f : L.flatten = (L.take k).flatten ++ L[k] ++ (L.drop (k + 1)).flatten := by
      calc L.flatten = (L.take k ++ L[k] :: L.drop (k + 1)).flatten := congrArg List.flatten hsplit
        _ = (L.take k).flatten ++ (L[k] ++ (L.drop (k + 1)).flatten) := by rw [List.flatten_append, List.flatten_cons]
        _ = (L.take k).flatten ++ L[k] ++ (L.drop (k + 1)).flatten := by rw [List.append_assoc]
    have hl_t : (L.take k).flatten.length = ((L.take k).map List.length).sum := List.length_flatten
    have hget : L.flatten[((L.take k).map List.length).sum + idx']'(by
          rw [heq_f, List.length_append, List.length_append, hl_t]; omega) =
        ((L.take k).flatten ++ L[k] ++ (L.drop (k + 1)).flatten)[(L.take k).flatten.length + idx']'(by
          rw [List.length_append, List.length_append]; omega) := by
      simp only [heq_f, hl_t]
    rw [List.getElem_append_left (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)] at hget
    simpa [Nat.add_sub_cancel_left] using hget
  have hsum_ofFn : ∀ {m : ℕ} (f : ℕ → ℕ), (List.ofFn (fun j : Fin m => f j.val)).sum = ∑ j ∈ Finset.range m, f j := by
    intro m; induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [List.ofFn_succ, List.sum_cons, Finset.sum_range_succ', Nat.add_comm]
      exact congrArg (· + f 0) (ih (fun j => f (j + 1)))
  have htake : (List.map List.length ((List.ofFn (c2StarLoopBSeg P hℓ)).take i)).sum = c2StarLoopBOff P i := by
    unfold c2StarLoopBOff
    have hlen_m : (List.ofFn (c2StarLoopBSeg P hℓ)).map List.length =
        List.ofFn (fun j : Fin P.d => c2StarLoopBSegLen P j.val) := by
      rw [List.map_ofFn]; congr 1; funext j; exact c2StarLoopBSeg_length P hℓ j
    have htake_ofFn : (List.ofFn (fun j : Fin P.d => c2StarLoopBSegLen P j.val)).take i =
        List.ofFn (fun j : Fin (min i P.d) => c2StarLoopBSegLen P j.val) := by
      apply List.ext_getElem <;> simp
    rw [List.map_take, hlen_m, htake_ofFn]
    have hmin : min i P.d = i := Nat.min_eq_left (Nat.le_of_lt hi)
    simpa [hmin] using hsum_ofFn (m := min i P.d) (c2StarLoopBSegLen P)
  have hseg_get := hflat (List.ofFn (c2StarLoopBSeg P hℓ)) i idx (by simp [hi])
    (by simpa [c2StarLoopBSeg_length] using hidx)
  calc (c2StarLoopB P hℓ)[c2StarLoopBOff P i + idx]'_
      = (List.ofFn (c2StarLoopBSeg P hℓ)).flatten[(List.map List.length ((List.ofFn (c2StarLoopBSeg P hℓ)).take i)).sum + idx]'(by
          rw [htake]; have := c2StarLoopB_length P hℓ; unfold c2StarLoopB at this; rw [this]; exact c2StarLoopBOff_lt P hi hidx) := by
          simp only [c2StarLoopB, htake]
    _ = (c2StarLoopBSeg P hℓ ⟨i, hi⟩)[idx]'(by rw [c2StarLoopBSeg_length]; exact hidx) := by
          simpa using hseg_get
    _ = _ := by simp [c2StarLoopBSeg]

def c2StarLoopAPerm {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    Equiv.Perm (Fin (lauVertCount P.k P.n P.d)) :=
  cyclesShift (c2StarLoopAList P hℓ)

def c2StarLoopBPerm {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    Equiv.Perm (Fin (lauVertCount P.k P.n P.d)) :=
  cycleShift (c2StarLoopB P hℓ)

def c2StarPerm {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    Equiv.Perm (Fin (lauVertCount P.k P.n P.d)) :=
  c2StarLoopAPerm P hℓ * c2StarLoopBPerm P hℓ

theorem c2StarPerm_loopA {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (a : Fin P.q) (idx : ℕ) (hidx : idx < c2StarLoopALen P) :
    c2StarPerm P hℓ
      (mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopACoord P a.val ((idx + 1) % c2StarLoopALen P)).1
        (c2StarLoopACoord P a.val ((idx + 1) % c2StarLoopALen P)).2
        (c2StarLoopA_vp P hℓ a.isLt (Nat.mod_lt _ (by have := c2Star_k_ge_3 P hℓ; unfold c2StarLoopALen; split_ifs <;> omega)))) =
      mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopACoord P a.val idx).1 (c2StarLoopACoord P a.val idx).2
        (c2StarLoopA_vp P hℓ a.isLt hidx) := by
  have hmemA : mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
      (c2StarLoopACoord P a.val ((idx + 1) % c2StarLoopALen P)).1
      (c2StarLoopACoord P a.val ((idx + 1) % c2StarLoopALen P)).2
      (c2StarLoopA_vp P hℓ a.isLt (Nat.mod_lt _ (by have := c2Star_k_ge_3 P hℓ; unfold c2StarLoopALen; split_ifs <;> omega))) ∈
      c2StarLoopACycle P hℓ a := by
    rw [c2StarLoopACycle, List.mem_ofFn]; exact ⟨⟨_, Nat.mod_lt _ (by have := c2Star_k_ge_3 P hℓ; unfold c2StarLoopALen; split_ifs <;> omega)⟩, rfl⟩
  change c2StarLoopAPerm P hℓ (c2StarLoopBPerm P hℓ _) = _
  rw [c2StarLoopBPerm, cycleShift_not_mem (c2StarLoopA_disj_loopB P hℓ hmemA)]
  have hnd : ∀ L ∈ c2StarLoopAList P hℓ, L.Nodup := by
    intro L hL; rw [c2StarLoopAList, List.mem_ofFn] at hL; obtain ⟨b, rfl⟩ := hL; exact c2StarLoopACycle_nodup P hℓ b
  have hmemL : c2StarLoopACycle P hℓ a ∈ c2StarLoopAList P hℓ := by
    rw [c2StarLoopAList, List.mem_ofFn]; exact ⟨a, rfl⟩
  have hstep := cyclesShift_get_elem hnd (c2StarLoopAList_disj P hℓ) hmemL idx (by simpa [c2StarLoopACycle] using hidx)
  simpa [c2StarLoopAPerm, c2StarLoopACycle] using hstep

theorem c2StarPerm_loopB_step {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i idx : ℕ} (hi : i < P.d) (hidx1 : idx + 1 < c2StarLoopBSegLen P i) :
    c2StarPerm P hℓ
      (mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopBSegCoord P i (idx + 1)).1 (c2StarLoopBSegCoord P i (idx + 1)).2
        (c2StarLoopBSeg_vp P hℓ hi hidx1)) =
      mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2
        (c2StarLoopBSeg_vp P hℓ hi (by omega)) := by
  have hlen := c2StarLoopB_length P hℓ
  have hj_lt : c2StarLoopBOff P i + idx < (c2StarLoopB P hℓ).length := by rw [hlen]; exact c2StarLoopBOff_lt P hi (by omega)
  have hj1_lt : c2StarLoopBOff P i + idx + 1 < (c2StarLoopB P hℓ).length := by rw [hlen]; exact c2StarLoopBOff_lt P hi hidx1
  have hstep := cycleShift_get (c2StarLoopB_nodup P hℓ) (c2StarLoopBOff P i + idx) hj_lt
  simp only [Nat.mod_eq_of_lt hj1_lt] at hstep
  have hget1 := c2StarLoopB_getElem_eq P hℓ hi hidx1
  have hget0 := c2StarLoopB_getElem_eq P hℓ hi (by omega : idx < c2StarLoopBSegLen P i)
  have hres_mem : mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
      (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2
      (c2StarLoopBSeg_vp P hℓ hi (by omega)) ∈ c2StarLoopB P hℓ := by
    rw [← hget0]; exact List.getElem_mem _
  have hnotinA : ∀ L ∈ c2StarLoopAList P hℓ,
      mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2
        (c2StarLoopBSeg_vp P hℓ hi (by omega)) ∉ L := by
    intro L hL hmem; rw [c2StarLoopAList, List.mem_ofFn] at hL; obtain ⟨a, rfl⟩ := hL
    exact c2StarLoopA_disj_loopB P hℓ hmem hres_mem
  change c2StarLoopAPerm P hℓ (c2StarLoopBPerm P hℓ _) = _
  have hbp : c2StarLoopBPerm P hℓ
      (mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopBSegCoord P i (idx + 1)).1 (c2StarLoopBSegCoord P i (idx + 1)).2
        (c2StarLoopBSeg_vp P hℓ hi hidx1)) =
      mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopBSegCoord P i idx).1 (c2StarLoopBSegCoord P i idx).2
        (c2StarLoopBSeg_vp P hℓ hi (by omega)) := by
    rw [← hget1, ← hget0]; simpa [c2StarLoopBPerm, Nat.add_assoc] using hstep
  rw [hbp, c2StarLoopAPerm, cyclesShift_not_mem hnotinA]

theorem c2StarPerm_loopB_hub {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {j : ℕ} (hj : j < P.d) :
    let prev := (j + P.d - 1) % P.d
    have hprev : prev < P.d := Nat.mod_lt _ (by have := P.hd_pos; omega)
    have hplen : 0 < c2StarLoopBSegLen P prev := by have := c2StarLoopBSegLen_ge_2 P hprev; omega
    c2StarPerm P hℓ
      (mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj)) =
      mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).1
        (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).2
        (c2StarLoopBSeg_vp P hℓ hprev (by omega)) := by
  dsimp only
  set prev := (j + P.d - 1) % P.d
  have hprev : prev < P.d := Nat.mod_lt _ (by have := P.hd_pos; omega)
  have hplen : 2 ≤ c2StarLoopBSegLen P prev := c2StarLoopBSegLen_ge_2 P hprev
  have hlen := c2StarLoopB_length P hℓ
  have hpos_j := c2StarLoopBOff_lt P hj (by have := c2StarLoopBSegLen_ge_2 P hj; omega : 0 < c2StarLoopBSegLen P j)
  have hpos_p := c2StarLoopBOff_lt P hprev (by omega : c2StarLoopBSegLen P prev - 1 < c2StarLoopBSegLen P prev)
  have hmod_eq : (c2StarLoopBOff P prev + (c2StarLoopBSegLen P prev - 1) + 1) % c2StarLoopBOff P P.d = c2StarLoopBOff P j := by
    have hsucc : c2StarLoopBOff P prev + (c2StarLoopBSegLen P prev - 1) + 1 = c2StarLoopBOff P (prev + 1) := by
      rw [c2StarLoopBOff_succ]; omega
    rw [hsucc]
    by_cases h0 : j = 0
    · subst h0
      have hp : prev = P.d - 1 := by dsimp only [prev]; rw [Nat.zero_add, Nat.mod_eq_of_lt (by have := P.hd_pos; omega)]
      rw [hp, show P.d - 1 + 1 = P.d by have := P.hd_pos; omega, Nat.mod_self]
      simp [c2StarLoopBOff]
    · have hp : prev = j - 1 := by
        dsimp only [prev]
        have : j + P.d - 1 = (j - 1) + P.d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp, show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt (by omega)]
  have hstep := cycleShift_get (c2StarLoopB_nodup P hℓ)
    (c2StarLoopBOff P prev + (c2StarLoopBSegLen P prev - 1)) (by rw [hlen]; exact hpos_p)
  have hget_j := c2StarLoopB_getElem_eq P hℓ hj (by have := c2StarLoopBSegLen_ge_2 P hj; omega : 0 < c2StarLoopBSegLen P j)
  have hget_p := c2StarLoopB_getElem_eq P hℓ hprev (by omega : c2StarLoopBSegLen P prev - 1 < c2StarLoopBSegLen P prev)
  have hres_mem : mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
      (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).1
      (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).2
      (c2StarLoopBSeg_vp P hℓ hprev (by omega)) ∈ c2StarLoopB P hℓ := by
    rw [← hget_p]; exact List.getElem_mem _
  have hnotinA : ∀ L ∈ c2StarLoopAList P hℓ,
      mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).1
        (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).2
        (c2StarLoopBSeg_vp P hℓ hprev (by omega)) ∉ L := by
    intro L hL hmem; rw [c2StarLoopAList, List.mem_ofFn] at hL; obtain ⟨a, rfl⟩ := hL
    exact c2StarLoopA_disj_loopB P hℓ hmem hres_mem
  have hstep' : c2StarLoopBPerm P hℓ
      ((c2StarLoopB P hℓ)[c2StarLoopBOff P j + 0]'(by rw [hlen]; exact hpos_j)) =
      (c2StarLoopB P hℓ)[c2StarLoopBOff P prev + (c2StarLoopBSegLen P prev - 1)]'(by rw [hlen]; exact hpos_p) := by
    have hidx_eq : (c2StarLoopBOff P prev + (c2StarLoopBSegLen P prev - 1) + 1) % (c2StarLoopB P hℓ).length =
        c2StarLoopBOff P j + 0 := by rw [hlen, hmod_eq, Nat.add_zero]
    rw [c2StarLoopBPerm, ← hstep]; congr 1
    simp only [hidx_eq]
  change c2StarLoopAPerm P hℓ (c2StarLoopBPerm P hℓ _) = _
  have hbp : c2StarLoopBPerm P hℓ
      (mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj)) =
      mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).1
        (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).2
        (c2StarLoopBSeg_vp P hℓ hprev (by omega)) := by
    have hhj : mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
        (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj) =
        (c2StarLoopB P hℓ)[c2StarLoopBOff P j + 0]'(by rw [hlen]; exact hpos_j) := by
      rw [hget_j]; rfl
    rw [hhj, hstep', hget_p]
  rw [hbp, c2StarLoopAPerm, cyclesShift_not_mem hnotinA]

theorem c2StarPerm_outside {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {x : Fin (lauVertCount P.k P.n P.d)}
    (hnotA : ∀ a : Fin P.q, x ∉ c2StarLoopACycle P hℓ a)
    (hnotB : x ∉ c2StarLoopB P hℓ) :
    c2StarPerm P hℓ x = x := by
  change c2StarLoopAPerm P hℓ (c2StarLoopBPerm P hℓ x) = x
  rw [c2StarLoopBPerm, cycleShift_not_mem hnotB]
  apply cyclesShift_not_mem
  intro L hL; rw [c2StarLoopAList, List.mem_ofFn] at hL; obtain ⟨a, rfl⟩ := hL; exact hnotA a

end FA1D