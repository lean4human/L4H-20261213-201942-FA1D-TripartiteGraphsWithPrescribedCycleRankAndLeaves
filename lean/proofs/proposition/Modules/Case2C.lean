import Case2C2

namespace FA1D

private theorem c2StarG_weightOf_hub_base {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {j : ℕ} (hj : j < P.d) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let prev := (j + P.d - 1) % P.d
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj)
    ((c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x : ℤ) =
      (lauVLab P.k P.n (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).1
        (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).2 : ℤ) +
      ((2 * (P.n : ℤ) + 2 * (P.rH j : ℤ) - 1) * (P.k : ℤ) + (c2StarSHub P.d ℓ j : ℤ) -
        (if j = 0 then ((P.q * c2StepCut P.useAlt P.k P.u : ℕ) : ℤ) else 0) * (P.k : ℤ)) := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hk3 := c2Star_k_ge_3 P hℓ
  have hd_pos := P.hd_pos
  have hst := c2Star_step_ge P hℓ
  have hinc := c2StarG_hub_inc P hℓ (c2StarPerm P hℓ) j hj
  set eTerm : Fin (lauEdgeCount P.k P.n) :=
    if j = 0 then
      have htop_b : 1 ≤ 2 * c2StarRTop P P.q - 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ 2 * P.n - 1 := by
        have := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl; unfold c2StarRTop at this ⊢; omega
      lauMkE 1 (2 * c2StarRTop P P.q - 1) (by omega) (by omega) htop_b.1 htop_b.2
    else
      lauMkE (j + 1) (2 * P.n - 1) (by omega) (by omega) (by omega) le_rfl
  set inits : Finset (Fin (lauEdgeCount P.k P.n)) :=
    ((Finset.Icc 1 P.k).filter (fun a => c2StarInitHub P.d ℓ a = j)).attach.image
      (fun a =>
        have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1
        lauMkE (k := P.k) a.val 1 ha.1 ha.2 (by omega) (by omega))
  set pathEdges : Finset (Fin (lauEdgeCount P.k P.n)) :=
    if ht : j = 0 ∧ P.tTerm = 1 then
      {lauMkE P.k (2 * P.n - 1) (by omega) le_rfl (by omega) le_rfl}
    else
      have hr2 := c2Star_rH_pos P hj ht
      have hrlt := c2Star_rH_lt_top P hℓ hj (Nat.zero_le P.q)
      {lauMkE P.k (2 * P.rH j - 1) (by omega) le_rfl (by omega) (by unfold c2StarRTop at hrlt; simp only [Nat.zero_mul, Nat.sub_zero] at hrlt; omega),
       lauMkE P.k (2 * P.rH j) (by omega) le_rfl (by omega) (by unfold c2StarRTop at hrlt; simp only [Nat.zero_mul, Nat.sub_zero] at hrlt; omega)}
  have he_snd_of_inits : ∀ e ∈ inits, (lauEUnidx P.k P.n e.val).2 = 1 := by
    intro e he; rw [Finset.mem_image] at he; obtain ⟨⟨a, ha⟩, _, rfl⟩ := he
    have hab := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    rw [lauUnidx_mkE (by omega) hab.1 hab.2 (show 1 ≤ 1 by omega) (by omega)]
  have he_fst_of_path : ∀ e ∈ pathEdges, (lauEUnidx P.k P.n e.val).1 = P.k ∧ 2 ≤ (lauEUnidx P.k P.n e.val).2 := by
    intro e he; dsimp only [pathEdges] at he
    split_ifs at he with ht
    · rw [Finset.mem_singleton] at he; subst he
      rw [lauUnidx_mkE (by omega) (by omega) le_rfl (show 1 ≤ 2 * P.n - 1 by omega) le_rfl]; exact ⟨rfl, by omega⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at he
      have hr2 := c2Star_rH_pos P hj ht
      have hrlt := c2Star_rH_lt_top P hℓ hj le_rfl; unfold c2StarRTop at hrlt
      rcases he with rfl | rfl
      · rw [lauUnidx_mkE (by omega) (by omega) le_rfl (show 1 ≤ 2 * P.rH j - 1 by omega) (by omega)]; exact ⟨rfl, by omega⟩
      · rw [lauUnidx_mkE (by omega) (by omega) le_rfl (show 1 ≤ 2 * P.rH j by omega) (by omega)]; exact ⟨rfl, by omega⟩
  have hdisj_pi : Disjoint pathEdges inits := by
    rw [Finset.disjoint_left]; intro e hp hi
    have h1 := (he_fst_of_path e hp).2; have h2 := he_snd_of_inits e hi; omega
  have hne_eTerm : eTerm ∉ pathEdges ∪ inits := by
    intro hm; rcases Finset.mem_union.mp hm with hp | hi
    · have h1 := (he_fst_of_path eTerm hp).1
      dsimp only [eTerm] at h1; split_ifs at h1 with h0
      · have htop_b : 1 ≤ 2 * c2StarRTop P P.q - 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ 2 * P.n - 1 := by
          have := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl; unfold c2StarRTop at this ⊢; omega
        rw [lauUnidx_mkE (by omega) le_rfl (by omega) htop_b.1 htop_b.2] at h1; dsimp only at h1; omega
      · rw [lauUnidx_mkE (by omega) (by omega) (by omega) (show 1 ≤ 2 * P.n - 1 by omega) le_rfl] at h1; dsimp only at h1; omega
    · have h2 := he_snd_of_inits eTerm hi
      dsimp only [eTerm] at h2; split_ifs at h2 with h0
      · have htop_b : 1 ≤ 2 * c2StarRTop P P.q - 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ 2 * P.n - 1 := by
          have := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl; unfold c2StarRTop at this ⊢; omega
        rw [lauUnidx_mkE (by omega) le_rfl (by omega) htop_b.1 htop_b.2] at h2; dsimp only at h2
        have := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl; omega
      · rw [lauUnidx_mkE (by omega) (by omega) (by omega) (show 1 ≤ 2 * P.n - 1 by omega) le_rfl] at h2; dsimp only at h2; omega
  have hweq := weightOf_eq_of_mem_iff (c2StarG P hℓ (c2StarPerm P hℓ)) _ (insert eTerm (pathEdges ∪ inits)) hinc
  rw [hweq, Finset.sum_insert hne_eTerm, Finset.sum_union hdisj_pi]
  have hsum_inits : ∑ e ∈ inits, (c2StarG P hℓ (c2StarPerm P hℓ)).he e =
      ∑ a ∈ (Finset.Icc 1 P.k).filter (fun a => c2StarInitHub P.d ℓ a = j), a := by
    dsimp only [inits]
    rw [Finset.sum_image]
    · calc ∑ x ∈ ((Finset.Icc 1 P.k).filter (fun a => c2StarInitHub P.d ℓ a = j)).attach,
              (c2StarG P hℓ (c2StarPerm P hℓ)).he (lauMkE (k := P.k) x.val 1 _ _ _ _)
          = ∑ x ∈ ((Finset.Icc 1 P.k).filter (fun a => c2StarInitHub P.d ℓ a = j)).attach, x.val := by
            apply Finset.sum_congr rfl; intro x _
            have hab := Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1
            change lauELab P.k P.n (lauEUnidx P.k P.n (lauMkE x.val 1 _ _ _ _).val).1 (lauEUnidx P.k P.n (lauMkE x.val 1 _ _ _ _).val).2 = x.val
            rw [lauUnidx_mkE (by omega) hab.1 hab.2 (show 1 ≤ 1 by omega) (by omega)]
            simpa using lauELab_odd P.k P.n x.val 1 le_rfl
        _ = ∑ a ∈ (Finset.Icc 1 P.k).filter (fun a => c2StarInitHub P.d ℓ a = j), a :=
            Finset.sum_attach _ (fun a => a)
    · intro x _ y _ hxy
      have := congrArg (lauEUnidx P.k P.n) (congrArg Fin.val hxy)
      have hx := Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1
      have hy := Finset.mem_Icc.mp (Finset.mem_filter.mp y.property).1
      rw [lauUnidx_mkE (by omega) hx.1 hx.2 (show 1 ≤ 1 by omega) (by omega),
          lauUnidx_mkE (by omega) hy.1 hy.2 (show 1 ≤ 1 by omega) (by omega)] at this
      exact Subtype.ext (congrArg Prod.fst this)
  have hshub := c2StarSHub_sum_eq hd_pos hℓ hj
  rw [← P.hk_eq] at hshub
  have hsum_eterm_inits : (c2StarG P hℓ (c2StarPerm P hℓ)).he eTerm + ∑ e ∈ inits, (c2StarG P hℓ (c2StarPerm P hℓ)).he e =
      (P.n - 1) * P.k + c2StarSHub P.d ℓ j - (if j = 0 then P.q * c2StepCut P.useAlt P.k P.u * P.k else 0) := by
    rw [hsum_inits]
    dsimp only [eTerm]
    by_cases h0 : j = 0
    · subst h0; rw [ite_eq_left rfl, ite_eq_left rfl]
      have htop_b : 1 ≤ 2 * c2StarRTop P P.q - 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ 2 * P.n - 1 := by
        have := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl; unfold c2StarRTop at this ⊢; omega
      change lauELab P.k P.n (lauEUnidx P.k P.n (lauMkE 1 _ _ _ _ _).val).1 (lauEUnidx P.k P.n (lauMkE 1 _ _ _ _ _).val).2 + _ = _
      rw [lauUnidx_mkE (by omega) le_rfl (by omega) htop_b.1 htop_b.2, lauELab_odd P.k P.n 1 _ (by omega)]
      have hq_le : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
      have : (c2StarRTop P P.q - 1) * P.k + P.q * c2StepCut P.useAlt P.k P.u * P.k = (P.n - 1) * P.k := by
        rw [← Nat.add_mul]; congr 1; unfold c2StarRTop; omega
      omega
    · rw [ite_eq_right h0, ite_eq_right h0]
      change lauELab P.k P.n (lauEUnidx P.k P.n (lauMkE (j + 1) _ _ _ _ _).val).1 (lauEUnidx P.k P.n (lauMkE (j + 1) _ _ _ _ _).val).2 + _ = _
      rw [lauUnidx_mkE (by omega) (by omega) (by omega) (show 1 ≤ 2 * P.n - 1 by omega) le_rfl,
          lauELab_odd P.k P.n (j + 1) P.n (by omega)]
      omega
  have hsum_path : ∑ e ∈ pathEdges, (c2StarG P hℓ (c2StarPerm P hℓ)).he e =
      (P.n + 2 * P.rH j) * P.k := by
    dsimp only [pathEdges]
    split_ifs with ht
    · rcases ht with ⟨rfl, ht1⟩
      have hr0 : P.rH 0 = 0 := by rw [P.hrH_0]; unfold c2R0; simp [ht1]
      rw [Finset.sum_singleton, hr0, Nat.mul_zero, Nat.add_zero]
      change lauELab P.k P.n (lauEUnidx P.k P.n (lauMkE P.k _ _ _ _ _).val).1 (lauEUnidx P.k P.n (lauMkE P.k _ _ _ _ _).val).2 = _
      rw [lauUnidx_mkE (by omega) (by omega) le_rfl (show 1 ≤ 2 * P.n - 1 by omega) le_rfl, lauELab_term_k P.k P.n (by omega)]
    · have hr2 := c2Star_rH_pos P hj ht
      have hrlt := c2Star_rH_lt_top P hℓ hj le_rfl; unfold c2StarRTop at hrlt
      have hne : lauMkE (k := P.k) (n := P.n) P.k (2 * P.rH j - 1) (by omega) le_rfl (by omega) (by omega) ≠
          lauMkE P.k (2 * P.rH j) (by omega) le_rfl (by omega) (by omega) :=
        lauMkE_ne_of_snd (by omega) (by omega)
      rw [Finset.sum_pair hne]
      change lauELab P.k P.n (lauEUnidx P.k P.n (lauMkE P.k _ _ _ _ _).val).1 (lauEUnidx P.k P.n (lauMkE P.k _ _ _ _ _).val).2 +
        lauELab P.k P.n (lauEUnidx P.k P.n (lauMkE P.k _ _ _ _ _).val).1 (lauEUnidx P.k P.n (lauMkE P.k _ _ _ _ _).val).2 = _
      rw [lauUnidx_mkE (by omega) (by omega) le_rfl (by omega) (by omega),
          lauUnidx_mkE (by omega) (by omega) le_rfl (by omega) (by omega),
          lau_odd_edge_sum P.k P.n P.k (P.rH j) (by omega) (by omega)]
      have h1 : P.n + 2 * P.rH j - 2 + 2 = P.n + 2 * P.rH j := by omega
      calc (P.n + 2 * P.rH j - 2) * P.k + 2 * P.k = (P.n + 2 * P.rH j - 2 + 2) * P.k := by ring
        _ = (P.n + 2 * P.rH j) * P.k := by rw [h1]
  have hsum_all_z : ((c2StarG P hℓ (c2StarPerm P hℓ)).he eTerm +
      (∑ e ∈ pathEdges, (c2StarG P hℓ (c2StarPerm P hℓ)).he e + ∑ e ∈ inits, (c2StarG P hℓ (c2StarPerm P hℓ)).he e) : ℤ) =
      (2 * (P.n : ℤ) + 2 * (P.rH j : ℤ) - 1) * (P.k : ℤ) + (c2StarSHub P.d ℓ j : ℤ) -
        (if j = 0 then ((P.q * c2StepCut P.useAlt P.k P.u : ℕ) : ℤ) else 0) * (P.k : ℤ) := by
    have hq_le : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
    have hnat : (c2StarG P hℓ (c2StarPerm P hℓ)).he eTerm + ∑ e ∈ inits, (c2StarG P hℓ (c2StarPerm P hℓ)).he e +
        ∑ e ∈ pathEdges, (c2StarG P hℓ (c2StarPerm P hℓ)).he e =
        (2 * P.n + 2 * P.rH j - 1) * P.k + c2StarSHub P.d ℓ j - (if j = 0 then P.q * c2StepCut P.useAlt P.k P.u * P.k else 0) := by
      have hmul_eq : (P.n - 1) * P.k + (P.n + 2 * P.rH j) * P.k = (2 * P.n + 2 * P.rH j - 1) * P.k := by
        rw [← Nat.add_mul]; congr 1; omega
      have hq_k : P.q * c2StepCut P.useAlt P.k P.u * P.k ≤ (P.n - 1) * P.k := Nat.mul_le_mul_right _ (by omega)
      rw [hsum_eterm_inits, hsum_path]; split_ifs <;> omega
    have hsub_ok : (if j = 0 then P.q * c2StepCut P.useAlt P.k P.u * P.k else 0) ≤
        (2 * P.n + 2 * P.rH j - 1) * P.k + c2StarSHub P.d ℓ j := by
      split_ifs
      · have := Nat.mul_le_mul_right P.k (show P.q * c2StepCut P.useAlt P.k P.u ≤ 2 * P.n + 2 * P.rH j - 1 by omega); omega
      · exact Nat.zero_le _
    split_ifs at hnat hsub_ok ⊢
    · zify [hsub_ok, show 1 ≤ 2 * P.n + 2 * P.rH j by omega] at hnat; push_cast at hnat ⊢; linarith
    · rw [Nat.sub_zero] at hnat; zify [show 1 ≤ 2 * P.n + 2 * P.rH j by omega] at hnat; push_cast at hnat ⊢; linarith
  set prev := (j + P.d - 1) % P.d
  have hprev : prev < P.d := Nat.mod_lt _ (by omega)
  have hhv : (c2StarG P hℓ (c2StarPerm P hℓ)).hv
      (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj)) =
      lauVLab P.k P.n (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).1
        (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).2 := by
    change lauVLab P.k P.n (lauUnidx P.k P.n P.d (c2StarPerm P hℓ _).val).1 (lauUnidx P.k P.n P.d (c2StarPerm P hℓ _).val).2 = _
    rw [c2StarPerm_loopB_hub P hℓ hj]
    dsimp only [mkLauV]
    have hu_h := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk)
      (i := (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).1)
      (pos := (c2StarLoopBSegCoord P prev (c2StarLoopBSegLen P prev - 1)).2)
      (c2StarLoopBSeg_vp P hℓ hprev (by have := c2StarLoopBSegLen_ge_2 P hprev; omega))
    rw [hu_h]
  rw [hhv]; push_cast; rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_all_z]
  split_ifs <;> push_cast <;> ring

private theorem hub_prev_next {d j : ℕ} (hd : 1 ≤ d) (hj : j < d) :
    ((j + d - 1) % d + 1) % d = j := by
  by_cases h0 : j = 0
  · subst h0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
        Nat.sub_add_cancel hd, Nat.mod_self]
  · have : j + d - 1 = (j - 1) + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - 1 < d),
        Nat.sub_add_cancel (by omega : 1 ≤ j), Nat.mod_eq_of_lt hj]

private theorem c2StarG_weightOf_hub_odd {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (hua : P.useAlt = false) {j : ℕ} (hj : j < P.d) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x =
      if P.isW3 j then c2StarW3 P else c2StarW1 P := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hd_pos := P.hd_pos
  have hbase := c2StarG_weightOf_hub_base P hℓ hj
  set prev := (j + P.d - 1) % P.d
  have hprev : prev < P.d := Nat.mod_lt _ (by omega)
  have hnext : (prev + 1) % P.d = j := hub_prev_next hd_pos hj
  have hseg := P.hseg_id prev hprev
  have hnseg := P.hn_seg prev hprev
  have hL_lo := P.hL_lo prev hprev
  have hplen := c2StarLoopBSegLen_ge_2 P hprev
  have hlast_pos : 1 ≤ c2StarLoopBSegLen P prev - 1 := by omega
  have hlast_b := c2StarLoopB_r_lt_top P hℓ hprev hlast_pos (by omega)
  dsimp only at hseg hnseg
  rw [hnext] at hseg hnseg
  simp only [hua, ite_true] at hseg hnseg hL_lo
  apply Int.natCast_inj.mp
  rw [hbase, P.hisW3_all_odd hua j hj]; simp only [ite_true]
  unfold c2StarW3 lauW1; rw [hua]; simp only [ite_true]
  set Li := P.LBase prev + P.wOf prev * P.k
  have hlen_eq : c2StarLoopBSegLen P prev = Li := by unfold c2StarLoopBSegLen; simp only [hua, ite_true, Li]
  have hcoord_l : c2StarLoopBSegCoord P prev (Li - 1) =
      ((c2WalkOdd P.h (Li - 1) P.k).1, 2 * (P.rH prev + (Li - 1) * P.u + (c2WalkOdd P.h (Li - 1) P.k).2) - 1) := by
    unfold c2StarLoopBSegCoord; simp only [ite_eq_right (by rw [hlen_eq] at hlast_pos; omega : Li - 1 ≠ 0), hua, ite_true]
  have hwa := c2WalkOdd_add_mul_k P.h (P.LBase prev - 1) (P.wOf prev) P.k (by omega) (by omega)
  rw [← hk_odd, show P.LBase prev - 1 + P.wOf prev * P.k = Li - 1 by omega] at hwa
  have hp_eq : (c2WalkOdd P.h (Li - 1) P.k).1 = (c2WalkOdd P.h (P.LBase prev - 1) P.k).1 := by rw [hwa]
  have hlo_l : 1 ≤ P.rH prev + (Li - 1) * P.u + (c2WalkOdd P.h (Li - 1) P.k).2 := by
    rw [hlen_eq] at hlast_pos; nlinarith only [hlast_pos, hu]
  have hhi_l : P.rH prev + (Li - 1) * P.u + (c2WalkOdd P.h (Li - 1) P.k).2 ≤ P.n - 1 := by
    rw [hlen_eq, hcoord_l] at hlast_b; unfold c2StarRTop at hlast_b; omega
  rw [hlen_eq, hcoord_l, lauVLab_odd P.k P.n _ _ hlo_l hhi_l]
  have hs_l : 2 * (c2WalkOdd P.h (Li - 1) P.k).1 ≤ (4 * P.n - 2 * (P.rH prev + (Li - 1) * P.u + (c2WalkOdd P.h (Li - 1) P.k).2) - 1) * P.k + 1 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (P.rH prev + (Li - 1) * P.u + (c2WalkOdd P.h (Li - 1) P.k).2) - 1 by omega)
    have hwb := c2WalkOdd_bounds P.h (Li - 1) P.k (by omega) (by omega); nlinarith only [this, hwb.2, hk_odd]
  have hsub0_l : 2 * (P.rH prev + (Li - 1) * P.u + (c2WalkOdd P.h (Li - 1) P.k).2) ≤ 4 * P.n := by omega
  have hsub1_l : 1 ≤ 4 * P.n - 2 * (P.rH prev + (Li - 1) * P.u + (c2WalkOdd P.h (Li - 1) P.k).2) := by omega
  zify [hs_l, hsub1_l, hsub0_l, show 1 ≤ Li by omega]
  rw [hp_eq]
  have h5n3 : ((5 * P.n - 3 : ℕ) : ℤ) = 5 * (P.n : ℤ) - 3 := by omega
  have hseg1' : 2 * ((c2WalkOdd P.h (P.LBase prev - 1) P.k).1 : ℤ) + 1 + P.cSeg prev * (P.k : ℤ) = (c2StarSHub P.d ℓ j : ℤ) := hseg.1
  have hnseg' : 2 * (P.rH prev : ℤ) + 2 * (Li : ℤ) * (P.u : ℤ) + 2 * ((c2WalkOdd P.h (Li - 1) P.k).2 : ℤ) - P.cSeg prev +
      (if j = 0 then ((P.q * c2StepCut false P.k P.u : ℕ) : ℤ) else 0) = (P.n : ℤ) + 2 * (P.rH j : ℤ) := hnseg
  rw [h5n3]
  have h2r : 2 * (P.rH j : ℤ) = 2 * (P.rH prev : ℤ) + 2 * (Li : ℤ) * (P.u : ℤ) + 2 * ((c2WalkOdd P.h (Li - 1) P.k).2 : ℤ) - P.cSeg prev +
      (if j = 0 then ((P.q * c2StepCut false P.k P.u : ℕ) : ℤ) else 0) - (P.n : ℤ) := by linarith [hnseg']
  have hq_e : (if j = 0 then ((P.q * c2StepCut false P.k P.u : ℕ) : ℤ) else 0) =
      (if (j : ℤ) = 0 then (P.q : ℤ) * (c2StepCut false P.k P.u : ℤ) else 0) := by
    by_cases h0 : j = 0 <;> simp [h0]
  rw [← hseg1', h2r, hq_e]; ring

private theorem c2StarG_weightOf_hub_alt_eb0 {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (hua : P.useAlt = true) {j : ℕ} (hj : j < P.d)
    (heb0 : c2StarEb (P.isW3 j) (c2StarSHub P.d ℓ j) = 0) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x =
      if P.isW3 j then c2StarW3 P else c2StarW1 P := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hd_pos := P.hd_pos
  have hbase := c2StarG_weightOf_hub_base P hℓ hj
  set prev := (j + P.d - 1) % P.d
  have hprev : prev < P.d := Nat.mod_lt _ (by omega)
  have hnext : (prev + 1) % P.d = j := hub_prev_next hd_pos hj
  have hseg := P.hseg_id prev hprev
  have hnseg := P.hn_seg prev hprev
  have hL_lo := P.hL_lo prev hprev
  have hplen := c2StarLoopBSegLen_ge_2 P hprev
  have hlast_pos : 1 ≤ c2StarLoopBSegLen P prev - 1 := by omega
  have hlast_b := c2StarLoopB_r_lt_top P hℓ hprev hlast_pos (by omega)
  dsimp only at hseg hnseg
  rw [hnext] at hseg hnseg
  simp only [hua, Bool.true_eq_false, ite_false] at hseg hnseg hL_lo
  set Li := P.LBase prev + P.wOf prev * P.k
  set ue := c2StarUe (P.isW3 j)
  have hlen_eq : c2StarLoopBSegLen P prev = 2 * Li + 1 := by
    unfold c2StarLoopBSegLen; simp only [hua, Bool.true_eq_false, ite_false]; rw [hnext, heb0]; omega
  have hidx_last : c2StarLoopBSegLen P prev - 1 = 2 * Li := by omega
  have hcoord_l : c2StarLoopBSegCoord P prev (2 * Li) =
      ((c2WalkAlt P.h Li P.k).1, 2 * (P.rH prev + 2 * Li * P.u - (c2WalkAlt P.h Li P.k).2) - 1) := by
    unfold c2StarLoopBSegCoord; simp only [hua, Bool.true_eq_false, ite_false]
    rw [ite_eq_right (by omega : 2 * Li ≠ 0), ite_eq_left (by omega : (2 * Li) % 2 = 0),
        show (2 * Li) / 2 = Li by omega]
  have hwa := c2WalkAlt_add_mul_k P.h (P.LBase prev) (P.wOf prev) P.k (by omega) (by omega)
  rw [← hk_odd, show P.LBase prev + P.wOf prev * P.k = Li by rfl] at hwa
  have hp_eq : (c2WalkAlt P.h Li P.k).1 = (c2WalkAlt P.h (P.LBase prev) P.k).1 := by rw [hwa]
  have hD_le := c2WalkAlt_D_le P.h Li P.k
  have hsub_l : (c2WalkAlt P.h Li P.k).2 ≤ 2 * Li * P.u := by nlinarith only [hD_le, hu, show 1 ≤ Li by omega]
  have hlo_l : 1 ≤ P.rH prev + 2 * Li * P.u - (c2WalkAlt P.h Li P.k).2 := by
    have : (c2WalkAlt P.h Li P.k).2 < 2 * Li * P.u := by nlinarith only [hD_le, hu, show 1 ≤ Li by omega]
    omega
  have hhi_l : P.rH prev + 2 * Li * P.u - (c2WalkAlt P.h Li P.k).2 ≤ P.n - 1 := by
    rw [hidx_last, hcoord_l] at hlast_b; unfold c2StarRTop at hlast_b; omega
  apply Int.natCast_inj.mp
  rw [hbase, hidx_last, hcoord_l, lauVLab_odd P.k P.n _ _ hlo_l hhi_l]
  have hs_l : 2 * (c2WalkAlt P.h Li P.k).1 ≤ (4 * P.n - 2 * (P.rH prev + 2 * Li * P.u - (c2WalkAlt P.h Li P.k).2) - 1) * P.k + 1 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (P.rH prev + 2 * Li * P.u - (c2WalkAlt P.h Li P.k).2) - 1 by omega)
    have hwb := c2WalkAlt_bounds P.h Li P.k (by omega) (by omega); nlinarith only [this, hwb.2, hk_odd]
  have hsub0_l : 2 * (P.rH prev + 2 * Li * P.u - (c2WalkAlt P.h Li P.k).2) ≤ 4 * P.n := by omega
  have hsub1_l : 1 ≤ 4 * P.n - 2 * (P.rH prev + 2 * Li * P.u - (c2WalkAlt P.h Li P.k).2) := by omega
  zify [hs_l, hsub1_l, hsub0_l, hsub_l, show (c2WalkAlt P.h Li P.k).2 ≤ P.rH prev + 2 * Li * P.u by omega]
  rw [hp_eq, hua]
  have h5n3 : ((5 * P.n - 3 : ℕ) : ℤ) = 5 * (P.n : ℤ) - 3 := by omega
  have hseg1' : 2 * ((c2WalkAlt P.h (P.LBase prev) P.k).1 : ℤ) + (ue : ℤ) + P.cSeg prev * (P.k : ℤ) = (c2StarSHub P.d ℓ j : ℤ) := by
    simpa [heb0, ue] using hseg.1
  have hnseg' : 2 * (P.rH prev : ℤ) + (4 * (Li : ℤ) + 2 * (ue : ℤ)) * (P.u : ℤ) -
      2 * ((c2WalkAlt P.h Li P.k).2 : ℤ) - P.cSeg prev - 1 +
      (if j = 0 then ((P.q * c2StepCut true P.k P.u : ℕ) : ℤ) else 0) = (P.n : ℤ) + 2 * (P.rH j : ℤ) := by
    simpa [heb0, ue] using hnseg
  cases hw3 : P.isW3 j
  · have hue : (ue : ℤ) = 0 := by dsimp only [ue]; simp [c2StarUe, hw3]
    simp only [Bool.false_eq_true, ite_false]; unfold c2StarW1 lauW1
    rw [hue] at hseg1' hnseg'
    have h2r : 2 * (P.rH j : ℤ) = 2 * (P.rH prev : ℤ) + (4 * (Li : ℤ) + 2 * 0) * (P.u : ℤ) -
        2 * ((c2WalkAlt P.h Li P.k).2 : ℤ) - P.cSeg prev - 1 +
        (if j = 0 then ((P.q * c2StepCut true P.k P.u : ℕ) : ℤ) else 0) - (P.n : ℤ) := by linarith [hnseg']
    rw [← hseg1', h2r]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]; rw [h5n3]
    by_cases h0 : j = 0 <;> simp only [h0, Nat.cast_zero, ite_true, ite_false, show ((j : ℤ) = 0) ↔ j = 0 by omega] <;> ring
  · have hue : (ue : ℤ) = 1 := by dsimp only [ue]; simp [c2StarUe, hw3]
    simp only [ite_true]; unfold c2StarW3 lauW1; rw [hua]; simp only [Bool.true_eq_false, ite_false]
    rw [hue] at hseg1' hnseg'
    have h2r : 2 * (P.rH j : ℤ) = 2 * (P.rH prev : ℤ) + (4 * (Li : ℤ) + 2 * 1) * (P.u : ℤ) -
        2 * ((c2WalkAlt P.h Li P.k).2 : ℤ) - P.cSeg prev - 1 +
        (if j = 0 then ((P.q * c2StepCut true P.k P.u : ℕ) : ℤ) else 0) - (P.n : ℤ) := by linarith [hnseg']
    rw [← hseg1', h2r]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; rw [h5n3]
    by_cases h0 : j = 0 <;> simp only [h0, Nat.cast_zero, ite_true, ite_false, show ((j : ℤ) = 0) ↔ j = 0 by omega] <;> ring

private theorem c2StarG_weightOf_hub_alt_eb1 {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (hua : P.useAlt = true) {j : ℕ} (hj : j < P.d)
    (heb1 : c2StarEb (P.isW3 j) (c2StarSHub P.d ℓ j) = 1) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x =
      if P.isW3 j then c2StarW3 P else c2StarW1 P := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hd_pos := P.hd_pos
  have hbase := c2StarG_weightOf_hub_base P hℓ hj
  set prev := (j + P.d - 1) % P.d
  have hprev : prev < P.d := Nat.mod_lt _ (by omega)
  have hnext : (prev + 1) % P.d = j := hub_prev_next hd_pos hj
  have hseg := P.hseg_id prev hprev
  have hnseg := P.hn_seg prev hprev
  have hL_lo := P.hL_lo prev hprev
  have hplen := c2StarLoopBSegLen_ge_2 P hprev
  have hlast_pos : 1 ≤ c2StarLoopBSegLen P prev - 1 := by omega
  have hlast_b := c2StarLoopB_r_lt_top P hℓ hprev hlast_pos (by omega)
  dsimp only at hseg hnseg
  rw [hnext] at hseg hnseg
  simp only [hua, Bool.true_eq_false, ite_false] at hseg hnseg hL_lo
  set Li := P.LBase prev + P.wOf prev * P.k
  set ue := c2StarUe (P.isW3 j)
  have hlen_eq : c2StarLoopBSegLen P prev = 2 * Li := by
    unfold c2StarLoopBSegLen; simp only [hua, Bool.true_eq_false, ite_false]; rw [hnext, heb1]; omega
  have hidx_last : c2StarLoopBSegLen P prev - 1 = 2 * Li - 1 := by omega
  have hcoord_l : c2StarLoopBSegCoord P prev (2 * Li - 1) =
      ((c2WalkAlt P.h Li P.k).1, 2 * (P.rH prev + (2 * Li - 1) * P.u - (c2WalkAlt P.h Li P.k).2)) := by
    unfold c2StarLoopBSegCoord; simp only [hua, Bool.true_eq_false, ite_false]
    rw [ite_eq_right (by omega : 2 * Li - 1 ≠ 0), ite_eq_right (by omega : ¬ (2 * Li - 1) % 2 = 0),
        show (2 * Li - 1) / 2 = Li - 1 by omega, show Li - 1 + 1 = Li by omega, show 2 * (Li - 1) + 1 = 2 * Li - 1 by omega]
  have hwa := c2WalkAlt_add_mul_k P.h (P.LBase prev) (P.wOf prev) P.k (by omega) (by omega)
  rw [← hk_odd, show P.LBase prev + P.wOf prev * P.k = Li by rfl] at hwa
  have hp_eq : (c2WalkAlt P.h Li P.k).1 = (c2WalkAlt P.h (P.LBase prev) P.k).1 := by rw [hwa]
  have hD_le := c2WalkAlt_D_le P.h Li P.k
  have h2Li : Li ≤ 2 * Li - 1 := by omega
  have hsub_l : (c2WalkAlt P.h Li P.k).2 ≤ (2 * Li - 1) * P.u := by nlinarith only [hD_le, hu, h2Li, show 1 ≤ Li by omega]
  have hlo_l : 1 ≤ P.rH prev + (2 * Li - 1) * P.u - (c2WalkAlt P.h Li P.k).2 := by
    have : (c2WalkAlt P.h Li P.k).2 < (2 * Li - 1) * P.u := by nlinarith only [hD_le, hu, h2Li, show 1 ≤ Li by omega]
    omega
  have hhi_l : P.rH prev + (2 * Li - 1) * P.u - (c2WalkAlt P.h Li P.k).2 ≤ P.n - 1 := by
    rw [hidx_last, hcoord_l] at hlast_b; unfold c2StarRTop at hlast_b; omega
  apply Int.natCast_inj.mp
  rw [hbase, hidx_last, hcoord_l, lauVLab_even P.k P.n _ _ hlo_l hhi_l]
  have hs_l : 2 * (c2WalkAlt P.h Li P.k).1 ≤ (4 * P.n - 2 * (P.rH prev + (2 * Li - 1) * P.u - (c2WalkAlt P.h Li P.k).2) - 1) * P.k + 2 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (P.rH prev + (2 * Li - 1) * P.u - (c2WalkAlt P.h Li P.k).2) - 1 by omega)
    have hwb := c2WalkAlt_bounds P.h Li P.k (by omega) (by omega); nlinarith only [this, hwb.2, hk_odd]
  have hsub0_l : 2 * (P.rH prev + (2 * Li - 1) * P.u - (c2WalkAlt P.h Li P.k).2) ≤ 4 * P.n := by omega
  have hsub1_l : 1 ≤ 4 * P.n - 2 * (P.rH prev + (2 * Li - 1) * P.u - (c2WalkAlt P.h Li P.k).2) := by omega
  zify [hs_l, hsub1_l, hsub0_l, hsub_l, show (c2WalkAlt P.h Li P.k).2 ≤ P.rH prev + (2 * Li - 1) * P.u by omega, show 1 ≤ 2 * Li by omega]
  rw [hp_eq, hua]
  have h5n3 : ((5 * P.n - 3 : ℕ) : ℤ) = 5 * (P.n : ℤ) - 3 := by omega
  have hseg1' : 2 * ((c2WalkAlt P.h (P.LBase prev) P.k).1 : ℤ) - 1 + (ue : ℤ) + P.cSeg prev * (P.k : ℤ) = (c2StarSHub P.d ℓ j : ℤ) := by
    simpa [heb1, ue] using hseg.1
  have hnseg' : 2 * (P.rH prev : ℤ) + (4 * (Li : ℤ) - 2 + 2 * (ue : ℤ)) * (P.u : ℤ) -
      2 * ((c2WalkAlt P.h Li P.k).2 : ℤ) - P.cSeg prev - 1 +
      (if j = 0 then ((P.q * c2StepCut true P.k P.u : ℕ) : ℤ) else 0) = (P.n : ℤ) + 2 * (P.rH j : ℤ) := by
    simpa [heb1, ue] using hnseg
  cases hw3 : P.isW3 j
  · have hue : (ue : ℤ) = 0 := by dsimp only [ue]; simp [c2StarUe, hw3]
    simp only [Bool.false_eq_true, ite_false]; unfold c2StarW1 lauW1
    rw [hue] at hseg1' hnseg'
    have h2r : 2 * (P.rH j : ℤ) = 2 * (P.rH prev : ℤ) + (4 * (Li : ℤ) - 2 + 2 * 0) * (P.u : ℤ) -
        2 * ((c2WalkAlt P.h Li P.k).2 : ℤ) - P.cSeg prev - 1 +
        (if j = 0 then ((P.q * c2StepCut true P.k P.u : ℕ) : ℤ) else 0) - (P.n : ℤ) := by linarith [hnseg']
    rw [← hseg1', h2r]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]; rw [h5n3]
    by_cases h0 : j = 0 <;> simp only [h0, Nat.cast_zero, ite_true, ite_false, show ((j : ℤ) = 0) ↔ j = 0 by omega] <;> ring
  · have hue : (ue : ℤ) = 1 := by dsimp only [ue]; simp [c2StarUe, hw3]
    simp only [ite_true]; unfold c2StarW3 lauW1; rw [hua]; simp only [Bool.true_eq_false, ite_false]
    rw [hue] at hseg1' hnseg'
    have h2r : 2 * (P.rH j : ℤ) = 2 * (P.rH prev : ℤ) + (4 * (Li : ℤ) - 2 + 2 * 1) * (P.u : ℤ) -
        2 * ((c2WalkAlt P.h Li P.k).2 : ℤ) - P.cSeg prev - 1 +
        (if j = 0 then ((P.q * c2StepCut true P.k P.u : ℕ) : ℤ) else 0) - (P.n : ℤ) := by linarith [hnseg']
    rw [← hseg1', h2r]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; rw [h5n3]
    by_cases h0 : j = 0 <;> simp only [h0, Nat.cast_zero, ite_true, ite_false, show ((j : ℤ) = 0) ↔ j = 0 by omega] <;> ring

/-- Every hub `j < P.d` has weight `if P.isW3 j then c2StarW3 P else c2StarW1 P`. -/
theorem c2StarG_weightOf_hub {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {j : ℕ} (hj : j < P.d) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x =
      if P.isW3 j then c2StarW3 P else c2StarW1 P := by
  cases hua : P.useAlt
  · exact c2StarG_weightOf_hub_odd P hℓ hua hj
  · have heb_le : c2StarEb (P.isW3 j) (c2StarSHub P.d ℓ j) ≤ 1 := by unfold c2StarEb; split_ifs <;> omega
    by_cases heb0 : c2StarEb (P.isW3 j) (c2StarSHub P.d ℓ j) = 0
    · exact c2StarG_weightOf_hub_alt_eb0 P hℓ hua hj heb0
    · exact c2StarG_weightOf_hub_alt_eb1 P hℓ hua hj (by omega)

/-- Every vertex outside `loopA ∪ loopB` has weight `W1` if leaf or odd `pos`, else `W2`. -/
theorem c2StarG_weightOf_outside {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i pos : ℕ} (vp : LauVertProp P.k P.n P.d (i, pos))
    (hnotA : ∀ a : Fin P.q, mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ)) i pos vp ∉ c2StarLoopACycle P hℓ a)
    (hnotB : mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ)) i pos vp ∉ c2StarLoopB P hℓ) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) i pos vp
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x =
      if pos % 2 = 1 then c2StarW1 P else c2StarW2 P := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hfix := c2StarPerm_outside P hℓ hnotA hnotB
  have hnot_hub : ∀ j < P.d, c2StarHubKey P j ≠ (i, pos) := by
    intro j hj heq; apply hnotB
    have hget := c2StarLoopB_getElem_eq P hℓ hj (by have := c2StarLoopBSegLen_ge_2 P hj; omega : 0 < c2StarLoopBSegLen P j)
    have hx_eq : mkLauV (by omega) (Nat.le_of_lt hdk) i pos vp =
        (c2StarLoopB P hℓ)[c2StarLoopBOff P j + 0]'(by rw [c2StarLoopB_length P hℓ]; exact c2StarLoopBOff_lt P hj (by have := c2StarLoopBSegLen_ge_2 P hj; omega)) := by
      rw [hget]; apply Fin.ext; change lauIdx P.k P.n P.d i pos = lauIdx P.k P.n P.d (c2StarHubKey P j).1 (c2StarHubKey P j).2; rw [heq]
    rw [hx_eq]; exact List.getElem_mem _
  have hnot_cut : ¬ (i = 1 ∧ ∃ a < P.q, pos = 2 * c2StarRTop P (a + 1) - 1) := by
    rintro ⟨hi1, a, ha, hpos⟩; apply hnotA ⟨a, ha⟩
    rw [c2StarLoopACycle, List.mem_ofFn]
    refine ⟨⟨0, by unfold c2StarLoopALen; have := c2Star_k_ge_3 P hℓ; split_ifs <;> omega⟩, ?_⟩
    apply Fin.ext
    have hc0 : c2StarLoopACoord P a 0 = (1, 2 * c2StarRTop P (a + 1) - 1) := by
      unfold c2StarLoopACoord; cases P.useAlt <;> simp [c2WalkOdd, c2WalkAlt]
    change lauIdx P.k P.n P.d (c2StarLoopACoord P a 0).1 (c2StarLoopACoord P a 0).2 = lauIdx P.k P.n P.d i pos
    rw [hc0, hi1, hpos]
  by_cases hleaf : P.d + 1 ≤ i ∧ i ≤ P.d + ℓ ∧ pos = 2 * P.n - 1
  · rcases hleaf with ⟨hi1, hi2, hpos⟩
    have hpo : pos % 2 = 1 := by omega
    rw [ite_eq_left hpo]
    have hinc := c2StarG_leaf_inc P hℓ (c2StarPerm P hℓ) i hi1 hi2
    have hik : i ≤ P.k := by rw [P.hk_eq]; unfold c2K; omega
    have hx_eq : mkLauV (by omega) (Nat.le_of_lt hdk) i pos vp =
        mkLauV (by omega) (Nat.le_of_lt hdk) i (2 * P.n - 1)
          (c2Star_vp P hℓ i (2 * P.n - 1) (by omega) hik (by omega) (by rw [ite_eq_right (by omega)])) :=
      Fin.ext (by change lauIdx P.k P.n P.d i pos = lauIdx P.k P.n P.d i (2 * P.n - 1); rw [hpos])
    rw [hx_eq, weightOf_eq_of_mem_iff _ _ {lauMkE i (2 * P.n - 1) (by omega) hik (by omega) le_rfl}
      (fun e => by simpa [Finset.mem_singleton] using hinc e), Finset.sum_singleton]
    have hhv : (c2StarG P hℓ (c2StarPerm P hℓ)).hv
        (mkLauV (by omega) (Nat.le_of_lt hdk) i (2 * P.n - 1)
          (c2Star_vp P hℓ i (2 * P.n - 1) (by omega) hik (by omega) (by rw [ite_eq_right (by omega)]))) =
        lauVLab P.k P.n i (2 * P.n - 1) := by
      change lauVLab P.k P.n (lauUnidx P.k P.n P.d (c2StarPerm P hℓ _).val).1 (lauUnidx P.k P.n P.d (c2StarPerm P hℓ _).val).2 = _
      rw [← hx_eq, hfix]; dsimp only [mkLauV]
      have hu_m := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := i) (pos := pos) vp
      rw [hu_m, hpos]
    have hhe : (c2StarG P hℓ (c2StarPerm P hℓ)).he (lauMkE i (2 * P.n - 1) (by omega) hik (by omega) le_rfl) =
        lauELab P.k P.n i (2 * P.n - 1) := by
      change lauELab P.k P.n (lauEUnidx P.k P.n _).1 (lauEUnidx P.k P.n _).2 = _
      rw [lauUnidx_mkE (by omega) (by omega) hik (show 1 ≤ 2 * P.n - 1 by omega) le_rfl]
    rw [hhv, hhe]; exact lau_term_weight_eq P.k P.n i (by omega) hik (by omega)
  · have hrw := c2StarG_reg_weight P hℓ (c2StarPerm P hℓ) i pos vp hnot_hub hnot_cut hleaf
    dsimp only at hrw
    rw [hfix] at hrw; dsimp only [mkLauV] at hrw
    have hu_m := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := i) (pos := pos) vp
    rw [hu_m] at hrw
    apply Int.natCast_inj.mp; dsimp only [mkLauV]; rw [hrw]; dsimp only; split_ifs <;> omega

end FA1D
