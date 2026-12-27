import Case2B0

namespace FA1D

/-! ### Exact incidence lemmas for `c2StarG` -/

theorem c2StarG_hub_inc {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d)))
    (j : ℕ) (hj : j < P.d) :
    let G := c2StarG P hℓ σ
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let hk := c2StarHubKey P j
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) hk.1 hk.2 (c2Star_hubKey_vp P hℓ hj)
    let eTerm : Fin (lauEdgeCount P.k P.n) :=
      if j = 0 then
        have htop_b : 1 ≤ 2 * c2StarRTop P P.q - 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ 2 * P.n - 1 := by
          have := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl; unfold c2StarRTop at this ⊢; omega
        lauMkE 1 (2 * c2StarRTop P P.q - 1) (by omega) (by omega) htop_b.1 htop_b.2
      else
        lauMkE (j + 1) (2 * P.n - 1) (by omega) (by omega) (by omega) le_rfl
    let inits : Finset (Fin (lauEdgeCount P.k P.n)) :=
      ((Finset.Icc 1 P.k).filter (fun a => c2StarInitHub P.d ℓ a = j)).attach.image
        (fun a =>
          have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1
          lauMkE (k := P.k) a.val 1 ha.1 ha.2 (by omega) (by omega))
    let pathEdges : Finset (Fin (lauEdgeCount P.k P.n)) :=
      if ht : j = 0 ∧ P.tTerm = 1 then
        {lauMkE P.k (2 * P.n - 1) (by omega) le_rfl (by omega) le_rfl}
      else
        have hr2 := c2Star_rH_pos P hj ht
        have hrlt := c2Star_rH_lt_top P hℓ hj (Nat.zero_le P.q)
        {lauMkE P.k (2 * P.rH j - 1) (by omega) le_rfl (by omega) (by unfold c2StarRTop at hrlt; simp at hrlt; omega),
         lauMkE P.k (2 * P.rH j) (by omega) le_rfl (by omega) (by unfold c2StarRTop at hrlt; simp at hrlt; omega)}
    ∀ e : Fin (lauEdgeCount P.k P.n), (G.eu e = x ∨ G.ev e = x) ↔ e ∈ (insert eTerm (pathEdges ∪ inits)) := by
  dsimp only
  intro e
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hst := c2Star_step_ge P hℓ
  have he := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
  have hrlt := c2Star_rH_lt_top P hℓ hj (Nat.zero_le P.q)
  unfold c2StarRTop at hrlt; simp at hrlt
  have hq_lt : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
  have hmk : ∀ {i epos : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ P.k) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * P.n - 1),
      (lauEUnidx P.k P.n e.val).1 = i → (lauEUnidx P.k P.n e.val).2 = epos →
      e = lauMkE i epos hi1 hi2 he1 he2 :=
    fun hi1 hi2 he1 he2 h1 h2 => lauMkE_eq (by omega) e hi1 hi2 he1 he2 h1 h2
  change ((c2StarG P hℓ σ).eu e = _ ∨ (c2StarG P hℓ σ).ev e = _) ↔ _
  rw [show c2StarG P hℓ σ = lauBuildGraph _ _ _ _ _ _ _ _ _ from rfl, lauBuildGraph_eu_iff, lauBuildGraph_ev_iff]
  constructor
  · rintro (hu | hv)
    · unfold c2StarEUCoord at hu; dsimp only at hu
      split_ifs at hu with he1
      · have hj_eq : c2StarInitHub P.d ℓ (lauEUnidx P.k P.n e.val).1 = j :=
          c2Star_hubKey_inj P hℓ (c2StarInitHub_lt P.hd_pos) hj hu
        refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        rw [Finset.mem_image]
        exact ⟨⟨(lauEUnidx P.k P.n e.val).1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he.1, he.2.1⟩, hj_eq⟩⟩,
          Finset.mem_attach _ _, (hmk he.1 he.2.1 (by omega) (by omega) rfl he1).symm⟩
      · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
        by_cases ht : j = 0 ∧ P.tTerm = 1
        · exfalso
          simp only [c2StarHubKey, ht, and_self, ite_true] at hu
          have := congrArg Prod.snd hu; dsimp only at this; omega
        · simp only [c2StarHubKey, ht, ite_false] at hu
          have h1 := congrArg Prod.fst hu; have h2 := congrArg Prod.snd hu; dsimp only at h1 h2
          have hr2 := c2Star_rH_pos P hj ht
          rw [dite_eq_right ht, Finset.mem_insert, Finset.mem_singleton]
          right
          exact hmk (by omega) le_rfl (by omega) (by omega) h1 (by omega)
    · unfold c2StarEVCoord at hv; dsimp only at hv
      split_ifs at hv with hcut ha hdisc
      · obtain ⟨a, ha_le, hpeq⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hcut
        have hidx := c2Star_cut_idx P hℓ ha_le
        have hf := congrArg Prod.fst hv; dsimp only at hf
        unfold c2StarHubKey at hf; split_ifs at hf <;> omega
      · have hj0 : j = 0 := c2Star_hubKey_inj P hℓ hj (by omega) hv.symm
        obtain ⟨a, ha_le, hpeq⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hcut
        have hidx := c2Star_cut_idx P hℓ ha_le
        have ha_eq : a = P.q := by rw [congrArg Prod.snd hpeq, hidx] at ha; omega
        subst ha_eq
        refine Finset.mem_insert.mpr (Or.inl ?_)
        rw [ite_eq_left hj0]
        exact hmk (by omega) (by omega) (by unfold c2StarRTop; omega) (by unfold c2StarRTop; omega)
          (congrArg Prod.fst hpeq) (congrArg Prod.snd hpeq)
      · have hj_eq : (lauEUnidx P.k P.n e.val).1 - 1 = j :=
          c2Star_hubKey_inj P hℓ (by omega) hj hv
        have hj_ne0 : j ≠ 0 := by omega
        refine Finset.mem_insert.mpr (Or.inl ?_)
        rw [ite_eq_right hj_ne0]
        exact hmk (by omega) (by omega) (by omega) le_rfl (by omega) hdisc.1
      · by_cases ht : j = 0 ∧ P.tTerm = 1
        · simp only [c2StarHubKey, ht, and_self, ite_true] at hv
          refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
          rw [dite_eq_left ht, Finset.mem_singleton]
          exact hmk (by omega) le_rfl (by omega) le_rfl (congrArg Prod.fst hv) (congrArg Prod.snd hv)
        · simp only [c2StarHubKey, ht, ite_false] at hv
          have hr2 := c2Star_rH_pos P hj ht
          refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
          rw [dite_eq_right ht, Finset.mem_insert, Finset.mem_singleton]
          left
          exact hmk (by omega) le_rfl (by omega) (by omega) (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  · intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · right
      by_cases h0 : j = 0
      · subst h0
        rw [ite_eq_left rfl]
        have htop_b : 1 ≤ 2 * c2StarRTop P P.q - 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ 2 * P.n - 1 := by
          have := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl; unfold c2StarRTop at this ⊢; omega
        have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (show 1 ≤ 1 by omega) (by omega) htop_b.1 htop_b.2
        have hcut : c2StarIsCut P (1, 2 * c2StarRTop P P.q - 1) = true :=
          (c2Star_isCut_iff P hℓ htop_b.2).mpr ⟨P.q, le_rfl, rfl⟩
        unfold c2StarEVCoord; dsimp only; rw [hu, ite_eq_left hcut, c2Star_cut_idx P hℓ le_rfl, ite_eq_right (by omega)]
      · rw [ite_eq_right h0]
        have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (show 1 ≤ j + 1 by omega) (by omega) (by omega : 1 ≤ 2 * P.n - 1) le_rfl
        have hnc : c2StarIsCut P (j + 1, 2 * P.n - 1) = false := by
          unfold c2StarIsCut; simp [h0]
        unfold c2StarEVCoord; dsimp only
        rw [hu, hnc, ite_eq_right (by decide : false ≠ true), ite_eq_left ⟨rfl, by omega, by omega⟩]
        simp
    · rcases Finset.mem_union.mp hmem with hp | hi
      · by_cases ht : j = 0 ∧ P.tTerm = 1
        · right
          rw [dite_eq_left ht, Finset.mem_singleton] at hp; rw [hp]
          have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (by omega) le_rfl (by omega : 1 ≤ 2 * P.n - 1) le_rfl
          have hnc : c2StarIsCut P (P.k, 2 * P.n - 1) = false := by unfold c2StarIsCut; simp [show P.k ≠ 1 by omega]
          unfold c2StarEVCoord; dsimp only
          rw [hu, hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]
          simp [c2StarHubKey, ht]
        · have hr2 := c2Star_rH_pos P hj ht
          rw [dite_eq_right ht, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · right
            have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (by omega) le_rfl (by omega : 1 ≤ 2 * P.rH j - 1) (by omega)
            have hnc : c2StarIsCut P (P.k, 2 * P.rH j - 1) = false := by unfold c2StarIsCut; simp [show P.k ≠ 1 by omega]
            unfold c2StarEVCoord; dsimp only
            rw [hu, hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]
            simp [c2StarHubKey, ht]
          · left
            have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (by omega) le_rfl (by omega : 1 ≤ 2 * P.rH j) (by omega)
            unfold c2StarEUCoord; dsimp only
            rw [hu, ite_eq_right (by omega)]
            simp [c2StarHubKey, ht]
      · left
        rw [Finset.mem_image] at hi
        obtain ⟨⟨a, ha_mem⟩, _, rfl⟩ := hi
        have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1
        have hia := (Finset.mem_filter.mp ha_mem).2
        have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) ha.1 ha.2 (show 1 ≤ 1 by omega) (by omega)
        unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_left rfl, hia]

theorem c2StarG_cut_inc {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d)))
    (a : ℕ) (ha : a < P.q) :
    let G := c2StarG P hℓ σ
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let hst := c2Star_step_ge P hℓ
    let hlt1 := c2Star_rH_lt_top P hℓ P.hd_pos (show a + 1 ≤ P.q by omega)
    let hlt0 := c2Star_rH_lt_top P hℓ P.hd_pos (show a ≤ P.q by omega)
    let htop_le1 : c2StarRTop P (a + 1) ≤ P.n - 1 := by
      unfold c2StarRTop; have : 1 * c2StepCut P.useAlt P.k P.u ≤ (a + 1) * c2StepCut P.useAlt P.k P.u :=
        Nat.mul_le_mul_right _ (by omega); omega
    let htop_le0 : c2StarRTop P a ≤ P.n := by unfold c2StarRTop; omega
    let vp : LauVertProp P.k P.n P.d (1, 2 * c2StarRTop P (a + 1) - 1) :=
      c2Star_vp P hℓ 1 _ le_rfl (by omega) (by omega) (by split_ifs <;> omega)
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) 1 (2 * c2StarRTop P (a + 1) - 1) vp
    let eA : Fin (lauEdgeCount P.k P.n) := lauMkE 1 (2 * c2StarRTop P a - 1) le_rfl (by omega) (by omega) (by omega)
    let eB : Fin (lauEdgeCount P.k P.n) := lauMkE 1 (2 * c2StarRTop P (a + 1)) le_rfl (by omega) (by omega) (by omega)
    ∀ e : Fin (lauEdgeCount P.k P.n), (G.eu e = x ∨ G.ev e = x) ↔ (e = eA ∨ e = eB) := by
  dsimp only
  intro e
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hst := c2Star_step_ge P hℓ
  have he := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
  have hlt1 := c2Star_rH_lt_top P hℓ P.hd_pos (show a + 1 ≤ P.q by omega)
  have hlt0 := c2Star_rH_lt_top P hℓ P.hd_pos (show a ≤ P.q by omega)
  have htop_le1 : c2StarRTop P (a + 1) ≤ P.n - 1 := by
    unfold c2StarRTop; have : 1 * c2StepCut P.useAlt P.k P.u ≤ (a + 1) * c2StepCut P.useAlt P.k P.u :=
      Nat.mul_le_mul_right _ (by omega); omega
  have htop_le0 : c2StarRTop P a ≤ P.n := by unfold c2StarRTop; omega
  have hnot_hub : ∀ j < P.d, c2StarHubKey P j ≠ (1, 2 * c2StarRTop P (a + 1) - 1) := by
    intro j _ hEq; have := congrArg Prod.fst hEq; unfold c2StarHubKey at this; split_ifs at this <;> omega
  change ((c2StarG P hℓ σ).eu e = _ ∨ (c2StarG P hℓ σ).ev e = _) ↔ _
  rw [show c2StarG P hℓ σ = lauBuildGraph _ _ _ _ _ _ _ _ _ from rfl, lauBuildGraph_eu_iff, lauBuildGraph_ev_iff]
  constructor
  · rintro (hu | hv)
    · unfold c2StarEUCoord at hu; dsimp only at hu
      split_ifs at hu with he1
      · exact absurd hu (hnot_hub _ (c2StarInitHub_lt P.hd_pos))
      · right; have h1 := congrArg Prod.fst hu; have h2 := congrArg Prod.snd hu; dsimp only at h1 h2
        exact lauMkE_eq (by omega) e le_rfl (by omega) (by omega) (by omega) h1 (by omega)
    · unfold c2StarEVCoord at hv; dsimp only at hv
      split_ifs at hv with hcut ha' hdisc
      · obtain ⟨a0, ha0, hpeq⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hcut
        have hidx := c2Star_cut_idx P hℓ ha0
        have hs := congrArg Prod.snd hv; dsimp only at hs
        rw [congrArg Prod.snd hpeq, hidx] at hs ha'
        have ha_eq : a0 = a := by
          unfold c2StarRTop at hs
          have h1 : (a0 + 1) * c2StepCut P.useAlt P.k P.u = (a + 1) * c2StepCut P.useAlt P.k P.u := by
            have := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show a0 + 1 ≤ P.q by omega)
            have := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show a + 1 ≤ P.q by omega)
            have : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
            omega
          have := Nat.eq_of_mul_eq_mul_right (by omega) h1; omega
        subst ha_eq
        left; exact lauMkE_eq (by omega) e le_rfl (by omega) (by omega) (by omega)
          (congrArg Prod.fst hpeq) (congrArg Prod.snd hpeq)
      · exact absurd hv (hnot_hub 0 P.hd_pos)
      · exact absurd hv (hnot_hub _ (by omega))
      · exfalso
        exact hcut ((c2Star_isCut_iff P hℓ he.2.2.2.1).mpr ⟨a + 1, by omega, hv⟩)
  · rintro (rfl | rfl)
    · right
      have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) le_rfl (by omega) (by omega : 1 ≤ 2 * c2StarRTop P a - 1) (by omega)
      have hcut : c2StarIsCut P (1, 2 * c2StarRTop P a - 1) = true :=
        (c2Star_isCut_iff P hℓ (by omega)).mpr ⟨a, by omega, rfl⟩
      unfold c2StarEVCoord; dsimp only; rw [hu, ite_eq_left hcut, c2Star_cut_idx P hℓ (by omega), ite_eq_left ha]
    · left
      have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) le_rfl (by omega) (by omega : 1 ≤ 2 * c2StarRTop P (a + 1)) (by omega)
      unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_right (by omega)]

theorem c2StarG_leaf_inc {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d)))
    (i : ℕ) (hi1 : P.d + 1 ≤ i) (hi2 : i ≤ P.d + ℓ) :
    let G := c2StarG P hℓ σ
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let hik : i ≤ P.k := by rw [P.hk_eq]; unfold c2K; omega
    let vp : LauVertProp P.k P.n P.d (i, 2 * P.n - 1) :=
      c2Star_vp P hℓ i (2 * P.n - 1) (by omega) hik (by omega) (by rw [ite_eq_right (by omega)])
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) i (2 * P.n - 1) vp
    let eT : Fin (lauEdgeCount P.k P.n) := lauMkE i (2 * P.n - 1) (by omega) hik (by omega) le_rfl
    ∀ e : Fin (lauEdgeCount P.k P.n), (G.eu e = x ∨ G.ev e = x) ↔ e = eT := by
  dsimp only
  intro e
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hik : i ≤ P.k := by rw [P.hk_eq]; unfold c2K; omega
  have he := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
  have hnot_hub : ∀ j < P.d, c2StarHubKey P j ≠ (i, 2 * P.n - 1) := by
    intro j hj hEq
    unfold c2StarHubKey at hEq
    split_ifs at hEq with ht
    · have hf := congrArg Prod.fst hEq; dsimp only at hf
      rw [P.hk_eq] at hf; rw [P.ht_eq] at ht; have ht_le : c2TTerm P.d ℓ ≤ 1 := by unfold c2TTerm; split_ifs <;> omega
      unfold c2K at hf; omega
    · have hs := congrArg Prod.snd hEq; dsimp only at hs
      have hlt := c2Star_rH_lt_top P hℓ hj (Nat.zero_le P.q); unfold c2StarRTop at hlt; simp at hlt; omega
  change ((c2StarG P hℓ σ).eu e = _ ∨ (c2StarG P hℓ σ).ev e = _) ↔ _
  rw [show c2StarG P hℓ σ = lauBuildGraph _ _ _ _ _ _ _ _ _ from rfl, lauBuildGraph_eu_iff, lauBuildGraph_ev_iff]
  constructor
  · rintro (hu | hv)
    · exfalso; unfold c2StarEUCoord at hu; dsimp only at hu
      split_ifs at hu with he1
      · exact hnot_hub _ (c2StarInitHub_lt P.hd_pos) hu
      · have := congrArg Prod.snd hu; dsimp only at this; omega
    · unfold c2StarEVCoord at hv; dsimp only at hv
      split_ifs at hv with hcut ha hdisc
      · obtain ⟨a0, ha0, hpeq⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hcut
        have hf := congrArg Prod.fst hv; dsimp only at hf; have := P.hd_pos; omega
      · exact absurd hv (hnot_hub 0 P.hd_pos)
      · exact absurd hv (hnot_hub _ (by omega))
      · exact lauMkE_eq (by omega) e (by omega) hik (by omega) le_rfl (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  · rintro rfl; right
    have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (by omega) hik (by omega : 1 ≤ 2 * P.n - 1) le_rfl
    have hnc : c2StarIsCut P (i, 2 * P.n - 1) = false := by unfold c2StarIsCut; simp [show i ≠ 1 by have := P.hd_pos; omega]
    unfold c2StarEVCoord; dsimp only
    rw [hu, hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]

theorem c2StarG_reg_inc {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d)))
    (i pos : ℕ) (vp : LauVertProp P.k P.n P.d (i, pos))
    (hnot_hub : ∀ j < P.d, c2StarHubKey P j ≠ (i, pos))
    (hnot_cut : ¬ (i = 1 ∧ ∃ a < P.q, pos = 2 * c2StarRTop P (a + 1) - 1))
    (hnot_leaf : ¬ (P.d + 1 ≤ i ∧ i ≤ P.d + ℓ ∧ pos = 2 * P.n - 1)) :
    let G := c2StarG P hℓ σ
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) i pos vp
    let hp_lt : pos < 2 * P.n - 1 := by
      have hp2 := vp.2.2.2; dsimp only at hp2
      split_ifs at hp2 with hle
      · omega
      · by_contra hge
        have heq : pos = 2 * P.n - 1 := by omega
        by_cases htl : i ≤ P.d + ℓ
        · exact hnot_leaf ⟨by omega, htl, heq⟩
        · have hk_t : P.k = P.d + ℓ + P.tTerm := by rw [P.hk_eq, P.ht_eq]; rfl
          have ht_le : P.tTerm ≤ 1 := by rw [P.ht_eq]; unfold c2TTerm; split_ifs <;> omega
          have hik : i = P.k ∧ P.tTerm = 1 := ⟨by have := vp.2.1; omega, by have := vp.2.1; omega⟩
          exact hnot_hub 0 P.hd_pos (by unfold c2StarHubKey; rw [ite_eq_left ⟨rfl, hik.2⟩, hik.1, heq])
    let e1 : Fin (lauEdgeCount P.k P.n) := lauMkE i pos vp.1 vp.2.1 vp.2.2.1 (by omega)
    let e2 : Fin (lauEdgeCount P.k P.n) := lauMkE i (pos + 1) vp.1 vp.2.1 (by omega) (by omega)
    ∀ e : Fin (lauEdgeCount P.k P.n), (G.eu e = x ∨ G.ev e = x) ↔ (e = e1 ∨ e = e2) := by
  dsimp only
  intro e
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have he := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
  have hp_lt : pos < 2 * P.n - 1 := by
    have hp2 := vp.2.2.2; dsimp only at hp2
    split_ifs at hp2 with hle
    · omega
    · by_contra hge
      have heq : pos = 2 * P.n - 1 := by omega
      by_cases htl : i ≤ P.d + ℓ
      · exact hnot_leaf ⟨by omega, htl, heq⟩
      · have hk_t : P.k = P.d + ℓ + P.tTerm := by rw [P.hk_eq, P.ht_eq]; rfl
        have ht_le : P.tTerm ≤ 1 := by rw [P.ht_eq]; unfold c2TTerm; split_ifs <;> omega
        have hik : i = P.k ∧ P.tTerm = 1 := ⟨by have := vp.2.1; omega, by have := vp.2.1; omega⟩
        exact hnot_hub 0 P.hd_pos (by unfold c2StarHubKey; rw [ite_eq_left ⟨rfl, hik.2⟩, hik.1, heq])
  change ((c2StarG P hℓ σ).eu e = _ ∨ (c2StarG P hℓ σ).ev e = _) ↔ _
  rw [show c2StarG P hℓ σ = lauBuildGraph _ _ _ _ _ _ _ _ _ from rfl, lauBuildGraph_eu_iff, lauBuildGraph_ev_iff]
  constructor
  · rintro (hu | hv)
    · unfold c2StarEUCoord at hu; dsimp only at hu
      split_ifs at hu with he1
      · exact absurd hu (hnot_hub _ (c2StarInitHub_lt P.hd_pos))
      · right; have h1 := congrArg Prod.fst hu; have h2 := congrArg Prod.snd hu; dsimp only at h1 h2
        exact lauMkE_eq (by omega) e vp.1 vp.2.1 (by omega) (by omega) h1 (by omega)
    · unfold c2StarEVCoord at hv; dsimp only at hv
      split_ifs at hv with hcut ha hdisc
      · exfalso
        obtain ⟨a0, ha0, hpeq⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hcut
        have hidx := c2Star_cut_idx P hℓ ha0
        rw [congrArg Prod.snd hpeq, hidx] at ha hv
        exact hnot_cut ⟨(congrArg Prod.fst hv).symm, a0, ha, (congrArg Prod.snd hv).symm⟩
      · exact absurd hv (hnot_hub 0 P.hd_pos)
      · exact absurd hv (hnot_hub _ (by omega))
      · left; exact lauMkE_eq (by omega) e vp.1 vp.2.1 vp.2.2.1 (by omega) (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  · rintro (rfl | rfl)
    · right
      have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) vp.1 vp.2.1 vp.2.2.1 (by omega : pos ≤ 2 * P.n - 1)
      have hnc : c2StarIsCut P (i, pos) = false := by
        cases hc : c2StarIsCut P (i, pos)
        · rfl
        · exfalso
          obtain ⟨a0, ha0, hpeq⟩ := (c2Star_isCut_iff P hℓ (by omega : pos ≤ 2 * P.n - 1)).mp hc
          by_cases ha_eq : a0 = 0
          · subst ha_eq; have := congrArg Prod.snd hpeq; simp [c2StarRTop] at this; omega
          · exact hnot_cut ⟨congrArg Prod.fst hpeq, a0 - 1, by omega, by
              have := congrArg Prod.snd hpeq; dsimp only at this; rw [Nat.sub_add_cancel (by omega)]; exact this⟩
      unfold c2StarEVCoord; dsimp only
      rw [hu, hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]
    · left
      have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) vp.1 vp.2.1 (by omega : 1 ≤ pos + 1) (by omega)
      have hp1 : 1 ≤ pos := vp.2.2.1
      unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_right (by omega)]
      rfl

end FA1D