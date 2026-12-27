import CaseUnicyclicB0

namespace FA1D

/-! ### Exact incidence lemmas for `c3BG` -/

private theorem mem_le_sum_nat {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) : a ≤ ∑ x ∈ S, x := by
  rw [← Finset.add_sum_erase S (fun x => x) ha]; omega

theorem c3BG_term_inc {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg) :
    let G := c3BG cfg n hn hn_rH hn_odd
    let x := mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl)
    let eTerm : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE i (2 * n - 1) hi1 hi2 (by omega) le_rfl
    let extra : Finset (Fin (lauEdgeCount (c3B_k cfg) n)) :=
      if h : c3TermPerm cfg.mode i ≠ i then
        let hb := c3TermNext_bounds (c3B_mode_bound cfg) hi1 hi2
        {lauMkE (c3TermNext cfg.mode i) 1 hb.1 hb.2 (by omega) (by omega)}
      else
        ((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i)).attach.image
          (fun a =>
            have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1
            lauMkE (k := c3B_k cfg) a.val 1 ha.1 ha.2 (by omega) (by omega))
    ∀ e : Fin (lauEdgeCount (c3B_k cfg) n), (G.eu e = x ∨ G.ev e = x) ↔ e ∈ insert eTerm extra := by
  dsimp only
  intro e
  have he := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
  rw [lauBuildGraph_eu_iff, lauBuildGraph_ev_iff]
  constructor
  · rintro (hu | hv)
    · rw [Finset.mem_insert]; right
      unfold c3B_eu_coord at hu; dsimp only at hu
      split_ifs at hu with he1 ht hl hh hc hlt
      · have h1 := (Prod.mk.inj hu).1
        have hmb : (cfg.mode = 0) ∨ (cfg.mode = 1 ∧ (lauEUnidx (c3B_k cfg) n e.val).1 ≤ 7) ∨
            (cfg.mode = 2 ∧ (lauEUnidx (c3B_k cfg) n e.val).1 ≤ 11) := by
          rcases c3B_mode_bound cfg with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1', by omega⟩)
          · exact Or.inr (Or.inr ⟨h1', by omega⟩)
        have hnxt := (c3TermTarget_of_next hmb).2
        have hnxt_eq : (lauEUnidx (c3B_k cfg) n e.val).1 = c3TermNext cfg.mode i := by
          rw [← h1]; exact hnxt.symm
        have hcyc_i : c3TermPerm cfg.mode i ≠ i := by
          rw [← h1]; exact c3TermPerm_target_ne ht
        rw [dite_eq_left hcyc_i, Finset.mem_singleton]
        exact c3B_mkE_eq e (by omega) _ _ (by omega) (by omega) hnxt_eq he1
      · have h1 := (Prod.mk.inj hu).1
        have hnot_cyc : ¬ (c3TermPerm cfg.mode i ≠ i) := by
          push Not
          have hx := (cfg.hlt_disj_term _ he.1 he.2.1 hl).2; rwa [h1] at hx
        rw [dite_eq_right hnot_cyc, Finset.mem_image]
        refine ⟨⟨(lauEUnidx (c3B_k cfg) n e.val).1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he.1, he.2.1⟩, h1⟩⟩,
          Finset.mem_attach _ _, (c3B_mkE_eq e (by omega) _ _ (by omega) (by omega) rfl he1).symm⟩
      · have := (Prod.mk.inj hu).2; omega
      · have := (Prod.mk.inj hu).2; omega
      · have h2 := (Prod.mk.inj hu).2
        have hle : ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg ≤
            cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
        have hassoc : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg =
            2 * (((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg) := by ring
        rw [hassoc] at h2; omega
      · have := (Prod.mk.inj hu).2; omega
      · have := (Prod.mk.inj hu).2; omega
    · simp only [Finset.mem_insert]; left
      unfold c3B_ev_coord at hv
      apply Fin.ext
      change e.val = lauEIdx (c3B_k cfg) n i (2 * n - 1)
      rw [← he.2.2.2.2, hv]
  · intro hm
    rw [Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · right
      unfold c3B_ev_coord
      exact lauUnidx_mkE (by omega : 1 ≤ n) hi1 hi2 (by omega) le_rfl
    · left
      by_cases hcyc : c3TermPerm cfg.mode i ≠ i
      · rw [dite_eq_left hcyc, Finset.mem_singleton] at hm
        rw [hm]
        have hb := c3TermNext_bounds (c3B_mode_bound cfg) hi1 hi2
        have hmb_i : (cfg.mode = 0) ∨ (cfg.mode = 1 ∧ i ≤ 7) ∨ (cfg.mode = 2 ∧ i ≤ 11) := by
          rcases c3B_mode_bound cfg with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1', by omega⟩)
          · exact Or.inr (Or.inr ⟨h1', by omega⟩)
        have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) hb.1 hb.2 (show 1 ≤ 1 by omega) (by omega)
        unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only
        have hnc := c3TermNext_in_cycle hmb_i hcyc
        have ht := (c3TermTarget_of_next hmb_i).1
        rw [ite_eq_left rfl, ite_eq_left hnc, ht]
      · rw [dite_eq_right hcyc, Finset.mem_image] at hm
        obtain ⟨⟨a, ha⟩, _, ha_eq⟩ := hm
        rw [← ha_eq]
        have ha_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
        have ha_lt := (Finset.mem_filter.mp ha).2
        have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) ha_mem.1 ha_mem.2 (show 1 ≤ 1 by omega) (by omega)
        unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only
        have hnt := (cfg.hlt_disj_term a ha_mem.1 ha_mem.2 (by rw [ha_lt]; omega)).1
        rw [ite_eq_left rfl, ite_eq_right (by rw [hnt]; exact not_not.mpr rfl),
            ite_eq_left (by rw [ha_lt]; omega), ha_lt]

theorem c3BG_hub_inc {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) :
    let G := c3BG cfg n hn hn_rH hn_odd
    let _hrH_ge : 3 ≤ c3B_rH cfg := by unfold c3B_rH; omega
    let x := mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
      (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))
    let _hrH_ge2 : 3 ≤ c3B_rH cfg := by unfold c3B_rH; omega
    let e1 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE (k := c3B_k cfg) cfg.hubPath (2 * c3B_rH cfg - 1) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)
    let e2 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE (k := c3B_k cfg) cfg.hubPath (2 * c3B_rH cfg) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)
    let Sinit : Finset (Fin (lauEdgeCount (c3B_k cfg) n)) :=
      ((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.hubInit a = true)).attach.image
        (fun a =>
          have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1
          lauMkE (k := c3B_k cfg) a.val 1 ha.1 ha.2 (by omega) (by omega))
    let Scut : Finset (Fin (lauEdgeCount (c3B_k cfg) n)) :=
      if _h : cfg.qCuts ≥ 1 then
        {lauMkE (k := c3B_k cfg) cfg.pCut (2 * cfg.qCuts * c3B_step cfg + 1) cfg.hpCut_lo cfg.hpCut_hi (by omega)
          (by have hr : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
              have hc : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
              omega)}
      else ∅
    ∀ e : Fin (lauEdgeCount (c3B_k cfg) n), (G.eu e = x ∨ G.ev e = x) ↔ e ∈ insert e1 (insert e2 (Sinit ∪ Scut)) := by
  dsimp only
  intro e
  have he := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
  rw [lauBuildGraph_eu_iff, lauBuildGraph_ev_iff]
  constructor
  · rintro (hu | hv)
    · unfold c3B_eu_coord at hu; dsimp only at hu
      split_ifs at hu with he1 ht hl hh hc hlt
      · have := (Prod.mk.inj hu).2; omega
      · have := (Prod.mk.inj hu).2; omega
      · have hm : e ∈ ((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.hubInit a = true)).attach.image
            (fun a => lauMkE (k := c3B_k cfg) a.val 1 (Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1).1
              (Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1).2 (by omega) (by omega)) := by
          rw [Finset.mem_image]
          refine ⟨⟨(lauEUnidx (c3B_k cfg) n e.val).1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he.1, he.2.1⟩, hh⟩⟩,
            Finset.mem_attach _ _, (c3B_mkE_eq e (by omega) _ _ (by omega) (by omega) rfl he1).symm⟩
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
      · have h2 := (Prod.mk.inj hu).2
        have hle : c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := by
          rcases cfg.hinit_cover _ he.1 he.2.1 with x | x | x | ⟨hq, _⟩
          · exact absurd x ht
          · exact absurd x hl
          · exact absurd x hh
          · exact Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have h2 := (Prod.mk.inj hu).2
        have hle : ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg ≤
            cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
        have hassoc : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg =
            2 * (((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg) := by ring
        rw [hassoc] at h2; omega
      · have hqeq : (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) = cfg.qCuts := by omega
        have hdm := Nat.div_add_mod (lauEUnidx (c3B_k cfg) n e.val).2 (2 * c3B_step cfg)
        rw [hqeq, hc.2.2.1] at hdm
        have hc_eq : e = lauMkE (k := c3B_k cfg) cfg.pCut (2 * cfg.qCuts * c3B_step cfg + 1) cfg.hpCut_lo cfg.hpCut_hi (by omega)
            (by have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by { ring }; omega) :=
          c3B_mkE_eq e (by omega) cfg.hpCut_lo cfg.hpCut_hi (by omega)
            (by have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by { ring }; omega) hc.2.1
            (by have : 2 * c3B_step cfg * cfg.qCuts = 2 * cfg.qCuts * c3B_step cfg := by { ring }; omega)
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (by rw [dite_eq_left hc.1]; exact Finset.mem_singleton.mpr hc_eq)))
      · have h1 := (Prod.mk.inj hu).1; have h2 := (Prod.mk.inj hu).2
        exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (c3B_mkE_eq e (by omega) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega) h1 (by omega))))
    · exact Finset.mem_insert.mpr (Or.inl (by
        unfold c3B_ev_coord at hv
        exact c3B_mkE_eq e (by omega) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega) (congrArg Prod.fst hv) (congrArg Prod.snd hv)))
  · intro hm
    simp only [Finset.mem_insert, Finset.mem_union] at hm
    rcases hm with rfl | rfl | hm | hm
    · right; unfold c3B_ev_coord; exact lauUnidx_mkE (by omega : 1 ≤ n) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)
    · left
      have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) cfg.hHub_lo cfg.hHub_hi (show 1 ≤ 2 * c3B_rH cfg by omega) (by omega)
      unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only
      have hne1 : ¬ (2 * c3B_rH cfg = 1) := by omega
      have hmod : (2 * c3B_rH cfg) % (2 * c3B_step cfg) ≠ 1 := by
        have hrewrite : 2 * c3B_rH cfg = 6 + cfg.qCuts * (2 * c3B_step cfg) := by
          have : 2 * (cfg.qCuts * c3B_step cfg) = cfg.qCuts * (2 * c3B_step cfg) := by ring
          omega
        rw [hrewrite, Nat.add_mul_mod_self_right]
        by_cases h2 : c3B_step cfg = 2
        · rw [h2]; decide
        · by_cases h3 : c3B_step cfg = 3
          · rw [h3]; decide
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hne1, ite_false, hmod, false_and, and_false]
    · left
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm
      obtain ⟨a, ha, rfl⟩ := hm
      have ha_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have ha_hi := (Finset.mem_filter.mp ha).2
      have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) ha_mem.1 ha_mem.2 (show 1 ≤ 1 by omega) (by omega)
      unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only
      have hnt := cfg.hinit_hub_disj_term a ha_mem.1 ha_mem.2 ha_hi
      have hnl : cfg.leafTarget a = 0 := by
        by_contra hne; have := cfg.hlt_disj_hub a ha_mem.1 ha_mem.2 hne; rw [ha_hi] at this; cases this
      rw [ite_eq_left rfl, ite_eq_right (by rw [hnt]; exact not_not.mpr rfl), ite_eq_right (by rw [hnl]; exact not_not.mpr rfl), ite_eq_left ha_hi]
    · left
      by_cases hq : cfg.qCuts ≥ 1
      · simp only [hq, dite_true, Finset.mem_singleton] at hm
        subst hm
        have hc_eq : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
        have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) cfg.hpCut_lo cfg.hpCut_hi
          (show 1 ≤ 2 * cfg.qCuts * c3B_step cfg + 1 by omega) (by omega)
        unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only
        have hne1 : ¬ (2 * cfg.qCuts * c3B_step cfg + 1 = 1) := by
          have : 1 * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ hq; omega
        have hrw : 2 * cfg.qCuts * c3B_step cfg + 1 = 1 + cfg.qCuts * (2 * c3B_step cfg) := by ring
        have hmod : (2 * cfg.qCuts * c3B_step cfg + 1) % (2 * c3B_step cfg) = 1 := by
          rw [hrw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (2 * cfg.qCuts * c3B_step cfg + 1) / (2 * c3B_step cfg) = cfg.qCuts := by
          rw [hrw, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        simp only [hne1, ite_false, hmod, hdiv, hq, le_refl, and_self, ite_true,
          show ¬ (cfg.qCuts - 1 + 1 < cfg.qCuts) by omega]
      · simp only [hq, dite_false, Finset.notMem_empty] at hm

theorem c3BG_cut_inc {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (a : ℕ) (ha : a < cfg.qCuts) :
    let G := c3BG cfg n hn hn_rH hn_odd
    let hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
    let hle : (a + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    let hlea : a * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    let hst2 : 2 ≤ c3B_step cfg := c3B_step_ge_2 cfg
    let x := mkLauV hn (Nat.zero_le _) cfg.pCut (2 * ((a + 1) * c3B_step cfg))
      (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by have : 1 * c3B_step cfg ≤ (a + 1) * c3B_step cfg := Nat.mul_le_mul_right _ (by omega); omega) (by omega))
    let e1 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE (k := c3B_k cfg) cfg.pCut (2 * ((a + 1) * c3B_step cfg)) cfg.hpCut_lo cfg.hpCut_hi (by have : 1 * c3B_step cfg ≤ (a + 1) * c3B_step cfg := Nat.mul_le_mul_right _ (by omega); omega) (by omega)
    let e2 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE (k := c3B_k cfg) cfg.pCut (2 * a * c3B_step cfg + 1) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by have hc2 : 2 * a * c3B_step cfg = 2 * (a * c3B_step cfg) := by { ring }; omega)
    ∀ e : Fin (lauEdgeCount (c3B_k cfg) n), (G.eu e = x ∨ G.ev e = x) ↔ e ∈ ({e1, e2} : Finset _) := by
  dsimp only
  intro e
  have he := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
  rw [lauBuildGraph_eu_iff, lauBuildGraph_ev_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hu | hv)
    · right
      unfold c3B_eu_coord at hu; dsimp only at hu
      split_ifs at hu with he1 ht hl hh hc hlt
      · have := (Prod.mk.inj hu).2; omega
      · have := (Prod.mk.inj hu).2; omega
      · have := (Prod.mk.inj hu).2; omega
      · have h2 := (Prod.mk.inj hu).2
        have ha0 : a = 0 := by
          have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < c3B_step cfg) (show (a + 1) * c3B_step cfg = 1 * c3B_step cfg by omega)
          omega
        have hp_eq : (lauEUnidx (c3B_k cfg) n e.val).1 = cfg.pCut := by
          rcases cfg.hinit_cover _ he.1 he.2.1 with x | x | x | ⟨_, hx⟩
          · exact absurd x ht
          · exact absurd x hl
          · exact absurd x hh
          · exact hx
        have hrew_a : 2 * a * c3B_step cfg = 2 * (a * c3B_step cfg) := by ring
        have hlea : a * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
        exact c3B_mkE_eq e (by omega) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega) hp_eq (by rw [he1, ha0]; simp)
      · have h2 := (Prod.mk.inj hu).2
        have hmul : ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg =
            (a + 1) * c3B_step cfg := by
          have hassoc : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg =
              2 * (((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg) := by ring
          omega
        have hqeq : (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) = a := by
          have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < c3B_step cfg) hmul; omega
        have hdm := Nat.div_add_mod (lauEUnidx (c3B_k cfg) n e.val).2 (2 * c3B_step cfg)
        rw [hqeq, hc.2.2.1] at hdm
        have hrew_a : 2 * a * c3B_step cfg = 2 * (a * c3B_step cfg) := by ring
        have hlea : a * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
        exact c3B_mkE_eq e (by omega) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega) hc.2.1
          (by have : 2 * c3B_step cfg * a = 2 * a * c3B_step cfg := by { ring }; omega)
      · have h2 := (Prod.mk.inj hu).2
        have hle : (a + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
        omega
      · exfalso
        have h1 := (Prod.mk.inj hu).1; have h2 := (Prod.mk.inj hu).2
        apply hc
        have hrew1 : 2 * (a + 1) * c3B_step cfg = 2 * ((a + 1) * c3B_step cfg) := by ring
        have he2 : (lauEUnidx (c3B_k cfg) n e.val).2 = 2 * (a + 1) * c3B_step cfg + 1 := by omega
        have hrw : 2 * (a + 1) * c3B_step cfg + 1 = 1 + (a + 1) * (2 * c3B_step cfg) := by ring
        have hmod : (lauEUnidx (c3B_k cfg) n e.val).2 % (2 * c3B_step cfg) = 1 := by
          rw [he2, hrw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) = a + 1 := by
          rw [he2, hrw, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        exact ⟨by omega, h1, hmod, by omega, by omega⟩
    · left; unfold c3B_ev_coord at hv
      have hpos_a : 1 ≤ (a + 1) * c3B_step cfg := Nat.mul_pos (Nat.succ_pos a) (by omega)
      have hle_a : (a + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
      exact c3B_mkE_eq e (by omega) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega) (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  · rintro (rfl | rfl)
    · right; unfold c3B_ev_coord
      have hpos_a : 1 ≤ (a + 1) * c3B_step cfg := Nat.mul_pos (Nat.succ_pos a) (by omega)
      have hle_a : (a + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
      exact lauUnidx_mkE (by omega : 1 ≤ n) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)
    · left
      have hrew_a : 2 * a * c3B_step cfg = 2 * (a * c3B_step cfg) := by ring
      have hlea : a * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
      have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) cfg.hpCut_lo cfg.hpCut_hi
        (show 1 ≤ 2 * a * c3B_step cfg + 1 by omega) (by omega)
      unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only
      by_cases ha0 : a = 0
      · subst ha0
        have hdc := cfg.hlt_disj_cut cfg.pCut cfg.hpCut_lo cfg.hpCut_hi (by omega) rfl
        simp [hdc.1, hdc.2.1, hdc.2.2]
      · have hne1 : ¬ (2 * a * c3B_step cfg + 1 = 1) := by
          have : 1 * c3B_step cfg ≤ a * c3B_step cfg := Nat.mul_le_mul_right _ (by omega); omega
        have hrw : 2 * a * c3B_step cfg + 1 = 1 + a * (2 * c3B_step cfg) := by ring
        have hmod : (2 * a * c3B_step cfg + 1) % (2 * c3B_step cfg) = 1 := by
          rw [hrw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (2 * a * c3B_step cfg + 1) / (2 * c3B_step cfg) = a := by
          rw [hrw, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        rw [ite_eq_right hne1, ite_eq_left ⟨by omega, rfl, hmod, by omega, by omega⟩]
        rw [hdiv, ite_eq_left (by omega), show a - 1 + 2 = a + 1 by omega, Nat.mul_assoc]

theorem c3BG_reg_inc {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (i pos : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg) (hp1 : 1 ≤ pos) (hp2 : pos ≤ 2 * n - 2)
    (hnot_hub : (i, pos) ≠ (cfg.hubPath, 2 * c3B_rH cfg - 1))
    (hnot_cut : ¬ (cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 0 ∧
      1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts)) :
    let G := c3BG cfg n hn hn_rH hn_odd
    let x := mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 (by omega))
    let e1 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE i pos hi1 hi2 hp1 (by omega)
    let e2 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE i (pos + 1) hi1 hi2 (by omega) (by omega)
    ∀ e : Fin (lauEdgeCount (c3B_k cfg) n), (G.eu e = x ∨ G.ev e = x) ↔ e ∈ ({e1, e2} : Finset _) := by
  dsimp only
  intro e
  have he := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
  rw [lauBuildGraph_eu_iff, lauBuildGraph_ev_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hu | hv)
    · right
      unfold c3B_eu_coord at hu; dsimp only at hu
      split_ifs at hu with he1 ht hl hh hc hlt
      · have := (Prod.mk.inj hu).2; omega
      · have := (Prod.mk.inj hu).2; omega
      · exact absurd hu.symm hnot_hub
      · exfalso; apply hnot_cut
        have hq : cfg.qCuts ≥ 1 := by
          rcases cfg.hinit_cover _ he.1 he.2.1 with x | x | x | ⟨hq, _⟩
          · exact absurd x ht
          · exact absurd x hl
          · exact absurd x hh
          · exact hq
        have h1 := (Prod.mk.inj hu).1; have h2 := (Prod.mk.inj hu).2
        refine ⟨hq, h1.symm, by rw [← h2, Nat.mod_self], by rw [← h2, Nat.div_self (by omega)], by rw [← h2, Nat.div_self (by omega)]; exact hq⟩
      · exfalso; apply hnot_cut
        have h1 := (Prod.mk.inj hu).1; have h2 := (Prod.mk.inj hu).2
        have hpos_eq : pos = ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * (2 * c3B_step cfg) := by
          rw [← h2]; ring
        refine ⟨hc.1, h1.symm, by rw [hpos_eq, Nat.mul_mod_left],
          by rw [hpos_eq, Nat.mul_div_cancel _ (by omega)]; omega,
          by rw [hpos_eq, Nat.mul_div_cancel _ (by omega)]; omega⟩
      · exact absurd hu.symm hnot_hub
      · have h1 := (Prod.mk.inj hu).1; have h2 := (Prod.mk.inj hu).2
        exact c3B_mkE_eq e (by omega) hi1 hi2 (by omega) (by omega) h1 (by omega)
    · left; unfold c3B_ev_coord at hv
      exact c3B_mkE_eq e (by omega) _ _ (by omega) (by omega) (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  · rintro (rfl | rfl)
    · right; unfold c3B_ev_coord
      exact lauUnidx_mkE (by omega : 1 ≤ n) hi1 hi2 hp1 (by omega)
    · left
      have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) hi1 hi2 (show 1 ≤ pos + 1 by omega) (by omega)
      unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only
      have hne1 : ¬ (pos + 1 = 1) := by omega
      have hnc : ¬ (cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ (pos + 1) % (2 * c3B_step cfg) = 1 ∧
          1 ≤ (pos + 1) / (2 * c3B_step cfg) ∧ (pos + 1) / (2 * c3B_step cfg) ≤ cfg.qCuts) := by
        intro hc; apply hnot_cut
        have hdm := Nat.div_add_mod (pos + 1) (2 * c3B_step cfg)
        rw [hc.2.2.1] at hdm
        have hpos_eq : pos = ((pos + 1) / (2 * c3B_step cfg)) * (2 * c3B_step cfg) := by
          have : 2 * c3B_step cfg * ((pos + 1) / (2 * c3B_step cfg)) = ((pos + 1) / (2 * c3B_step cfg)) * (2 * c3B_step cfg) := by ring
          omega
        refine ⟨hc.1, hc.2.1, by rw [hpos_eq, Nat.mul_mod_left],
          by rw [hpos_eq, Nat.mul_div_cancel _ (by omega)]; exact hc.2.2.2.1,
          by rw [hpos_eq, Nat.mul_div_cancel _ (by omega)]; exact hc.2.2.2.2⟩
      simp only [hne1, ite_false, hnc, Nat.add_sub_cancel]

/-! ### Exact weight theorem for `c3BG` -/

private theorem c3BG_isEven_iff {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (i pos : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg)
    (hp1 : 1 ≤ pos) (hp2 : pos ≤ 2 * n - 1) :
    let v := mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)
    (∃ L ∈ c3BEvenList cfg n hn hn_rH, v ∈ L) ↔
    ∃ (a : Fin cfg.qCuts) (j : Fin (c3B_k cfg)), c3BEvenVert cfg n hn hn_rH a.val a.isLt j = v := by
  constructor
  · rintro ⟨L, hL, hv⟩
    rw [c3BEvenList, List.mem_ofFn] at hL; obtain ⟨a, rfl⟩ := hL
    rw [c3BEvenCycle, List.mem_ofFn] at hv; obtain ⟨j, hj⟩ := hv
    exact ⟨a, j, hj⟩
  · rintro ⟨a, j, hj⟩
    rw [← hj]
    exact ⟨c3BEvenCycle cfg n hn hn_rH a,
      by rw [c3BEvenList, List.mem_ofFn]; exact ⟨a, rfl⟩,
      by rw [c3BEvenCycle, List.mem_ofFn]; exact ⟨j, rfl⟩⟩

private theorem c3BG_isOdd_iff {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (v : Fin (lauVertCount (c3B_k cfg) n 0)) :
    v ∈ c3BOddList cfg n hn hn_odd ↔
    cfg.oddLen ≥ 2 ∧ ∃ j : Fin cfg.oddLen, c3BOddVert cfg n hn hn_odd j = v := by
  unfold c3BOddList
  split_ifs with h1
  · simp [show ¬ (cfg.oddLen ≥ 2) by omega]
  · simp [List.mem_ofFn, show cfg.oddLen ≥ 2 by omega]

private theorem c3BG_weight_term {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg) :
    let G := c3BG cfg n hn hn_rH hn_odd
    let x := mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl)
    G.weightOf x =
      if c3TermPerm cfg.mode i ≠ i ∨
         (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i) ≠ ∅
      then lauW1 (c3B_k cfg) n + c3B_step cfg
      else lauW1 (c3B_k cfg) n := by
  dsimp only
  set G := c3BG cfg n hn hn_rH hn_odd
  set x := mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl)
  set eTerm : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE i (2 * n - 1) hi1 hi2 (by omega) le_rfl
  let extra : Finset (Fin (lauEdgeCount (c3B_k cfg) n)) :=
    if h : c3TermPerm cfg.mode i ≠ i then
      let hb := c3TermNext_bounds (c3B_mode_bound cfg) hi1 hi2
      {lauMkE (c3TermNext cfg.mode i) 1 hb.1 hb.2 (by omega) (by omega)}
    else
      ((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i)).attach.image
        (fun a =>
          have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1
          lauMkE (k := c3B_k cfg) a.val 1 ha.1 ha.2 (by omega) (by omega))
  rw [weightOf_eq_of_mem_iff G x (insert eTerm extra) (c3BG_term_inc cfg n hn hn_rH hn_odd i hi1 hi2)]
  have hnot_mem : eTerm ∉ extra := by
    intro hm
    by_cases hcyc : c3TermPerm cfg.mode i ≠ i
    · dsimp only [extra] at hm; rw [dite_eq_left hcyc, Finset.mem_singleton] at hm
      have := congrArg (fun e => (lauEUnidx (c3B_k cfg) n e.val).2) hm
      rw [lauUnidx_mkE (by omega), lauUnidx_mkE (by omega)] at this
      omega
    · dsimp only [extra] at hm; rw [dite_eq_right hcyc, Finset.mem_image] at hm
      obtain ⟨⟨a, _⟩, _, heq⟩ := hm
      have := congrArg (fun e => (lauEUnidx (c3B_k cfg) n e.val).2) heq
      rw [lauUnidx_mkE (by omega), lauUnidx_mkE (by omega)] at this
      omega
  rw [Finset.sum_insert hnot_mem]
  have heTerm : G.he eTerm = lauELab (c3B_k cfg) n i (2 * n - 1) :=
    lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ hi1 hi2 (by omega) le_rfl
  have hhb := c3TermPerm_bounds (c3B_mode_bound cfg) hi1 hi2
  have hhv : G.hv x = lauVLab (c3B_k cfg) n (c3TermPerm cfg.mode i) (2 * n - 1) :=
    c3BG_hv_eq cfg n hn hn_rH hn_odd x _ _ _ (c3BSigma_term cfg n hn hn_rH hn_odd i hi1 hi2)
  rw [hhv, heTerm]
  have hbase := lau_term_weight_eq (c3B_k cfg) n i hi1 hi2 (by omega)
  by_cases hcyc : c3TermPerm cfg.mode i ≠ i
  · dsimp only [extra]; rw [dite_eq_left hcyc, Finset.sum_singleton, ite_eq_left (Or.inl hcyc)]
    have hnb := c3TermNext_bounds (c3B_mode_bound cfg) hi1 hi2
    rw [lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ hnb.1 hnb.2 (by omega) (by omega)]
    rw [lauELab_odd (c3B_k cfg) n _ 1 (by omega), Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    simp only [lauVLab_term] at hbase ⊢
    have hm_ne0 : cfg.mode ≠ 0 := fun h0 => by simp [h0, c3TermPerm] at hcyc
    have hms : (cfg.mode = 1 ∧ c3B_step cfg = 4) ∨ (cfg.mode = 2 ∧ c3B_step cfg = 6) := by unfold c3B_step; rcases cfg.hk_eq with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact absurd h0 hm_ne0; exact Or.inl ⟨h1, by omega⟩; exact Or.inr ⟨h1, by omega⟩]
    have hbal := c3Term_balance hms hcyc
    have hsub1 : i ≤ (4 * n - 2) * c3B_k cfg + 1 := by
      have := Nat.mul_le_mul_right (c3B_k cfg) (show 1 ≤ 4 * n - 2 by omega); omega
    have hsub2 : c3TermPerm cfg.mode i ≤ (4 * n - 2) * c3B_k cfg + 1 := by
      have := Nat.mul_le_mul_right (c3B_k cfg) (show 1 ≤ 4 * n - 2 by omega); omega
    omega
  · have hcyc_eq : c3TermPerm cfg.mode i = i := not_not.mp hcyc
    rw [hcyc_eq]
    have hsum_extra : ∑ e ∈ extra, G.he e =
        ∑ a ∈ (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i), a := by
      dsimp only [extra]; rw [dite_eq_right hcyc]
      rw [Finset.sum_image]
      · calc ∑ x_1 ∈ ((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i)).attach,
              G.he (lauMkE x_1.val 1 _ _ _ _)
            = ∑ x_1 ∈ ((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i)).attach, x_1.val := by
                apply Finset.sum_congr rfl; intro a _
                have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1
                rw [lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ ha.1 ha.2 (by omega) (by omega)]
                rw [lauELab_odd (c3B_k cfg) n a.val 1 (by omega), Nat.sub_self, Nat.zero_mul, Nat.zero_add]
          _ = ∑ a ∈ (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i), a := Finset.sum_attach _ (fun a => a)
      · intro a _ b _ heq
        have h1 := congrArg (fun e => (lauEUnidx (c3B_k cfg) n e.val).1) heq
        rw [lauUnidx_mkE (by omega), lauUnidx_mkE (by omega)] at h1
        exact Subtype.ext h1
    rw [hsum_extra]
    have hlt := cfg.hlt_sum i hi1 hi2
    change (∑ a ∈ (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i), a) = 0 ∨
           (∑ a ∈ (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i), a) = c3B_step cfg at hlt
    split_ifs with hor
    · rcases hor with h1 | hne_s
      · exact absurd rfl h1
      · rcases hlt with hz | hst
        · exfalso
          rcases Finset.nonempty_iff_ne_empty.mpr hne_s with ⟨a, ha⟩
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
          have hle := mem_le_sum_nat ha
          omega
        · rw [hst]; omega
    · push Not at hor
      rw [hor.2, Finset.sum_empty]; omega

private theorem c3BG_weight_hub {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) :
    let G := c3BG cfg n hn hn_rH hn_odd
    let _hrH_ge : 3 ≤ c3B_rH cfg := by unfold c3B_rH; omega
    let x := mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
      (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))
    G.weightOf x = lauW1 (c3B_k cfg) n + c3B_step cfg := by
  dsimp only
  set G := c3BG cfg n hn hn_rH hn_odd
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hrH_ge : 3 ≤ c3B_rH cfg := by omega
  set x := mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
    (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))
  have he1_lo : 1 ≤ 2 * c3B_rH cfg - 1 := by omega
  have he1_hi : 2 * c3B_rH cfg - 1 ≤ 2 * n - 1 := by omega
  have he2_lo : 1 ≤ 2 * c3B_rH cfg := by omega
  have he2_hi : 2 * c3B_rH cfg ≤ 2 * n - 1 := by omega
  set e1 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE (k := c3B_k cfg) cfg.hubPath (2 * c3B_rH cfg - 1) cfg.hHub_lo cfg.hHub_hi he1_lo he1_hi
  set e2 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE (k := c3B_k cfg) cfg.hubPath (2 * c3B_rH cfg) cfg.hHub_lo cfg.hHub_hi he2_lo he2_hi
  let Sinit : Finset (Fin (lauEdgeCount (c3B_k cfg) n)) :=
    ((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.hubInit a = true)).attach.image
      (fun a =>
        have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1
        lauMkE (k := c3B_k cfg) a.val 1 ha.1 ha.2 (by omega) (by omega))
  let Scut : Finset (Fin (lauEdgeCount (c3B_k cfg) n)) :=
    if h : cfg.qCuts ≥ 1 then
      {lauMkE (k := c3B_k cfg) cfg.pCut (2 * cfg.qCuts * c3B_step cfg + 1) cfg.hpCut_lo cfg.hpCut_hi (by omega)
        (by have hc : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by { ring }; omega)}
    else ∅
  rw [weightOf_eq_of_mem_iff G x _ (c3BG_hub_inc cfg n hn hn_rH hn_odd)]
  have he_snd : ∀ e ∈ Sinit ∪ Scut, (lauEUnidx (c3B_k cfg) n e.val).2 ≤ 2 * cfg.qCuts * c3B_step cfg + 1 := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with hm | hm
    · simp only [Sinit, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm
      obtain ⟨a, _, rfl⟩ := hm; rw [lauUnidx_mkE (by omega)]; dsimp only; omega
    · by_cases hq : cfg.qCuts ≥ 1
      · have hm' : e ∈ ({lauMkE (k := c3B_k cfg) cfg.pCut (2 * cfg.qCuts * c3B_step cfg + 1) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by { ring }; omega)} : Finset _) := by dsimp only [Scut] at hm; rwa [dite_eq_left hq] at hm
        rw [Finset.mem_singleton.mp hm']
        exact le_of_eq (congrArg Prod.snd (lauUnidx_mkE (by omega : 1 ≤ n) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by { ring }; omega)))
      · simp only [Scut, hq, dite_false, Finset.notMem_empty] at hm
  have hdisj_12 : e1 ≠ e2 := by
    dsimp only [e1, e2]; exact lauMkE_ne_of_snd (by omega) (by omega)
  have hnot1 : e1 ∉ insert e2 (Sinit ∪ Scut) := by
    simp only [Finset.mem_insert, hdisj_12, false_or]
    intro hm; have := he_snd e1 hm; rw [lauUnidx_mkE (by omega)] at this; dsimp only at this
    have : 2 * (cfg.qCuts * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg := by ring
    omega
  have hnot2 : e2 ∉ Sinit ∪ Scut := by
    intro hm; have := he_snd e2 hm; rw [lauUnidx_mkE (by omega)] at this; dsimp only at this
    have : 2 * (cfg.qCuts * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg := by ring
    omega
  have hdisj_ic : Disjoint Sinit Scut := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Sinit, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h1
    obtain ⟨a, ha_m, rfl⟩ := h1
    have ha_i := Finset.mem_Icc.mp (Finset.mem_filter.mp ha_m).1
    by_cases hq : cfg.qCuts ≥ 1
    · have hcut_lo : 1 ≤ 2 * cfg.qCuts * c3B_step cfg + 1 := by omega
      have hcut_hi : 2 * cfg.qCuts * c3B_step cfg + 1 ≤ 2 * n - 1 := by have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by { ring }; omega
      have h2' : lauMkE (k := c3B_k cfg) a 1 ha_i.1 ha_i.2 (by omega) (by omega) ∈ ({lauMkE (k := c3B_k cfg) cfg.pCut (2 * cfg.qCuts * c3B_step cfg + 1) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by { ring }; omega)} : Finset _) := by dsimp only [Scut] at h2; rwa [dite_eq_left hq] at h2
      have h2eq := Finset.mem_singleton.mp h2'
      have := congrArg (fun f => (lauEUnidx (c3B_k cfg) n f.val).2) h2eq
      rw [lauUnidx_mkE (by omega), lauUnidx_mkE (by omega)] at this
      dsimp only at this
      have : 1 * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ hq
      have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
      have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
      omega
    · simp only [Scut, hq, dite_false, Finset.notMem_empty] at h2
  have hset_eq : insert (lauMkE (k := c3B_k cfg) cfg.hubPath (2 * c3B_rH cfg - 1) _ _ _ _) (insert (lauMkE (k := c3B_k cfg) cfg.hubPath (2 * c3B_rH cfg) _ _ _ _) _) = insert e1 (insert e2 (Sinit ∪ Scut)) := rfl
  rw [hset_eq, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_union hdisj_ic]
  have hsum_init : ∑ e ∈ Sinit, G.he e =
      ∑ a ∈ (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.hubInit a = true), a := by
    simp only [Sinit]
    rw [Finset.sum_image]
    · calc ∑ x_1 ∈ ((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.hubInit a = true)).attach,
            G.he (lauMkE x_1.val 1 _ _ _ _)
          = ∑ x_1 ∈ ((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.hubInit a = true)).attach, x_1.val := by
              apply Finset.sum_congr rfl; intro a _
              have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1
              rw [lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ ha.1 ha.2 (by omega) (by omega)]
              rw [lauELab_odd (c3B_k cfg) n a.val 1 (by omega), Nat.sub_self, Nat.zero_mul, Nat.zero_add]
        _ = ∑ a ∈ (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.hubInit a = true), a := Finset.sum_attach _ (fun a => a)
    · intro a _ b _ heq
      have := congrArg (fun f => (lauEUnidx (c3B_k cfg) n f.val).1) heq
      rw [lauUnidx_mkE (by omega), lauUnidx_mkE (by omega)] at this
      exact Subtype.ext this
  have hsum_cut : ∑ e ∈ Scut, G.he e =
      if cfg.qCuts ≥ 1 then cfg.qCuts * c3B_step cfg * c3B_k cfg + cfg.pCut else 0 := by
    by_cases hq : cfg.qCuts ≥ 1
    · simp only [Scut, hq, dite_true, ite_true, Finset.sum_singleton]
      have hrew_q : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
      rw [lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)]
      have h1 := lauELab_odd (c3B_k cfg) n cfg.pCut (cfg.qCuts * c3B_step cfg + 1) (by omega)
      have heq_pos : 2 * (cfg.qCuts * c3B_step cfg + 1) - 1 = 2 * cfg.qCuts * c3B_step cfg + 1 := by omega
      rw [heq_pos, Nat.add_sub_cancel] at h1; exact h1
    · simp [Scut, hq]
  have he1 : G.he e1 = lauELab (c3B_k cfg) n cfg.hubPath (2 * c3B_rH cfg - 1) :=
    lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)
  have he2 : G.he e2 = lauELab (c3B_k cfg) n cfg.hubPath (2 * c3B_rH cfg) :=
    lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)
  have hx_eq : x = c3BOddVert cfg n hn hn_odd ⟨0, cfg.hoddLen_pos⟩ := by apply Fin.ext; rfl
  have hloop := c3BG_hv_odd_loop cfg n hn hn_rH hn_odd 0 cfg.hoddLen_pos
  simp only [c3OddIter, ite_true] at hloop
  rw [← hx_eq] at hloop
  have hhub := cfg.hhub_sum
  change (∑ a ∈ (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.hubInit a = true), a) +
    (if cfg.qCuts ≥ 1 then cfg.qCuts * c3B_step cfg * c3B_k cfg + cfg.pCut else 0) =
    cfg.oddLen * c3B_step cfg at hhub
  have hmul : cfg.oddLen * c3B_step cfg = (cfg.oddLen - 1) * c3B_step cfg + c3B_step cfg := by
    calc cfg.oddLen * c3B_step cfg = ((cfg.oddLen - 1) + 1) * c3B_step cfg := by rw [Nat.sub_add_cancel cfg.hoddLen_pos]
      _ = (cfg.oddLen - 1) * c3B_step cfg + c3B_step cfg := by ring
  have hle_w : (cfg.oddLen - 1) * c3B_step cfg ≤ lauW1 (c3B_k cfg) n := by
    have hd1 : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
    have hdk : c3B_d cfg < c3B_k cfg := by dsimp only [c3B_k]; unfold c3B_d; omega
    have hjp : cfg.oddLen - 1 < cfg.oddLen := by have := cfg.hoddLen_pos; omega
    have hpack := c3OddIter_s_upper hdk cfg.hubPath (c3B_rH cfg) (cfg.oddLen - 1)
    have hsu := c3OddIter_s_le (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi (cfg.oddLen - 1)
    have hq : ((cfg.oddLen - 1) / c3B_k cfg + 2) * c3B_d cfg ≤ (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2)
    have hbp := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi (cfg.oddLen - 1)
    have hst_eq : c3B_step cfg = 2 * c3B_d cfg := by unfold c3B_step c3B_d; ring
    have h1 : (cfg.oddLen - 1) * c3B_d cfg ≤
        (c3OddIter (c3B_k cfg) (c3B_d cfg) (cfg.oddLen - 1) (cfg.hubPath, c3B_rH cfg)).2 * c3B_k cfg +
        (c3OddIter (c3B_k cfg) (c3B_d cfg) (cfg.oddLen - 1) (cfg.hubPath, c3B_rH cfg)).1 := by omega
    have h2 : 2 * ((c3OddIter (c3B_k cfg) (c3B_d cfg) (cfg.oddLen - 1) (cfg.hubPath, c3B_rH cfg)).2 * c3B_k cfg +
        (c3OddIter (c3B_k cfg) (c3B_d cfg) (cfg.oddLen - 1) (cfg.hubPath, c3B_rH cfg)).1) ≤ (4 * n - 1) * c3B_k cfg := by
      have hs_le : (c3OddIter (c3B_k cfg) (c3B_d cfg) (cfg.oddLen - 1) (cfg.hubPath, c3B_rH cfg)).2 + 1 ≤ n := by omega
      have hmul2 : (2 * ((c3OddIter (c3B_k cfg) (c3B_d cfg) (cfg.oddLen - 1) (cfg.hubPath, c3B_rH cfg)).2 + 1)) * c3B_k cfg ≤
          (4 * n - 1) * c3B_k cfg := Nat.mul_le_mul_right _ (by omega)
      have hrew : (2 * ((c3OddIter (c3B_k cfg) (c3B_d cfg) (cfg.oddLen - 1) (cfg.hubPath, c3B_rH cfg)).2 + 1)) * c3B_k cfg =
          2 * ((c3OddIter (c3B_k cfg) (c3B_d cfg) (cfg.oddLen - 1) (cfg.hubPath, c3B_rH cfg)).2 * c3B_k cfg + c3B_k cfg) := by ring
      omega
    have h5 : (4 * n - 1) * c3B_k cfg ≤ (5 * n - 3) * c3B_k cfg := Nat.mul_le_mul_right _ (by omega)
    have hst_w : lauW1 (c3B_k cfg) n = (5 * n - 3) * c3B_k cfg + 1 := rfl
    have h2d : (cfg.oddLen - 1) * c3B_step cfg = 2 * ((cfg.oddLen - 1) * c3B_d cfg) := by rw [hst_eq]; ring
    omega
  rw [hsum_init, hsum_cut, he1, he2]
  have hsum_add : G.hv x + (lauELab (c3B_k cfg) n cfg.hubPath (2 * c3B_rH cfg - 1) +
      (lauELab (c3B_k cfg) n cfg.hubPath (2 * c3B_rH cfg) +
        ((∑ a ∈ (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.hubInit a = true), a) +
          if cfg.qCuts ≥ 1 then cfg.qCuts * c3B_step cfg * c3B_k cfg + cfg.pCut else 0))) =
      (G.hv x + (lauELab (c3B_k cfg) n cfg.hubPath (2 * c3B_rH cfg - 1) +
        lauELab (c3B_k cfg) n cfg.hubPath (2 * c3B_rH cfg))) + cfg.oddLen * c3B_step cfg := by
    rw [← hhub]; ring
  rw [hsum_add, hloop]; omega

private theorem c3BG_weight_cut {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (a : ℕ) (ha : a < cfg.qCuts) :
    let G := c3BG cfg n hn hn_rH hn_odd
    let hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
    let hle : (a + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    let hst2 : 2 ≤ c3B_step cfg := c3B_step_ge_2 cfg
    let x := mkLauV hn (Nat.zero_le _) cfg.pCut (2 * ((a + 1) * c3B_step cfg))
      (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by have : 1 * c3B_step cfg ≤ (a + 1) * c3B_step cfg := Nat.mul_le_mul_right _ (by omega); omega) (by omega))
    G.weightOf x = lauW1 (c3B_k cfg) n + c3B_step cfg := by
  dsimp only
  set G := c3BG cfg n hn hn_rH hn_odd
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hle : (a + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
  have hlea : a * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
  have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
  have hpos_a : 1 ≤ (a + 1) * c3B_step cfg := Nat.mul_pos (Nat.succ_pos a) (by omega)
  have hpos_a2 : 2 * a * c3B_step cfg = 2 * (a * c3B_step cfg) := by ring
  set x := mkLauV hn (Nat.zero_le _) cfg.pCut (2 * ((a + 1) * c3B_step cfg))
    (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega))
  have he1_lo : 1 ≤ 2 * ((a + 1) * c3B_step cfg) := by omega
  have he1_hi : 2 * ((a + 1) * c3B_step cfg) ≤ 2 * n - 1 := by omega
  have he2_lo : 1 ≤ 2 * a * c3B_step cfg + 1 := by omega
  have he2_hi : 2 * a * c3B_step cfg + 1 ≤ 2 * n - 1 := by omega
  set e1 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE (k := c3B_k cfg) cfg.pCut (2 * ((a + 1) * c3B_step cfg)) cfg.hpCut_lo cfg.hpCut_hi he1_lo he1_hi
  set e2 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE (k := c3B_k cfg) cfg.pCut (2 * a * c3B_step cfg + 1) cfg.hpCut_lo cfg.hpCut_hi he2_lo he2_hi
  have hne : e1 ≠ e2 := by dsimp only [e1, e2]; exact lauMkE_ne_of_snd (by omega) (by omega)
  have hsum_cut_pair : G.weightOf x = G.hv x + ∑ e ∈ ({e1, e2} : Finset _), G.he e := weightOf_eq_of_mem_iff G x {e1, e2} (c3BG_cut_inc cfg n hn hn_rH hn_odd a ha)
  rw [hsum_cut_pair, Finset.sum_pair hne]
  have he1 : G.he e1 = lauELab (c3B_k cfg) n cfg.pCut (2 * ((a + 1) * c3B_step cfg)) :=
    lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)
  have he2 : G.he e2 = lauELab (c3B_k cfg) n cfg.pCut (2 * a * c3B_step cfg + 1) :=
    lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)
  have hx_eq : x = c3BEvenVert cfg n hn hn_rH a ha ⟨0, by dsimp only [c3B_k]; omega⟩ := by apply Fin.ext; rfl
  have hloop := c3BG_hv_even_loop cfg n hn hn_rH hn_odd ⟨a, ha⟩ 0 (by dsimp only [c3B_k]; omega)
  simp only [c3EvenIter, ite_true] at hloop
  rw [← hx_eq] at hloop
  have hdiff_e : lauELab (c3B_k cfg) n cfg.pCut (2 * ((a + 1) * c3B_step cfg) + 1) =
      lauELab (c3B_k cfg) n cfg.pCut (2 * a * c3B_step cfg + 1) + c3B_step cfg * c3B_k cfg := by
    have h1 := lauELab_odd (c3B_k cfg) n cfg.pCut ((a + 1) * c3B_step cfg + 1) (by omega)
    have h2 := lauELab_odd (c3B_k cfg) n cfg.pCut (a * c3B_step cfg + 1) (by omega)
    rw [show 2 * ((a + 1) * c3B_step cfg + 1) - 1 = 2 * ((a + 1) * c3B_step cfg) + 1 by omega, Nat.add_sub_cancel] at h1
    rw [show 2 * (a * c3B_step cfg + 1) - 1 = 2 * a * c3B_step cfg + 1 by ring_nf; omega, Nat.add_sub_cancel] at h2
    rw [h1, h2]; ring
  have hw3 := c3B_W3_eq cfg n (by omega)
  have hmul_k : (c3B_k cfg - 1) * c3B_step cfg + c3B_step cfg = c3B_step cfg * c3B_k cfg := by
    have hk : 1 ≤ c3B_k cfg := by dsimp only [c3B_k]; omega
    calc (c3B_k cfg - 1) * c3B_step cfg + c3B_step cfg
        = (c3B_k cfg - 1 + 1) * c3B_step cfg := by ring
      _ = c3B_k cfg * c3B_step cfg := by rw [Nat.sub_add_cancel hk]
      _ = c3B_step cfg * c3B_k cfg := by ring
  rw [he1, he2]
  have hrew_c : G.hv x + (lauELab (c3B_k cfg) n cfg.pCut (2 * ((a + 1) * c3B_step cfg)) +
      lauELab (c3B_k cfg) n cfg.pCut (2 * a * c3B_step cfg + 1)) +
      c3B_step cfg * c3B_k cfg =
      G.hv x + (lauELab (c3B_k cfg) n cfg.pCut (2 * ((a + 1) * c3B_step cfg)) +
      lauELab (c3B_k cfg) n cfg.pCut (2 * ((a + 1) * c3B_step cfg) + 1)) := by
    rw [hdiff_e]; ring
  have hle_w : c3B_step cfg * c3B_k cfg ≤ lauW2 (c3B_k cfg) n + (c3B_k cfg - 1) * c3B_step cfg := by omega
  have hadd_eq : G.hv x + (lauELab (c3B_k cfg) n cfg.pCut (2 * ((a + 1) * c3B_step cfg)) +
      lauELab (c3B_k cfg) n cfg.pCut (2 * a * c3B_step cfg + 1)) + c3B_step cfg * c3B_k cfg =
      lauW2 (c3B_k cfg) n + (c3B_k cfg - 1) * c3B_step cfg := by rw [hrew_c, hloop]
  rw [show lauW1 (c3B_k cfg) n + c3B_step cfg = lauW2 (c3B_k cfg) n - c3B_step cfg from hw3.symm]
  have hst_le : c3B_step cfg ≤ lauW2 (c3B_k cfg) n := by
    have hw2 := lauW2_eq_W1_add (c3B_k cfg) n (by omega); have hk1 := c3B_k_add_1 cfg; omega
  omega

private theorem c3BG_weight_internal {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (i pos : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg) (hp1 : 1 ≤ pos) (hp2 : pos ≤ 2 * n - 2)
    (hnot_hub : (i, pos) ≠ (cfg.hubPath, 2 * c3B_rH cfg - 1))
    (hnot_cut : ¬ (cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 0 ∧
      1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts)) :
    let G := c3BG cfg n hn hn_rH hn_odd
    let x := mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 (by omega))
    if pos % 2 = 1 then
      G.weightOf x =
        if x ∈ c3BOddList cfg n hn hn_odd then lauW1 (c3B_k cfg) n + c3B_step cfg
        else lauW1 (c3B_k cfg) n
    else
      G.weightOf x =
        if ∃ L ∈ c3BEvenList cfg n hn hn_rH, x ∈ L then lauW1 (c3B_k cfg) n + c3B_step cfg
        else lauW2 (c3B_k cfg) n := by
  dsimp only
  set G := c3BG cfg n hn hn_rH hn_odd
  set x := mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 (by omega))
  have hp_le1 : pos ≤ 2 * n - 1 := by omega
  have hp_le2 : pos + 1 ≤ 2 * n - 1 := by omega
  set e1 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE i pos hi1 hi2 hp1 hp_le1
  set e2 : Fin (lauEdgeCount (c3B_k cfg) n) := lauMkE i (pos + 1) hi1 hi2 (by omega) hp_le2
  have hinc := c3BG_reg_inc cfg n hn hn_rH hn_odd i pos hi1 hi2 hp1 hp2 hnot_hub hnot_cut
  have hne : e1 ≠ e2 := by dsimp only [e1, e2]; exact lauMkE_ne_of_snd (by omega) (by omega)
  have he1 : G.he e1 = lauELab (c3B_k cfg) n i pos :=
    lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ hi1 hi2 hp1 (by omega)
  have he2 : G.he e2 = lauELab (c3B_k cfg) n i (pos + 1) :=
    lauBuildGraph_he_at hn (Nat.zero_le _) _ _ _ _ _ _ _ hi1 hi2 (by omega) (by omega)
  have hweight : G.weightOf x = G.hv x + (lauELab (c3B_k cfg) n i pos + lauELab (c3B_k cfg) n i (pos + 1)) := by
    rw [weightOf_eq_of_mem_iff G x {e1, e2} hinc, Finset.sum_pair hne, he1, he2]
  have hu_x : lauUnidx (c3B_k cfg) n 0 x.val = (i, pos) :=
    lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n i pos hi1 hi2 hp1 (by omega))
  split_ifs with hodd hmem1 hmem2
  · -- Odd loop, non-hub (j ≥ 1)
    rw [c3BG_isOdd_iff] at hmem1
    obtain ⟨_, j, hj⟩ := hmem1
    have hu_j := c3BOddVert_unidx cfg n hn hn_odd j
    rw [hj, hu_x] at hu_j
    have h1 := (Prod.mk.inj hu_j).1; have h2 := (Prod.mk.inj hu_j).2
    have hpos_eq : pos = 2 * (c3OddIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.hubPath, c3B_rH cfg)).2 - 1 := h2
    have hne0 : j.val ≠ 0 := by
      intro hz; apply hnot_hub
      have hps : c3OddIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.hubPath, c3B_rH cfg) = (cfg.hubPath, c3B_rH cfg) := by
        rw [hz]; rfl
      rw [hps] at h1 h2; exact Prod.ext h1 (by omega)
    have hloop := c3BG_hv_odd_loop cfg n hn hn_rH hn_odd j.val j.isLt
    simp only [hne0, ite_false] at hloop
    rw [hj, ← h1, ← hpos_eq] at hloop
    have : pos + 1 = 2 * (c3OddIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.hubPath, c3B_rH cfg)).2 := by
      have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
      have hd1 : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
      have hdk : c3B_d cfg < c3B_k cfg := by dsimp only [c3B_k]; unfold c3B_d; omega
      have hb := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j.val
      omega
    rw [hweight, this]; exact hloop
  · -- Regular odd vertex
    have hσ : c3BSigma cfg n hn hn_rH hn_odd x = x := by
      rw [c3BSigma_odd cfg n hn hn_rH hn_odd x (by rw [hu_x]; exact hodd) (by rw [hu_x]; dsimp only; omega)]
      exact cycleShift_not_mem hmem1
    have hhv : G.hv x = lauVLab (c3B_k cfg) n i pos :=
      c3BG_hv_eq cfg n hn hn_rH hn_odd x i pos _ hσ
    rw [hweight, hhv]
    have hp_rw : pos = 2 * ((pos + 1) / 2) - 1 := by omega
    have hbase := lau_odd_weight_eq (c3B_k cfg) n i ((pos + 1) / 2) hi1 hi2 (by omega) (by omega)
    rw [← hp_rw, show 2 * ((pos + 1) / 2) = pos + 1 by omega] at hbase
    exact hbase
  · -- Even loop, non-cut (j ≥ 1)
    have hmem2' := (c3BG_isEven_iff cfg n hn hn_rH i pos hi1 hi2 hp1 (by omega)).mp hmem2
    obtain ⟨a, j, hj⟩ := hmem2'
    have hu_j := c3BEvenVert_unidx cfg n hn hn_rH a.val a.isLt j
    rw [hj, hu_x] at hu_j
    have h1 := (Prod.mk.inj hu_j).1; have h2 := (Prod.mk.inj hu_j).2
    have hne0 : j.val ≠ 0 := by
      intro hz; apply hnot_cut
      have hps : c3EvenIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.pCut, (a.val + 1) * c3B_step cfg) =
          (cfg.pCut, (a.val + 1) * c3B_step cfg) := by rw [hz]; rfl
      rw [hps] at h1 h2; dsimp only at h1 h2
      have hpos_eq : pos = (a.val + 1) * (2 * c3B_step cfg) := by rw [h2]; ring
      exact ⟨by have := a.isLt; omega, h1, by rw [hpos_eq, Nat.mul_mod_left],
        by rw [hpos_eq, Nat.mul_div_cancel _ (by unfold c3B_step; omega)]; omega,
        by rw [hpos_eq, Nat.mul_div_cancel _ (by unfold c3B_step; omega)]; omega⟩
    have hloop := c3BG_hv_even_loop cfg n hn hn_rH hn_odd a j.val j.isLt
    simp only [hne0, ite_false] at hloop
    rw [hj, ← h1] at hloop
    have h2' : 2 * (c3EvenIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.pCut, (a.val + 1) * c3B_step cfg)).2 = pos := h2.symm
    rw [h2'] at hloop
    rw [hweight, hloop]; exact c3B_W3_eq cfg n (by omega)
  · -- Regular even vertex
    have hσ : c3BSigma cfg n hn hn_rH hn_odd x = x := by
      rw [c3BSigma_even cfg n hn hn_rH hn_odd x (by rw [hu_x]; dsimp only; omega)]
      apply cyclesShift_not_mem
      intro L hL hxL; exact hmem2 ⟨L, hL, hxL⟩
    have hhv : G.hv x = lauVLab (c3B_k cfg) n i pos :=
      c3BG_hv_eq cfg n hn hn_rH hn_odd x i pos _ hσ
    rw [hweight, hhv]
    have hp_rw : pos = 2 * (pos / 2) := by omega
    have hbase := lau_even_weight_eq (c3B_k cfg) n i (pos / 2) hi1 hi2 (by omega) (by omega)
    rw [← hp_rw] at hbase
    exact hbase

/-! ### Complete Subcase 3B theorem from `C3BCfg` -/

private theorem c3BG_weight_lt {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 1 ≤ n) :
    lauW1 (c3B_k cfg) n < lauW1 (c3B_k cfg) n + c3B_step cfg ∧
    lauW1 (c3B_k cfg) n + c3B_step cfg < lauW2 (c3B_k cfg) n := by
  have hw2 := lauW2_eq_W1_add (c3B_k cfg) n hn
  have hk := c3B_k_add_1 cfg
  have hs := c3B_step_ge_2 cfg
  omega

theorem c3BG_weight_of_coord {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (i pos : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg) (hp1 : 1 ≤ pos) (hp2 : pos ≤ 2 * n - 1) :
    let G := c3BG cfg n hn hn_rH hn_odd
    let x := mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)
    let W1 := lauW1 (c3B_k cfg) n
    let W2 := lauW2 (c3B_k cfg) n
    let W3 := W1 + c3B_step cfg
    (pos % 2 = 1 → G.weightOf x = W1 ∨ G.weightOf x = W3) ∧
    (pos % 2 = 0 → G.weightOf x = W2 ∨ G.weightOf x = W3) ∧
    ((i, pos) = (cfg.hubPath, 2 * c3B_rH cfg - 1) → G.weightOf x = W3) ∧
    ((cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 0 ∧
      1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts) → G.weightOf x = W3) ∧
    (pos = 2 * n - 1 ∧ (c3TermPerm cfg.mode i ≠ i ∨
      (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i) ≠ ∅) → G.weightOf x = W3) ∧
    (pos % 2 = 1 ∧ pos < 2 * c3B_rH cfg - 1 → G.weightOf x = W1) ∧
    (pos % 2 = 0 ∧ 2 * (cfg.qCuts * c3B_step cfg) < pos → G.weightOf x = W2) := by
  dsimp only
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
  have hnot_odd_lt : ∀ (x : Fin (lauVertCount (c3B_k cfg) n 0)),
      (lauUnidx (c3B_k cfg) n 0 x.val).2 < 2 * c3B_rH cfg - 1 → x ∉ c3BOddList cfg n hn hn_odd := by
    intro x hx hmem
    rw [c3BG_isOdd_iff] at hmem
    obtain ⟨_, j, rfl⟩ := hmem
    rw [c3BOddVert_unidx] at hx
    have hd1 : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
    have hdk : c3B_d cfg < c3B_k cfg := by dsimp only [c3B_k]; unfold c3B_d; omega
    have hb := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j.val
    dsimp only at hx; omega
  have hnot_even_gt : ∀ (x : Fin (lauVertCount (c3B_k cfg) n 0)),
      2 * (cfg.qCuts * c3B_step cfg) < (lauUnidx (c3B_k cfg) n 0 x.val).2 →
      ¬ ∃ L ∈ c3BEvenList cfg n hn hn_rH, x ∈ L := by
    intro x hx ⟨L, hL, hmem⟩
    rw [c3BEvenList, List.mem_ofFn] at hL; obtain ⟨a, rfl⟩ := hL
    rw [c3BEvenCycle, List.mem_ofFn] at hmem; obtain ⟨j, rfl⟩ := hmem
    rw [c3BEvenVert_unidx] at hx
    have h1 := (c3BEven_sb cfg a.val j.val (Nat.le_of_lt j.isLt)).2.2.2.1
    have hle : (a.val + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    dsimp only at hx; omega
  have hwt_term : pos = 2 * n - 1 →
      (c3BG cfg n hn hn_rH hn_odd).weightOf (mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)) =
        if c3TermPerm cfg.mode i ≠ i ∨
           (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i) ≠ ∅
        then lauW1 (c3B_k cfg) n + c3B_step cfg
        else lauW1 (c3B_k cfg) n := by
    intro ht; subst ht; exact c3BG_weight_term cfg n hn hn_rH hn_odd i hi1 hi2
  have hwt_hub : (i, pos) = (cfg.hubPath, 2 * c3B_rH cfg - 1) →
      (c3BG cfg n hn hn_rH hn_odd).weightOf (mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)) =
        lauW1 (c3B_k cfg) n + c3B_step cfg := by
    intro hh; have h1 := (Prod.mk.inj hh).1; have h2 := (Prod.mk.inj hh).2; subst h1; subst h2
    exact c3BG_weight_hub cfg n hn hn_rH hn_odd
  have hwt_cut : (cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 0 ∧
      1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts) →
      (c3BG cfg n hn hn_rH hn_odd).weightOf (mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)) =
        lauW1 (c3B_k cfg) n + c3B_step cfg := by
    intro hc
    have hdm := Nat.div_add_mod pos (2 * c3B_step cfg)
    rw [hc.2.2.1] at hdm
    let a := pos / (2 * c3B_step cfg) - 1
    have ha : a < cfg.qCuts := by dsimp [a]; omega
    have hpos_eq : pos = 2 * ((a + 1) * c3B_step cfg) := by
      have : a + 1 = pos / (2 * c3B_step cfg) := by dsimp [a]; omega
      rw [this]; have : 2 * c3B_step cfg * (pos / (2 * c3B_step cfg)) = 2 * (pos / (2 * c3B_step cfg) * c3B_step cfg) := by ring
      omega
    have heq_v : mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2) =
        mkLauV hn (Nat.zero_le _) cfg.pCut (2 * ((a + 1) * c3B_step cfg))
          (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega)
            (by have : (a + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega); omega)) := by
      apply Fin.ext; change lauIdx _ _ _ i pos = lauIdx _ _ _ cfg.pCut (2 * ((a + 1) * c3B_step cfg))
      rw [hc.2.1, hpos_eq]
    rw [heq_v]; exact c3BG_weight_cut cfg n hn hn_rH hn_odd a ha
  refine ⟨?_, ?_, hwt_hub, hwt_cut, ?_, ?_, ?_⟩
  · intro hodd
    by_cases ht : pos = 2 * n - 1
    · rw [hwt_term ht]; split_ifs <;> [right; left] <;> rfl
    · by_cases hh : (i, pos) = (cfg.hubPath, 2 * c3B_rH cfg - 1)
      · right; exact hwt_hub hh
      · by_cases hc : cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 0 ∧
            1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts
        · right; exact hwt_cut hc
        · have hw := c3BG_weight_internal cfg n hn hn_rH hn_odd i pos hi1 hi2 hp1 (by omega) hh hc
          simp only [hodd, ite_true] at hw; rw [hw]; split_ifs <;> [right; left] <;> rfl
  · intro hev
    have hnt : pos ≠ 2 * n - 1 := by omega
    have hnh : (i, pos) ≠ (cfg.hubPath, 2 * c3B_rH cfg - 1) := by intro h; have := (Prod.mk.inj h).2; omega
    by_cases hc : cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 0 ∧
        1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts
    · right; exact hwt_cut hc
    · have hw := c3BG_weight_internal cfg n hn hn_rH hn_odd i pos hi1 hi2 hp1 (by omega) hnh hc
      simp only [show ¬ (pos % 2 = 1) by omega, ite_false] at hw; rw [hw]; split_ifs <;> [right; left] <;> rfl
  · rintro ⟨ht, hor⟩; rw [hwt_term ht, ite_eq_left hor]
  · rintro ⟨hodd, hlt⟩
    have hnh : (i, pos) ≠ (cfg.hubPath, 2 * c3B_rH cfg - 1) := by intro h; have := (Prod.mk.inj h).2; omega
    have hnc : ¬ (cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 0 ∧
        1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts) := by
      intro hc
      have hmod : pos % (2 * c3B_step cfg) = 0 := hc.2.2.1
      have h2 : pos % 2 = 0 := by
        rw [← Nat.mod_mod_of_dvd pos (show 2 ∣ 2 * c3B_step cfg from ⟨c3B_step cfg, rfl⟩), hmod]
      exact absurd h2 (by rw [hodd]; decide)
    have hw := c3BG_weight_internal cfg n hn hn_rH hn_odd i pos hi1 hi2 hp1 (by omega) hnh hnc
    simp only [hodd, ite_true] at hw
    have hu := lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)
    have hnm := hnot_odd_lt (mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)) (by change (lauUnidx (c3B_k cfg) n 0 (lauIdx (c3B_k cfg) n 0 i pos)).2 < _; rw [hu]; exact hlt)
    rw [hw, ite_eq_right hnm]
  · rintro ⟨hev, hgt⟩
    have hnh : (i, pos) ≠ (cfg.hubPath, 2 * c3B_rH cfg - 1) := by intro h; have := (Prod.mk.inj h).2; omega
    have hnc : ¬ (cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 0 ∧
        1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts) := by
      intro hc
      have hdm := Nat.div_add_mod pos (2 * c3B_step cfg)
      rw [hc.2.2.1] at hdm
      have hmul : 2 * c3B_step cfg * (pos / (2 * c3B_step cfg)) ≤ 2 * c3B_step cfg * cfg.qCuts :=
        Nat.mul_le_mul_left _ hc.2.2.2.2
      have : 2 * c3B_step cfg * cfg.qCuts = 2 * (cfg.qCuts * c3B_step cfg) := by ring
      omega
    have hw := c3BG_weight_internal cfg n hn hn_rH hn_odd i pos hi1 hi2 hp1 (by omega) hnh hnc
    simp only [show ¬ (pos % 2 = 1) by omega, ite_false] at hw
    have hu := lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)
    have hnm := hnot_even_gt (mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)) (by change _ < (lauUnidx (c3B_k cfg) n 0 (lauIdx (c3B_k cfg) n 0 i pos)).2; rw [hu]; exact hgt)
    rw [hw, ite_eq_right hnm]

theorem c3BG_weight_of_v {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (v : Fin (lauVertCount (c3B_k cfg) n 0)) (i pos : ℕ)
    (hv : lauUnidx (c3B_k cfg) n 0 v.val = (i, pos)) :
    let G := c3BG cfg n hn hn_rH hn_odd
    let W1 := lauW1 (c3B_k cfg) n
    let W2 := lauW2 (c3B_k cfg) n
    let W3 := W1 + c3B_step cfg
    (pos % 2 = 1 → G.weightOf v = W1 ∨ G.weightOf v = W3) ∧
    (pos % 2 = 0 → G.weightOf v = W2 ∨ G.weightOf v = W3) ∧
    ((i, pos) = (cfg.hubPath, 2 * c3B_rH cfg - 1) → G.weightOf v = W3) ∧
    ((cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 0 ∧
      1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts) → G.weightOf v = W3) ∧
    (pos = 2 * n - 1 ∧ (c3TermPerm cfg.mode i ≠ i ∨
      (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i) ≠ ∅) → G.weightOf v = W3) ∧
    (pos % 2 = 1 ∧ pos < 2 * c3B_rH cfg - 1 → G.weightOf v = W1) ∧
    (pos % 2 = 0 ∧ 2 * (cfg.qCuts * c3B_step cfg) < pos → G.weightOf v = W2) := by
  have hvu := lauIdx_unidx hn (Nat.zero_le _) v.isLt
  rw [hv] at hvu
  have hp2 : pos ≤ 2 * n - 1 := by have := hvu.1.2.2.2; split_ifs at this <;> omega
  have hv_eq : v = mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hvu.1.1 hvu.1.2.1 hvu.1.2.2.1 hp2) :=
    Fin.ext hvu.2.symm
  rw [hv_eq]
  exact c3BG_weight_of_coord cfg n hn hn_rH hn_odd i pos hvu.1.1 hvu.1.2.1 hvu.1.2.2.1 hp2

theorem c3BG_proper {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) :
    let G := c3BG cfg n hn hn_rH hn_odd
    ∀ e : Fin (lauEdgeCount (c3B_k cfg) n), G.weightOf (G.eu e) ≠ G.weightOf (G.ev e) := by
  dsimp only; intro e
  have he := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := c3B_step_ge_2 cfg
  have hlt_w := c3BG_weight_lt cfg n (by omega)
  have heu_u : lauUnidx (c3B_k cfg) n 0 ((c3BG cfg n hn hn_rH hn_odd).eu e).val = c3B_eu_coord cfg n e :=
    lauUnidx_idx hn (Nat.zero_le _) (c3B_heu_prop cfg n hn_rH e)
  have hev_u : lauUnidx (c3B_k cfg) n 0 ((c3BG cfg n hn hn_rH hn_odd).ev e).val = c3B_ev_coord cfg n e :=
    lauUnidx_idx hn (Nat.zero_le _) (c3B_hev_prop cfg n hn e)
  have hw_u := fun {i pos : ℕ} (h : c3B_eu_coord cfg n e = (i, pos)) =>
    c3BG_weight_of_v cfg n hn hn_rH hn_odd _ i pos (by rw [heu_u, h])
  have hw_v := fun {i pos : ℕ} (h : c3B_ev_coord cfg n e = (i, pos)) =>
    c3BG_weight_of_v cfg n hn hn_rH hn_odd _ i pos (by rw [hev_u, h])
  by_cases he1 : (lauEUnidx (c3B_k cfg) n e.val).2 = 1
  · have hwv1 := (hw_v (i := (lauEUnidx (c3B_k cfg) n e.val).1) (pos := 1)
      (by unfold c3B_ev_coord; exact Prod.ext rfl he1)).2.2.2.2.2.1 ⟨by decide, by omega⟩
    have heu_e : c3B_eu_coord cfg n e =
        if c3TermPerm cfg.mode (lauEUnidx (c3B_k cfg) n e.val).1 ≠ (lauEUnidx (c3B_k cfg) n e.val).1
        then (c3TermTarget cfg.mode (lauEUnidx (c3B_k cfg) n e.val).1, 2 * n - 1)
        else if cfg.leafTarget (lauEUnidx (c3B_k cfg) n e.val).1 ≠ 0
        then (cfg.leafTarget (lauEUnidx (c3B_k cfg) n e.val).1, 2 * n - 1)
        else if cfg.hubInit (lauEUnidx (c3B_k cfg) n e.val).1 = true
        then (cfg.hubPath, 2 * c3B_rH cfg - 1)
        else (cfg.pCut, 2 * c3B_step cfg) := by unfold c3B_eu_coord; dsimp only; rw [ite_eq_left he1]
    have hwu3 : (c3BG cfg n hn hn_rH hn_odd).weightOf ((c3BG cfg n hn hn_rH hn_odd).eu e) =
        lauW1 (c3B_k cfg) n + c3B_step cfg := by
      by_cases ht : c3TermPerm cfg.mode (lauEUnidx (c3B_k cfg) n e.val).1 ≠ (lauEUnidx (c3B_k cfg) n e.val).1
      · rw [ite_eq_left ht] at heu_e
        exact (hw_u heu_e).2.2.2.2.1 ⟨rfl, Or.inl (c3TermPerm_target_ne ht)⟩
      · rw [ite_eq_right ht] at heu_e
        by_cases hl : cfg.leafTarget (lauEUnidx (c3B_k cfg) n e.val).1 ≠ 0
        · rw [ite_eq_left hl] at heu_e
          exact (hw_u heu_e).2.2.2.2.1 ⟨rfl, Or.inr (by
            intro hempty
            have hmem : (lauEUnidx (c3B_k cfg) n e.val).1 ∈ (Finset.Icc 1 (c3B_k cfg)).filter
                (fun a => cfg.leafTarget a = cfg.leafTarget (lauEUnidx (c3B_k cfg) n e.val).1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he.1, he.2.1⟩, rfl⟩
            rw [hempty] at hmem; cases hmem)⟩
        · rw [ite_eq_right hl] at heu_e
          by_cases hh : cfg.hubInit (lauEUnidx (c3B_k cfg) n e.val).1 = true
          · rw [ite_eq_left hh] at heu_e
            exact (hw_u heu_e).2.2.1 rfl
          · rw [ite_eq_right hh] at heu_e
            have hq : cfg.qCuts ≥ 1 := by
              rcases cfg.hinit_cover _ he.1 he.2.1 with x | x | x | ⟨hq, _⟩
              · exact absurd x ht
              · exact absurd x hl
              · exact absurd x hh
              · exact hq
            exact (hw_u heu_e).2.2.2.1 ⟨hq, rfl, Nat.mod_self _,
              le_of_eq (Nat.div_self (by omega)).symm,
              by rw [Nat.div_self (by omega)]; exact hq⟩
    rw [hwu3, hwv1]; omega
  · by_cases hc : cfg.qCuts ≥ 1 ∧ (lauEUnidx (c3B_k cfg) n e.val).1 = cfg.pCut ∧
        (lauEUnidx (c3B_k cfg) n e.val).2 % (2 * c3B_step cfg) = 1 ∧
        1 ≤ (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) ∧
        (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) ≤ cfg.qCuts
    · have hdm := Nat.div_add_mod (lauEUnidx (c3B_k cfg) n e.val).2 (2 * c3B_step cfg)
      rw [hc.2.2.1] at hdm
      have hmul : 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) ≤
          2 * c3B_step cfg * cfg.qCuts := Nat.mul_le_mul_left _ hc.2.2.2.2
      have hcomm : 2 * c3B_step cfg * cfg.qCuts = 2 * (cfg.qCuts * c3B_step cfg) := by ring
      have hpos_odd : (lauEUnidx (c3B_k cfg) n e.val).2 % 2 = 1 := by
        rw [← hdm, show 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) =
          2 * (c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg))) by ring]; omega
      have hpos_lt : (lauEUnidx (c3B_k cfg) n e.val).2 < 2 * c3B_rH cfg - 1 := by omega
      have hwv1 := (hw_v rfl).2.2.2.2.2.1 ⟨hpos_odd, hpos_lt⟩
      have heu_c : c3B_eu_coord cfg n e =
          if (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 1 < cfg.qCuts
          then (cfg.pCut, 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg)
          else (cfg.hubPath, 2 * c3B_rH cfg - 1) := by
        unfold c3B_eu_coord; dsimp only; rw [ite_eq_right he1, ite_eq_left hc]
      have hwu3 : (c3BG cfg n hn hn_rH hn_odd).weightOf ((c3BG cfg n hn hn_rH hn_odd).eu e) =
          lauW1 (c3B_k cfg) n + c3B_step cfg := by
        by_cases hlt : (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 1 < cfg.qCuts
        · rw [ite_eq_left hlt] at heu_c
          have hpos_rw : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg =
              ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * (2 * c3B_step cfg) := by ring
          exact (hw_u heu_c).2.2.2.1 ⟨hc.1, rfl,
            by rw [hpos_rw, Nat.mul_mod_left],
            by rw [hpos_rw, Nat.mul_div_cancel _ (by omega)]; omega,
            by rw [hpos_rw, Nat.mul_div_cancel _ (by omega)]; omega⟩
        · rw [ite_eq_right hlt] at heu_c
          exact (hw_u heu_c).2.2.1 rfl
      rw [hwu3, hwv1]; omega
    · have heu_r : c3B_eu_coord cfg n e = ((lauEUnidx (c3B_k cfg) n e.val).1, (lauEUnidx (c3B_k cfg) n e.val).2 - 1) := by
        unfold c3B_eu_coord; dsimp only; rw [ite_eq_right he1, ite_eq_right hc]
      by_cases hodd : (lauEUnidx (c3B_k cfg) n e.val).2 % 2 = 1
      · by_cases hlt_s : (lauEUnidx (c3B_k cfg) n e.val).2 < 2 * c3B_rH cfg - 1
        · have hwv1 := (hw_v rfl).2.2.2.2.2.1 ⟨hodd, hlt_s⟩
          have hwu_c := (hw_u heu_r).2.1 (by omega)
          rw [hwv1]; rcases hwu_c with h | h <;> rw [h] <;> omega
        · have hwu2 := (hw_u heu_r).2.2.2.2.2.2 ⟨by omega, by omega⟩
          have hwv_c := (hw_v rfl).1 hodd
          rw [hwu2]; rcases hwv_c with h | h <;> rw [h] <;> omega
      · by_cases hlt_s : (lauEUnidx (c3B_k cfg) n e.val).2 - 1 < 2 * c3B_rH cfg - 1
        · have hwu1 := (hw_u heu_r).2.2.2.2.2.1 ⟨by omega, hlt_s⟩
          have hwv_c := (hw_v rfl).2.1 (by change (lauEUnidx (c3B_k cfg) n e.val).2 % 2 = 0; omega)
          rw [hwu1]; rcases hwv_c with h | h <;> rw [h] <;> omega
        · have hwv2 := (hw_v rfl).2.2.2.2.2.2 ⟨by change (lauEUnidx (c3B_k cfg) n e.val).2 % 2 = 0; omega, by change 2 * (cfg.qCuts * c3B_step cfg) < (lauEUnidx (c3B_k cfg) n e.val).2; omega⟩
          have hwu_c := (hw_u heu_r).1 (by omega)
          rw [hwv2]; rcases hwu_c with h | h <;> rw [h] <;> omega

end FA1D
