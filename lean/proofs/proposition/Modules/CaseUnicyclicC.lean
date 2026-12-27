import CaseUnicyclicB

namespace FA1D

/-! ### Component ID, representative vertices, leaves, odd cycle, and `case_unicyclic_of_cfg` -/

private def c3B_compId {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (ip : ℕ × ℕ) : ℕ :=
  if c3TermPerm cfg.mode ip.1 ≠ ip.1 then
    cfg.qCuts + c3TermComp cfg.mode ip.1
  else if cfg.qCuts ≥ 1 ∧ ip.1 = cfg.pCut ∧ ip.2 ≤ 2 * cfg.qCuts * c3B_step cfg then
    (ip.2 - 1) / (2 * c3B_step cfg) + 1
  else 0

private theorem c3B_compId_lt {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (ip : ℕ × ℕ) (hip1 : 1 ≤ ip.2) :
    c3B_compId cfg ip < c := by
  unfold c3B_compId
  have hcomp := cfg.hcomp_cnt
  have hst : 2 ≤ c3B_step cfg := c3B_step_ge_2 cfg
  split_ifs with ht hc
  · have hm : cfg.mode ≠ 0 := fun h0 => by simp [h0, c3TermPerm] at ht
    simp only [hm, ite_false] at hcomp
    have htc : c3TermComp cfg.mode ip.1 ≤ 2 := by
      rcases c3Term_perm_not_zero_mode ht with hm1 | hm2
      · rw [hm1]
        by_cases hi : ip.1 < 8
        · exact (by decide : ∀ j : Fin 8, c3TermComp 1 j.val ≤ 2) ⟨ip.1, hi⟩
        · match ip.1, hi with | n + 8, _ => simp [c3TermComp]
      · rw [hm2]
        by_cases hi : ip.1 < 12
        · exact (by decide : ∀ j : Fin 12, c3TermComp 2 j.val ≤ 2) ⟨ip.1, hi⟩
        · match ip.1, hi with | n + 12, _ => simp [c3TermComp]
    omega
  · have hq : (ip.2 - 1) / (2 * c3B_step cfg) < cfg.qCuts := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : cfg.qCuts * (2 * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg := by ring
      omega
    split_ifs at hcomp <;> omega
  · split_ifs at hcomp <;> omega

private theorem c3B_compId_edge {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (e : Fin (lauEdgeCount (c3B_k cfg) n)) :
    c3B_compId cfg (c3B_eu_coord cfg n e) = c3B_compId cfg (c3B_ev_coord cfg n e) := by
  have he := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := c3B_step_ge_2 cfg
  unfold c3B_eu_coord c3B_ev_coord; dsimp only
  split_ifs with he1 ht hl hh hc hlt
  · unfold c3B_compId; dsimp only
    have hnt_t : c3TermPerm cfg.mode (c3TermTarget cfg.mode (lauEUnidx (c3B_k cfg) n e.val).1) ≠
        c3TermTarget cfg.mode (lauEUnidx (c3B_k cfg) n e.val).1 := c3TermPerm_target_ne ht
    rw [ite_eq_left hnt_t, ite_eq_left ht, c3TermComp_target ht]
  · unfold c3B_compId; dsimp only
    have hdt := cfg.hlt_disj_term _ he.1 he.2.1 hl
    simp only [hdt.1, hdt.2, ne_eq, not_true_eq_false, ite_false]
    have hnc1 : ¬ (cfg.qCuts ≥ 1 ∧ cfg.leafTarget (lauEUnidx (c3B_k cfg) n e.val).1 = cfg.pCut ∧
        2 * n - 1 ≤ 2 * cfg.qCuts * c3B_step cfg) := by
      intro h; have : 2 * (cfg.qCuts * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg := by ring
      omega
    have hnc2 : ¬ (cfg.qCuts ≥ 1 ∧ (lauEUnidx (c3B_k cfg) n e.val).1 = cfg.pCut ∧
        (lauEUnidx (c3B_k cfg) n e.val).2 ≤ 2 * cfg.qCuts * c3B_step cfg) := by
      intro ⟨hq, hp, _⟩; exact hl (cfg.hlt_disj_cut _ he.1 he.2.1 hq hp).1
    rw [ite_eq_right hnc1, ite_eq_right hnc2]
  · unfold c3B_compId; dsimp only
    have hnt_i := cfg.hinit_hub_disj_term _ he.1 he.2.1 hh
    have hnt_h : c3TermPerm cfg.mode cfg.hubPath = cfg.hubPath := by
      rcases cfg.hhub_odd with h | ⟨hq, hp⟩
      · exact cfg.hinit_hub_disj_term _ cfg.hHub_lo cfg.hHub_hi h
      · exact (cfg.hlt_disj_cut _ cfg.hHub_lo cfg.hHub_hi hq hp.symm).2.2
    simp only [hnt_h, hnt_i, ne_eq, not_true_eq_false, ite_false]
    have hnc1 : ¬ (cfg.qCuts ≥ 1 ∧ cfg.hubPath = cfg.pCut ∧ 2 * c3B_rH cfg - 1 ≤ 2 * cfg.qCuts * c3B_step cfg) := by
      intro h; have : 2 * (cfg.qCuts * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg := by ring
      omega
    have hnc2 : ¬ (cfg.qCuts ≥ 1 ∧ (lauEUnidx (c3B_k cfg) n e.val).1 = cfg.pCut ∧
        (lauEUnidx (c3B_k cfg) n e.val).2 ≤ 2 * cfg.qCuts * c3B_step cfg) := by
      intro ⟨hq, hp, _⟩; have := (cfg.hlt_disj_cut _ he.1 he.2.1 hq hp).2.1; rw [hh] at this; cases this
    rw [ite_eq_right hnc1, ite_eq_right hnc2]
  · rcases cfg.hinit_cover _ he.1 he.2.1 with x | x | x | ⟨hq, hp⟩
    · exact absurd x ht
    · exact absurd x hl
    · exact absurd x hh
    · unfold c3B_compId; dsimp only
      have hdc := cfg.hlt_disj_cut cfg.pCut cfg.hpCut_lo cfg.hpCut_hi hq rfl
      simp only [hp, hdc.2.2, ne_eq, not_true_eq_false, ite_false]
      have hle : 2 * c3B_step cfg ≤ 2 * cfg.qCuts * c3B_step cfg := by
        have := Nat.mul_le_mul_right (c3B_step cfg) hq
        have hc1 : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
        omega
      rw [ite_eq_left ⟨hq, trivial, hle⟩, ite_eq_left ⟨hq, trivial, by rw [he1]; omega⟩]
      rw [he1, Nat.sub_self, Nat.zero_div,
          show (2 * c3B_step cfg - 1) / (2 * c3B_step cfg) = 0 from Nat.div_eq_of_lt (by omega)]
  · unfold c3B_compId; dsimp only
    have hdc := cfg.hlt_disj_cut cfg.pCut cfg.hpCut_lo cfg.hpCut_hi hc.1 rfl
    simp only [hc.2.1, hdc.2.2, ne_eq, not_true_eq_false, ite_false]
    have hdm := Nat.div_add_mod (lauEUnidx (c3B_k cfg) n e.val).2 (2 * c3B_step cfg)
    rw [hc.2.2.1] at hdm
    have hq_le : (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) + 1 ≤ cfg.qCuts := by omega
    have hmul1 : ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg ≤
        cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    have hmul2 : 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) ≤
        2 * cfg.qCuts * c3B_step cfg := by
      calc 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg))
          ≤ 2 * c3B_step cfg * cfg.qCuts := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * cfg.qCuts * c3B_step cfg := by ring
    have hrew : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg =
        2 * (((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg) := by ring
    have hrew2 : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
    have hle1 : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg ≤
        2 * cfg.qCuts * c3B_step cfg := by omega
    have hle2 : (lauEUnidx (c3B_k cfg) n e.val).2 ≤ 2 * cfg.qCuts * c3B_step cfg := by
      have hpos_le : (lauEUnidx (c3B_k cfg) n e.val).2 ≤
          2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hmul3 : 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) + 1) ≤
          2 * c3B_step cfg * cfg.qCuts := Nat.mul_le_mul_left _ hq_le
      have hcomm : 2 * c3B_step cfg * cfg.qCuts = 2 * cfg.qCuts * c3B_step cfg := by ring
      omega
    rw [ite_eq_left ⟨hc.1, trivial, hle1⟩, ite_eq_left ⟨hc.1, trivial, hle2⟩]
    congr 1
    have hsub1 : (lauEUnidx (c3B_k cfg) n e.val).2 - 1 =
        ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) * (2 * c3B_step cfg) := by
      have : 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) =
          ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) * (2 * c3B_step cfg) := by ring
      omega
    have hsub2 : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg - 1 =
        (2 * c3B_step cfg - 1) + ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) * (2 * c3B_step cfg) := by
      rw [show (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2 =
          (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) + 1 by omega]
      have : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) + 1) * c3B_step cfg =
          2 * c3B_step cfg + ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) * (2 * c3B_step cfg) := by ring
      omega
    rw [hsub1, hsub2, Nat.mul_div_cancel _ (by omega),
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · unfold c3B_compId; dsimp only
    have hdc := cfg.hlt_disj_cut cfg.pCut cfg.hpCut_lo cfg.hpCut_hi hc.1 rfl
    have hnt_h : c3TermPerm cfg.mode cfg.hubPath = cfg.hubPath := by
      rcases cfg.hhub_odd with h | ⟨hq, hp⟩
      · exact cfg.hinit_hub_disj_term _ cfg.hHub_lo cfg.hHub_hi h
      · exact (cfg.hlt_disj_cut _ cfg.hHub_lo cfg.hHub_hi hq hp.symm).2.2
    simp only [hc.2.1, hnt_h, hdc.2.2, ne_eq, not_true_eq_false, ite_false]
    have hnc1 : ¬ (cfg.qCuts ≥ 1 ∧ cfg.hubPath = cfg.pCut ∧ 2 * c3B_rH cfg - 1 ≤ 2 * cfg.qCuts * c3B_step cfg) := by
      intro h; have : 2 * (cfg.qCuts * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg := by ring
      omega
    have hnc2 : ¬ (cfg.qCuts ≥ 1 ∧ True ∧
        (lauEUnidx (c3B_k cfg) n e.val).2 ≤ 2 * cfg.qCuts * c3B_step cfg) := by
      intro ⟨_, _, hle⟩
      have hdm := Nat.div_add_mod (lauEUnidx (c3B_k cfg) n e.val).2 (2 * c3B_step cfg)
      rw [hc.2.2.1] at hdm
      have hqeq : (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) = cfg.qCuts := by omega
      rw [hqeq] at hdm
      have : 2 * c3B_step cfg * cfg.qCuts = 2 * cfg.qCuts * c3B_step cfg := by ring
      omega
    rw [ite_eq_right hnc1, ite_eq_right hnc2]
  · unfold c3B_compId; dsimp only
    by_cases ht' : c3TermPerm cfg.mode (lauEUnidx (c3B_k cfg) n e.val).1 ≠ (lauEUnidx (c3B_k cfg) n e.val).1
    · rw [ite_eq_left ht', ite_eq_left ht']
    · rw [ite_eq_right ht', ite_eq_right ht']
      by_cases hcut : cfg.qCuts ≥ 1 ∧ (lauEUnidx (c3B_k cfg) n e.val).1 = cfg.pCut
      · have hle_iff : (lauEUnidx (c3B_k cfg) n e.val).2 - 1 ≤ 2 * cfg.qCuts * c3B_step cfg ↔
            (lauEUnidx (c3B_k cfg) n e.val).2 ≤ 2 * cfg.qCuts * c3B_step cfg := by
          constructor
          · intro hle
            by_contra hgt
            have heq : (lauEUnidx (c3B_k cfg) n e.val).2 = 2 * cfg.qCuts * c3B_step cfg + 1 := by omega
            apply hc
            have hrw : 2 * cfg.qCuts * c3B_step cfg + 1 = 1 + cfg.qCuts * (2 * c3B_step cfg) := by ring
            exact ⟨hcut.1, hcut.2,
              by rw [heq, hrw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)],
              by rw [heq, hrw, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]; exact hcut.1,
              by rw [heq, hrw, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]⟩
          · omega
        by_cases hle : (lauEUnidx (c3B_k cfg) n e.val).2 ≤ 2 * cfg.qCuts * c3B_step cfg
        · rw [ite_eq_left ⟨hcut.1, hcut.2, by omega⟩, ite_eq_left ⟨hcut.1, hcut.2, hle⟩]
          congr 1
          have hne_m : (lauEUnidx (c3B_k cfg) n e.val).2 % (2 * c3B_step cfg) ≠ 1 := by
            intro hm; apply hc
            have hdm := Nat.div_add_mod (lauEUnidx (c3B_k cfg) n e.val).2 (2 * c3B_step cfg)
            rw [hm] at hdm
            have hpos_q : 1 ≤ (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) := by
              by_contra hz
              have hz0 : (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) = 0 :=
                Nat.eq_zero_of_not_pos (fun hp => hz hp)
              rw [hz0, Nat.mul_zero, Nat.zero_add] at hdm; exact he1 hdm.symm
            have hle_q : (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) ≤ cfg.qCuts := by
              by_contra hgt
              have h1 : (cfg.qCuts + 1) * (2 * c3B_step cfg) ≤
                  ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) * (2 * c3B_step cfg) :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : (cfg.qCuts + 1) * (2 * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg + 2 * c3B_step cfg := by ring
              have h3 : ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) * (2 * c3B_step cfg) =
                  2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) := by ring
              omega
            exact ⟨hcut.1, hcut.2, hm, hpos_q, hle_q⟩
          have hdm := Nat.div_add_mod ((lauEUnidx (c3B_k cfg) n e.val).2 - 1) (2 * c3B_step cfg)
          have hdm2 := Nat.div_add_mod ((lauEUnidx (c3B_k cfg) n e.val).2 - 1 - 1) (2 * c3B_step cfg)
          have hmod_ne0 : ((lauEUnidx (c3B_k cfg) n e.val).2 - 1) % (2 * c3B_step cfg) ≠ 0 := by
            intro h0; apply hne_m
            have h1 : (lauEUnidx (c3B_k cfg) n e.val).2 =
                1 + (((lauEUnidx (c3B_k cfg) n e.val).2 - 1) / (2 * c3B_step cfg)) * (2 * c3B_step cfg) := by
              have : 2 * c3B_step cfg * (((lauEUnidx (c3B_k cfg) n e.val).2 - 1) / (2 * c3B_step cfg)) =
                  (((lauEUnidx (c3B_k cfg) n e.val).2 - 1) / (2 * c3B_step cfg)) * (2 * c3B_step cfg) := by ring
              omega
            rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hmod_pos : 1 ≤ ((lauEUnidx (c3B_k cfg) n e.val).2 - 1) % (2 * c3B_step cfg) := by omega
          have hmod_lt : ((lauEUnidx (c3B_k cfg) n e.val).2 - 1) % (2 * c3B_step cfg) < 2 * c3B_step cfg :=
            Nat.mod_lt _ (by omega)
          have hrew : (lauEUnidx (c3B_k cfg) n e.val).2 - 1 - 1 =
              (((lauEUnidx (c3B_k cfg) n e.val).2 - 1) % (2 * c3B_step cfg) - 1) +
              (((lauEUnidx (c3B_k cfg) n e.val).2 - 1) / (2 * c3B_step cfg)) * (2 * c3B_step cfg) := by
            have : 2 * c3B_step cfg * (((lauEUnidx (c3B_k cfg) n e.val).2 - 1) / (2 * c3B_step cfg)) =
                (((lauEUnidx (c3B_k cfg) n e.val).2 - 1) / (2 * c3B_step cfg)) * (2 * c3B_step cfg) := by ring
            omega
          rw [hrew, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        · have hle' : ¬ ((lauEUnidx (c3B_k cfg) n e.val).2 - 1 ≤ 2 * cfg.qCuts * c3B_step cfg) :=
            fun h => hle (hle_iff.mp h)
          rw [ite_eq_right (fun h => hle' h.2.2), ite_eq_right (fun h => hle h.2.2)]
      · rw [ite_eq_right (fun h => hcut ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hcut ⟨h.1, h.2.1⟩)]

/-- Representative vertex for each component `cid ∈ Fin c`. -/
private def c3B_rep {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (cid : ℕ) : Fin (lauVertCount (c3B_k cfg) n 0) :=
  if cid = 0 then
    mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
      (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by have : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl; omega) (by omega))
  else if h : cid ≤ cfg.qCuts then
    mkLauV hn (Nat.zero_le _) cfg.pCut ((cid - 1) * (2 * c3B_step cfg) + 1)
      (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega)
        (by
          have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
          have : (cid - 1) * (2 * c3B_step cfg) ≤ (cfg.qCuts - 1) * (2 * c3B_step cfg) :=
            Nat.mul_le_mul_right _ (by omega)
          have : (cfg.qCuts - 1) * (2 * c3B_step cfg) ≤ cfg.qCuts * (2 * c3B_step cfg) :=
            Nat.mul_le_mul_right _ (by omega)
          have : cfg.qCuts * (2 * c3B_step cfg) = 2 * (cfg.qCuts * c3B_step cfg) := by ring
          omega))
  else if hm1 : cfg.mode = 1 then
    let p := if cid = cfg.qCuts + 1 then 1 else 2
    mkLauV hn (Nat.zero_le _) p (2 * n - 1)
      (c3B_vp cfg n p _ (by dsimp [p]; split_ifs <;> omega)
        (by
          have hk : c3B_k cfg = 7 := by
            rcases c3B_mode_bound cfg with h0 | ⟨_, hk7⟩ | ⟨h2, _⟩
            · exact absurd (h0.symm.trans hm1) (by decide)
            · exact hk7
            · exact absurd (h2.symm.trans hm1) (by decide)
          dsimp [p]; split_ifs <;> omega)
        (by omega) le_rfl)
  else if hm2 : cfg.mode = 2 then
    let p := if cid = cfg.qCuts + 1 then 5 else 7
    mkLauV hn (Nat.zero_le _) p (2 * n - 1)
      (c3B_vp cfg n p _ (by dsimp [p]; split_ifs <;> omega)
        (by
          have hk : c3B_k cfg = 11 := by
            rcases c3B_mode_bound cfg with h0 | ⟨h1, _⟩ | ⟨_, hk11⟩
            · exact absurd (h0.symm.trans hm2) (by decide)
            · exact absurd (h1.symm.trans hm2) (by decide)
            · exact hk11
          dsimp [p]; split_ifs <;> omega)
        (by omega) le_rfl)
  else
    mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
      (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by have : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl; omega) (by omega))

private theorem c3B_rep_cid {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (cid : Fin c) :
    c3B_compId cfg (lauUnidx (c3B_k cfg) n 0 (c3B_rep cfg n hn hn_rH cid.val).val) = cid.val := by
  have hcomp := cfg.hcomp_cnt
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := c3B_step_ge_2 cfg
  unfold c3B_rep
  split_ifs with h0 hq hm1 hcid1 hm2 hcid2
  · dsimp only [mkLauV]; rw [lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))]
    unfold c3B_compId; dsimp only
    have hnt : c3TermPerm cfg.mode cfg.hubPath = cfg.hubPath := by
      rcases cfg.hhub_odd with h | ⟨hq', hp'⟩
      · exact cfg.hinit_hub_disj_term _ cfg.hHub_lo cfg.hHub_hi h
      · exact (cfg.hlt_disj_cut _ cfg.hHub_lo cfg.hHub_hi hq' hp'.symm).2.2
    simp only [hnt, ne_eq, not_true_eq_false, ite_false]
    have hnc : ¬ (cfg.qCuts ≥ 1 ∧ cfg.hubPath = cfg.pCut ∧ 2 * c3B_rH cfg - 1 ≤ 2 * cfg.qCuts * c3B_step cfg) := by
      intro h; have : 2 * (cfg.qCuts * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg := by ring
      omega
    rw [ite_eq_right hnc]; omega
  · have hle : (cid.val - 1) * (2 * c3B_step cfg) + 1 ≤ 2 * cfg.qCuts * c3B_step cfg := by
      have : (cid.val - 1 + 1) * (2 * c3B_step cfg) ≤ cfg.qCuts * (2 * c3B_step cfg) :=
        Nat.mul_le_mul_right _ (by omega)
      have h1 : (cid.val - 1 + 1) * (2 * c3B_step cfg) = (cid.val - 1) * (2 * c3B_step cfg) + 2 * c3B_step cfg := by ring
      have h2 : cfg.qCuts * (2 * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg := by ring
      omega
    have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
    dsimp only [mkLauV]; rw [lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega))]
    unfold c3B_compId; dsimp only
    have hdc := cfg.hlt_disj_cut cfg.pCut cfg.hpCut_lo cfg.hpCut_hi (by omega) rfl
    simp only [hdc.2.2, ne_eq, not_true_eq_false, ite_false]
    rw [ite_eq_left ⟨by omega, trivial, hle⟩, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]; omega
  · have hk7 : c3B_k cfg = 7 := by rcases c3B_mode_bound cfg with h | ⟨_, k7⟩ | ⟨h, _⟩ <;> [exact absurd (h.symm.trans hm1) (by decide); exact k7; exact absurd (h.symm.trans hm1) (by decide)]
    dsimp only [mkLauV]; rw [lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n _ _ (by simp only [hcid1, ite_true]; omega) (by rw [hk7]; simp only [hcid1, ite_true]; omega) (by omega) le_rfl)]
    unfold c3B_compId; dsimp only
    have hlt_c := cid.isLt
    simp only [hm1, show ¬ ((1 : ℕ) = 0) by decide, ite_false] at hcomp
    simp only [hcid1, hm1, ite_true]; rw [ite_eq_left (by decide : c3TermPerm 1 1 ≠ 1)]; simp [c3TermComp]
  · have hk7 : c3B_k cfg = 7 := by rcases c3B_mode_bound cfg with h | ⟨_, k7⟩ | ⟨h, _⟩ <;> [exact absurd (h.symm.trans hm1) (by decide); exact k7; exact absurd (h.symm.trans hm1) (by decide)]
    dsimp only [mkLauV]; rw [lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n _ _ (by simp only [hcid1, ite_false]; omega) (by rw [hk7]; simp only [hcid1, ite_false]; omega) (by omega) le_rfl)]
    unfold c3B_compId; dsimp only
    have hlt_c := cid.isLt
    simp only [hm1, show ¬ ((1 : ℕ) = 0) by decide, ite_false] at hcomp
    have h2 : cid.val = cfg.qCuts + 2 := by omega
    simp only [h2, hm1, show cfg.qCuts + 2 ≠ cfg.qCuts + 1 by omega, ite_false]; rw [ite_eq_left (by decide : c3TermPerm 1 2 ≠ 2)]; simp [c3TermComp]
  · have hk11 : c3B_k cfg = 11 := by rcases c3B_mode_bound cfg with h | ⟨h, _⟩ | ⟨_, k11⟩ <;> [exact absurd (h.symm.trans hm2) (by decide); exact absurd (h.symm.trans hm2) (by decide); exact k11]
    dsimp only [mkLauV]; rw [lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n _ _ (by simp only [hcid2, ite_true]; omega) (by rw [hk11]; simp only [hcid2, ite_true]; omega) (by omega) le_rfl)]
    unfold c3B_compId; dsimp only
    have hlt_c := cid.isLt
    simp only [hm2, show ¬ ((2 : ℕ) = 0) by decide, ite_false] at hcomp
    simp only [hcid2, hm2, ite_true]; rw [ite_eq_left (by decide : c3TermPerm 2 5 ≠ 5)]; simp [c3TermComp]
  · have hk11 : c3B_k cfg = 11 := by rcases c3B_mode_bound cfg with h | ⟨h, _⟩ | ⟨_, k11⟩ <;> [exact absurd (h.symm.trans hm2) (by decide); exact absurd (h.symm.trans hm2) (by decide); exact k11]
    dsimp only [mkLauV]; rw [lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n _ _ (by simp only [hcid2, ite_false]; omega) (by rw [hk11]; simp only [hcid2, ite_false]; omega) (by omega) le_rfl)]
    unfold c3B_compId; dsimp only
    have hlt_c := cid.isLt
    simp only [hm2, show ¬ ((2 : ℕ) = 0) by decide, ite_false] at hcomp
    have h2 : cid.val = cfg.qCuts + 2 := by omega
    simp only [h2, hm2, show cfg.qCuts + 2 ≠ cfg.qCuts + 1 by omega, ite_false]; rw [ite_eq_left (by decide : c3TermPerm 2 7 ≠ 7)]; simp [c3TermComp]
  · exfalso
    have hm0 : cfg.mode = 0 := by
      rcases c3B_mode_bound cfg with h | ⟨h1, _⟩ | ⟨h2, _⟩
      · exact h
      · exact absurd h1 hm1
      · exact absurd h2 hm2
    simp only [hm0, ite_true] at hcomp
    have := cid.isLt; omega

private theorem c3BG_path_adj {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (i pos : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg) (hp1 : 2 ≤ pos) (hp2 : pos ≤ 2 * n - 1)
    (hnc : ¬ (cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 1 ∧
      1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts)) :
    (c3BG cfg n hn hn_rH hn_odd).toSimpleGraph.Adj
      (mkLauV hn (Nat.zero_le _) i (pos - 1) (c3B_vp cfg n i (pos - 1) hi1 hi2 (by omega) (by omega)))
      (mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 (by omega) hp2)) := by
  let G := c3BG cfg n hn hn_rH hn_odd
  refine ⟨lauMkE (k := c3B_k cfg) i pos hi1 hi2 (by omega) hp2, ?_⟩
  have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) hi1 hi2 (show 1 ≤ pos by omega) hp2
  have heu : G.eu (lauMkE (k := c3B_k cfg) i pos hi1 hi2 (by omega) hp2) =
      mkLauV hn (Nat.zero_le _) i (pos - 1) (c3B_vp cfg n i (pos - 1) hi1 hi2 (by omega) (by omega)) := by
    rw [lauBuildGraph_eu_iff]; unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only
    rw [ite_eq_right (by omega : ¬ (pos = 1)), ite_eq_right hnc]
  have hev : G.ev (lauMkE (k := c3B_k cfg) i pos hi1 hi2 (by omega) hp2) =
      mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 (by omega) hp2) := by
    rw [lauBuildGraph_ev_iff]; exact hu
  exact Sym2.eq_iff.mpr (Or.inl ⟨heu, hev⟩)

private theorem c3BG_reach_seg {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (i a b : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * n - 1)
    (hnc : ∀ pos, a < pos → pos ≤ b →
      ¬ (cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 1 ∧
        1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts)) :
    (c3BG cfg n hn hn_rH hn_odd).toSimpleGraph.Reachable
      (mkLauV hn (Nat.zero_le _) i a (c3B_vp cfg n i a hi1 hi2 ha (by omega)))
      (mkLauV hn (Nat.zero_le _) i b (c3B_vp cfg n i b hi1 hi2 (by omega) hb)) := by
  let f : ℕ → Fin (lauVertCount (c3B_k cfg) n 0) := fun t =>
    if ht : 1 ≤ t ∧ t ≤ 2 * n - 1 then mkLauV hn (Nat.zero_le _) i t (c3B_vp cfg n i t hi1 hi2 ht.1 ht.2)
    else mkLauV hn (Nat.zero_le _) i a (c3B_vp cfg n i a hi1 hi2 ha (by omega))
  have hch := reachable_of_chain (c3BG cfg n hn hn_rH hn_odd) f a b hab (fun t h1 h2 => by
    have ha1 : 1 ≤ t ∧ t ≤ 2 * n - 1 := ⟨by omega, by omega⟩
    have ha2 : 1 ≤ t + 1 ∧ t + 1 ≤ 2 * n - 1 := ⟨by omega, by omega⟩
    simp only [f, ha1, ha2]
    have := c3BG_path_adj cfg n hn hn_rH hn_odd i (t + 1) hi1 hi2 (by omega) (by omega)
      (hnc (t + 1) (by omega) (by omega))
    simpa [Nat.add_sub_cancel] using this)
  simpa [f, ha, show a ≤ 2 * n - 1 by omega, show 1 ≤ b by omega, hb] using hch

private theorem c3BG_reach_rep {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (v : Fin (lauVertCount (c3B_k cfg) n 0)) :
    (c3BG cfg n hn hn_rH hn_odd).toSimpleGraph.Reachable
      (c3B_rep cfg n hn hn_rH (c3B_compId cfg (lauUnidx (c3B_k cfg) n 0 v.val))) v := by
  let G := c3BG cfg n hn hn_rH hn_odd
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := c3B_step_ge_2 cfg
  have hreach_term : ∀ i : ℕ, (hi1 : 1 ≤ i) → (hi2 : i ≤ c3B_k cfg) →
      c3TermPerm cfg.mode i ≠ i →
      G.toSimpleGraph.Reachable
        (mkLauV hn (Nat.zero_le _) i 1 (c3B_vp cfg n i 1 hi1 hi2 (by omega) (by omega)))
        (mkLauV hn (Nat.zero_le _) (c3TermTarget cfg.mode i) (2 * n - 1)
          (c3B_vp cfg n _ _ (c3TermTarget_bounds (c3B_mode_bound cfg) hi1 hi2).1
            (c3TermTarget_bounds (c3B_mode_bound cfg) hi1 hi2).2 (by omega) le_rfl)) := by
    intro i hi1 hi2 hcyc
    refine SimpleGraph.Adj.reachable ⟨lauMkE (k := c3B_k cfg) i 1 hi1 hi2 (by omega) (by omega),
      Sym2.eq_iff.mpr (Or.inr ⟨?_, ?_⟩)⟩
    · rw [lauBuildGraph_eu_iff]
      have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) hi1 hi2 (show 1 ≤ 1 by omega) (by omega)
      unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only; simp [hcyc]
    · rw [lauBuildGraph_ev_iff]; exact lauUnidx_mkE (by omega : 1 ≤ n) hi1 hi2 (by omega) (by omega)
  have hreach_hub : ∀ i : ℕ, (hi1 : 1 ≤ i) → (hi2 : i ≤ c3B_k cfg) →
      cfg.hubInit i = true →
      G.toSimpleGraph.Reachable
        (mkLauV hn (Nat.zero_le _) i 1 (c3B_vp cfg n i 1 hi1 hi2 (by omega) (by omega)))
        (mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
          (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))) := by
    intro i hi1 hi2 hh
    refine SimpleGraph.Adj.reachable ⟨lauMkE (k := c3B_k cfg) i 1 hi1 hi2 (by omega) (by omega),
      Sym2.eq_iff.mpr (Or.inr ⟨?_, ?_⟩)⟩
    · rw [lauBuildGraph_eu_iff]
      have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) hi1 hi2 (show 1 ≤ 1 by omega) (by omega)
      have hnt := cfg.hinit_hub_disj_term i hi1 hi2 hh
      have hnl : cfg.leafTarget i = 0 := by
        by_contra hne; have := cfg.hlt_disj_hub i hi1 hi2 hne; rw [hh] at this; cases this
      unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only; simp [hnt, hnl, hh]
    · rw [lauBuildGraph_ev_iff]; exact lauUnidx_mkE (by omega : 1 ≤ n) hi1 hi2 (by omega) (by omega)
  have hreach_leaf : ∀ i : ℕ, (hi1 : 1 ≤ i) → (hi2 : i ≤ c3B_k cfg) →
      (hl : cfg.leafTarget i ≠ 0) →
      G.toSimpleGraph.Reachable
        (mkLauV hn (Nat.zero_le _) i 1 (c3B_vp cfg n i 1 hi1 hi2 (by omega) (by omega)))
        (mkLauV hn (Nat.zero_le _) (cfg.leafTarget i) (2 * n - 1)
          (c3B_vp cfg n _ _ ((cfg.hlt_bounds i hi1 hi2).resolve_left hl).1
            ((cfg.hlt_bounds i hi1 hi2).resolve_left hl).2 (by omega) le_rfl)) := by
    intro i hi1 hi2 hl
    refine SimpleGraph.Adj.reachable ⟨lauMkE (k := c3B_k cfg) i 1 hi1 hi2 (by omega) (by omega),
      Sym2.eq_iff.mpr (Or.inr ⟨?_, ?_⟩)⟩
    · rw [lauBuildGraph_eu_iff]
      have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) hi1 hi2 (show 1 ≤ 1 by omega) (by omega)
      have hnt := (cfg.hlt_disj_term i hi1 hi2 hl).1
      unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only; simp [hnt, hl]
    · rw [lauBuildGraph_ev_iff]; exact lauUnidx_mkE (by omega : 1 ≤ n) hi1 hi2 (by omega) (by omega)
  have hreach_last_cut : cfg.qCuts ≥ 1 →
      G.toSimpleGraph.Reachable
        (mkLauV hn (Nat.zero_le _) cfg.pCut (2 * cfg.qCuts * c3B_step cfg + 1)
          (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega)
            (by have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
                omega)))
        (mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
          (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))) := by
    intro hq
    have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
    refine SimpleGraph.Adj.reachable
      ⟨lauMkE (k := c3B_k cfg) cfg.pCut (2 * cfg.qCuts * c3B_step cfg + 1) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega),
       Sym2.eq_iff.mpr (Or.inr ⟨?_, ?_⟩)⟩
    · rw [lauBuildGraph_eu_iff]
      have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) cfg.hpCut_lo cfg.hpCut_hi
        (show 1 ≤ 2 * cfg.qCuts * c3B_step cfg + 1 by omega) (by omega)
      have hne1 : ¬ (2 * cfg.qCuts * c3B_step cfg + 1 = 1) := by
        have : 1 * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ hq; omega
      have hrw : 2 * cfg.qCuts * c3B_step cfg + 1 = 1 + cfg.qCuts * (2 * c3B_step cfg) := by ring
      have hmod : (2 * cfg.qCuts * c3B_step cfg + 1) % (2 * c3B_step cfg) = 1 := by
        rw [hrw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (2 * cfg.qCuts * c3B_step cfg + 1) / (2 * c3B_step cfg) = cfg.qCuts := by
        rw [hrw, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only
      rw [ite_eq_right hne1, ite_eq_left ⟨hq, rfl, hmod, by rw [hdiv]; exact hq, by rw [hdiv]⟩]
      rw [hdiv, ite_eq_right (by omega)]
    · rw [lauBuildGraph_ev_iff]
      exact lauUnidx_mkE (by omega : 1 ≤ n) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)
  have hreach_to_term : ∀ i pos : ℕ, (hi1 : 1 ≤ i) → (hi2 : i ≤ c3B_k cfg) → (hp1 : 1 ≤ pos) → (hp2 : pos ≤ 2 * n - 1) →
      (cfg.qCuts ≥ 1 → i = cfg.pCut → 2 * cfg.qCuts * c3B_step cfg + 1 ≤ pos) →
      G.toSimpleGraph.Reachable
        (mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2))
        (mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl)) := by
    intro i pos hi1 hi2 hp1 hp2 hsafe
    apply c3BG_reach_seg cfg n hn hn_rH hn_odd i pos (2 * n - 1) hi1 hi2 hp1 hp2 le_rfl
    intro p h1 _ hc'
    have hlo := hsafe hc'.1 hc'.2.1
    have hdm := Nat.div_add_mod p (2 * c3B_step cfg)
    rw [hc'.2.2.1] at hdm
    have hmul : 2 * c3B_step cfg * (p / (2 * c3B_step cfg)) ≤ 2 * c3B_step cfg * cfg.qCuts :=
      Nat.mul_le_mul_left _ hc'.2.2.2.2
    have hcomm : 2 * c3B_step cfg * cfg.qCuts = 2 * cfg.qCuts * c3B_step cfg := by ring
    omega
  have hterm_to_hub : ∀ i : ℕ, (hi1 : 1 ≤ i) → (hi2 : i ≤ c3B_k cfg) →
      c3TermPerm cfg.mode i = i → (cfg.qCuts ≥ 1 → i ≠ cfg.pCut) →
      G.toSimpleGraph.Reachable
        (mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl))
        (mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
          (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))) := by
    intro i hi1 hi2 hnt hnp
    have h1_to_term := hreach_to_term i 1 hi1 hi2 (by omega) (by omega) (fun hq hp => absurd hp (hnp hq))
    rcases cfg.hinit_cover i hi1 hi2 with hcyc | hl | hh | ⟨hq, hp⟩
    · exact absurd hnt hcyc
    · have hto_lt := hreach_leaf i hi1 hi2 hl
      have hlb := (cfg.hlt_bounds i hi1 hi2).resolve_left hl
      have hlt_nt := (cfg.hlt_disj_term i hi1 hi2 hl).2
      have hlt_to_hub : G.toSimpleGraph.Reachable
          (mkLauV hn (Nat.zero_le _) (cfg.leafTarget i) (2 * n - 1)
            (c3B_vp cfg n _ _ hlb.1 hlb.2 (by omega) le_rfl))
          (mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
            (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))) := by
        by_cases hlp : cfg.qCuts ≥ 1 ∧ cfg.leafTarget i = cfg.pCut
        · have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
          have hr := (hreach_to_term cfg.pCut (2 * cfg.qCuts * c3B_step cfg + 1)
            cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega) (fun _ _ => le_rfl)).symm.trans (hreach_last_cut hlp.1)
          have hv_eq : mkLauV hn (Nat.zero_le _) (cfg.leafTarget i) (2 * n - 1)
              (c3B_vp cfg n _ _ hlb.1 hlb.2 (by omega) le_rfl) =
            mkLauV hn (Nat.zero_le _) cfg.pCut (2 * n - 1)
              (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega) le_rfl) := by
            apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ _ _; rw [hlp.2]
          rw [hv_eq]; exact hr
        · have hlt_nl : cfg.leafTarget (cfg.leafTarget i) = 0 := cfg.hlt_not_target i hi1 hi2 hl
          rcases cfg.hinit_cover (cfg.leafTarget i) hlb.1 hlb.2 with h1' | hl' | hh' | ⟨hq', hp'⟩
          · exact absurd hlt_nt h1'
          · exact absurd hlt_nl hl'
          · exact (hreach_to_term _ 1 hlb.1 hlb.2 (by omega) (by omega)
              (fun hq hp => absurd ⟨hq, hp⟩ hlp)).symm.trans (hreach_hub _ hlb.1 hlb.2 hh')
          · exact absurd ⟨hq', hp'⟩ hlp
      exact h1_to_term.symm.trans (hto_lt.trans hlt_to_hub)
    · exact h1_to_term.symm.trans (hreach_hub i hi1 hi2 hh)
    · exact absurd hp (hnp hq)
  have hvu := lauIdx_unidx hn (Nat.zero_le _) v.isLt
  set i := (lauUnidx (c3B_k cfg) n 0 v.val).1
  set pos := (lauUnidx (c3B_k cfg) n 0 v.val).2
  have hi1 : 1 ≤ i := hvu.1.1; have hi2 : i ≤ c3B_k cfg := hvu.1.2.1
  have hp1 : 1 ≤ pos := hvu.1.2.2.1
  have hp2 : pos ≤ 2 * n - 1 := by have := hvu.1.2.2.2; split_ifs at this <;> omega
  have hv_eq : v = mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2) := by
    apply Fin.ext; exact hvu.2.symm
  symm
  rw [hv_eq, show lauUnidx (c3B_k cfg) n 0 (mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)).val = (i, pos)
    from lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n i pos hi1 hi2 hp1 hp2)]
  unfold c3B_compId; dsimp only
  split_ifs with ht hc
  · obtain ⟨a, b, cc, hab, hbc, hca, _ha_c, hb_c, hc_c, hmem, hrep_eq⟩ := c3TermComp_chain_eq ht
    have hpa : 1 ≤ a ∧ a ≤ c3B_k cfg := by
      rcases hmem with ha_eq | hb_eq | hc_eq
      · rw [← ha_eq]; exact ⟨hi1, hi2⟩
      · have hbi : a = c3TermTarget cfg.mode (c3TermTarget cfg.mode i) := by rw [← hca, ← hbc, ← hb_eq]
        have hb1 := c3TermTarget_bounds (c3B_mode_bound cfg) hi1 hi2
        rw [hbi]; exact c3TermTarget_bounds (c3B_mode_bound cfg) hb1.1 hb1.2
      · rw [← hca, ← hc_eq]; exact c3TermTarget_bounds (c3B_mode_bound cfg) hi1 hi2
    have hpb : 1 ≤ b ∧ b ≤ c3B_k cfg := by rw [← hab]; exact c3TermTarget_bounds (c3B_mode_bound cfg) hpa.1 hpa.2
    have hpc : 1 ≤ cc ∧ cc ≤ c3B_k cfg := by rw [← hbc]; exact c3TermTarget_bounds (c3B_mode_bound cfg) hpb.1 hpb.2
    have h_no_cut : ∀ x, c3TermPerm cfg.mode x ≠ x → 1 ≤ x → x ≤ c3B_k cfg → cfg.qCuts ≥ 1 → x ≠ cfg.pCut := by
      intro x hxc hx1 hx2 hq hp; exact hxc (cfg.hlt_disj_cut x hx1 hx2 hq hp).2.2
    have hstep_r : ∀ x, (hx1 : 1 ≤ x) → (hx2 : x ≤ c3B_k cfg) → c3TermPerm cfg.mode x ≠ x →
        G.toSimpleGraph.Reachable
          (mkLauV hn (Nat.zero_le _) x (2 * n - 1) (c3B_vp cfg n x (2 * n - 1) hx1 hx2 (by omega) le_rfl))
          (mkLauV hn (Nat.zero_le _) (c3TermTarget cfg.mode x) (2 * n - 1)
            (c3B_vp cfg n _ _ (c3TermTarget_bounds (c3B_mode_bound cfg) hx1 hx2).1
              (c3TermTarget_bounds (c3B_mode_bound cfg) hx1 hx2).2 (by omega) le_rfl)) := by
      intro x hx1 hx2 hxc
      exact (hreach_to_term x 1 hx1 hx2 (by omega) (by omega)
        (fun hq hp => absurd hp (h_no_cut x hxc hx1 hx2 hq))).symm.trans (hreach_term x hx1 hx2 hxc)
    have hto_a : G.toSimpleGraph.Reachable
        (mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl))
        (mkLauV hn (Nat.zero_le _) a (2 * n - 1) (c3B_vp cfg n a (2 * n - 1) hpa.1 hpa.2 (by omega) le_rfl)) := by
      rcases hmem with ha_eq | hb_eq | hc_eq
      · have heq : mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl) =
            mkLauV hn (Nat.zero_le _) a (2 * n - 1) (c3B_vp cfg n a (2 * n - 1) hpa.1 hpa.2 (by omega) le_rfl) := by
          apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ _ _; rw [ha_eq]
        rw [heq]
      · have heq0 : mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl) =
            mkLauV hn (Nat.zero_le _) b (2 * n - 1) (c3B_vp cfg n b (2 * n - 1) hpb.1 hpb.2 (by omega) le_rfl) := by
          apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ _ _; rw [hb_eq]
        have r1 : G.toSimpleGraph.Reachable
            (mkLauV hn (Nat.zero_le _) b (2 * n - 1) (c3B_vp cfg n b (2 * n - 1) hpb.1 hpb.2 (by omega) le_rfl))
            (mkLauV hn (Nat.zero_le _) cc (2 * n - 1) (c3B_vp cfg n cc (2 * n - 1) hpc.1 hpc.2 (by omega) le_rfl)) := by
          have := hstep_r b hpb.1 hpb.2 hb_c
          have heq : mkLauV hn (Nat.zero_le _) (c3TermTarget cfg.mode b) (2 * n - 1)
              (c3B_vp cfg n _ _ (c3TermTarget_bounds (c3B_mode_bound cfg) hpb.1 hpb.2).1
                (c3TermTarget_bounds (c3B_mode_bound cfg) hpb.1 hpb.2).2 (by omega) le_rfl) =
            mkLauV hn (Nat.zero_le _) cc (2 * n - 1) (c3B_vp cfg n cc (2 * n - 1) hpc.1 hpc.2 (by omega) le_rfl) := by
            apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ _ _; rw [hbc]
          rw [heq] at this; exact this
        have r2 : G.toSimpleGraph.Reachable
            (mkLauV hn (Nat.zero_le _) cc (2 * n - 1) (c3B_vp cfg n cc (2 * n - 1) hpc.1 hpc.2 (by omega) le_rfl))
            (mkLauV hn (Nat.zero_le _) a (2 * n - 1) (c3B_vp cfg n a (2 * n - 1) hpa.1 hpa.2 (by omega) le_rfl)) := by
          have := hstep_r cc hpc.1 hpc.2 hc_c
          have heq : mkLauV hn (Nat.zero_le _) (c3TermTarget cfg.mode cc) (2 * n - 1)
              (c3B_vp cfg n _ _ (c3TermTarget_bounds (c3B_mode_bound cfg) hpc.1 hpc.2).1
                (c3TermTarget_bounds (c3B_mode_bound cfg) hpc.1 hpc.2).2 (by omega) le_rfl) =
            mkLauV hn (Nat.zero_le _) a (2 * n - 1) (c3B_vp cfg n a (2 * n - 1) hpa.1 hpa.2 (by omega) le_rfl) := by
            apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ _ _; rw [hca]
          rw [heq] at this; exact this
        rw [heq0]; exact r1.trans r2
      · have heq0 : mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl) =
            mkLauV hn (Nat.zero_le _) cc (2 * n - 1) (c3B_vp cfg n cc (2 * n - 1) hpc.1 hpc.2 (by omega) le_rfl) := by
          apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ _ _; rw [hc_eq]
        have := hstep_r cc hpc.1 hpc.2 hc_c
        have heq : mkLauV hn (Nat.zero_le _) (c3TermTarget cfg.mode cc) (2 * n - 1)
            (c3B_vp cfg n _ _ (c3TermTarget_bounds (c3B_mode_bound cfg) hpc.1 hpc.2).1
              (c3TermTarget_bounds (c3B_mode_bound cfg) hpc.1 hpc.2).2 (by omega) le_rfl) =
          mkLauV hn (Nat.zero_le _) a (2 * n - 1) (c3B_vp cfg n a (2 * n - 1) hpa.1 hpa.2 (by omega) le_rfl) := by
          apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ _ _; rw [hca]
        rw [heq] at this; rw [heq0]; exact this
    have hrep_a : c3B_rep cfg n hn hn_rH (cfg.qCuts + c3TermComp cfg.mode i) =
        mkLauV hn (Nat.zero_le _) a (2 * n - 1) (c3B_vp cfg n a (2 * n - 1) hpa.1 hpa.2 (by omega) le_rfl) := by
      unfold c3B_rep
      rcases hrep_eq with ⟨hc1, ha_eq⟩ | ⟨hc2, ha_eq⟩
      · rw [hc1, ite_eq_right (by omega), dite_eq_right (by omega)]
        rcases c3Term_perm_not_zero_mode ht with hm1 | hm2
        · rw [dite_eq_left hm1]; simp [hm1] at ha_eq; apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ a _; simp [ha_eq]
        · rw [dite_eq_right (by omega), dite_eq_left hm2]; simp [hm2] at ha_eq; apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ a _; simp [ha_eq]
      · rw [hc2, ite_eq_right (by omega), dite_eq_right (by omega)]
        rcases c3Term_perm_not_zero_mode ht with hm1 | hm2
        · rw [dite_eq_left hm1]; simp [hm1] at ha_eq; apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ a _; simp [ha_eq]
        · rw [dite_eq_right (by omega), dite_eq_left hm2]; simp [hm2] at ha_eq; apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ a _; simp [ha_eq]
    rw [hrep_a]
    exact (hreach_to_term i pos hi1 hi2 hp1 hp2 (fun hq hp => absurd hp (h_no_cut i ht hi1 hi2 hq))).trans hto_a
  · let a := (pos - 1) / (2 * c3B_step cfg)
    have ha_lt : a < cfg.qCuts := by
      dsimp [a]; rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : cfg.qCuts * (2 * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg := by ring
      omega
    have hdm := Nat.div_add_mod (pos - 1) (2 * c3B_step cfg)
    have hlo : a * (2 * c3B_step cfg) + 1 ≤ pos := by
      have : 2 * c3B_step cfg * a = a * (2 * c3B_step cfg) := by ring
      dsimp [a] at *; omega
    have hhi : pos ≤ (a + 1) * (2 * c3B_step cfg) := by
      have hlt_m := Nat.mod_lt (pos - 1) (by omega : 0 < 2 * c3B_step cfg)
      have h1 : (a + 1) * (2 * c3B_step cfg) = a * (2 * c3B_step cfg) + 2 * c3B_step cfg := by ring
      have h2 : 2 * c3B_step cfg * a = a * (2 * c3B_step cfg) := by ring
      dsimp [a] at *; omega
    have hrep_eq : c3B_rep cfg n hn hn_rH (a + 1) =
        mkLauV hn (Nat.zero_le _) cfg.pCut (a * (2 * c3B_step cfg) + 1)
          (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega)
            (by have : (a + 1) * (2 * c3B_step cfg) ≤ cfg.qCuts * (2 * c3B_step cfg) :=
                  Nat.mul_le_mul_right _ (by omega)
                have : cfg.qCuts * (2 * c3B_step cfg) = 2 * (cfg.qCuts * c3B_step cfg) := by ring
                omega)) := by
      have hne0 : ¬ (a + 1 = 0) := Nat.succ_ne_zero a
      have hle_q : a + 1 ≤ cfg.qCuts := by have := ha_lt; omega
      unfold c3B_rep; rw [ite_eq_right hne0, dite_eq_left hle_q]; simp
    rw [hrep_eq]; symm
    have hseg := c3BG_reach_seg cfg n hn hn_rH hn_odd cfg.pCut (a * (2 * c3B_step cfg) + 1) pos
      cfg.hpCut_lo cfg.hpCut_hi (by omega) hlo (by omega)
      (fun p h1 h2 hc' => by
        have hdm' := Nat.div_add_mod p (2 * c3B_step cfg)
        rw [hc'.2.2.1] at hdm'
        have hmul1 : a * (2 * c3B_step cfg) < p / (2 * c3B_step cfg) * (2 * c3B_step cfg) := by
          have : 2 * c3B_step cfg * (p / (2 * c3B_step cfg)) = p / (2 * c3B_step cfg) * (2 * c3B_step cfg) := by ring
          omega
        have hdiv_gt : a < p / (2 * c3B_step cfg) := by
          by_contra hle; have := Nat.mul_le_mul_right (2 * c3B_step cfg) (by omega : p / (2 * c3B_step cfg) ≤ a); omega
        have hge : (a + 1) * (2 * c3B_step cfg) + 1 ≤ p := by
          have := Nat.mul_le_mul_right (2 * c3B_step cfg) (by omega : a + 1 ≤ p / (2 * c3B_step cfg))
          have : 2 * c3B_step cfg * (p / (2 * c3B_step cfg)) = p / (2 * c3B_step cfg) * (2 * c3B_step cfg) := by ring
          omega
        omega)
    have heq_p : mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2) =
        mkLauV hn (Nat.zero_le _) cfg.pCut pos (c3B_vp cfg n cfg.pCut pos cfg.hpCut_lo cfg.hpCut_hi hp1 hp2) := by
      apply Fin.ext; change lauIdx _ _ _ i pos = lauIdx _ _ _ cfg.pCut pos; rw [hc.2.1]
    rw [heq_p]; exact hseg
  · have hrep0 : c3B_rep cfg n hn hn_rH 0 =
        mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
          (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)) := by
      simp [c3B_rep]
    rw [hrep0]
    by_cases hpc : cfg.qCuts ≥ 1 ∧ i = cfg.pCut
    · have hc_eq : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
      have hgt : 2 * cfg.qCuts * c3B_step cfg + 1 ≤ pos := by
        by_contra hle; exact hc ⟨hpc.1, hpc.2, by omega⟩
      have h1 := c3BG_reach_seg cfg n hn hn_rH hn_odd cfg.pCut (2 * cfg.qCuts * c3B_step cfg + 1) pos
        cfg.hpCut_lo cfg.hpCut_hi (by omega) hgt hp2
        (fun p h1 _ hc' => by
          have hdm := Nat.div_add_mod p (2 * c3B_step cfg); rw [hc'.2.2.1] at hdm
          have hmul : 2 * c3B_step cfg * (p / (2 * c3B_step cfg)) ≤ 2 * c3B_step cfg * cfg.qCuts :=
            Nat.mul_le_mul_left _ hc'.2.2.2.2
          have : 2 * c3B_step cfg * cfg.qCuts = 2 * cfg.qCuts * c3B_step cfg := by ring
          omega)
      have heq_p : mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2) =
          mkLauV hn (Nat.zero_le _) cfg.pCut pos (c3B_vp cfg n cfg.pCut pos cfg.hpCut_lo cfg.hpCut_hi hp1 hp2) := by
        apply Fin.ext; change lauIdx _ _ _ i pos = lauIdx _ _ _ cfg.pCut pos; rw [hpc.2]
      rw [heq_p]; exact h1.symm.trans (hreach_last_cut hpc.1)
    · exact (hreach_to_term i pos hi1 hi2 hp1 hp2 (fun hq hp => absurd ⟨hq, hp⟩ hpc)).trans
        (hterm_to_hub i hi1 hi2 (not_not.mp ht) (fun hq hp => hpc ⟨hq, hp⟩))

private theorem c3BG_leaves_card {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) :
    (Finset.univ.filter (fun v : Fin (lauVertCount (c3B_k cfg) n 0) =>
      ((c3BG cfg n hn hn_rH hn_odd).incEdges v).card = 1)).card = ℓ := by
  let G := c3BG cfg n hn hn_rH hn_odd
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := c3B_step_ge_2 cfg
  let leafPaths := (Finset.Icc 1 (c3B_k cfg)).filter (fun i =>
    c3TermPerm cfg.mode i = i ∧ (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i) = ∅)
  have hEq : Finset.univ.filter (fun v : Fin (lauVertCount (c3B_k cfg) n 0) => (G.incEdges v).card = 1) =
      leafPaths.attach.image (fun i =>
        have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1
        mkLauV hn (Nat.zero_le _) i.val (2 * n - 1) (c3B_vp cfg n i.val (2 * n - 1) hi.1 hi.2 (by omega) le_rfl)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
    have hvu := lauIdx_unidx hn (Nat.zero_le _) v.isLt
    set i := (lauUnidx (c3B_k cfg) n 0 v.val).1; set pos := (lauUnidx (c3B_k cfg) n 0 v.val).2
    have hi1 : 1 ≤ i := hvu.1.1; have hi2 : i ≤ c3B_k cfg := hvu.1.2.1
    have hp1 : 1 ≤ pos := hvu.1.2.2.1
    have hp2 : pos ≤ 2 * n - 1 := by have := hvu.1.2.2.2; split_ifs at this <;> omega
    have hv_eq : v = mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2) := by
      apply Fin.ext; exact hvu.2.symm
    constructor
    · intro hdeg
      by_cases ht : pos = 2 * n - 1
      · rw [hv_eq] at hdeg
        have hdeg' := hdeg; simp only [ht] at hdeg'
        rw [card_incEdges_eq_of_mem_iff G _ _ (c3BG_term_inc cfg n hn hn_rH hn_odd i hi1 hi2)] at hdeg'
        have hcyc : c3TermPerm cfg.mode i = i := by
          by_contra hc
          have hnb := c3TermNext_bounds (c3B_mode_bound cfg) hi1 hi2
          have hne : lauMkE (k := c3B_k cfg) i (2 * n - 1) hi1 hi2 (by omega) le_rfl ≠
              lauMkE (k := c3B_k cfg) (c3TermNext cfg.mode i) 1 hnb.1 hnb.2 (by omega) (by omega) :=
            lauMkE_ne_of_snd (by omega) (by omega)
          rw [dite_eq_left hc, Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hdeg'
          omega
        have hemp : (Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i) = ∅ := by
          by_contra hne_s
          rcases Finset.nonempty_iff_ne_empty.mpr hne_s with ⟨a, ha⟩
          have hnot_m : lauMkE (k := c3B_k cfg) i (2 * n - 1) hi1 hi2 (by omega) le_rfl ∉
              ((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i)).attach.image
                (fun b => lauMkE (k := c3B_k cfg) b.val 1 (Finset.mem_Icc.mp (Finset.mem_filter.mp b.property).1).1
                  (Finset.mem_Icc.mp (Finset.mem_filter.mp b.property).1).2 (by omega) (by omega)) := by
            intro hm; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm
            obtain ⟨b, _, hb⟩ := hm
            have := congrArg (fun e => (lauEUnidx (c3B_k cfg) n e.val).2) hb
            rw [lauUnidx_mkE (by omega), lauUnidx_mkE (by omega)] at this; dsimp only at this; omega
          have hcard_pos : 0 < (((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.leafTarget a = i)).attach.image
                (fun b => lauMkE (k := c3B_k cfg) (n := n) b.val 1 (Finset.mem_Icc.mp (Finset.mem_filter.mp b.property).1).1
                  (Finset.mem_Icc.mp (Finset.mem_filter.mp b.property).1).2 le_rfl (show 1 ≤ 2 * n - 1 by omega))).card := by
            rw [Finset.card_pos]; exact ⟨_, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
          simp only [hcyc, ne_eq, not_true_eq_false, dite_false, Finset.card_insert_of_notMem hnot_m] at hdeg'
          omega
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi2⟩, hcyc, hemp⟩, ?_⟩
        rw [hv_eq]; apply Fin.ext; change lauIdx _ _ _ i (2 * n - 1) = lauIdx _ _ _ i pos; rw [ht]
      · exfalso
        rw [hv_eq] at hdeg
        by_cases hh : (i, pos) = (cfg.hubPath, 2 * c3B_rH cfg - 1)
        · have h1 := (Prod.mk.inj hh).1; have h2 := (Prod.mk.inj hh).2
          have hv_h : mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2) =
              mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
                (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)) := by
            apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ _ _; rw [h1, h2]
          rw [hv_h, card_incEdges_eq_of_mem_iff G _ _ (c3BG_hub_inc cfg n hn hn_rH hn_odd)] at hdeg
          have hne12 : lauMkE (k := c3B_k cfg) (n := n) cfg.hubPath (2 * c3B_rH cfg - 1) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega) ≠
              lauMkE (k := c3B_k cfg) (n := n) cfg.hubPath (2 * c3B_rH cfg) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega) :=
            lauMkE_ne_of_snd (by omega) (by omega)
          have hnm : lauMkE (k := c3B_k cfg) (n := n) cfg.hubPath (2 * c3B_rH cfg - 1) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega) ∉
              insert (lauMkE (k := c3B_k cfg) (n := n) cfg.hubPath (2 * c3B_rH cfg) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))
                ((((Finset.Icc 1 (c3B_k cfg)).filter (fun a => cfg.hubInit a = true)).attach.image
                    (fun a => lauMkE (k := c3B_k cfg) (n := n) a.val 1 (Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1).1
                      (Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1).2 le_rfl (by omega))) ∪
                 (if hq : cfg.qCuts ≥ 1 then
                    {lauMkE (k := c3B_k cfg) (n := n) cfg.pCut (2 * cfg.qCuts * c3B_step cfg + 1) cfg.hpCut_lo cfg.hpCut_hi (by omega)
                      (by have : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by { ring }
                          omega)}
                  else ∅)) := by
            simp only [Finset.mem_insert, hne12, false_or, Finset.mem_union]
            rintro (hm | hm)
            · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm
              obtain ⟨a, _, ha⟩ := hm; have := congrArg (fun e => (lauEUnidx (c3B_k cfg) n e.val).2) ha
              rw [lauUnidx_mkE (by omega), lauUnidx_mkE (by omega)] at this; dsimp only at this; omega
            · by_cases hq : cfg.qCuts ≥ 1
              · simp only [hq, dite_true, Finset.mem_singleton] at hm
                have := congrArg (fun e => (lauEUnidx (c3B_k cfg) n e.val).2) hm
                rw [lauUnidx_mkE (by omega), lauUnidx_mkE (by omega)] at this; dsimp only at this
                have : 2 * (cfg.qCuts * c3B_step cfg) = 2 * cfg.qCuts * c3B_step cfg := by ring
                omega
              · simp [hq] at hm
          rw [Finset.card_insert_of_notMem hnm] at hdeg
          exact absurd (Finset.card_eq_zero.mp (Nat.succ.inj hdeg)) (Finset.insert_ne_empty _ _)
        · by_cases hc : cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ pos % (2 * c3B_step cfg) = 0 ∧
              1 ≤ pos / (2 * c3B_step cfg) ∧ pos / (2 * c3B_step cfg) ≤ cfg.qCuts
          · have hdm := Nat.div_add_mod pos (2 * c3B_step cfg); rw [hc.2.2.1] at hdm
            let a := pos / (2 * c3B_step cfg) - 1; have ha : a < cfg.qCuts := by dsimp [a]; omega
            have hpos_eq : pos = 2 * ((a + 1) * c3B_step cfg) := by
              have : a + 1 = pos / (2 * c3B_step cfg) := by dsimp [a]; omega
              rw [this]; have : 2 * c3B_step cfg * (pos / (2 * c3B_step cfg)) = 2 * (pos / (2 * c3B_step cfg) * c3B_step cfg) := by ring
              omega
            have hv' : mkLauV hn (Nat.zero_le _) i pos (c3B_vp cfg n i pos hi1 hi2 hp1 hp2) =
                mkLauV hn (Nat.zero_le _) cfg.pCut (2 * ((a + 1) * c3B_step cfg))
                  (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega)
                    (by have : (a + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega); omega)) := by
              apply Fin.ext; change lauIdx _ _ _ i pos = lauIdx _ _ _ cfg.pCut (2 * ((a + 1) * c3B_step cfg)); rw [hc.2.1, hpos_eq]
            rw [hv', card_incEdges_eq_of_mem_iff G _ _ (c3BG_cut_inc cfg n hn hn_rH hn_odd a ha)] at hdeg
            rw [Finset.card_pair (lauMkE_ne_of_snd (n := n) (by omega) (by have : 2 * ((a + 1) * c3B_step cfg) = 2 * a * c3B_step cfg + 2 * c3B_step cfg := by ring
                                                                           omega))] at hdeg; omega
          · rw [card_incEdges_eq_of_mem_iff G _ _ (c3BG_reg_inc cfg n hn hn_rH hn_odd i pos hi1 hi2 hp1 (by omega) hh hc)] at hdeg
            rw [Finset.card_pair (lauMkE_ne_of_snd (by omega) (by omega))] at hdeg; omega
    · rintro ⟨j, hj, rfl⟩
      have hjm := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hjt := (Finset.mem_filter.mp hj).2.1
      have hjl := (Finset.mem_filter.mp hj).2.2
      rw [card_incEdges_eq_of_mem_iff G _ _ (c3BG_term_inc cfg n hn hn_rH hn_odd j hjm.1 hjm.2)]
      simp [hjt, hjl]
  rw [hEq, Finset.card_image_of_injective _ (fun a b heq => by
    have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1
    have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp b.property).1
    have h1 := lauIdx_inj hn (Nat.zero_le _) (c3B_vp cfg n a.val (2 * n - 1) ha.1 ha.2 (by omega) le_rfl)
      (c3B_vp cfg n b.val (2 * n - 1) hb.1 hb.2 (by omega) le_rfl) (congrArg Fin.val heq)
    exact Subtype.ext h1.1), Finset.card_attach]
  exact cfg.hleaf_cnt

private theorem c3BG_exists_odd_cycle {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) :
    ∃ (r : ℕ) (cyc : Fin (2 * r + 1) → Fin (lauVertCount (c3B_k cfg) n 0)),
      ∀ i : Fin (2 * r + 1),
        (c3BG cfg n hn hn_rH hn_odd).toSimpleGraph.Adj
          (cyc i) (cyc ⟨(i.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩) := by
  let G := c3BG cfg n hn hn_rH hn_odd
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := c3B_step_ge_2 cfg
  rcases cfg.hhub_odd with hh | ⟨hq, hp_eq⟩
  · -- Odd cycle of length 2*(rH - 1) + 1 = 2*rH - 1 along hubPath
    let r := c3B_rH cfg - 1
    let cyc : Fin (2 * r + 1) → Fin (lauVertCount (c3B_k cfg) n 0) := fun i =>
      mkLauV hn (Nat.zero_le _) cfg.hubPath (i.val + 1)
        (c3B_vp cfg n cfg.hubPath (i.val + 1) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))
    refine ⟨r, cyc, fun i => ?_⟩
    by_cases hlast : i.val + 1 < 2 * r + 1
    · have hmod : (i.val + 1) % (2 * r + 1) = i.val + 1 := Nat.mod_eq_of_lt hlast
      have hnc : ¬ (cfg.qCuts ≥ 1 ∧ cfg.hubPath = cfg.pCut ∧ (i.val + 2) % (2 * c3B_step cfg) = 1 ∧
          1 ≤ (i.val + 2) / (2 * c3B_step cfg) ∧ (i.val + 2) / (2 * c3B_step cfg) ≤ cfg.qCuts) := by
        intro hc; have := (cfg.hlt_disj_cut cfg.pCut cfg.hpCut_lo cfg.hpCut_hi hc.1 rfl).2.1
        rw [← hc.2.1, hh] at this; cases this
      have hadj := c3BG_path_adj cfg n hn hn_rH hn_odd cfg.hubPath (i.val + 2)
        cfg.hHub_lo cfg.hHub_hi (by omega) (by omega) hnc
      have h1 : cyc i = mkLauV hn (Nat.zero_le _) cfg.hubPath (i.val + 2 - 1)
          (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)) := rfl
      have h2 : cyc ⟨(i.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩ =
          mkLauV hn (Nat.zero_le _) cfg.hubPath (i.val + 2)
            (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)) := by
        apply Fin.ext; change lauIdx _ _ _ cfg.hubPath ((i.val + 1) % (2 * r + 1) + 1) = lauIdx _ _ _ cfg.hubPath (i.val + 2); rw [hmod]
      rw [h1, h2]; exact hadj
    · have hi_eq : i.val = 2 * r := by omega
      have hmod : (i.val + 1) % (2 * r + 1) = 0 := by rw [hi_eq, Nat.mod_self]
      have h1 : cyc i = mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * c3B_rH cfg - 1)
          (c3B_vp cfg n cfg.hubPath _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)) := by
        apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ _ _; congr 1; omega
      have h2 : cyc ⟨(i.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩ =
          mkLauV hn (Nat.zero_le _) cfg.hubPath 1
            (c3B_vp cfg n cfg.hubPath 1 cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)) := by
        apply Fin.ext; change lauIdx _ _ _ cfg.hubPath ((i.val + 1) % (2 * r + 1) + 1) = lauIdx _ _ _ cfg.hubPath 1; rw [hmod]
      rw [h1, h2]
      refine ⟨lauMkE (k := c3B_k cfg) cfg.hubPath 1 cfg.hHub_lo cfg.hHub_hi (by omega) (by omega),
        Sym2.eq_iff.mpr (Or.inl ⟨?_, ?_⟩)⟩
      · rw [lauBuildGraph_eu_iff]
        have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) cfg.hHub_lo cfg.hHub_hi (show 1 ≤ 1 by omega) (by omega)
        have hnt := cfg.hinit_hub_disj_term cfg.hubPath cfg.hHub_lo cfg.hHub_hi hh
        have hnl : cfg.leafTarget cfg.hubPath = 0 := by
          by_contra hne; have := cfg.hlt_disj_hub cfg.hubPath cfg.hHub_lo cfg.hHub_hi hne; rw [hh] at this; cases this
        unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only; simp [hnt, hnl, hh]
      · rw [lauBuildGraph_ev_iff]
        exact lauUnidx_mkE (by omega : 1 ≤ n) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)
  · -- 5-cycle on pCut = hubPath: (pCut, 2*qCuts*st + 1) .. (pCut, 2*qCuts*st + 5)
    have hc' : 2 * cfg.qCuts * c3B_step cfg = 2 * (cfg.qCuts * c3B_step cfg) := by ring
    let base := 2 * cfg.qCuts * c3B_step cfg + 1
    let cyc : Fin (2 * 2 + 1) → Fin (lauVertCount (c3B_k cfg) n 0) := fun i =>
      mkLauV hn (Nat.zero_le _) cfg.pCut (base + i.val)
        (c3B_vp cfg n cfg.pCut (base + i.val) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega))
    refine ⟨2, cyc, fun i => ?_⟩
    by_cases hlast : i.val + 1 < 5
    · have hmod : (i.val + 1) % 5 = i.val + 1 := Nat.mod_eq_of_lt hlast
      have hnc : ¬ (cfg.qCuts ≥ 1 ∧ cfg.pCut = cfg.pCut ∧ (base + i.val + 1) % (2 * c3B_step cfg) = 1 ∧
          1 ≤ (base + i.val + 1) / (2 * c3B_step cfg) ∧ (base + i.val + 1) / (2 * c3B_step cfg) ≤ cfg.qCuts) := by
        intro hc
        have hdm := Nat.div_add_mod (base + i.val + 1) (2 * c3B_step cfg); rw [hc.2.2.1] at hdm
        have hmul : 2 * c3B_step cfg * ((base + i.val + 1) / (2 * c3B_step cfg)) ≤ 2 * c3B_step cfg * cfg.qCuts :=
          Nat.mul_le_mul_left _ hc.2.2.2.2
        have hcomm : 2 * c3B_step cfg * cfg.qCuts = 2 * cfg.qCuts * c3B_step cfg := by ring
        omega
      have hadj := c3BG_path_adj cfg n hn hn_rH hn_odd cfg.pCut (base + i.val + 1)
        cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega) hnc
      have h1 : cyc i = mkLauV hn (Nat.zero_le _) cfg.pCut (base + i.val + 1 - 1)
          (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)) := rfl
      have h2 : cyc ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ =
          mkLauV hn (Nat.zero_le _) cfg.pCut (base + i.val + 1)
            (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)) := by
        apply Fin.ext; change lauIdx _ _ _ cfg.pCut (base + (i.val + 1) % 5) = lauIdx _ _ _ cfg.pCut (base + i.val + 1); rw [hmod, ← Nat.add_assoc]
      rw [h1, h2]; exact hadj
    · have hi_eq : i.val = 4 := by omega
      have hmod : (i.val + 1) % 5 = 0 := by rw [hi_eq]
      have h1 : cyc i = mkLauV hn (Nat.zero_le _) cfg.pCut (2 * c3B_rH cfg - 1)
          (c3B_vp cfg n cfg.pCut _ cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)) := by
        apply Fin.ext; change lauIdx _ _ _ _ _ = lauIdx _ _ _ _ _; congr 1; dsimp [base]; omega
      have h2 : cyc ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ =
          mkLauV hn (Nat.zero_le _) cfg.pCut base
            (c3B_vp cfg n cfg.pCut base cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)) := by
        apply Fin.ext; change lauIdx _ _ _ cfg.pCut (base + (i.val + 1) % 5) = lauIdx _ _ _ cfg.pCut base; rw [hmod]
      rw [h1, h2]
      refine ⟨lauMkE (k := c3B_k cfg) cfg.pCut base cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega),
        Sym2.eq_iff.mpr (Or.inl ⟨?_, ?_⟩)⟩
      · rw [lauBuildGraph_eu_iff]
        have hu := lauUnidx_mkE (k := c3B_k cfg) (by omega : 1 ≤ n) cfg.hpCut_lo cfg.hpCut_hi
          (show 1 ≤ base by omega) (by omega)
        have hne1 : ¬ (base = 1) := by
          have : 1 * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ hq; omega
        have hrw : base = 1 + cfg.qCuts * (2 * c3B_step cfg) := by dsimp [base]; ring
        have hmodb : base % (2 * c3B_step cfg) = 1 := by
          rw [hrw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdivb : base / (2 * c3B_step cfg) = cfg.qCuts := by
          rw [hrw, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        unfold c3B_eu_coord; dsimp only; rw [hu]; dsimp only
        rw [ite_eq_right hne1, ite_eq_left ⟨hq, rfl, hmodb, by rw [hdivb]; exact hq, by rw [hdivb]⟩]
        rw [hdivb, ite_eq_right (by omega), hp_eq]
      · rw [lauBuildGraph_ev_iff]
        exact lauUnidx_mkE (by omega : 1 ≤ n) cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)

/-- Main Subcase 3B theorem from any valid `C3BCfg c ℓ`, packaged via `ExplicitGraph.verify_all`. -/
theorem case_unicyclic_of_cfg {c ℓ N : ℕ} (cfg : C3BCfg c ℓ) :
    ∃ (p : ℕ) (G : SimpleGraph (Fin p)),
      N ≤ p ∧
      Nat.card G.ConnectedComponent = c ∧
      Nat.card G.edgeSet + c = p + c ∧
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
  let k := c3B_k cfg
  let d := c3B_d cfg
  let st := c3B_step cfg
  let rH := c3B_rH cfg
  let n := max (rH + (cfg.oddLen / k + 2) * d + 5) ((N + k) / (2 * k) + 3)
  have hrH : rH = cfg.qCuts * st + 3 := rfl
  have hk_ge : 3 ≤ k := by dsimp [k, c3B_k]; omega
  have hd_ge : 1 ≤ d := by dsimp [d, c3B_d]; omega
  have hst_ge : 2 ≤ st := c3B_step_ge_2 cfg
  have hn_odd : rH + (cfg.oddLen / k + 2) * d + 3 ≤ n := by
    have : rH + (cfg.oddLen / k + 2) * d + 5 ≤ n := le_max_left _ _; omega
  have hn_rH : rH + 2 ≤ n := by omega
  have hn : 2 ≤ n := by omega
  let G := c3BG cfg n hn hn_rH hn_odd
  let σ := c3BSigma cfg n hn hn_rH hn_odd
  have hN_le : N ≤ lauVertCount k n 0 := by
    have hn_N : (N + k) / (2 * k) + 3 ≤ n := le_max_right _ _
    unfold lauVertCount
    have hmul : (N + k) ≤ ((N + k) / (2 * k) + 1) * (2 * k) := by
      have hdm := Nat.div_add_mod (N + k) (2 * k)
      have hlt := Nat.mod_lt (N + k) (by omega : 0 < 2 * k)
      have : ((N + k) / (2 * k) + 1) * (2 * k) = 2 * k * ((N + k) / (2 * k)) + 2 * k := by ring
      omega
    have h2 : ((N + k) / (2 * k) + 1) * (2 * k) ≤ (2 * n - 1) * k := by
      calc ((N + k) / (2 * k) + 1) * (2 * k)
          = (2 * ((N + k) / (2 * k)) + 2) * k := by ring
        _ ≤ (2 * n - 1) * k := Nat.mul_le_mul_right k (by omega)
    omega
  let compId : Fin (lauVertCount k n 0) → Fin c := fun v =>
    ⟨c3B_compId cfg (lauUnidx k n 0 v.val),
      c3B_compId_lt cfg _ (lauIdx_unidx hn (Nat.zero_le _) v.isLt).1.2.2.1⟩
  let rep : Fin c → Fin (lauVertCount k n 0) := fun j => c3B_rep cfg n hn hn_rH j.val
  have hCompEdge : ∀ e : Fin (lauEdgeCount k n), compId (G.eu e) = compId (G.ev e) := by
    intro e; apply Fin.ext
    dsimp only [compId]
    have hu : lauUnidx k n 0 (G.eu e).val = c3B_eu_coord cfg n e := by
      change lauUnidx k n 0 (lauIdx k n 0 (c3B_eu_coord cfg n e).1 (c3B_eu_coord cfg n e).2) = _
      exact lauUnidx_idx hn (Nat.zero_le _) (c3B_heu_prop cfg n hn_rH e)
    have hv : lauUnidx k n 0 (G.ev e).val = c3B_ev_coord cfg n e := by
      change lauUnidx k n 0 (lauIdx k n 0 (c3B_ev_coord cfg n e).1 (c3B_ev_coord cfg n e).2) = _
      exact lauUnidx_idx hn (Nat.zero_le _) (c3B_hev_prop cfg n hn e)
    rw [hu, hv]; exact c3B_compId_edge cfg n hn_rH e
  have hCompRep : ∀ j : Fin c, compId (rep j) = j := by
    intro j; exact Fin.ext (c3B_rep_cid cfg n hn hn_rH j)
  have hCompReach : ∀ x : Fin (lauVertCount k n 0), G.toSimpleGraph.Reachable (rep (compId x)) x :=
    fun x => c3BG_reach_rep cfg n hn hn_rH hn_odd x
  obtain ⟨r, cyc, hCyc⟩ := c3BG_exists_odd_cycle cfg n hn hn_rH hn_odd
  let W1 := lauW1 k n
  let W2 := lauW2 k n
  let W3 := lauW1 k n + st
  have hW : W1 < W3 ∧ W3 < W2 := by
    have hw2 := lauW2_eq_W1_add k n (by omega)
    have hk := c3B_k_add_1 cfg
    dsimp only [W1, W2, W3]; omega
  have hw_mem : ∀ x, G.weightOf x = W1 ∨ G.weightOf x = W2 ∨ G.weightOf x = W3 := by
    intro x
    have hw := c3BG_weight_of_v cfg n hn hn_rH hn_odd x (lauUnidx (c3B_k cfg) n 0 x.val).1 (lauUnidx (c3B_k cfg) n 0 x.val).2 rfl
    by_cases hodd : (lauUnidx (c3B_k cfg) n 0 x.val).2 % 2 = 1
    · rcases hw.1 hodd with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
    · rcases hw.2.1 (by omega) with h | h <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
  have hx1 : ∃ x, G.weightOf x = W1 := by
    let x := mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * rH - 3)
      (c3B_vp cfg n cfg.hubPath (2 * rH - 3) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))
    refine ⟨x, ?_⟩
    have hw := c3BG_weight_of_v cfg n hn hn_rH hn_odd x cfg.hubPath (2 * rH - 3)
      (lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n cfg.hubPath (2 * rH - 3) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)))
    exact hw.2.2.2.2.2.1 ⟨by omega, by show 2 * rH - 3 < 2 * c3B_rH cfg - 1; change 2 * rH - 3 < 2 * rH - 1; omega⟩
  have hx2 : ∃ x, G.weightOf x = W2 := by
    let x := mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * rH)
      (c3B_vp cfg n cfg.hubPath (2 * rH) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))
    refine ⟨x, ?_⟩
    have hw := c3BG_weight_of_v cfg n hn hn_rH hn_odd x cfg.hubPath (2 * rH)
      (lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n cfg.hubPath (2 * rH) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)))
    exact hw.2.2.2.2.2.2 ⟨by omega, by change 2 * (cfg.qCuts * c3B_step cfg) < 2 * (cfg.qCuts * c3B_step cfg + 3); omega⟩
  have hx3 : ∃ x, G.weightOf x = W3 := by
    let x := mkLauV hn (Nat.zero_le _) cfg.hubPath (2 * rH - 1)
      (c3B_vp cfg n cfg.hubPath (2 * rH - 1) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega))
    refine ⟨x, ?_⟩
    have hw := c3BG_weight_of_v cfg n hn hn_rH hn_odd x cfg.hubPath (2 * rH - 1)
      (lauUnidx_idx hn (Nat.zero_le _) (c3B_vp cfg n cfg.hubPath (2 * rH - 1) cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)))
    exact hw.2.2.1 rfl
  have hinj_lab : Function.Injective (Sum.elim G.hv G.he) := by
    have hlo_v : ∀ x, lauVertCount k n 0 + 1 ≤ G.hv x := by
      intro x; change lauVertCount k n 0 + 1 ≤ lauVLab k n (lauUnidx k n 0 (σ x).val).1 (lauUnidx k n 0 (σ x).val).2
      exact (lauVLab_bounds (by omega) hn (Nat.zero_le _) (lauIdx_unidx hn (Nat.zero_le _) (σ x).isLt).1).1
    have hhi_e : ∀ e, G.he e ≤ lauEdgeCount k n := by
      intro e; change lauELab k n (lauEUnidx k n e.val).1 (lauEUnidx k n e.val).2 ≤ lauEdgeCount k n
      have he := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
      exact (lauELab_bounds (by omega) (by omega) he.1 he.2.1 he.2.2.1 he.2.2.2.1).2
    have hvc : lauEdgeCount k n ≤ lauVertCount k n 0 := by
      unfold lauEdgeCount lauVertCount; omega
    rintro (a | a) (b | b) h
    · congr 1
      have h2 := lauIdx_unidx hn (Nat.zero_le _) (σ a).isLt
      have h3 := lauIdx_unidx hn (Nat.zero_le _) (σ b).isLt
      have h1 := lauVLab_inj (by omega) hn (Nat.zero_le _) h2.1 h3.1 h
      have hidx : lauIdx k n 0 (lauUnidx k n 0 (σ a).val).1 (lauUnidx k n 0 (σ a).val).2 =
          lauIdx k n 0 (lauUnidx k n 0 (σ b).val).1 (lauUnidx k n 0 (σ b).val).2 :=
        congrArg (fun p => lauIdx k n 0 p.1 p.2) (Prod.ext h1.1 h1.2)
      exact σ.injective (Fin.ext (by rw [← h2.2, ← h3.2, hidx]))
    · exfalso; have := hlo_v a; have := hhi_e b; dsimp at h; omega
    · exfalso; have := hhi_e a; have := hlo_v b; dsimp at h; omega
    · congr 1
      have h2 := lauEIdx_unidx (by omega : 1 ≤ n) a.isLt
      have h3 := lauEIdx_unidx (by omega : 1 ≤ n) b.isLt
      have h1 := lauELab_inj (by omega) (by omega) h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h
      have hidx : lauEIdx k n (lauEUnidx k n a.val).1 (lauEUnidx k n a.val).2 =
          lauEIdx k n (lauEUnidx k n b.val).1 (lauEUnidx k n b.val).2 :=
        congrArg (fun p => lauEIdx k n p.1 p.2) (Prod.ext h1.1 h1.2)
      exact Fin.ext (by rw [← h2.2.2.2.2, ← h3.2.2.2.2, hidx])
  exact ⟨lauVertCount k n 0, G.verify_all (r := r) hN_le
    (lauBuildGraph_rank hn (Nat.zero_le _) (by omega))
    compId rep hCompEdge hCompRep hCompReach
    (c3BG_leaves_card cfg n hn hn_rH hn_odd)
    cyc hCyc
    (lauVLab_perm_lo (by omega) hn (Nat.zero_le _) σ)
    (lauVLab_perm_hi (by omega) hn (Nat.zero_le _) σ)
    (lauELab_idx_lo (by omega) hn)
    (lauELab_idx_hi (by omega) hn (Nat.zero_le _))
    hinj_lab
    W1 W2 W3 (by omega) (by omega) (by omega)
    hw_mem (c3BG_proper cfg n hn hn_rH hn_odd) hx1 hx2 hx3⟩

end FA1D
