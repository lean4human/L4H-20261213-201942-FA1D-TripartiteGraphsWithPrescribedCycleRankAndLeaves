import Case2B1

namespace FA1D

/-! ### Component ID, exact leaf count, and odd cycle for `c2StarG` -/

def c2StarCompId {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (ip : ℕ × ℕ) : ℕ :=
  let step := c2StepCut P.useAlt P.k P.u
  if ip.1 = 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ ip.2 ∧ ip.2 ≤ 2 * P.n - 2 then
    (2 * P.n - 2 - ip.2) / (2 * step) + 1
  else 0

theorem c2StarCompId_lt {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) (ip : ℕ × ℕ) :
    c2StarCompId P ip < c := by
  have hst := c2Star_step_ge P hℓ
  have hq_eq := P.hq_eq; have hq_pos := P.hq_pos
  have hq_lt : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
  unfold c2StarCompId; dsimp only
  split_ifs with hc
  · have htop_q : 2 * c2StarRTop P P.q - 1 = 2 * P.n - 1 - P.q * (2 * c2StepCut P.useAlt P.k P.u) := by
      unfold c2StarRTop
      have : P.q * (2 * c2StepCut P.useAlt P.k P.u) = 2 * (P.q * c2StepCut P.useAlt P.k P.u) := by ring
      omega
    have hlt : (2 * P.n - 2 - ip.2) / (2 * c2StepCut P.useAlt P.k P.u) < P.q := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    omega
  · omega

theorem c2StarCompId_edge {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (e : Fin (lauEdgeCount P.k P.n)) :
    c2StarCompId P (c2StarEUCoord P e) = c2StarCompId P (c2StarEVCoord P e) := by
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hst := c2Star_step_ge P hℓ
  have hq_lt : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
  have he := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
  have hhub_0 : ∀ j < P.d, c2StarCompId P (c2StarHubKey P j) = 0 := fun j _ => by
    unfold c2StarCompId c2StarHubKey; dsimp only; split_ifs <;> omega
  unfold c2StarEUCoord c2StarEVCoord; dsimp only
  by_cases h1 : (lauEUnidx P.k P.n e.val).2 = 1
  · have hnc : c2StarIsCut P (lauEUnidx P.k P.n e.val) = false := by
      cases hc : c2StarIsCut P _
      · rfl
      · obtain ⟨a, ha, hp⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hc
        have hlt := c2Star_rH_lt_top P hℓ P.hd_pos ha; have := congrArg Prod.snd hp; dsimp only at this; omega
    rw [ite_eq_left h1, hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]
    rw [hhub_0 _ (c2StarInitHub_lt P.hd_pos)]
    unfold c2StarCompId
    have hlt := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl
    rw [ite_eq_right (by omega)]
  · rw [ite_eq_right h1]
    split_ifs with hcut ha hdisc
    · obtain ⟨a, ha_le, hpeq⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hcut
      have hidx := c2Star_cut_idx P hℓ ha_le
      have hf := congrArg Prod.fst hpeq; have hs := congrArg Prod.snd hpeq; dsimp only at hf hs
      rw [hs, hidx] at ha ⊢
      have ht_a : 2 * c2StarRTop P a - 1 = 2 * P.n - 1 - a * (2 * c2StepCut P.useAlt P.k P.u) := by
        unfold c2StarRTop
        have : a * (2 * c2StepCut P.useAlt P.k P.u) = 2 * (a * c2StepCut P.useAlt P.k P.u) := by ring
        have : a * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ ha_le
        omega
      have ht_a1 : 2 * c2StarRTop P (a + 1) - 1 = 2 * P.n - 1 - (a + 1) * (2 * c2StepCut P.useAlt P.k P.u) := by
        unfold c2StarRTop
        have : (a + 1) * (2 * c2StepCut P.useAlt P.k P.u) = 2 * ((a + 1) * c2StepCut P.useAlt P.k P.u) := by ring
        have : (a + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
        omega
      have ht_q : 2 * c2StarRTop P P.q - 1 = 2 * P.n - 1 - P.q * (2 * c2StepCut P.useAlt P.k P.u) := by
        unfold c2StarRTop
        have : P.q * (2 * c2StepCut P.useAlt P.k P.u) = 2 * (P.q * c2StepCut P.useAlt P.k P.u) := by ring
        omega
      have hm1 : (a + 1) * (2 * c2StepCut P.useAlt P.k P.u) ≤ P.q * (2 * c2StepCut P.useAlt P.k P.u) := Nat.mul_le_mul_right _ (by omega)
      have hm2 : (a + 1) * (2 * c2StepCut P.useAlt P.k P.u) = a * (2 * c2StepCut P.useAlt P.k P.u) + 2 * c2StepCut P.useAlt P.k P.u := by ring
      have hlt_a := c2Star_rH_lt_top P hℓ P.hd_pos (show a + 1 ≤ P.q by omega)
      unfold c2StarCompId; dsimp only
      rw [hf]
      rw [ite_eq_left ⟨rfl, by omega, by omega⟩, ite_eq_left ⟨rfl, by omega, by omega⟩]
      have hd1 : (2 * P.n - 2 - (2 * c2StarRTop P a - 1 - 1)) / (2 * c2StepCut P.useAlt P.k P.u) = a := by
        have heq1 : 2 * P.n - 2 - (2 * c2StarRTop P a - 1 - 1) = a * (2 * c2StepCut P.useAlt P.k P.u) := by omega
        rw [heq1, Nat.mul_div_cancel a (by omega)]
      have hd2 : (2 * P.n - 2 - (2 * c2StarRTop P (a + 1) - 1)) / (2 * c2StepCut P.useAlt P.k P.u) = a := by
        have heq2 : 2 * P.n - 2 - (2 * c2StarRTop P (a + 1) - 1) = 2 * c2StepCut P.useAlt P.k P.u - 1 + a * (2 * c2StepCut P.useAlt P.k P.u) := by omega
        rw [heq2, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [hd1, hd2]
    · obtain ⟨a, ha_le, hpeq⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hcut
      have hidx := c2Star_cut_idx P hℓ ha_le
      have hf := congrArg Prod.fst hpeq; have hs := congrArg Prod.snd hpeq; dsimp only at hf hs
      have ha_eq : a = P.q := by rw [hs, hidx] at ha; omega
      subst ha_eq
      rw [hhub_0 0 P.hd_pos]
      unfold c2StarCompId; dsimp only
      rw [hf, hs, ite_eq_right (by omega)]
    · rw [hhub_0 _ (by omega)]
      unfold c2StarCompId; dsimp only; rw [ite_eq_right (by omega)]
    · unfold c2StarCompId; dsimp only
      by_cases hi1 : (lauEUnidx P.k P.n e.val).1 = 1
      · have hnot_cut_pos : (lauEUnidx P.k P.n e.val).2 ≠ 2 * c2StarRTop P P.q - 1 := by
          intro heq
          exact hcut ((c2Star_isCut_iff P hℓ he.2.2.2.1).mpr ⟨P.q, le_rfl, Prod.ext hi1 heq⟩)
        by_cases htop : (lauEUnidx P.k P.n e.val).2 = 2 * P.n - 1
        · exfalso; exact hcut ((c2Star_isCut_iff P hℓ he.2.2.2.1).mpr ⟨0, Nat.zero_le _, Prod.ext hi1 (by simp [c2StarRTop, htop])⟩)
        · by_cases hlo : 2 * c2StarRTop P P.q - 1 ≤ (lauEUnidx P.k P.n e.val).2
          · have hgt : 2 * c2StarRTop P P.q - 1 < (lauEUnidx P.k P.n e.val).2 := by omega
            have hc1 : (lauEUnidx P.k P.n e.val).1 = 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ (lauEUnidx P.k P.n e.val).2 - 1 ∧
                (lauEUnidx P.k P.n e.val).2 - 1 ≤ 2 * P.n - 2 := ⟨hi1, by omega, by omega⟩
            have hc2 : (lauEUnidx P.k P.n e.val).1 = 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ (lauEUnidx P.k P.n e.val).2 ∧
                (lauEUnidx P.k P.n e.val).2 ≤ 2 * P.n - 2 := ⟨hi1, by omega, by omega⟩
            rw [ite_eq_left hc1, ite_eq_left hc2]
            have hne_mod : (2 * P.n - 1 - (lauEUnidx P.k P.n e.val).2) % (2 * c2StepCut P.useAlt P.k P.u) ≠ 0 := by
              intro hm; unfold c2StarIsCut at hcut; simp [hi1, hlo, hm] at hcut
            have hadd : 2 * P.n - 2 - ((lauEUnidx P.k P.n e.val).2 - 1) =
                (2 * P.n - 2 - (lauEUnidx P.k P.n e.val).2) + 1 := by omega
            have hnot_last : (2 * P.n - 2 - (lauEUnidx P.k P.n e.val).2 + 1) % (2 * c2StepCut P.useAlt P.k P.u) ≠ 0 := by
              rw [show 2 * P.n - 2 - (lauEUnidx P.k P.n e.val).2 + 1 = 2 * P.n - 1 - (lauEUnidx P.k P.n e.val).2 by omega]
              exact hne_mod
            rw [hadd]
            have hdiv_eq : ∀ x m : ℕ, 0 < m → (x + 1) % m ≠ 0 → (x + 1) / m = x / m := by
              intro x m hm hn
              have h1 := Nat.div_add_mod x m
              have h2 := Nat.mod_lt x hm
              by_cases hl : x % m + 1 < m
              · have heq : x + 1 = m * (x / m) + (x % m + 1) := by omega
                rw [heq, Nat.mul_add_div hm, Nat.div_eq_of_lt hl, add_zero]
              · exfalso; apply hn
                have heq : x + 1 = (x / m + 1) * m := by nlinarith
                rw [heq, Nat.mul_mod_left]
            rw [hdiv_eq _ _ (by omega) hnot_last]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem c2StarG_adj_edge {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d)))
    (e : Fin (lauEdgeCount P.k P.n)) :
    (c2StarG P hℓ σ).toSimpleGraph.Adj ((c2StarG P hℓ σ).eu e) ((c2StarG P hℓ σ).ev e) :=
  ⟨e, rfl⟩

private theorem c2StarG_path_reach {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d)))
    {i a b : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ P.k) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ if i ≤ P.d then 2 * P.n - 2 else 2 * P.n - 1)
    (hnocut : ∀ t, a < t → t ≤ b → c2StarIsCut P (i, t) = false) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let G := c2StarG P hℓ σ
    G.toSimpleGraph.Reachable
      (mkLauV (by omega) (Nat.le_of_lt hdk) i a (c2Star_vp P hℓ i a hi1 hi2 ha (by split_ifs at hb ⊢ <;> omega)))
      (mkLauV (by omega) (Nat.le_of_lt hdk) i b (c2Star_vp P hℓ i b hi1 hi2 (by omega) hb)) := by
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact SimpleGraph.Reachable.refl _
    · have hab' : a ≤ b := by omega
      have hb_le : b ≤ if i ≤ P.d then 2 * P.n - 2 else 2 * P.n - 1 := by split_ifs at hb ⊢ <;> omega
      have hprev := ih hab' hb_le (fun t h1 h2 => hnocut t h1 (by omega))
      have hb1_le : b + 1 ≤ 2 * P.n - 1 := by split_ifs at hb <;> omega
      let e : Fin (lauEdgeCount P.k P.n) := lauMkE i (b + 1) hi1 hi2 (by omega) hb1_le
      have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) hi1 hi2 (show 1 ≤ b + 1 by omega) hb1_le
      have heu : (c2StarG P hℓ σ).eu e =
          mkLauV (by omega) (Nat.le_of_lt hdk) i b (c2Star_vp P hℓ i b hi1 hi2 (by omega) hb_le) := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 = _
        unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_right (by omega)]; rfl
      have hev : (c2StarG P hℓ σ).ev e =
          mkLauV (by omega) (Nat.le_of_lt hdk) i (b + 1) (c2Star_vp P hℓ i (b + 1) hi1 hi2 (by omega) hb) := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 = _
        unfold c2StarEVCoord; dsimp only
        have hnc := hnocut (b + 1) (by omega) le_rfl
        have hnd : ¬ (b + 1 = 2 * P.n - 1 ∧ 2 ≤ i ∧ i ≤ P.d) := by
          intro ⟨ht, _, hd⟩; simp [hd] at hb; omega
        rw [hu, hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right hnd]
        rfl
      exact hprev.trans (by rw [← heu, ← hev]; exact (c2StarG_adj_edge P hℓ σ e).reachable)

theorem c2StarG_comp_card {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d))) :
    Nat.card (c2StarG P hℓ σ).toSimpleGraph.ConnectedComponent = c := by
  set G := c2StarG P hℓ σ
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hst := c2Star_step_ge P hℓ
  have hq_eq := P.hq_eq; have hq_pos := P.hq_pos; have hd_pos := P.hd_pos
  have hq_lt : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
  let hubV : ∀ j < P.d, Fin (lauVertCount P.k P.n P.d) := fun j hj =>
    mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj)
  have hinit_edge : ∀ i (hi1 : 1 ≤ i) (hi2 : i ≤ P.k),
      G.toSimpleGraph.Reachable
        (hubV (c2StarInitHub P.d ℓ i) (c2StarInitHub_lt P.hd_pos))
        (mkLauV (by omega) (Nat.le_of_lt hdk) i 1 (c2Star_vp P hℓ i 1 hi1 hi2 le_rfl (by split_ifs <;> omega))) := by
    intro i hi1 hi2
    let e : Fin (lauEdgeCount P.k P.n) := lauMkE i 1 hi1 hi2 (by omega) (by omega)
    have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) hi1 hi2 (show 1 ≤ 1 by omega) (by omega)
    have heu : G.eu e = hubV (c2StarInitHub P.d ℓ i) (c2StarInitHub_lt P.hd_pos) := by
      apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 = _
      unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_left rfl]; rfl
    have hev : G.ev e = mkLauV (by omega) (Nat.le_of_lt hdk) i 1 (c2Star_vp P hℓ i 1 hi1 hi2 le_rfl (by split_ifs <;> omega)) := by
      apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 = _
      unfold c2StarEVCoord; dsimp only
      have hnc : c2StarIsCut P (i, 1) = false := by
        cases hc : c2StarIsCut P (i, 1)
        · rfl
        · obtain ⟨a, ha, hp⟩ := (c2Star_isCut_iff P hℓ (by omega)).mp hc
          have := c2Star_rH_lt_top P hℓ P.hd_pos ha; have := congrArg Prod.snd hp; dsimp only at this; omega
      rw [hu, hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]
      rfl
    rw [← heu, ← hev]; exact (c2StarG_adj_edge P hℓ σ e).reachable
  have hdisc_edge : ∀ j (hj1 : 1 ≤ j) (hjd : j < P.d),
      G.toSimpleGraph.Reachable
        (mkLauV (by omega) (Nat.le_of_lt hdk) (j + 1) (2 * P.n - 2) (c2Star_vp P hℓ (j + 1) (2 * P.n - 2) (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)])))
        (hubV j (by omega)) := by
    intro j hj1 hjd
    let e : Fin (lauEdgeCount P.k P.n) := lauMkE (j + 1) (2 * P.n - 1) (by omega) (by omega) (by omega) le_rfl
    have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (show 1 ≤ j + 1 by omega) (by omega) (by omega : 1 ≤ 2 * P.n - 1) le_rfl
    have heu : G.eu e = mkLauV (by omega) (Nat.le_of_lt hdk) (j + 1) (2 * P.n - 2) (c2Star_vp P hℓ (j + 1) (2 * P.n - 2) (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)])) := by
      apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEUCoord P e).1 (c2StarEUCoord P e).2 = _
      unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_right (by omega)]; rfl
    have hev : G.ev e = hubV j (by omega) := by
      apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEVCoord P e).1 (c2StarEVCoord P e).2 = _
      unfold c2StarEVCoord; dsimp only
      have hnc : c2StarIsCut P (j + 1, 2 * P.n - 1) = false := by unfold c2StarIsCut; simp [show j ≠ 0 by omega]
      rw [hu, hnc, ite_eq_right (by decide : false ≠ true), ite_eq_left ⟨rfl, by omega, by omega⟩]; simp; rfl
    rw [← heu, ← hev]; exact (c2StarG_adj_edge P hℓ σ e).reachable
  have hhub_via_path : ∀ j (hj1 : 1 ≤ j) (hjd : j < P.d),
      G.toSimpleGraph.Reachable (hubV (c2StarInitHub P.d ℓ (j + 1)) (c2StarInitHub_lt P.hd_pos)) (hubV j (by omega)) := by
    intro j hj1 hjd
    have h1 := hinit_edge (j + 1) (by omega) (by omega)
    have h2 := c2StarG_path_reach P hℓ σ (i := j + 1) (a := 1) (b := 2 * P.n - 2)
      (by omega) (by omega) le_rfl (by omega) (by rw [ite_eq_left (by omega)])
      (fun t _ _ => by unfold c2StarIsCut; simp [show j ≠ 0 by omega])
    have h3 := hdisc_edge j hj1 hjd
    exact (h1.trans h2).trans h3
  have hhub_reach0 : ∀ j (hj : j < P.d), G.toSimpleGraph.Reachable (hubV 0 P.hd_pos) (hubV j hj) := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; exact SimpleGraph.Reachable.refl _
    · by_cases hstar : c2StarUseAlt P.d ℓ = true ∨ P.d ≤ 2
      · have hi0 : c2StarInitHub P.d ℓ (j + 1) = 0 := by unfold c2StarInitHub; rw [ite_eq_left hstar]
        have hr := hhub_via_path j (by omega) hj
        simpa [hi0] using hr
      · push Not at hstar
        have hde : P.d % 2 = 0 := by
          have hf : c2StarUseAlt P.d ℓ = false := by cases h : c2StarUseAlt P.d ℓ <;> simp_all
          unfold c2StarUseAlt at hf; simp at hf; omega
        have hd4 : 4 ≤ P.d := by omega
        have hbij := c2ZigZ_bijection hd4 hde
        by_cases hjo : j % 2 = 1
        · have hi0 : c2StarInitHub P.d ℓ (j + 1) = 0 := by
            unfold c2StarInitHub; rw [ite_eq_right (by simp [hstar.1]; omega)]
            split_ifs with h1 h2
            · omega
            · omega
            · rfl
          have hr := hhub_via_path j (by omega) hj
          simpa [hi0] using hr
        · have hjp := hbij.2 (j + 1) (by omega) (by omega) (by omega)
          have hrev : ∀ t, ∀ j' (hje : j' % 2 = 0) (hj2 : 2 ≤ j') (hjd : j' < P.d),
              (P.d / 2 - 1) - c2ZigInv P.d (j' + 1) ≤ t →
              G.toSimpleGraph.Reachable (hubV 0 P.hd_pos) (hubV j' hjd) := by
            intro t; induction t with
            | zero =>
              intro j' hje hj2 hjd hle
              have hi0 : c2StarInitHub P.d ℓ (j' + 1) = 0 := by
                unfold c2StarInitHub; rw [ite_eq_right (by simp [hstar.1]; omega)]
                split_ifs with h1 h2
                · omega
                · omega
                · rfl
              have hr := hhub_via_path j' (by omega) hjd
              simpa [hi0] using hr
            | succ t ih =>
              intro j' hje hj2 hjd hle
              have hj'b := hbij.2 (j' + 1) (by omega) (by omega) (by omega)
              set r := c2ZigInv P.d (j' + 1)
              by_cases hlast : r + 1 < P.d / 2 - 1
              · set nxt := c2ZigZ P.d (r + 1) - 1
                have hnb := hbij.1 (r + 1) hlast
                have hnxt_eq : c2StarInitHub P.d ℓ (j' + 1) = nxt := by
                  unfold c2StarInitHub; rw [ite_eq_right (by simp [hstar.1]; omega)]
                  rw [ite_eq_right (by omega : j' + 1 ≠ P.d + 1)]
                  rw [ite_eq_left ⟨by omega, by omega, by omega, hlast⟩]
                have hnxt_inv : c2ZigInv P.d (nxt + 1) = r + 1 := by
                  rw [show nxt + 1 = c2ZigZ P.d (r + 1) by dsimp only [nxt]; omega]; exact hnb.2.2.2
                have hr_prev := ih nxt (by dsimp only [nxt]; omega) (by dsimp only [nxt]; omega) (by dsimp only [nxt]; omega) (by rw [hnxt_inv]; omega)
                have hr_step := hhub_via_path j' (by omega) hjd
                have : hubV (c2StarInitHub P.d ℓ (j' + 1)) (c2StarInitHub_lt P.hd_pos) = hubV nxt (by dsimp only [nxt]; omega) := by
                  apply Fin.ext; simp [hubV, hnxt_eq]
                rw [this] at hr_step
                exact hr_prev.trans hr_step
              · have hi0 : c2StarInitHub P.d ℓ (j' + 1) = 0 := by
                  unfold c2StarInitHub; rw [ite_eq_right (by simp [hstar.1]; omega)]
                  split_ifs with h1 h2
                  · omega
                  · exact absurd h2.2.2.2 hlast
                  · rfl
                have hr := hhub_via_path j' (by omega) hjd
                simpa [hi0] using hr
          exact hrev (P.d / 2 - 1) j (by omega) (by omega) hj (by omega)
  let rep : Fin c → Fin (lauVertCount P.k P.n P.d) := fun idx =>
    if hi0 : idx.val = 0 then hubV 0 P.hd_pos
    else
      have hlt := c2Star_rH_lt_top P hℓ P.hd_pos (show idx.val ≤ P.q by omega)
      have hle : c2StarRTop P idx.val ≤ P.n - 1 := by
        unfold c2StarRTop
        have : 1 * c2StepCut P.useAlt P.k P.u ≤ idx.val * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
        omega
      mkLauV (by omega) (Nat.le_of_lt hdk) 1 (2 * c2StarRTop P idx.val - 1)
        (c2Star_vp P hℓ 1 _ le_rfl (by omega) (by omega) (by rw [ite_eq_left hd_pos]; omega))
  have hrep_id : ∀ idx : Fin c, c2StarCompId P (lauUnidx P.k P.n P.d (rep idx).val) = idx.val := by
    intro idx; dsimp only [rep]
    split_ifs with hi0
    · rw [hi0]; dsimp only [hubV]
      change c2StarCompId P (lauUnidx P.k P.n P.d (lauIdx P.k P.n P.d (c2StarHubKey P 0).1 (c2StarHubKey P 0).2)) = 0
      have hu0 := lauUnidx_idx (by omega) (Nat.le_of_lt hdk) (i := (c2StarHubKey P 0).1) (pos := (c2StarHubKey P 0).2) (c2Star_hubKey_vp P hℓ (j := 0) P.hd_pos)
      rw [hu0]
      unfold c2StarCompId c2StarHubKey; dsimp only; split_ifs <;> omega
    · have hlt := c2Star_rH_lt_top P hℓ P.hd_pos (show idx.val ≤ P.q by omega)
      have hle : c2StarRTop P idx.val ≤ P.n - 1 := by
        unfold c2StarRTop; have : 1 * c2StepCut P.useAlt P.k P.u ≤ idx.val * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega); omega
      have hvp_r : LauVertProp P.k P.n P.d (1, 2 * c2StarRTop P idx.val - 1) :=
        c2Star_vp P hℓ 1 _ le_rfl (by omega) (by omega) (by rw [ite_eq_left hd_pos]; omega)
      change c2StarCompId P (lauUnidx P.k P.n P.d (lauIdx P.k P.n P.d 1 (2 * c2StarRTop P idx.val - 1))) = idx.val
      rw [lauUnidx_idx (by omega) (Nat.le_of_lt hdk) hvp_r]
      unfold c2StarCompId; dsimp only
      have hq_top : 2 * c2StarRTop P P.q - 1 ≤ 2 * c2StarRTop P idx.val - 1 := by
        unfold c2StarRTop; have := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show idx.val ≤ P.q by omega); omega
      rw [ite_eq_left ⟨rfl, hq_top, by omega⟩]
      have ht_idx : 2 * P.n - 2 - (2 * c2StarRTop P idx.val - 1) = (idx.val - 1) * (2 * c2StepCut P.useAlt P.k P.u) + (2 * c2StepCut P.useAlt P.k P.u - 1) := by
        unfold c2StarRTop
        have : idx.val * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
        have : idx.val * c2StepCut P.useAlt P.k P.u = (idx.val - 1) * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by
          have : (idx.val - 1) + 1 = idx.val := by omega
          calc idx.val * c2StepCut P.useAlt P.k P.u = ((idx.val - 1) + 1) * c2StepCut P.useAlt P.k P.u := by rw [this]
            _ = (idx.val - 1) * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by ring
        have : (idx.val - 1) * (2 * c2StepCut P.useAlt P.k P.u) = 2 * ((idx.val - 1) * c2StepCut P.useAlt P.k P.u) := by ring
        omega
      rw [ht_idx, Nat.add_comm ((idx.val - 1) * (2 * c2StepCut P.useAlt P.k P.u)), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      omega
  have hcomp_reach : ∀ v : Fin (lauVertCount P.k P.n P.d),
      G.toSimpleGraph.Reachable (rep ⟨c2StarCompId P (lauUnidx P.k P.n P.d v.val), c2StarCompId_lt P hℓ _⟩) v := by
    intro v
    have hv := lauIdx_unidx (by omega : 2 ≤ P.n) (Nat.le_of_lt hdk) v.isLt
    set ip := lauUnidx P.k P.n P.d v.val
    have hv_eq : v = mkLauV (by omega) (Nat.le_of_lt hdk) ip.1 ip.2 hv.1 := Fin.ext hv.2.symm
    by_cases hcut_c : ip.1 = 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ ip.2 ∧ ip.2 ≤ 2 * P.n - 2
    · set a := (2 * P.n - 2 - ip.2) / (2 * c2StepCut P.useAlt P.k P.u)
      have hcid : c2StarCompId P ip = a + 1 := by unfold c2StarCompId; rw [ite_eq_left hcut_c]
      have ha_lt : a < P.q := by have := c2StarCompId_lt P hℓ ip; rw [hcid] at this; have := P.hq_eq; omega
      have hdm : a * (2 * c2StepCut P.useAlt P.k P.u) + (2 * P.n - 2 - ip.2) % (2 * c2StepCut P.useAlt P.k P.u) = 2 * P.n - 2 - ip.2 := by
        have h := Nat.div_add_mod (2 * P.n - 2 - ip.2) (2 * c2StepCut P.useAlt P.k P.u)
        rw [Nat.mul_comm] at h; exact h
      have hm_lt := Nat.mod_lt (2 * P.n - 2 - ip.2) (by omega : 0 < 2 * c2StepCut P.useAlt P.k P.u)
      have htop_a1 : 2 * c2StarRTop P (a + 1) - 1 ≤ ip.2 := by
        unfold c2StarRTop
        have : (a + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
        have : (a + 1) * (2 * c2StepCut P.useAlt P.k P.u) = 2 * ((a + 1) * c2StepCut P.useAlt P.k P.u) := by ring
        have : (a + 1) * (2 * c2StepCut P.useAlt P.k P.u) = a * (2 * c2StepCut P.useAlt P.k P.u) + 2 * c2StepCut P.useAlt P.k P.u := by ring
        omega
      have htop_a : ip.2 ≤ 2 * c2StarRTop P a - 2 := by
        unfold c2StarRTop
        have : a * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
        have : a * (2 * c2StepCut P.useAlt P.k P.u) = 2 * (a * c2StepCut P.useAlt P.k P.u) := by ring
        omega
      have hlt_a1 := c2Star_rH_lt_top P hℓ P.hd_pos (show a + 1 ≤ P.q by omega)
      have hle_a1 : c2StarRTop P (a + 1) ≤ P.n - 1 := by
        unfold c2StarRTop
        have hmul : c2StepCut P.useAlt P.k P.u ≤ (a + 1) * c2StepCut P.useAlt P.k P.u :=
          by simpa using Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (Nat.succ_pos a)
        exact Nat.sub_le_sub_left (le_trans (by omega) hmul) P.n
      have hrep_eq : rep ⟨c2StarCompId P ip, c2StarCompId_lt P hℓ _⟩ =
          mkLauV (by omega) (Nat.le_of_lt hdk) 1 (2 * c2StarRTop P (a + 1) - 1)
            (c2Star_vp P hℓ 1 _ le_rfl (by omega) (by omega) (by rw [ite_eq_left hd_pos]; omega)) := by
        apply Fin.ext; dsimp only [rep]
        rw [dite_eq_right (show c2StarCompId P ip ≠ 0 by rw [hcid]; exact Nat.succ_ne_zero a)]
        simp only [hcid]
      rw [hrep_eq]
      have hpr := c2StarG_path_reach P hℓ σ (i := 1) (a := 2 * c2StarRTop P (a + 1) - 1) (b := ip.2)
        le_rfl (by omega) (by omega) htop_a1
        (by rw [ite_eq_left hd_pos]; exact hcut_c.2.2)
        (fun t ht1 ht2 => by
          cases hc : c2StarIsCut P (1, t)
          · rfl
          · exfalso
            obtain ⟨b, hb, hp⟩ := (c2Star_isCut_iff P hℓ (by omega)).mp hc
            have hs := congrArg Prod.snd hp; dsimp only at hs
            rw [hs] at ht1 ht2
            have hle_t : 2 * c2StarRTop P b - 1 ≤ 2 * c2StarRTop P a - 2 := le_trans ht2 htop_a
            have hlt_t : 2 * c2StarRTop P (a + 1) - 1 < 2 * c2StarRTop P b - 1 := ht1
            have hba : c2StarRTop P (a + 1) < c2StarRTop P b := by omega
            have hba' : c2StarRTop P b < c2StarRTop P a := by omega
            unfold c2StarRTop at hba hba'
            have hbq : b * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ hb
            have ha1q : (a + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
            have haq : a * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
            by_cases hle : b ≤ a
            · have hle' := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) hle; omega
            · have hle' := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show a + 1 ≤ b by omega); omega)
      convert hpr using 1
      exact Fin.ext (by rw [← hv.2]; change lauIdx P.k P.n P.d ip.1 ip.2 = lauIdx P.k P.n P.d 1 ip.2; rw [hcut_c.1])
    · have hcid : c2StarCompId P ip = 0 := by unfold c2StarCompId; rw [ite_eq_right hcut_c]
      have hrep_eq : rep ⟨c2StarCompId P ip, c2StarCompId_lt P hℓ _⟩ = hubV 0 P.hd_pos := by
        dsimp only [rep]; rw [dite_eq_left hcid]
      rw [hrep_eq, hv_eq]
      have h0_to_init := hhub_reach0 (c2StarInitHub P.d ℓ ip.1) (c2StarInitHub_lt P.hd_pos)
      have hinit_to_1 := hinit_edge ip.1 hv.1.1 hv.1.2.1
      by_cases hi1 : ip.1 = 1
      · have hpos_lt : ip.2 < 2 * c2StarRTop P P.q - 1 := by
          have hp2 := hv.1.2.2.2; simp only [hi1, show 1 ≤ P.d from hd_pos, ite_true] at hp2; omega
        have hp_reach := c2StarG_path_reach P hℓ σ (i := ip.1) (a := 1) (b := ip.2)
          hv.1.1 hv.1.2.1 le_rfl hv.1.2.2.1 hv.1.2.2.2
          (fun t _ ht2 => by unfold c2StarIsCut; simp [hi1]; omega)
        exact (h0_to_init.trans hinit_to_1).trans hp_reach
      · have hp_reach := c2StarG_path_reach P hℓ σ (i := ip.1) (a := 1) (b := ip.2)
          hv.1.1 hv.1.2.1 le_rfl hv.1.2.2.1 hv.1.2.2.2
          (fun t _ _ => by unfold c2StarIsCut; simp [hi1])
        exact (h0_to_init.trans hinit_to_1).trans hp_reach
  exact G.card_connectedComponent_eq
    (fun v => ⟨c2StarCompId P (lauUnidx P.k P.n P.d v.val), c2StarCompId_lt P hℓ _⟩)
    rep
    (fun e => by
      apply Fin.ext
      have hu := lauUnidx_idx (by omega : 2 ≤ P.n) (Nat.le_of_lt hdk) (i := (c2StarEUCoord P e).1) (pos := (c2StarEUCoord P e).2) (c2Star_heu_prop P hℓ e)
      have hv := lauUnidx_idx (by omega : 2 ≤ P.n) (Nat.le_of_lt hdk) (i := (c2StarEVCoord P e).1) (pos := (c2StarEVCoord P e).2) (c2Star_hev_prop P hℓ e)
      have hce := c2StarCompId_edge P hℓ e
      change c2StarCompId P (lauUnidx P.k P.n P.d (lauIdx P.k P.n P.d (c2StarEUCoord P e).1 (c2StarEUCoord P e).2)) =
        c2StarCompId P (lauUnidx P.k P.n P.d (lauIdx P.k P.n P.d (c2StarEVCoord P e).1 (c2StarEVCoord P e).2))
      rw [hu, hv]; exact hce)
    (fun i => Fin.ext (hrep_id i))
    hcomp_reach

theorem c2StarG_leaf_card {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d))) :
    Nat.card {v : Fin (lauVertCount P.k P.n P.d) //
      Nat.card {w : Fin (lauVertCount P.k P.n P.d) // (c2StarG P hℓ σ).toSimpleGraph.Adj v w} = 1} = ℓ := by
  set G := c2StarG P hℓ σ
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hdeg_eq : ∀ v, Nat.card {w // G.toSimpleGraph.Adj v w} = (G.incEdges v).card :=
    fun v => G.card_adj_eq v
  have hleaf_iff : ∀ v : Fin (lauVertCount P.k P.n P.d),
      (Nat.card {w // G.toSimpleGraph.Adj v w} = 1) ↔
      let ip := lauUnidx P.k P.n P.d v.val
      P.d + 1 ≤ ip.1 ∧ ip.1 ≤ P.d + ℓ ∧ ip.2 = 2 * P.n - 1 := by
    intro v
    have hv := lauIdx_unidx (by omega : 2 ≤ P.n) (Nat.le_of_lt hdk) v.isLt
    set ip := lauUnidx P.k P.n P.d v.val
    rw [hdeg_eq v]
    constructor
    · intro h1
      by_contra hnot
      by_cases hhub : ∃ j < P.d, c2StarHubKey P j = ip
      · obtain ⟨j, hj, hjeq⟩ := hhub
        have hinc := c2StarG_hub_inc P hℓ σ j hj
        have hve : v = mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj) :=
          Fin.ext (by rw [← hv.2]; simp [hjeq]; rfl)
        have hgt1 : 1 < (G.incEdges v).card := by
          rw [hve, card_incEdges_eq_of_mem_iff G _ _ hinc]
          refine Finset.one_lt_card.mpr ?_
          set eT : Fin (lauEdgeCount P.k P.n) :=
            if j = 0 then
              have htop_b : 1 ≤ 2 * c2StarRTop P P.q - 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ 2 * P.n - 1 := by
                have := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl; unfold c2StarRTop at this ⊢; omega
              lauMkE 1 (2 * c2StarRTop P P.q - 1) (by omega) (by omega) htop_b.1 htop_b.2
            else
              lauMkE (j + 1) (2 * P.n - 1) (by omega) (by omega) (by omega) le_rfl
          by_cases ht : j = 0 ∧ P.tTerm = 1
          · refine ⟨eT, Finset.mem_insert_self _ _, lauMkE P.k (2 * P.n - 1) (by omega) le_rfl (by omega) le_rfl,
              Finset.mem_insert_of_mem (Finset.mem_union_left _ (by rw [dite_eq_left ht, Finset.mem_singleton])), ?_⟩
            dsimp only [eT]; rw [ite_eq_left ht.1]; exact lauMkE_ne_of_fst (by omega) (by omega)
          · have hr2 := c2Star_rH_pos P hj ht
            have hrlt := c2Star_rH_lt_top P hℓ hj (Nat.zero_le P.q); unfold c2StarRTop at hrlt; simp at hrlt
            refine ⟨eT, Finset.mem_insert_self _ _, lauMkE P.k (2 * P.rH j - 1) (by omega) le_rfl (by omega) (by omega),
              Finset.mem_insert_of_mem (Finset.mem_union_left _ (by rw [dite_eq_right ht, Finset.mem_insert]; left; rfl)), ?_⟩
            dsimp only [eT]; split_ifs <;> exact lauMkE_ne_of_fst (by omega) (by omega)
        omega
      · push Not at hhub
        by_cases hcut : ip.1 = 1 ∧ ∃ a < P.q, ip.2 = 2 * c2StarRTop P (a + 1) - 1
        · obtain ⟨hi1, a, ha, hip2⟩ := hcut
          have hinc := c2StarG_cut_inc P hℓ σ a ha
          have hlt1 := c2Star_rH_lt_top P hℓ P.hd_pos (show a + 1 ≤ P.q by omega)
          have hst := c2Star_step_ge P hℓ
          have htop_le1 : c2StarRTop P (a + 1) ≤ P.n - 1 := by
            unfold c2StarRTop; have : 1 * c2StepCut P.useAlt P.k P.u ≤ (a + 1) * c2StepCut P.useAlt P.k P.u :=
              Nat.mul_le_mul_right _ (by omega); omega
          have hve : v = mkLauV (by omega) (Nat.le_of_lt hdk) 1 (2 * c2StarRTop P (a + 1) - 1)
              (c2Star_vp P hℓ 1 _ le_rfl (by omega) (by omega) (by split_ifs <;> omega)) :=
            Fin.ext (by rw [← hv.2]; simp [hi1, hip2]; rfl)
          have hcard2 : (G.incEdges v).card = 2 := by
            rw [hve, card_incEdges_eq_of_mem_iff G _ ({_, _} : Finset _) (fun e => by simpa [Finset.mem_insert, Finset.mem_singleton] using hinc e)]
            apply Finset.card_pair
            apply lauMkE_ne_of_snd (by omega)
            have : (a + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
            have : (a + 1) * c2StepCut P.useAlt P.k P.u = a * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by ring
            have : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
            unfold c2StarRTop; omega
          omega
        · have hinc := c2StarG_reg_inc P hℓ σ ip.1 ip.2 hv.1 hhub hcut hnot
          have hve : v = mkLauV (by omega) (Nat.le_of_lt hdk) ip.1 ip.2 hv.1 := Fin.ext hv.2.symm
          have hcard2 : (G.incEdges v).card = 2 := by
            rw [hve, card_incEdges_eq_of_mem_iff G _ ({_, _} : Finset _) (fun e => by simpa [Finset.mem_insert, Finset.mem_singleton] using hinc e)]
            exact Finset.card_pair (lauMkE_ne_of_snd (by omega) (by omega : ip.2 ≠ ip.2 + 1))
          omega
    · rintro ⟨hi1, hi2, hip2⟩
      have hinc := c2StarG_leaf_inc P hℓ σ ip.1 hi1 hi2
      have hik : ip.1 ≤ P.k := by rw [P.hk_eq]; unfold c2K; omega
      have hve : v = mkLauV (by omega) (Nat.le_of_lt hdk) ip.1 (2 * P.n - 1)
          (c2Star_vp P hℓ ip.1 (2 * P.n - 1) (by omega) hik (by omega) (by rw [ite_eq_right (by omega)])) :=
        Fin.ext (by rw [← hv.2]; simp [hip2]; rfl)
      rw [hve, card_incEdges_eq_of_mem_iff G _ {lauMkE ip.1 (2 * P.n - 1) (by omega) hik (by omega) le_rfl}
        (fun e => by simpa [Finset.mem_singleton] using hinc e)]
      simp
  let e : {v : Fin (lauVertCount P.k P.n P.d) // Nat.card {w // G.toSimpleGraph.Adj v w} = 1} ≃
      Finset.Icc (P.d + 1) (P.d + ℓ) := {
    toFun := fun ⟨v, hv⟩ =>
      let h := (hleaf_iff v).mp hv
      ⟨(lauUnidx P.k P.n P.d v.val).1, Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩⟩
    invFun := fun ⟨i, hi⟩ =>
      have hib := Finset.mem_Icc.mp hi
      have hik : i ≤ P.k := by rw [P.hk_eq]; unfold c2K; omega
      have hvp := c2Star_vp P hℓ i (2 * P.n - 1) (by omega) hik (by omega) (by rw [ite_eq_right (by omega)])
      ⟨mkLauV (by omega) (Nat.le_of_lt hdk) i (2 * P.n - 1) hvp,
        (hleaf_iff _).mpr (by
          dsimp only
          change P.d + 1 ≤ (lauUnidx P.k P.n P.d (lauIdx P.k P.n P.d i (2 * P.n - 1))).1 ∧
            (lauUnidx P.k P.n P.d (lauIdx P.k P.n P.d i (2 * P.n - 1))).1 ≤ P.d + ℓ ∧
            (lauUnidx P.k P.n P.d (lauIdx P.k P.n P.d i (2 * P.n - 1))).2 = 2 * P.n - 1
          rw [lauUnidx_idx (by omega) (Nat.le_of_lt hdk) hvp]; exact ⟨hib.1, hib.2, rfl⟩)⟩
    left_inv := fun ⟨v, hv⟩ => by
      apply Subtype.ext; apply Fin.ext
      have h := (hleaf_iff v).mp hv
      have hu := lauIdx_unidx (by omega : 2 ≤ P.n) (Nat.le_of_lt hdk) v.isLt
      change lauIdx P.k P.n P.d (lauUnidx P.k P.n P.d v.val).1 (2 * P.n - 1) = v.val
      rw [← h.2.2]; exact hu.2
    right_inv := fun ⟨i, hi⟩ => by
      apply Subtype.ext
      have hib := Finset.mem_Icc.mp hi
      have hik : i ≤ P.k := by rw [P.hk_eq]; unfold c2K; omega
      have hvp := c2Star_vp P hℓ i (2 * P.n - 1) (by omega) hik (by omega) (by rw [ite_eq_right (by omega)])
      exact congrArg Prod.fst (lauUnidx_idx (by omega) (Nat.le_of_lt hdk) hvp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]; omega

theorem c2StarG_odd_cycle {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d))) :
    ∃ (r : ℕ) (cyc : Fin (2 * r + 1) → Fin (lauVertCount P.k P.n P.d)),
      ∀ i : Fin (2 * r + 1),
        (c2StarG P hℓ σ).toSimpleGraph.Adj (cyc i)
          (cyc ⟨(i.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩) := by
  set G := c2StarG P hℓ σ
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hk3 := c2Star_k_ge_3 P hℓ
  have hinit_k : c2StarInitHub P.d ℓ P.k = 0 := by
    unfold c2StarInitHub
    split_ifs with h1 h2 h3
    · rfl
    · exfalso
      have huse_f : c2StarUseAlt P.d ℓ = false := by cases h : c2StarUseAlt P.d ℓ <;> simp_all
      have hde : P.d % 2 = 0 ∧ c2SAll P.d ℓ % 2 = 0 := by unfold c2StarUseAlt at huse_f; simp at huse_f; omega
      have hℓ1 : ℓ = 1 := by rw [P.hk_eq] at h2; unfold c2K c2TTerm at h2; split_ifs at h2 <;> omega
      subst hℓ1
      have hS1 : c2SAll P.d 1 = (P.d + 1) * (P.d + 1) := by
        unfold c2SAll c2K c2TTerm; rw [ite_eq_right (by omega)]
        have : (P.d + 1) * (P.d + 1 + 1) / 2 + P.d * (P.d + 1) / 2 = (P.d + 1) * (P.d + 1) := by
          have : (P.d + 1) * (P.d + 1 + 1) + P.d * (P.d + 1) = 2 * ((P.d + 1) * (P.d + 1)) := by ring
          have he1 : 2 ∣ (P.d + 1) * (P.d + 1 + 1) := by
            refine dvd_mul_of_dvd_right ?_ _; exact ⟨(P.d + 2) / 2, by omega⟩
          have he2 : 2 ∣ P.d * (P.d + 1) := dvd_mul_of_dvd_left ⟨P.d / 2, by omega⟩ _
          omega
        simp only [Nat.add_zero]; exact this
      rw [hS1, Nat.mul_mod, show (P.d + 1) % 2 = 1 by omega] at hde; omega
    · omega
    · rfl
  have hnc_k : ∀ pos, c2StarIsCut P (P.k, pos) = false := fun pos => by
    unfold c2StarIsCut; simp [show P.k ≠ 1 by omega]
  by_cases ht : P.tTerm = 0
  · have hr0 : P.rH 0 = 2 := by rw [P.hrH_0]; unfold c2R0; simp [ht]
    let v0 := mkLauV (by omega) (Nat.le_of_lt hdk) P.k 3 (c2Star_vp P hℓ P.k 3 (by omega) le_rfl (by omega) (by split_ifs <;> omega))
    let v1 := mkLauV (by omega) (Nat.le_of_lt hdk) P.k 1 (c2Star_vp P hℓ P.k 1 (by omega) le_rfl le_rfl (by split_ifs <;> omega))
    let v2 := mkLauV (by omega) (Nat.le_of_lt hdk) P.k 2 (c2Star_vp P hℓ P.k 2 (by omega) le_rfl (by omega) (by split_ifs <;> omega))
    refine ⟨1, fun i => if i.val = 0 then v0 else if i.val = 1 then v1 else v2, ?_⟩
    intro i; fin_cases i
    · change G.toSimpleGraph.Adj v0 v1
      refine ⟨lauMkE P.k 1 (by omega) le_rfl le_rfl (by omega), ?_⟩
      have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (by omega) le_rfl (show 1 ≤ 1 by omega) (by omega)
      have h1 : G.eu (lauMkE P.k 1 (by omega) le_rfl le_rfl (by omega)) = v0 := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEUCoord P _).1 (c2StarEUCoord P _).2 = _
        unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_left rfl, hinit_k]; simp [c2StarHubKey, ht, hr0]; rfl
      have h2 : G.ev (lauMkE P.k 1 (by omega) le_rfl le_rfl (by omega)) = v1 := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEVCoord P _).1 (c2StarEVCoord P _).2 = _
        unfold c2StarEVCoord; dsimp only; rw [hu, hnc_k, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]; rfl
      rw [h1, h2]
    · change G.toSimpleGraph.Adj v1 v2
      refine ⟨lauMkE P.k 2 (by omega) le_rfl (by omega) (by omega), ?_⟩
      have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (by omega) le_rfl (show 1 ≤ 2 by omega) (by omega)
      have h1 : G.eu (lauMkE P.k 2 (by omega) le_rfl (by omega) (by omega)) = v1 := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEUCoord P _).1 (c2StarEUCoord P _).2 = _
        unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_right (by omega)]; rfl
      have h2 : G.ev (lauMkE P.k 2 (by omega) le_rfl (by omega) (by omega)) = v2 := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEVCoord P _).1 (c2StarEVCoord P _).2 = _
        unfold c2StarEVCoord; dsimp only; rw [hu, hnc_k, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]; rfl
      rw [h1, h2]
    · change G.toSimpleGraph.Adj v2 v0
      refine ⟨lauMkE P.k 3 (by omega) le_rfl (by omega) (by omega), ?_⟩
      have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (by omega) le_rfl (show 1 ≤ 3 by omega) (by omega)
      have h1 : G.eu (lauMkE P.k 3 (by omega) le_rfl (by omega) (by omega)) = v2 := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEUCoord P _).1 (c2StarEUCoord P _).2 = _
        unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_right (by omega)]; rfl
      have h2 : G.ev (lauMkE P.k 3 (by omega) le_rfl (by omega) (by omega)) = v0 := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEVCoord P _).1 (c2StarEVCoord P _).2 = _
        unfold c2StarEVCoord; dsimp only; rw [hu, hnc_k, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]; rfl
      rw [h1, h2]
  · have ht1 : P.tTerm = 1 := by have := P.ht_eq; unfold c2TTerm at this; split_ifs at this <;> omega
    let cyc : Fin (2 * (P.n - 1) + 1) → Fin (lauVertCount P.k P.n P.d) := fun i =>
      mkLauV (by omega) (Nat.le_of_lt hdk) P.k (i.val + 1)
        (c2Star_vp P hℓ P.k (i.val + 1) (by omega) le_rfl (by omega) (by rw [ite_eq_right (by omega)]; omega))
    refine ⟨P.n - 1, cyc, ?_⟩
    intro i
    by_cases hlast : i.val = 2 * (P.n - 1)
    · have hm0 : (i.val + 1) % (2 * (P.n - 1) + 1) = 0 := by rw [hlast]; exact Nat.mod_self _
      refine ⟨lauMkE P.k 1 (by omega) le_rfl le_rfl (by omega), ?_⟩
      have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (by omega) le_rfl (show 1 ≤ 1 by omega) (by omega)
      have h1 : G.eu (lauMkE P.k 1 (by omega) le_rfl le_rfl (by omega)) = cyc i := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEUCoord P _).1 (c2StarEUCoord P _).2 = _
        unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_left rfl, hinit_k]
        simp only [c2StarHubKey, ht1, and_self, ite_true, cyc, mkLauV]
        congr 1; omega
      have h2 : G.ev (lauMkE P.k 1 (by omega) le_rfl le_rfl (by omega)) =
          cyc ⟨(i.val + 1) % (2 * (P.n - 1) + 1), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEVCoord P _).1 (c2StarEVCoord P _).2 = _
        unfold c2StarEVCoord; dsimp only; rw [hu, hnc_k, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]
        simp only [cyc, mkLauV, hm0]
      rw [h1, h2]
    · have hm : (i.val + 1) % (2 * (P.n - 1) + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨lauMkE P.k (i.val + 2) (by omega) le_rfl (by omega) (by omega), ?_⟩
      have hu := lauUnidx_mkE (k := P.k) (by omega : 1 ≤ P.n) (by omega) le_rfl (show 1 ≤ i.val + 2 by omega) (by omega)
      have h1 : G.eu (lauMkE P.k (i.val + 2) (by omega) le_rfl (by omega) (by omega)) = cyc i := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEUCoord P _).1 (c2StarEUCoord P _).2 = _
        unfold c2StarEUCoord; dsimp only; rw [hu, ite_eq_right (by omega)]; rfl
      have h2 : G.ev (lauMkE P.k (i.val + 2) (by omega) le_rfl (by omega) (by omega)) =
          cyc ⟨(i.val + 1) % (2 * (P.n - 1) + 1), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; change lauIdx P.k P.n P.d (c2StarEVCoord P _).1 (c2StarEVCoord P _).2 = _
        unfold c2StarEVCoord; dsimp only; rw [hu, hnc_k, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]
        simp only [cyc, mkLauV, hm]
      rw [h1, h2]

end FA1D