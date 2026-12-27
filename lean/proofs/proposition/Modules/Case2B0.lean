import Case2A2
import Mathlib.Tactic.Linarith

namespace FA1D

/-! ### Case 2 (`c ≥ 2, μ > c, ℓ ≥ 1`): Rewired graph construction, incidence, and rank -/

def c2StarHubKey {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (j : ℕ) : ℕ × ℕ :=
  if j = 0 ∧ P.tTerm = 1 then (P.k, 2 * P.n - 1) else (P.k, 2 * P.rH j - 1)

def c2StarRTop {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (a : ℕ) : ℕ :=
  P.n - a * c2StepCut P.useAlt P.k P.u

def c2StarIsCut {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (ie : ℕ × ℕ) : Bool :=
  decide (ie.1 = 1 ∧ 2 * c2StarRTop P P.q - 1 ≤ ie.2 ∧
    (2 * P.n - 1 - ie.2) % (2 * c2StepCut P.useAlt P.k P.u) = 0)

def c2StarEUCoord {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N)
    (e : Fin (lauEdgeCount P.k P.n)) : ℕ × ℕ :=
  let ie := lauEUnidx P.k P.n e.val
  if ie.2 = 1 then c2StarHubKey P (c2StarInitHub P.d ℓ ie.1)
  else (ie.1, ie.2 - 1)

def c2StarEVCoord {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N)
    (e : Fin (lauEdgeCount P.k P.n)) : ℕ × ℕ :=
  let ie := lauEUnidx P.k P.n e.val
  let step := c2StepCut P.useAlt P.k P.u
  if c2StarIsCut P ie = true then
    let a := (2 * P.n - 1 - ie.2) / (2 * step)
    if a < P.q then (1, 2 * c2StarRTop P (a + 1) - 1) else c2StarHubKey P 0
  else if ie.2 = 2 * P.n - 1 ∧ 2 ≤ ie.1 ∧ ie.1 ≤ P.d then c2StarHubKey P (ie.1 - 1)
  else ie

theorem c2Star_k_odd {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) : P.k = 2 * P.h + 1 := by
  rw [P.hk_eq, P.hh_eq]; exact c2K_odd P.d ℓ

theorem c2Star_k_ge_3 {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) : 3 ≤ P.k := by
  rw [P.hk_eq]; exact c2K_ge_3 P.hd_pos hℓ

theorem c2Star_d_lt_k {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) : P.d < P.k := by
  rw [P.hk_eq]; have := c2K_ge_d_add_1 (d := P.d) hℓ; omega

theorem c2Star_P_ge {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    P.k * P.u ≤ c2P P.useAlt P.k P.h P.u := by
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  unfold c2P
  cases P.useAlt <;> dsimp
  · nlinarith only [hk3, hu]
  · zify [show P.h ≤ 2 * P.k * P.u by nlinarith only [hk_odd, hu]]
    nlinarith only [hk_odd, hu]

theorem c2Star_step_eq {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) :
    c2StepCut P.useAlt P.k P.u = 2 * c2P P.useAlt P.k P.h P.u :=
  c2StepCut_eq_two_mul_P (c2Star_k_odd P) (by have := P.hu_ge; omega)

theorem c2Star_step_ge {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    36 ≤ c2StepCut P.useAlt P.k P.u := by
  rw [c2Star_step_eq P]
  have h1 := c2Star_P_ge P hℓ
  have h2 := c2Star_k_ge_3 P hℓ
  have h3 := P.hu_ge
  nlinarith only [h1, h2, h3]

theorem c2Star_rH_lt_top {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i a : ℕ} (hi : i < P.d) (ha : a ≤ P.q) :
    P.rH i + (P.wStar + P.dw + 2) * c2P P.useAlt P.k P.h P.u + 2 < c2StarRTop P a := by
  have hsep := P.hn_sep i hi
  have hle : a * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u :=
    Nat.mul_le_mul_right _ ha
  unfold c2StarRTop
  have := c2Star_step_ge P hℓ
  omega

theorem c2Star_n_ge_10 {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) : 10 ≤ P.n := by
  have h := c2Star_rH_lt_top P hℓ P.hd_pos (Nat.zero_le P.q)
  unfold c2StarRTop at h; simp at h
  have h1 := c2Star_P_ge P hℓ
  have h2 := c2Star_k_ge_3 P hℓ
  have h3 := P.hu_ge
  have h18 : 18 ≤ c2P P.useAlt P.k P.h P.u := by nlinarith only [h1, h2, h3]
  have hmul : c2P P.useAlt P.k P.h P.u ≤ (P.wStar + P.dw + 2) * c2P P.useAlt P.k P.h P.u :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem c2Star_rH_pos {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) {j : ℕ}
    (hj : j < P.d) (hnot : ¬ (j = 0 ∧ P.tTerm = 1)) :
    2 ≤ P.rH j := by
  by_cases h0 : j = 0
  · subst h0; rw [P.hrH_0]; unfold c2R0
    rw [ite_eq_right (by intro ht; exact hnot ⟨rfl, ht⟩)]
  · exact P.hrH_ge2 j (by omega) hj

theorem c2Star_hubKey_inj {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {j₁ j₂ : ℕ} (h1 : j₁ < P.d) (h2 : j₂ < P.d)
    (heq : c2StarHubKey P j₁ = c2StarHubKey P j₂) : j₁ = j₂ := by
  have hs := congrArg Prod.snd heq
  unfold c2StarHubKey at hs
  have hr_ne : ∀ i j : ℕ, i < j → j < P.d → P.rH i ≠ P.rH j := by
    intro i j hij hjd hr
    have hnc := P.hnoncoll i j hij hjd
    have h0 : ((P.rH j : ℤ) - (P.rH i : ℤ)) % (c2P P.useAlt P.k P.h P.u : ℤ) = 0 := by
      rw [hr, sub_self, Int.zero_emod]
    cases hu : P.useAlt <;> simp [hu] at hnc h0
    · exact hnc h0
    · exact hnc.1 h0
  split_ifs at hs with a b b
  · omega
  · have hlt := c2Star_rH_lt_top P hℓ h2 (Nat.zero_le P.q); unfold c2StarRTop at hlt; simp at hlt; omega
  · have hlt := c2Star_rH_lt_top P hℓ h1 (Nat.zero_le P.q); unfold c2StarRTop at hlt; simp at hlt; omega
  · have h1p := c2Star_rH_pos P h1 a
    have h2p := c2Star_rH_pos P h2 b
    have hr : P.rH j₁ = P.rH j₂ := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hr_ne j₁ j₂ hlt h2 hr
    · exact hr_ne j₂ j₁ hgt h1 hr.symm

theorem c2Star_isCut_iff {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {ie : ℕ × ℕ} (hle : ie.2 ≤ 2 * P.n - 1) :
    c2StarIsCut P ie = true ↔ ∃ a ≤ P.q, ie = (1, 2 * c2StarRTop P a - 1) := by
  have hst : 36 ≤ c2StepCut P.useAlt P.k P.u := c2Star_step_ge P hℓ
  have hq_le : P.q * c2StepCut P.useAlt P.k P.u < P.n := by
    have := P.hn_sep 0 P.hd_pos; omega
  have htop_q : 2 * c2StarRTop P P.q - 1 = 2 * P.n - 1 - P.q * (2 * c2StepCut P.useAlt P.k P.u) := by
    unfold c2StarRTop
    have : P.q * (2 * c2StepCut P.useAlt P.k P.u) = 2 * (P.q * c2StepCut P.useAlt P.k P.u) := by ring
    omega
  unfold c2StarIsCut
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hi1, hlo, hmod⟩
    rw [htop_q] at hlo
    set a := (2 * P.n - 1 - ie.2) / (2 * c2StepCut P.useAlt P.k P.u)
    have hdm := Nat.div_add_mod (2 * P.n - 1 - ie.2) (2 * c2StepCut P.useAlt P.k P.u)
    rw [hmod, add_zero] at hdm
    have hm_eq : 2 * c2StepCut P.useAlt P.k P.u * a = a * (2 * c2StepCut P.useAlt P.k P.u) := by ring
    rw [hm_eq] at hdm
    have ha_le : a ≤ P.q := by
      have : a * (2 * c2StepCut P.useAlt P.k P.u) ≤ P.q * (2 * c2StepCut P.useAlt P.k P.u) := by omega
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have heq2 : ie.2 = 2 * c2StarRTop P a - 1 := by
      unfold c2StarRTop
      have : a * (2 * c2StepCut P.useAlt P.k P.u) = 2 * (a * c2StepCut P.useAlt P.k P.u) := by ring
      have : a * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ ha_le
      omega
    exact ⟨a, ha_le, Prod.ext hi1 heq2⟩
  · rintro ⟨a, ha, rfl⟩
    have ha_le : a * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ ha
    have htop_a : 2 * c2StarRTop P a - 1 = 2 * P.n - 1 - a * (2 * c2StepCut P.useAlt P.k P.u) := by
      unfold c2StarRTop
      have : a * (2 * c2StepCut P.useAlt P.k P.u) = 2 * (a * c2StepCut P.useAlt P.k P.u) := by ring
      omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [htop_q, htop_a]
      have := Nat.mul_le_mul_right (2 * c2StepCut P.useAlt P.k P.u) ha
      omega
    · rw [htop_a]
      have hmul : a * (2 * c2StepCut P.useAlt P.k P.u) ≤ 2 * P.n - 1 := by
        have : a * (2 * c2StepCut P.useAlt P.k P.u) = 2 * (a * c2StepCut P.useAlt P.k P.u) := by ring
        omega
      rw [show 2 * P.n - 1 - (2 * P.n - 1 - a * (2 * c2StepCut P.useAlt P.k P.u)) = a * (2 * c2StepCut P.useAlt P.k P.u) by omega]
      exact Nat.mul_mod_left _ _

theorem c2Star_cut_idx {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {a : ℕ} (ha : a ≤ P.q) :
    (2 * P.n - 1 - (2 * c2StarRTop P a - 1)) / (2 * c2StepCut P.useAlt P.k P.u) = a := by
  have hst : 36 ≤ c2StepCut P.useAlt P.k P.u := c2Star_step_ge P hℓ
  have hq_le : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
  have hle : a * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ ha
  unfold c2StarRTop
  have heq : 2 * P.n - 1 - (2 * (P.n - a * c2StepCut P.useAlt P.k P.u) - 1) = a * (2 * c2StepCut P.useAlt P.k P.u) := by
    have : a * (2 * c2StepCut P.useAlt P.k P.u) = 2 * (a * c2StepCut P.useAlt P.k P.u) := by ring
    omega
  rw [heq, Nat.mul_div_cancel a (by omega)]

theorem c2Star_vp {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (_hℓ : 1 ≤ ℓ)
    (i pos : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ P.k) (hp1 : 1 ≤ pos)
    (hp2 : pos ≤ if i ≤ P.d then 2 * P.n - 2 else 2 * P.n - 1) :
    LauVertProp P.k P.n P.d (i, pos) := ⟨hi1, hi2, hp1, hp2⟩

theorem c2Star_hubKey_vp {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {j : ℕ} (hj : j < P.d) :
    LauVertProp P.k P.n P.d (c2StarHubKey P j) := by
  have hdk := c2Star_d_lt_k P hℓ
  have hlt := c2Star_rH_lt_top P hℓ hj (Nat.zero_le P.q)
  unfold c2StarRTop at hlt; simp at hlt
  have hn10 := c2Star_n_ge_10 P hℓ
  unfold c2StarHubKey
  split_ifs with ht
  · exact c2Star_vp P hℓ P.k (2 * P.n - 1) (by omega) le_rfl (by omega) (by rw [ite_eq_right (by omega)])
  · have hr2 := c2Star_rH_pos P hj ht
    exact c2Star_vp P hℓ P.k (2 * P.rH j - 1) (by omega) le_rfl (by omega) (by rw [ite_eq_right (by omega)]; omega)

theorem c2Star_heu_prop {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (e : Fin (lauEdgeCount P.k P.n)) :
    LauVertProp P.k P.n P.d (c2StarEUCoord P e) := by
  have hn10 := c2Star_n_ge_10 P hℓ
  have he := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
  unfold c2StarEUCoord; dsimp only
  split_ifs with h1
  · exact c2Star_hubKey_vp P hℓ (c2StarInitHub_lt P.hd_pos)
  · refine c2Star_vp P hℓ _ _ he.1 he.2.1 (by omega) ?_
    split_ifs <;> omega

theorem c2Star_hev_prop {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (e : Fin (lauEdgeCount P.k P.n)) :
    LauVertProp P.k P.n P.d (c2StarEVCoord P e) := by
  have hn10 := c2Star_n_ge_10 P hℓ
  have he := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
  unfold c2StarEVCoord; dsimp only
  split_ifs with hcut ha hdisc
  · obtain ⟨a, ha_le, hpeq⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hcut
    have hidx := c2Star_cut_idx P hℓ ha_le
    rw [congrArg Prod.snd hpeq, hidx] at ha ⊢
    have hlt := c2Star_rH_lt_top P hℓ P.hd_pos (show a + 1 ≤ P.q by omega)
    have hst := c2Star_step_ge P hℓ
    have htop_le : c2StarRTop P (a + 1) ≤ P.n - 1 := by
      unfold c2StarRTop; have : 1 * c2StepCut P.useAlt P.k P.u ≤ (a + 1) * c2StepCut P.useAlt P.k P.u :=
        Nat.mul_le_mul_right _ (by omega); omega
    exact c2Star_vp P hℓ 1 _ (by omega) (by have := c2Star_d_lt_k P hℓ; omega) (by omega)
      (by split_ifs <;> omega)
  · exact c2Star_hubKey_vp P hℓ P.hd_pos
  · exact c2Star_hubKey_vp P hℓ (by omega)
  · have htop_le' : (lauEUnidx P.k P.n e.val).2 ≤ 2 * P.n - 1 := he.2.2.2.1
    refine c2Star_vp P hℓ _ _ he.1 he.2.1 he.2.2.1 ?_
    change (lauEUnidx P.k P.n e.val).2 ≤ if (lauEUnidx P.k P.n e.val).1 ≤ P.d then 2 * P.n - 2 else 2 * P.n - 1
    by_cases hle : (lauEUnidx P.k P.n e.val).1 ≤ P.d
    · rw [ite_eq_left hle]
      by_cases h1 : (lauEUnidx P.k P.n e.val).1 = 1
      · by_cases htop : (lauEUnidx P.k P.n e.val).2 = 2 * P.n - 1
        · exfalso
          have : c2StarIsCut P (lauEUnidx P.k P.n e.val) = true :=
            (c2Star_isCut_iff P hℓ htop_le').mpr ⟨0, Nat.zero_le _, Prod.ext h1 (by simp [c2StarRTop, htop])⟩
          exact hcut this
        · omega
      · by_cases htop : (lauEUnidx P.k P.n e.val).2 = 2 * P.n - 1
        · exact absurd ⟨htop, by omega, hle⟩ hdisc
        · omega
    · rw [ite_eq_right hle]; exact htop_le'

theorem c2Star_hne_coord {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (e : Fin (lauEdgeCount P.k P.n)) :
    c2StarEUCoord P e ≠ c2StarEVCoord P e := by
  have hn10 := c2Star_n_ge_10 P hℓ
  have he := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
  have hdk := c2Star_d_lt_k P hℓ
  have hk3 := c2Star_k_ge_3 P hℓ
  have hst := c2Star_step_ge P hℓ
  unfold c2StarEUCoord c2StarEVCoord; dsimp only
  intro heq
  by_cases h1 : (lauEUnidx P.k P.n e.val).2 = 1
  · rw [ite_eq_left h1] at heq
    have hnc : c2StarIsCut P (lauEUnidx P.k P.n e.val) = false := by
      cases hc : c2StarIsCut P (lauEUnidx P.k P.n e.val)
      · rfl
      · obtain ⟨a, ha, hpeq⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hc
        have hlt := c2Star_rH_lt_top P hℓ P.hd_pos ha
        have h2 := congrArg Prod.snd hpeq; dsimp only at h2; omega
    rw [hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)] at heq
    have := congrArg Prod.snd heq
    unfold c2StarHubKey at this
    split_ifs at this with ht
    · omega
    · have := c2Star_rH_pos P (c2StarInitHub_lt P.hd_pos) ht; omega
  · rw [ite_eq_right h1] at heq
    split_ifs at heq with hcut ha hdisc
    · obtain ⟨a0, ha0, hpeq⟩ := (c2Star_isCut_iff P hℓ he.2.2.2.1).mp hcut
      have hidx := c2Star_cut_idx P hℓ ha0
      have h2 := congrArg Prod.snd hpeq; dsimp only at h2
      have h2' := congrArg Prod.snd heq; dsimp only at h2'
      rw [h2, hidx] at h2'
      unfold c2StarRTop at h2'
      have hle : (a0 + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u :=
        Nat.mul_le_mul_right _ (by rw [h2, hidx] at ha; omega)
      have hq_lt : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
      have hadd : (a0 + 1) * c2StepCut P.useAlt P.k P.u = a0 * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by ring
      omega
    · have h1 := congrArg Prod.fst heq; unfold c2StarHubKey at h1
      have hfst : (lauEUnidx P.k P.n e.val).1 = 1 := by
        unfold c2StarIsCut at hcut; simp only [decide_eq_true_eq] at hcut; exact hcut.1
      split_ifs at h1
      · change (lauEUnidx P.k P.n e.val).1 = P.k at h1; omega
      · change (lauEUnidx P.k P.n e.val).1 = P.k at h1; omega
    · have := congrArg Prod.fst heq; unfold c2StarHubKey at this
      split_ifs at this <;> omega
    · have := congrArg Prod.snd heq; dsimp only at this; omega

theorem c2Star_hinj_coord {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (e₁ e₂ : Fin (lauEdgeCount P.k P.n))
    (h : (c2StarEUCoord P e₁ = c2StarEUCoord P e₂ ∧ c2StarEVCoord P e₁ = c2StarEVCoord P e₂) ∨
         (c2StarEUCoord P e₁ = c2StarEVCoord P e₂ ∧ c2StarEVCoord P e₁ = c2StarEUCoord P e₂)) :
    e₁ = e₂ := by
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hk3 := c2Star_k_ge_3 P hℓ
  have hst := c2Star_step_ge P hℓ
  have h1 := lauEIdx_unidx (by omega : 1 ≤ P.n) e₁.isLt
  have h2 := lauEIdx_unidx (by omega : 1 ≤ P.n) e₂.isLt
  rcases h with ⟨heu, hev⟩ | ⟨h12, h21⟩
  · have hpair_one : ∀ a b : Fin (lauEdgeCount P.k P.n),
        (lauEUnidx P.k P.n a.val).2 = 1 → (lauEUnidx P.k P.n b.val).2 ≠ 1 →
        c2StarEUCoord P a = c2StarEUCoord P b → c2StarEVCoord P a = c2StarEVCoord P b → False := by
      intro a b ha1 hb2 heu' hev'
      have hba' := lauEIdx_unidx (by omega : 1 ≤ P.n) a.isLt
      have hbb' := lauEIdx_unidx (by omega : 1 ≤ P.n) b.isLt
      unfold c2StarEUCoord at heu'; unfold c2StarEVCoord at hev'; dsimp only at heu' hev'
      rw [ite_eq_left ha1, ite_eq_right hb2] at heu'
      have hnca : c2StarIsCut P (lauEUnidx P.k P.n a.val) = false := by
        cases hc : c2StarIsCut P _
        · rfl
        · obtain ⟨a0, ha0, hp⟩ := (c2Star_isCut_iff P hℓ hba'.2.2.2.1).mp hc
          have hlt := c2Star_rH_lt_top P hℓ P.hd_pos ha0; have := congrArg Prod.snd hp; dsimp only at this; omega
      have hnda : ¬ ((lauEUnidx P.k P.n a.val).2 = 2 * P.n - 1 ∧ 2 ≤ (lauEUnidx P.k P.n a.val).1 ∧ (lauEUnidx P.k P.n a.val).1 ≤ P.d) := by omega
      rw [hnca, ite_eq_right (by decide : false ≠ true), ite_eq_right hnda] at hev'
      have hs_ev := congrArg Prod.snd hev'; rw [ha1] at hs_ev
      by_cases hcb : c2StarIsCut P (lauEUnidx P.k P.n b.val) = true
      · obtain ⟨a0, ha0, hp⟩ := (c2Star_isCut_iff P hℓ hbb'.2.2.2.1).mp hcb
        have hidx := c2Star_cut_idx P hℓ ha0
        rw [ite_eq_left hcb] at hs_ev
        rw [congrArg Prod.snd hp, hidx] at hs_ev
        split_ifs at hs_ev with hltq
        · have htop_b := c2Star_rH_lt_top P hℓ P.hd_pos (show a0 + 1 ≤ P.q by omega); omega
        · unfold c2StarHubKey at hs_ev
          split_ifs at hs_ev with ht
          · omega
          · have := c2Star_rH_pos P P.hd_pos ht; omega
      · rw [ite_eq_right hcb] at hs_ev
        by_cases hdb : (lauEUnidx P.k P.n b.val).2 = 2 * P.n - 1 ∧ 2 ≤ (lauEUnidx P.k P.n b.val).1 ∧ (lauEUnidx P.k P.n b.val).1 ≤ P.d
        · rw [ite_eq_left hdb] at hs_ev
          unfold c2StarHubKey at hs_ev
          split_ifs at hs_ev with ht
          · omega
          · have := c2Star_rH_pos P (by omega) ht; omega
        · rw [ite_eq_right hdb] at hs_ev
          have := congrArg Prod.snd heu'; dsimp only at this
          omega
    have hpair : lauEUnidx P.k P.n e₁.val = lauEUnidx P.k P.n e₂.val := by
      by_cases ha1 : (lauEUnidx P.k P.n e₁.val).2 = 1 <;> by_cases ha2 : (lauEUnidx P.k P.n e₂.val).2 = 1
      · unfold c2StarEVCoord at hev; dsimp only at hev
        have hnc1 : c2StarIsCut P (lauEUnidx P.k P.n e₁.val) = false := by
          cases hc : c2StarIsCut P _
          · rfl
          · obtain ⟨a, ha, hp⟩ := (c2Star_isCut_iff P hℓ h1.2.2.2.1).mp hc
            have hlt := c2Star_rH_lt_top P hℓ P.hd_pos ha; have := congrArg Prod.snd hp; dsimp only at this; omega
        have hnc2 : c2StarIsCut P (lauEUnidx P.k P.n e₂.val) = false := by
          cases hc : c2StarIsCut P _
          · rfl
          · obtain ⟨a, ha, hp⟩ := (c2Star_isCut_iff P hℓ h2.2.2.2.1).mp hc
            have hlt := c2Star_rH_lt_top P hℓ P.hd_pos ha; have := congrArg Prod.snd hp; dsimp only at this; omega
        have hnd1 : ¬ ((lauEUnidx P.k P.n e₁.val).2 = 2 * P.n - 1 ∧ 2 ≤ (lauEUnidx P.k P.n e₁.val).1 ∧ (lauEUnidx P.k P.n e₁.val).1 ≤ P.d) := by omega
        have hnd2 : ¬ ((lauEUnidx P.k P.n e₂.val).2 = 2 * P.n - 1 ∧ 2 ≤ (lauEUnidx P.k P.n e₂.val).1 ∧ (lauEUnidx P.k P.n e₂.val).1 ≤ P.d) := by omega
        rw [hnc1, hnc2, ite_eq_right (by decide : false ≠ true), ite_eq_right (by decide : false ≠ true), ite_eq_right hnd1, ite_eq_right hnd2] at hev
        exact hev
      · exact False.elim (hpair_one e₁ e₂ ha1 ha2 heu hev)
      · exact False.elim (hpair_one e₂ e₁ ha2 ha1 heu.symm hev.symm)
      · unfold c2StarEUCoord at heu; dsimp only at heu
        rw [ite_eq_right ha1, ite_eq_right ha2] at heu
        have hf := congrArg Prod.fst heu; have hs := congrArg Prod.snd heu; dsimp only at hf hs
        exact Prod.ext hf (by omega)
    apply Fin.ext; rw [← h1.2.2.2.2, ← h2.2.2.2.2, hpair]
  · exfalso
    have hpar_eu : ∀ e : Fin (lauEdgeCount P.k P.n),
        (c2StarEUCoord P e).2 % 2 = 1 →
        (lauEUnidx P.k P.n e.val).2 = 1 ∨ ((lauEUnidx P.k P.n e.val).2 % 2 = 0 ∧ c2StarEUCoord P e = ((lauEUnidx P.k P.n e.val).1, (lauEUnidx P.k P.n e.val).2 - 1)) := by
      intro e ho; unfold c2StarEUCoord at ho ⊢; dsimp only at ho ⊢
      split_ifs at ho ⊢ with he1
      · left; exact he1
      · right; exact ⟨by omega, rfl⟩
    have hpar_ev_hub : ∀ e : Fin (lauEdgeCount P.k P.n),
        (lauEUnidx P.k P.n e.val).2 = 1 →
        c2StarEVCoord P e = lauEUnidx P.k P.n e.val := by
      intro e he1; unfold c2StarEVCoord; dsimp only
      have hnc : c2StarIsCut P (lauEUnidx P.k P.n e.val) = false := by
        cases hc : c2StarIsCut P _
        · rfl
        · obtain ⟨a, ha, hp⟩ := (c2Star_isCut_iff P hℓ (lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt).2.2.2.1).mp hc
          have hlt := c2Star_rH_lt_top P hℓ P.hd_pos ha; have := congrArg Prod.snd hp; dsimp only at this; omega
      rw [hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)]
    have hswap : ∀ a b : Fin (lauEdgeCount P.k P.n),
        c2StarEUCoord P a = c2StarEVCoord P b → c2StarEVCoord P a = c2StarEUCoord P b →
        (c2StarEVCoord P b).2 % 2 = 1 → False := by
      intro a b hab hba hob
      have hba1 := lauEIdx_unidx (by omega : 1 ≤ P.n) a.isLt
      have hbb1 := lauEIdx_unidx (by omega : 1 ≤ P.n) b.isLt
      have hoa : (c2StarEUCoord P a).2 % 2 = 1 := by rw [hab]; exact hob
      rcases hpar_eu a hoa with ha1 | ⟨ha_ev, ha_eq⟩
      · have hva := hpar_ev_hub a ha1
        rw [hva] at hba
        unfold c2StarEUCoord at hba; dsimp only at hba
        split_ifs at hba with hb1
        · have := congrArg Prod.snd hba; unfold c2StarHubKey at this
          split_ifs at this with ht
          · omega
          · have := c2Star_rH_pos P (c2StarInitHub_lt P.hd_pos) ht; omega
        · have := congrArg Prod.snd hba; dsimp only at this
          rw [ha1] at this
          have hb2 : (lauEUnidx P.k P.n b.val).2 = 2 := by omega
          have hnc : c2StarIsCut P (lauEUnidx P.k P.n b.val) = false := by
            cases hc : c2StarIsCut P _
            · rfl
            · obtain ⟨a0, ha0, hp⟩ := (c2Star_isCut_iff P hℓ hbb1.2.2.2.1).mp hc
              have hlt := c2Star_rH_lt_top P hℓ P.hd_pos ha0; have := congrArg Prod.snd hp; dsimp only at this; omega
          unfold c2StarEVCoord at hob; dsimp only at hob
          rw [hnc, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega)] at hob; omega
      · rw [ha_eq] at hab
        unfold c2StarEVCoord at hab hob; dsimp only at hab hob
        split_ifs at hab hob with hcb ha' hdb
        · have ha_ne1 : (lauEUnidx P.k P.n a.val).2 ≠ 1 := by omega
          have hva : c2StarEVCoord P a = lauEUnidx P.k P.n a.val := by
            unfold c2StarEVCoord; dsimp only
            split_ifs with hca _ hda
            · exfalso
              obtain ⟨a0, ha0, hp⟩ := (c2Star_isCut_iff P hℓ hba1.2.2.2.1).mp hca
              have := congrArg Prod.snd hp; dsimp only at this; omega
            · exfalso
              obtain ⟨a0, ha0, hp⟩ := (c2Star_isCut_iff P hℓ hba1.2.2.2.1).mp hca
              have := congrArg Prod.snd hp; dsimp only at this; omega
            · omega
            · rfl
          rw [hva] at hba
          obtain ⟨a0, ha0, hp⟩ := (c2Star_isCut_iff P hℓ hbb1.2.2.2.1).mp hcb
          have hidx := c2Star_cut_idx P hℓ ha0
          have hs1 := congrArg Prod.snd hab; have hs2 := congrArg Prod.snd hba
          have hbp2 := congrArg Prod.snd hp; dsimp only at hs1 hs2 hbp2
          have hb_ne1 : (lauEUnidx P.k P.n b.val).2 ≠ 1 := by
            have := c2Star_rH_lt_top P hℓ P.hd_pos ha0; omega
          unfold c2StarEUCoord at hs2; rw [ite_eq_right hb_ne1] at hs2; dsimp only at hs2
          rw [hbp2, hidx] at hs1 ha'
          unfold c2StarRTop at hs1 hbp2
          have : (a0 + 1) * c2StepCut P.useAlt P.k P.u = a0 * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by ring
          have : (a0 + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
          have : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
          omega
        · have hf1 := congrArg Prod.fst hab; dsimp only at hf1
          have hb_f : (lauEUnidx P.k P.n b.val).1 = 1 := by
            unfold c2StarIsCut at hcb; simp only [decide_eq_true_eq] at hcb; exact hcb.1
          have ha_k : (lauEUnidx P.k P.n a.val).1 = P.k := by unfold c2StarHubKey at hf1; split_ifs at hf1 <;> omega
          have hva_f : (c2StarEVCoord P a).1 = P.k := by
            unfold c2StarEVCoord; dsimp only
            split_ifs with hca ha_c
            · exfalso; unfold c2StarIsCut at hca; simp only [decide_eq_true_eq] at hca; omega
            · unfold c2StarHubKey; split_ifs <;> rfl
            · unfold c2StarHubKey; split_ifs <;> rfl
            · exact ha_k
          have hba_f := congrArg Prod.fst hba; rw [hva_f] at hba_f
          unfold c2StarEUCoord at hba_f; dsimp only at hba_f
          have hb_ne1 : (lauEUnidx P.k P.n b.val).2 ≠ 1 := by
            have := c2Star_rH_lt_top P hℓ P.hd_pos ((c2Star_isCut_iff P hℓ hbb1.2.2.2.1).mp hcb).choose_spec.1
            have hp2 := congrArg Prod.snd ((c2Star_isCut_iff P hℓ hbb1.2.2.2.1).mp hcb).choose_spec.2
            dsimp only at hp2; omega
          rw [ite_eq_right hb_ne1] at hba_f; dsimp only at hba_f; omega
        · have hf1 := congrArg Prod.fst hab; dsimp only at hf1
          have ha_k : (lauEUnidx P.k P.n a.val).1 = P.k := by unfold c2StarHubKey at hf1; split_ifs at hf1 <;> omega
          have hva_f : (c2StarEVCoord P a).1 = P.k := by
            unfold c2StarEVCoord; dsimp only
            split_ifs with hca ha_c
            · exfalso; unfold c2StarIsCut at hca; simp only [decide_eq_true_eq] at hca; omega
            · unfold c2StarHubKey; split_ifs <;> rfl
            · unfold c2StarHubKey; split_ifs <;> rfl
            · exact ha_k
          have hba_f := congrArg Prod.fst hba; rw [hva_f] at hba_f
          unfold c2StarEUCoord at hba_f; dsimp only at hba_f
          rw [ite_eq_right (by omega)] at hba_f; dsimp only at hba_f; omega
        · have hs1 := congrArg Prod.snd hab; dsimp only at hs1
          have hva_eq : c2StarEVCoord P a = lauEUnidx P.k P.n a.val := by
            unfold c2StarEVCoord; dsimp only
            split_ifs with hca _ hda
            · exfalso; obtain ⟨a0, _, hp⟩ := (c2Star_isCut_iff P hℓ hba1.2.2.2.1).mp hca
              have := congrArg Prod.snd hp; dsimp only at this; omega
            · exfalso; obtain ⟨a0, _, hp⟩ := (c2Star_isCut_iff P hℓ hba1.2.2.2.1).mp hca
              have := congrArg Prod.snd hp; dsimp only at this; omega
            · omega
            · rfl
          have hb_ne1 : (lauEUnidx P.k P.n b.val).2 ≠ 1 := by
            intro hb1
            have := congrArg Prod.snd hba; rw [hva_eq] at this
            unfold c2StarEUCoord at this; rw [ite_eq_left hb1] at this
            unfold c2StarHubKey at this; split_ifs at this <;> omega
          unfold c2StarEUCoord at hba; rw [ite_eq_right hb_ne1] at hba
          have hsa := congrArg Prod.snd hba
          rw [hva_eq] at hsa; dsimp only at hsa; omega
    by_cases hob2 : (c2StarEVCoord P e₂).2 % 2 = 1
    · exact hswap e₁ e₂ h12 h21 hob2
    · by_cases hob1 : (c2StarEVCoord P e₁).2 % 2 = 1
      · exact hswap e₂ e₁ h21.symm h12.symm hob1
      · have hev_ev : ∀ e : Fin (lauEdgeCount P.k P.n), (c2StarEVCoord P e).2 % 2 = 0 →
            c2StarEVCoord P e = lauEUnidx P.k P.n e.val := by
          intro e hev
          have hbe := lauEIdx_unidx (by omega : 1 ≤ P.n) e.isLt
          unfold c2StarEVCoord at hev ⊢; dsimp only at hev ⊢
          split_ifs at hev ⊢ with hc ha hd
          · obtain ⟨a0, ha0, hpeq⟩ := (c2Star_isCut_iff P hℓ hbe.2.2.2.1).mp hc
            have hidx := c2Star_cut_idx P hℓ ha0
            have htop := c2Star_rH_lt_top P hℓ P.hd_pos (show a0 + 1 ≤ P.q by
              rw [congrArg Prod.snd hpeq, hidx] at ha; omega)
            rw [congrArg Prod.snd hpeq, hidx] at hev
            omega
          · unfold c2StarHubKey at hev; split_ifs at hev with ht
            · omega
            · have := c2Star_rH_pos P P.hd_pos ht; omega
          · unfold c2StarHubKey at hev; split_ifs at hev with ht
            · omega
            · have := c2Star_rH_pos P (by omega) ht; omega
          · rfl
        have h1e := hev_ev e₁ (by omega); have h2e := hev_ev e₂ (by omega)
        rw [h2e] at h12; rw [h1e] at h21
        have h1p : (lauEUnidx P.k P.n e₁.val).2 % 2 = 0 := by rw [← h1e]; omega
        have h2p : (lauEUnidx P.k P.n e₂.val).2 % 2 = 0 := by rw [← h2e]; omega
        unfold c2StarEUCoord at h12 h21; dsimp only at h12 h21
        by_cases ha1 : (lauEUnidx P.k P.n e₁.val).2 = 1
        · rw [ite_eq_left ha1] at h12
          have := congrArg Prod.snd h12; unfold c2StarHubKey at this
          split_ifs at this with ht
          · omega
          · have := c2Star_rH_pos P (c2StarInitHub_lt P.hd_pos) ht; omega
        · by_cases ha2 : (lauEUnidx P.k P.n e₂.val).2 = 1
          · rw [ite_eq_left ha2] at h21
            have := congrArg Prod.snd h21; unfold c2StarHubKey at this
            split_ifs at this with ht
            · omega
            · have := c2Star_rH_pos P (c2StarInitHub_lt P.hd_pos) ht; omega
          · rw [ite_eq_right ha1] at h12; rw [ite_eq_right ha2] at h21
            have := congrArg Prod.snd h12; have := congrArg Prod.snd h21; dsimp only at *; omega

def c2StarG {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d))) :
    ExplicitGraph (lauVertCount P.k P.n P.d) (lauEdgeCount P.k P.n) :=
  lauBuildGraph (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
    (c2StarEUCoord P) (c2StarEVCoord P)
    (c2Star_heu_prop P hℓ) (c2Star_hev_prop P hℓ)
    (c2Star_hne_coord P hℓ) (c2Star_hinj_coord P hℓ) σ

theorem c2StarG_rank {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    lauEdgeCount P.k P.n + c = lauVertCount P.k P.n P.d + μ := by
  have hd_eq := P.hd_eq; have hq_eq := P.hq_eq; have hd_pos := P.hd_pos; have hq_pos := P.hq_pos
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hle : P.d ≤ (2 * P.n - 1) * P.k := Nat.le_trans (Nat.le_of_lt hdk) (Nat.le_mul_of_pos_left _ (by omega))
  unfold lauEdgeCount lauVertCount
  omega

end FA1D