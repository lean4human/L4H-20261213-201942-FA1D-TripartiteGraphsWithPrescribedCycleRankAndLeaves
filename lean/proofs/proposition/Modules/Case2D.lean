import Case2C

namespace FA1D

/-! ### Case 2 (`c ≥ 2, μ > c, ℓ ≥ 1`): Loop membership, weight membership, and no-adjacency lemmas -/

private theorem c2StarWalkAlt_period {h t₁ t₂ : ℕ} (hh : 1 ≤ h)
    (heq : (c2WalkAlt h t₁ 1).1 = (c2WalkAlt h t₂ 1).1) :
    t₁ % (2 * h + 1) = t₂ % (2 * h + 1) := by
  have hi1 := c2WalkAlt_inv h t₁ 1 le_rfl (by omega)
  have hi2 := c2WalkAlt_inv h t₂ 1 le_rfl (by omega)
  have hdiff : ((t₂ : ℤ) - (t₁ : ℤ)) * (h : ℤ) =
      ((2 * h + 1 : ℕ) : ℤ) * (((c2WalkAlt h t₂ 1).2 : ℤ) - ((c2WalkAlt h t₁ 1).2 : ℤ)) := by
    rw [heq] at hi1; linarith
  have hcop : Nat.Coprime (2 * h + 1) h := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (2 * h + 1) h
    have h1 := Nat.gcd_dvd_left (2 * h + 1) h
    have h2 := Nat.gcd_dvd_right (2 * h + 1) h
    have h2' : g ∣ 2 * h := dvd_mul_of_dvd_right h2 2
    have hsub : g ∣ (2 * h + 1) - 2 * h := Nat.dvd_sub h1 h2'
    have hsub' : g ∣ 1 := by simpa [show (2 * h + 1) - 2 * h = 1 by omega] using hsub
    have := Nat.le_of_dvd (by decide) hsub'
    have hpos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  have hdvd : ((2 * h + 1 : ℕ) : ℤ) ∣ ((t₂ : ℤ) - (t₁ : ℤ)) := by
    have hdvd_nat : (2 * h + 1) ∣ ((t₂ : ℤ) - (t₁ : ℤ)).natAbs * h := by
      have h1 : ((2 * h + 1 : ℕ) : ℤ) ∣ ((t₂ : ℤ) - (t₁ : ℤ)) * (h : ℤ) := ⟨_, hdiff⟩
      have h2 := Int.natCast_dvd.mp h1
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h2
    exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_right hdvd_nat)
  exact Int.natCast_inj.mp (by
    have h0 := Int.emod_eq_zero_of_dvd hdvd
    simpa [Int.natCast_emod] using (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0).symm)

theorem c2StarG_coord_mem_loopA {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i pos : ℕ} (vp : LauVertProp P.k P.n P.d (i, pos)) :
    (∃ a : Fin P.q, mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ)) i pos vp ∈ c2StarLoopACycle P hℓ a) ↔
    ∃ (a : ℕ) (_ha : a < P.q) (idx : ℕ) (_hidx : idx < c2StarLoopALen P),
      c2StarLoopACoord P a idx = (i, pos) := by
  have hn := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  constructor
  · rintro ⟨a, ha⟩
    rw [c2StarLoopACycle, List.mem_ofFn] at ha
    obtain ⟨idx, hEq⟩ := ha
    have hu := congrArg (lauUnidx P.k P.n P.d) (congrArg Fin.val hEq)
    dsimp only [mkLauV] at hu
    have h1 := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk)
      (i := (c2StarLoopACoord P a.val idx.val).1) (pos := (c2StarLoopACoord P a.val idx.val).2)
      (c2StarLoopA_vp P hℓ a.isLt idx.isLt)
    have h2 := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk)
      (i := i) (pos := pos) vp
    rw [h1, h2] at hu
    exact ⟨a.val, a.isLt, idx.val, idx.isLt, hu⟩
  · rintro ⟨a, ha, idx, hidx, hEq⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [c2StarLoopACycle, List.mem_ofFn]
    exact ⟨⟨idx, hidx⟩, Fin.ext (by change lauIdx P.k P.n P.d (c2StarLoopACoord P a idx).1 (c2StarLoopACoord P a idx).2 = lauIdx P.k P.n P.d i pos; rw [hEq])⟩

theorem c2StarG_coord_mem_loopB {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i pos : ℕ} (vp : LauVertProp P.k P.n P.d (i, pos)) :
    (mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ)) i pos vp ∈ c2StarLoopB P hℓ) ↔
    ∃ (j : ℕ) (_hj : j < P.d) (idx : ℕ) (_hidx : idx < c2StarLoopBSegLen P j),
      c2StarLoopBSegCoord P j idx = (i, pos) := by
  have hn := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  constructor
  · intro hB
    rw [c2StarLoopB, List.mem_flatten] at hB
    obtain ⟨L, hL, hx⟩ := hB
    rw [List.mem_ofFn] at hL; obtain ⟨j, rfl⟩ := hL
    rw [c2StarLoopBSeg, List.mem_ofFn] at hx; obtain ⟨idx, hEq⟩ := hx
    have hu := congrArg (lauUnidx P.k P.n P.d) (congrArg Fin.val hEq)
    dsimp only [mkLauV] at hu
    have h1 := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk)
      (i := (c2StarLoopBSegCoord P j.val idx.val).1) (pos := (c2StarLoopBSegCoord P j.val idx.val).2)
      (c2StarLoopBSeg_vp P hℓ j.isLt idx.isLt)
    have h2 := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk)
      (i := i) (pos := pos) vp
    rw [h1, h2] at hu
    exact ⟨j.val, j.isLt, idx.val, idx.isLt, hu⟩
  · rintro ⟨j, hj, idx, hidx, hEq⟩
    have hget := c2StarLoopB_getElem_eq P hℓ hj hidx
    have heq_v : mkLauV (by omega) (Nat.le_of_lt hdk) i pos vp =
        (c2StarLoopB P hℓ)[c2StarLoopBOff P j + idx]'(by rw [c2StarLoopB_length P hℓ]; exact c2StarLoopBOff_lt P hj hidx) := by
      rw [hget]; exact Fin.ext (by change lauIdx P.k P.n P.d i pos = lauIdx P.k P.n P.d (c2StarLoopBSegCoord P j idx).1 (c2StarLoopBSegCoord P j idx).2; rw [hEq])
    rw [heq_v]; exact List.getElem_mem _

theorem c2StarG_weight_mem {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (x : Fin (lauVertCount P.k P.n P.d)) :
    let G := c2StarG P hℓ (c2StarPerm P hℓ)
    G.weightOf x = c2StarW1 P ∨ G.weightOf x = c2StarW2 P ∨ G.weightOf x = c2StarW3 P := by
  dsimp only
  have hn := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hx := lauIdx_unidx (by omega : 2 ≤ P.n) (Nat.le_of_lt hdk) x.isLt
  set ip := lauUnidx P.k P.n P.d x.val
  have hx_eq : x = mkLauV (by omega) (Nat.le_of_lt hdk) ip.1 ip.2 hx.1 := Fin.ext hx.2.symm
  rw [hx_eq]
  by_cases hA : ∃ a : Fin P.q, mkLauV (by omega) (Nat.le_of_lt hdk) ip.1 ip.2 hx.1 ∈ c2StarLoopACycle P hℓ a
  · obtain ⟨a, ha, idx, hidx, hcoord⟩ := (c2StarG_coord_mem_loopA P hℓ hx.1).mp hA
    right; right
    have hw := c2StarG_weightOf_loopA P hℓ ⟨a, ha⟩ idx hidx
    have h1 : (c2StarLoopACoord P a idx).1 = ip.1 := congrArg Prod.fst hcoord
    have h2 : (c2StarLoopACoord P a idx).2 = ip.2 := congrArg Prod.snd hcoord
    rw [show mkLauV (by omega) (Nat.le_of_lt hdk) ip.1 ip.2 hx.1 =
        mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopACoord P a idx).1 (c2StarLoopACoord P a idx).2 (c2StarLoopA_vp P hℓ ha hidx) from
      Fin.ext (by change lauIdx P.k P.n P.d ip.1 ip.2 = lauIdx P.k P.n P.d (c2StarLoopACoord P a idx).1 (c2StarLoopACoord P a idx).2; rw [h1, h2])]
    exact hw
  · by_cases hB : mkLauV (by omega) (Nat.le_of_lt hdk) ip.1 ip.2 hx.1 ∈ c2StarLoopB P hℓ
    · obtain ⟨j, hj, idx, hidx, hcoord⟩ := (c2StarG_coord_mem_loopB P hℓ hx.1).mp hB
      have h1 : (c2StarLoopBSegCoord P j idx).1 = ip.1 := congrArg Prod.fst hcoord
      have h2 : (c2StarLoopBSegCoord P j idx).2 = ip.2 := congrArg Prod.snd hcoord
      by_cases h0 : idx = 0
      · subst h0
        have hw := c2StarG_weightOf_hub P hℓ hj
        have hve : mkLauV (by omega) (Nat.le_of_lt hdk) ip.1 ip.2 hx.1 =
            mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarHubKey P j).1 (c2StarHubKey P j).2 (c2Star_hubKey_vp P hℓ hj) :=
          Fin.ext (by change lauIdx P.k P.n P.d ip.1 ip.2 = lauIdx P.k P.n P.d (c2StarLoopBSegCoord P j 0).1 (c2StarLoopBSegCoord P j 0).2; rw [← h1, ← h2])
        rw [hve, hw]; split_ifs
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
      · right; right
        have hw := c2StarG_weightOf_loopB_step P hℓ hj (by omega) hidx
        rw [show mkLauV (by omega) (Nat.le_of_lt hdk) ip.1 ip.2 hx.1 =
            mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopBSegCoord P j idx).1 (c2StarLoopBSegCoord P j idx).2 (c2StarLoopBSeg_vp P hℓ hj hidx) from
          Fin.ext (by change lauIdx P.k P.n P.d ip.1 ip.2 = lauIdx P.k P.n P.d (c2StarLoopBSegCoord P j idx).1 (c2StarLoopBSegCoord P j idx).2; rw [h1, h2])]
        exact hw
    · push Not at hA
      have hw := c2StarG_weightOf_outside P hℓ hx.1 hA hB
      change (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf (mkLauV _ _ ip.1 ip.2 hx.1) = _ at hw
      rw [hw]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

theorem c2Star_loopA_bounds_n {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {a idx : ℕ} (ha : a < P.q) (hidx : idx < c2StarLoopALen P) :
    2 * c2StarRTop P P.q - 1 ≤ (c2StarLoopACoord P a idx).2 ∧
    (c2StarLoopACoord P a idx).2 + 2 * c2P P.useAlt P.k P.h P.u ≤ 2 * P.n - 2 := by
  have hb := c2StarLoopA_r_band P hℓ ha hidx
  have hst := c2Star_step_eq P
  have hr_lo : c2StarRTop P P.q ≤ c2StarRTop P (a + 1) := by
    unfold c2StarRTop
    have := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show a + 1 ≤ P.q by omega); omega
  have hr_hi : c2StarRTop P (a + 1) + 2 * c2P P.useAlt P.k P.h P.u ≤ P.n := by
    unfold c2StarRTop
    have h1 : (a + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
    have h2 : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
    have h3 : 1 * c2StepCut P.useAlt P.k P.u ≤ (a + 1) * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨by omega, by omega⟩

theorem c2Star_loopA_no_adj {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (halt : P.useAlt = true)
    {a₁ a₂ idx₁ idx₂ : ℕ} (ha1 : a₁ < P.q) (ha2 : a₂ < P.q)
    (hi1 : idx₁ < c2StarLoopALen P) (hi2 : idx₂ < c2StarLoopALen P)
    (hfst : (c2StarLoopACoord P a₁ idx₁).1 = (c2StarLoopACoord P a₂ idx₂).1)
    (hsnd : (c2StarLoopACoord P a₁ idx₁).2 + 1 = (c2StarLoopACoord P a₂ idx₂).2 ∨
            (c2StarLoopACoord P a₂ idx₂).2 + 1 = (c2StarLoopACoord P a₁ idx₁).2) : False := by
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hst := c2Star_step_eq P
  have hsame_a : a₁ = a₂ := by
    by_contra hne
    have hgap_ab : ∀ x y ix iy, x < y → y < P.q → ix < c2StarLoopALen P → iy < c2StarLoopALen P →
        (c2StarLoopACoord P y iy).2 + 2 < (c2StarLoopACoord P x ix).2 := by
      intro x y ix iy hxy hy hix hiy
      have b1 := c2StarLoopA_r_band P hℓ (show x < P.q by omega) hix
      have b2 := c2StarLoopA_r_band P hℓ hy hiy
      have h1 : (x + 2) * c2StepCut P.useAlt P.k P.u ≤ (y + 1) * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
      have h2 : (y + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
      have h3 : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
      have h4 : (x + 2) * c2StepCut P.useAlt P.k P.u = (x + 1) * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by ring
      have h5 : 1 ≤ c2P P.useAlt P.k P.h P.u := by have := c2Star_P_ge P hℓ; have := c2Star_k_ge_3 P hℓ; nlinarith
      have hcut_eq : c2StepCut P.useAlt P.k P.u = 2 * c2P P.useAlt P.k P.h P.u := hst
      rw [h4] at h1
      unfold c2StarRTop at b1 b2
      rw [hcut_eq] at b1 b2 h1 h2 h3
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hgap_ab a₁ a₂ idx₁ idx₂ hlt ha2 hi1 hi2; omega
    · have := hgap_ab a₂ a₁ idx₂ idx₁ hgt ha1 hi2 hi1; omega
  subst hsame_a
  have hpair : ∀ ie io : ℕ, ie < 2 * P.k → io < 2 * P.k → ie % 2 = 0 → io % 2 = 1 →
      (c2StarLoopACoord P a₁ ie).1 = (c2StarLoopACoord P a₁ io).1 →
      ((c2StarLoopACoord P a₁ ie).2 + 1 = (c2StarLoopACoord P a₁ io).2 ∨
       (c2StarLoopACoord P a₁ io).2 + 1 = (c2StarLoopACoord P a₁ ie).2) → False := by
    intro ie io hie hio hee hoo hf hs
    set te := ie / 2; set to1 := io / 2 + 1
    have hte_lt : te < P.k := by omega
    have hto_le : to1 ≤ P.k := by omega
    have hf' : (c2WalkAlt P.h te 1).1 = (c2WalkAlt P.h to1 1).1 := by
      unfold c2StarLoopACoord at hf; simp only [halt, Bool.true_eq_false, ite_false] at hf
      rw [ite_eq_left hee, ite_eq_right (by omega)] at hf; exact hf
    have hper := c2StarWalkAlt_period (by omega : 1 ≤ P.h) hf'
    rw [← hk_odd] at hper
    unfold c2StarLoopACoord at hs; simp only [halt, Bool.true_eq_false, ite_false] at hs
    rw [ite_eq_left hee, ite_eq_right (by omega)] at hs
    by_cases hlast : to1 = P.k
    · have hte0 : te = 0 := by
        rw [hlast, Nat.mod_self, Nat.mod_eq_of_lt hte_lt] at hper; exact hper
      have hDk : c2WalkAlt P.h P.k 1 = (1, P.h) := by rw [hk_odd]; exact c2StarWalkAlt_k P.h (by omega)
      have hD0 : c2WalkAlt P.h 0 1 = (1, 0) := rfl
      have hD0_e : c2WalkAlt P.h te 1 = (1, 0) := by rw [hte0]; exact hD0
      have hDk_o : c2WalkAlt P.h to1 1 = (1, P.h) := by rw [hlast]; exact hDk
      have hs1' : 2 * (c2StarRTop P (a₁ + 1) + 2 * (ie / 2) * P.u - (c2WalkAlt P.h te 1).2) - 1 + 1 =
          2 * (c2StarRTop P (a₁ + 1) + (2 * (io / 2) + 1) * P.u - (c2WalkAlt P.h to1 1).2) ∨
          2 * (c2StarRTop P (a₁ + 1) + (2 * (io / 2) + 1) * P.u - (c2WalkAlt P.h to1 1).2) + 1 =
          2 * (c2StarRTop P (a₁ + 1) + 2 * (ie / 2) * P.u - (c2WalkAlt P.h te 1).2) - 1 := hs
      rw [hD0_e, hDk_o, show ie / 2 = 0 from hte0] at hs1'
      have h2io : 2 * (io / 2) + 1 + 1 = 2 * P.k := by omega
      have hsub_big : P.h + 2 * P.u ≤ (2 * (io / 2) + 1) * P.u := by nlinarith only [h2io, hk_odd, hk3, hu]
      have htop_pos : 1 ≤ c2StarRTop P (a₁ + 1) := by
        have := c2Star_rH_lt_top P hℓ P.hd_pos (show a₁ + 1 ≤ P.q by omega); omega
      omega
    · have hto_lt : to1 < P.k := by omega
      rw [Nat.mod_eq_of_lt hte_lt, Nat.mod_eq_of_lt hto_lt] at hper
      have heq_t : te = to1 := hper
      have hde : (c2WalkAlt P.h te 1).2 ≤ 2 * te * P.u := by have := c2WalkAlt_D_le P.h te 1; nlinarith only [this, hu]
      have hdo : (c2WalkAlt P.h to1 1).2 ≤ (2 * (io / 2) + 1) * P.u := by
        have h1 := c2WalkAlt_D_le P.h to1 1
        have h2 : to1 ≤ 2 * (io / 2) + 1 := by omega
        nlinarith only [h1, h2, hu]
      have hD_eq : (c2WalkAlt P.h te 1).2 = (c2WalkAlt P.h to1 1).2 := by rw [heq_t]
      have hie_eq : ie / 2 = io / 2 + 1 := heq_t
      dsimp only [te, to1] at hde hdo hD_eq
      rw [hD_eq] at hs hde
      rw [hie_eq] at hs hde
      have hmul : 2 * (io / 2 + 1) * P.u = (2 * (io / 2) + 1) * P.u + P.u := by ring
      omega
  have hlen_eq : c2StarLoopALen P = 2 * P.k := by unfold c2StarLoopALen; simp [halt]
  rw [hlen_eq] at hi1 hi2
  have hpar1 : (c2StarLoopACoord P a₁ idx₁).2 % 2 = (idx₁ + 1) % 2 := by
    unfold c2StarLoopACoord; simp only [halt, Bool.true_eq_false, ite_false]
    split_ifs with he
    · have := c2WalkAlt_D_le P.h (idx₁ / 2) 1
      have : (c2WalkAlt P.h (idx₁ / 2) 1).2 ≤ 2 * (idx₁ / 2) * P.u := by nlinarith only [this, hu]
      have := c2Star_rH_lt_top P hℓ P.hd_pos (show a₁ + 1 ≤ P.q by omega); omega
    · omega
  have hpar2 : (c2StarLoopACoord P a₁ idx₂).2 % 2 = (idx₂ + 1) % 2 := by
    unfold c2StarLoopACoord; simp only [halt, Bool.true_eq_false, ite_false]
    split_ifs with he
    · have := c2WalkAlt_D_le P.h (idx₂ / 2) 1
      have : (c2WalkAlt P.h (idx₂ / 2) 1).2 ≤ 2 * (idx₂ / 2) * P.u := by nlinarith only [this, hu]
      have := c2Star_rH_lt_top P hℓ P.hd_pos (show a₁ + 1 ≤ P.q by omega); omega
    · omega
  by_cases he1 : idx₁ % 2 = 0
  · exact hpair idx₁ idx₂ hi1 hi2 he1 (by omega) hfst hsnd
  · exact hpair idx₂ idx₁ hi2 hi1 (by omega) (by omega) hfst.symm hsnd.symm

theorem c2Star_loopB_no_adj {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (halt : P.useAlt = true)
    {j₁ j₂ idx₁ idx₂ : ℕ} (hj1 : j₁ < P.d) (hj2 : j₂ < P.d)
    (hi1 : idx₁ < c2StarLoopBSegLen P j₁) (hi2 : idx₂ < c2StarLoopBSegLen P j₂)
    (hfst : (c2StarLoopBSegCoord P j₁ idx₁).1 = (c2StarLoopBSegCoord P j₂ idx₂).1)
    (hsnd : (c2StarLoopBSegCoord P j₁ idx₁).2 + 1 = (c2StarLoopBSegCoord P j₂ idx₂).2 ∨
            (c2StarLoopBSegCoord P j₂ idx₂).2 + 1 = (c2StarLoopBSegCoord P j₁ idx₁).2) : False := by
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hno_top : ∀ j idx, j < P.d → idx < c2StarLoopBSegLen P j →
      (j = 0 ∧ P.tTerm = 1 ∧ idx = 0) →
      ∀ j' idx', j' < P.d → idx' < c2StarLoopBSegLen P j' →
      ((c2StarLoopBSegCoord P j idx).2 + 1 = (c2StarLoopBSegCoord P j' idx').2 ∨
       (c2StarLoopBSegCoord P j' idx').2 + 1 = (c2StarLoopBSegCoord P j idx).2) → False := by
    rintro j idx _ _ ⟨rfl, ht1, rfl⟩ j' idx' hj' hi' hs
    have hlt_n := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl
    have hc0 : (c2StarLoopBSegCoord P 0 0).2 = 2 * P.n - 1 := by
      unfold c2StarLoopBSegCoord c2StarHubKey; simp [ht1]
    rw [hc0] at hs
    by_cases h0 : idx' = 0
    · subst h0
      unfold c2StarLoopBSegCoord c2StarHubKey at hs; simp only [ite_true] at hs
      have hlt' := c2Star_rH_lt_top P hℓ hj' le_rfl
      unfold c2StarRTop at hlt' hlt_n
      split_ifs at hs <;> omega
    · have hb' := c2StarLoopB_r_lt_top_strong P hℓ hj' (by omega) hi'
      unfold c2StarRTop at hb' hlt_n; omega
  have hno1 : ¬ (j₁ = 0 ∧ P.tTerm = 1 ∧ idx₁ = 0) := fun h => hno_top j₁ idx₁ hj1 hi1 h j₂ idx₂ hj2 hi2 hsnd
  have hno2 : ¬ (j₂ = 0 ∧ P.tTerm = 1 ∧ idx₂ = 0) := fun h => hno_top j₂ idx₂ hj2 hi2 h j₁ idx₁ hj1 hi1 hsnd.symm
  have hp1 := c2StarLoopBSegCoord_snd_parity P hj1 hno1
  have hp2 := c2StarLoopBSegCoord_snd_parity P hj2 hno2
  simp only [halt, Bool.true_eq_false, ite_false] at hp1 hp2
  have hpair : ∀ je jo ie io : ℕ, je < P.d → jo < P.d →
      ie < c2StarLoopBSegLen P je → io < c2StarLoopBSegLen P jo →
      ¬ (je = 0 ∧ P.tTerm = 1 ∧ ie = 0) → ¬ (jo = 0 ∧ P.tTerm = 1 ∧ io = 0) →
      ie % 2 = 0 → io % 2 = 1 →
      (c2StarLoopBSegCoord P je ie).1 = (c2StarLoopBSegCoord P jo io).1 →
      ((c2StarLoopBSegCoord P je ie).2 + 1 = (c2StarLoopBSegCoord P jo io).2 ∨
       (c2StarLoopBSegCoord P jo io).2 + 1 = (c2StarLoopBSegCoord P je ie).2) → False := by
    intro je jo ie io hje hjo hie hio hnoe hnoo hee hoo hf hs
    have hce := c2StarLoopB_congr P hℓ hje hie
    have hco := c2StarLoopB_congr P hℓ hjo hio
    dsimp only at hce hco
    rw [ite_eq_right hnoe] at hce; rw [ite_eq_right hnoo] at hco
    simp only [halt, Bool.true_eq_false, ite_false, ite_eq_left hee, ite_eq_right (by omega : ¬ io % 2 = 0)] at hce hco
    set re : ℤ := ((((c2StarLoopBSegCoord P je ie).2 + 1) / 2 : ℕ) : ℤ)
    set ro : ℤ := ((((c2StarLoopBSegCoord P jo io).2 + 1) / 2 : ℕ) : ℤ)
    have hpe : (c2StarLoopBSegCoord P je ie).2 % 2 = 1 := by
      have := c2StarLoopBSegCoord_snd_parity P hje hnoe; simp only [halt, Bool.true_eq_false, ite_false] at this; omega
    have hpo : (c2StarLoopBSegCoord P jo io).2 % 2 = 0 := by
      have := c2StarLoopBSegCoord_snd_parity P hjo hnoo; simp only [halt, Bool.true_eq_false, ite_false] at this; omega
    have hdiff_r : re - ro = 0 ∨ re - ro = 1 := by
      rcases hs with h1 | h2
      · left; omega
      · right; omega
    set Pv : ℕ := c2P true P.k P.h P.u
    have hPv_z : (Pv : ℤ) = 2 * (P.k : ℤ) * (P.u : ℤ) - (P.h : ℤ) := by
      dsimp only [Pv]; unfold c2P; simp only [Bool.true_eq_false, ite_false]
      zify [show P.h ≤ 2 * P.k * P.u by nlinarith only [hk_odd, hu]]
    have hsub2 : 2 * (P.k : ℤ) * ((re - ro) - (P.u : ℤ) - ((P.rH je : ℤ) - (P.rH jo : ℤ))) =
        (2 * ((ie / 2 : ℕ) : ℤ) - (io : ℤ) - 1) * (Pv : ℤ) := by
      rw [hf] at hce
      have : (P.h : ℤ) = 2 * (P.k : ℤ) * (P.u : ℤ) - (Pv : ℤ) := by linarith
      linarith
    have hidx_ev : 2 * ((ie / 2 : ℕ) : ℤ) - (io : ℤ) - 1 = 2 * (((ie / 2 : ℕ) : ℤ) - ((io / 2 : ℕ) : ℤ) - 1) := by omega
    have hsub : (P.k : ℤ) * ((P.rH je : ℤ) - (P.rH jo : ℤ) + (P.u : ℤ) - (re - ro)) =
        (-(((ie / 2 : ℕ) : ℤ) - ((io / 2 : ℕ) : ℤ) - 1)) * (Pv : ℤ) := by
      rw [hidx_ev] at hsub2; linarith
    have hcop_nat : Nat.Coprime Pv P.k := by
      dsimp only [Pv]; rw [← halt]; exact (c2Star_coprime_k_P P hℓ).symm
    have hdvd : (Pv : ℤ) ∣ ((P.rH je : ℤ) - (P.rH jo : ℤ) + ((P.u : ℤ) - (re - ro))) := by
      have hdvd_nat : Pv ∣ P.k * ((P.rH je : ℤ) - (P.rH jo : ℤ) + ((P.u : ℤ) - (re - ro))).natAbs := by
        have h1 : (Pv : ℤ) ∣ (P.k : ℤ) * ((P.rH je : ℤ) - (P.rH jo : ℤ) + ((P.u : ℤ) - (re - ro))) :=
          ⟨-(((ie / 2 : ℕ) : ℤ) - ((io / 2 : ℕ) : ℤ) - 1), by linarith⟩
        have h2 := Int.natCast_dvd.mp h1
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h2
      exact Int.natCast_dvd.mpr (hcop_nat.dvd_of_dvd_mul_left hdvd_nat)
    have hPv_gt : (P.u : ℤ) < (Pv : ℤ) := by
      have hge := c2Star_P_ge P hℓ; rw [halt] at hge; nlinarith only [hge, hk3, hu]
    have hmod_eq : ∀ (a b : ℤ), (Pv : ℤ) ∣ (a - b) →
        a % (c2P true P.k P.h P.u : ℤ) = b % (c2P true P.k P.h P.u : ℤ) := fun a b h => by
      dsimp only [Pv] at h
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
    by_cases hjj : je = jo
    · subst hjj; rw [sub_self, zero_add] at hdvd
      rcases hdiff_r with h0 | h1
      · rw [h0, sub_zero] at hdvd
        have := Int.le_of_dvd (by omega) hdvd; omega
      · rw [h1] at hdvd
        have := Int.le_of_dvd (by omega) hdvd; omega
    · rcases lt_or_gt_of_ne hjj with hlt | hgt
      · have hnc := P.hnoncoll je jo hlt hjo; simp only [halt, Bool.true_eq_false, ite_false] at hnc
        rcases hdiff_r with h0 | h1
        · rw [h0, sub_zero] at hdvd
          exact hnc.2.1 (hmod_eq _ _ (by obtain ⟨m, hm⟩ := hdvd; exact ⟨-m, by linarith⟩))
        · rw [h1] at hdvd
          exact hnc.2.2.1 (hmod_eq _ _ (by obtain ⟨m, hm⟩ := hdvd; exact ⟨-m, by linarith⟩))
      · have hnc := P.hnoncoll jo je hgt hje; simp only [halt, Bool.true_eq_false, ite_false] at hnc
        rcases hdiff_r with h0 | h1
        · rw [h0, sub_zero] at hdvd
          exact hnc.2.2.2.1 (hmod_eq _ _ (by obtain ⟨m, hm⟩ := hdvd; exact ⟨m, by linarith⟩))
        · rw [h1] at hdvd
          exact hnc.2.2.2.2 (hmod_eq _ _ (by obtain ⟨m, hm⟩ := hdvd; exact ⟨m, by linarith⟩))
  by_cases he1 : idx₁ % 2 = 0
  · exact hpair j₁ j₂ idx₁ idx₂ hj1 hj2 hi1 hi2 hno1 hno2 he1 (by omega) hfst hsnd
  · exact hpair j₂ j₁ idx₂ idx₁ hj2 hj1 hi2 hi1 hno2 hno1 (by omega) (by omega) hfst.symm hsnd.symm

theorem c2Star_not_even_gap {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (i pos : ℕ) (vp : LauVertProp P.k P.n P.d (i, pos))
    (hcase : pos = 2 * P.n - 2 ∨ ∃ a < P.q, pos = 2 * c2StarRTop P a - 2) :
    (∀ a : Fin P.q, mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ)) i pos vp ∉ c2StarLoopACycle P hℓ a) ∧
    mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ)) i pos vp ∉ c2StarLoopB P hℓ := by
  have hn := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hst := c2Star_step_eq P
  have hP_pos : 1 ≤ c2P P.useAlt P.k P.h P.u := by have := c2Star_P_ge P hℓ; have := c2Star_k_ge_3 P hℓ; have := P.hu_ge; nlinarith
  refine ⟨?_, ?_⟩
  · intro a hmem
    obtain ⟨a0, ha0, idx, hidx, hcoord⟩ := (c2StarG_coord_mem_loopA P hℓ vp).mp ⟨a, hmem⟩
    have hs := congrArg Prod.snd hcoord; dsimp only at hs
    have hba := c2StarLoopA_r_band P hℓ ha0 hidx
    rcases hcase with htop | ⟨b, hb, hbp⟩
    · have hhi := (c2Star_loopA_bounds_n P hℓ ha0 hidx).2; omega
    · by_cases hle : b ≤ a0
      · have hr_le : c2StarRTop P (a0 + 1) + 2 * c2P P.useAlt P.k P.h P.u ≤ c2StarRTop P b := by
          unfold c2StarRTop
          have h1 : (b + 1) * c2StepCut P.useAlt P.k P.u ≤ (a0 + 1) * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
          have h2 : (a0 + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
          have h3 : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
          have h4 : (b + 1) * c2StepCut P.useAlt P.k P.u = b * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by ring
          omega
        omega
      · have hr_ge : c2StarRTop P b ≤ c2StarRTop P (a0 + 1) := by
          unfold c2StarRTop; have := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show a0 + 1 ≤ b by omega); omega
        have hb_top : c2StarRTop P P.q ≤ c2StarRTop P b := by
          unfold c2StarRTop; have := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show b ≤ P.q by omega); omega
        have hlt_q := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl
        omega
  · intro hmem
    obtain ⟨j, hj, idx, hidx, hcoord⟩ := (c2StarG_coord_mem_loopB P hℓ vp).mp hmem
    have hs := congrArg Prod.snd hcoord; dsimp only at hs
    have hlo : 2 * c2StarRTop P P.q - 2 ≤ pos := by
      rcases hcase with htop | ⟨b, hb, hbp⟩
      · have := c2Star_rH_lt_top P hℓ P.hd_pos le_rfl; unfold c2StarRTop at this ⊢; omega
      · rw [hbp]; unfold c2StarRTop; have := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show b ≤ P.q by omega); omega
    by_cases h0 : idx = 0
    · subst h0; unfold c2StarLoopBSegCoord c2StarHubKey at hs; simp only [ite_true] at hs
      have hlt_j := c2Star_rH_lt_top P hℓ hj le_rfl
      split_ifs at hs with ht
      · omega
      · have := c2Star_rH_pos P hj ht; omega
    · have hb := c2StarLoopB_r_lt_top_strong P hℓ hj (by omega) hidx; omega

end FA1D
