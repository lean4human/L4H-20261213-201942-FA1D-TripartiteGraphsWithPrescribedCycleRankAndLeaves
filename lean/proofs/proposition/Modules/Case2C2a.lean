import Case2C1

namespace FA1D

/-! ### Case 2 exact vertex weights under `c2StarPerm` -/

theorem c2StarWalkOdd_k_sub_1 (h : ℕ) :
    c2WalkOdd h (2 * h) 1 = (h + 1, h) := by
  have hk_eq : 2 * h + 1 = 2 * h + 1 := rfl
  have hb := c2WalkOdd_bounds h (2 * h) 1 le_rfl (by omega)
  have hinv := c2WalkOdd_inv h (2 * h) 1 le_rfl (by omega)
  have hmul : 2 * h * (h + 1) = (2 * h + 1) * h + h := by ring
  rw [hmul] at hinv
  have hB : (c2WalkOdd h (2 * h) 1).2 = h := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (c2WalkOdd h (2 * h) 1).2 + 1 ≤ h := by omega
      nlinarith only [hinv, hb.2, this]
    · have : h + 1 ≤ (c2WalkOdd h (2 * h) 1).2 := by omega
      nlinarith only [hinv, hb.1, this]
  rw [hB] at hinv
  exact Prod.ext (by omega) hB

theorem c2StarWalkAlt_k (h : ℕ) (hh : 1 ≤ h) :
    c2WalkAlt h (2 * h + 1) 1 = (1, h) := by
  have hb := c2WalkAlt_bounds h (2 * h + 1) 1 le_rfl (by omega)
  have hinv := c2WalkAlt_inv h (2 * h + 1) 1 le_rfl (by omega)
  have hD : (c2WalkAlt h (2 * h + 1) 1).2 = h := by
    have hdiff : ((c2WalkAlt h (2 * h + 1) 1).1 : ℤ) - 1 =
        (2 * (h : ℤ) + 1) * (((c2WalkAlt h (2 * h + 1) 1).2 : ℤ) - (h : ℤ)) := by
      push_cast at hinv; linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith only [hdiff, hb.1, hb.2, hh, show ((c2WalkAlt h (2 * h + 1) 1).2 : ℤ) - (h : ℤ) ≤ -1 by omega]
    · nlinarith only [hdiff, hb.1, hb.2, hh, show 1 ≤ ((c2WalkAlt h (2 * h + 1) 1).2 : ℤ) - (h : ℤ) by omega]
  rw [hD] at hinv
  exact Prod.ext (by omega) hD

/-- Helper: `lauVLab` on `(p, 2*r - 1)` when `r = 0, p = k` equals `lauVLab k n k (2*n - 1)`. -/
theorem lauVLab_hub_eq {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {j : ℕ} (hj : j < P.d) :
    lauVLab P.k P.n (c2StarHubKey P j).1 (c2StarHubKey P j).2 =
      (4 * P.n - 1) * P.k + 1 - 2 * P.rH j * P.k - 2 * P.k := by
  have hn10 := c2Star_n_ge_10 P hℓ
  have hlt := c2Star_rH_lt_top P hℓ hj (Nat.zero_le P.q)
  unfold c2StarRTop at hlt; simp at hlt
  unfold c2StarHubKey
  split_ifs with ht
  · rcases ht with ⟨rfl, ht1⟩
    have hr0 : P.rH 0 = 0 := by rw [P.hrH_0]; unfold c2R0; simp [ht1]
    rw [lauVLab_term_k P.k P.n (by omega), hr0]
    have : 4 * P.n - 1 = (4 * P.n - 3) + 2 := by omega
    rw [this, Nat.add_mul]; omega
  · have hr2 := c2Star_rH_pos P hj ht
    rw [lauVLab_odd P.k P.n P.k (P.rH j) (by omega) (by omega)]
    have h1 : 4 * P.n - 2 * P.rH j - 1 + 2 * P.rH j = 4 * P.n - 1 := by omega
    have h2 : (4 * P.n - 2 * P.rH j - 1) * P.k + 2 * P.rH j * P.k = (4 * P.n - 1) * P.k := by
      rw [← Nat.add_mul, h1]
    omega

/-- Weight of a regular vertex `(i, pos)` mapped to `(p, pos')` under `σ`. -/
theorem c2StarG_reg_weight {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (σ : Equiv.Perm (Fin (lauVertCount P.k P.n P.d)))
    (i pos : ℕ) (vp : LauVertProp P.k P.n P.d (i, pos))
    (hnot_hub : ∀ j < P.d, c2StarHubKey P j ≠ (i, pos))
    (hnot_cut : ¬ (i = 1 ∧ ∃ a < P.q, pos = 2 * c2StarRTop P (a + 1) - 1))
    (hnot_leaf : ¬ (P.d + 1 ≤ i ∧ i ≤ P.d + ℓ ∧ pos = 2 * P.n - 1)) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk) i pos vp
    let p' := lauUnidx P.k P.n P.d (σ x).val
    ((c2StarG P hℓ σ).weightOf x : ℤ) =
      (if pos % 2 = 1 then (c2StarW1 P : ℤ) else (c2StarW2 P : ℤ)) +
      (lauVLab P.k P.n p'.1 p'.2 : ℤ) - (lauVLab P.k P.n i pos : ℤ) := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hinc := c2StarG_reg_inc P hℓ σ i pos vp hnot_hub hnot_cut hnot_leaf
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
  have hne : lauMkE (k := P.k) (n := P.n) i pos vp.1 vp.2.1 vp.2.2.1 (by omega) ≠
      lauMkE i (pos + 1) vp.1 vp.2.1 (by omega) (by omega) :=
    lauMkE_ne_of_snd (by omega) (by omega)
  have hweq := weightOf_eq_of_mem_iff (c2StarG P hℓ σ)
    (mkLauV (by omega) (Nat.le_of_lt hdk) i pos vp)
    {lauMkE i pos vp.1 vp.2.1 vp.2.2.1 (by omega), lauMkE i (pos + 1) vp.1 vp.2.1 (by omega) (by omega)}
    (fun e => by simpa [Finset.mem_insert, Finset.mem_singleton] using hinc e)
  rw [hweq, Finset.sum_pair hne]
  have he1 : (c2StarG P hℓ σ).he (lauMkE i pos vp.1 vp.2.1 vp.2.2.1 (by omega)) = lauELab P.k P.n i pos := by
    change lauELab P.k P.n (lauEUnidx P.k P.n _).1 (lauEUnidx P.k P.n _).2 = _
    rw [lauUnidx_mkE (by omega) vp.1 vp.2.1 vp.2.2.1 (by omega)]
  have he2 : (c2StarG P hℓ σ).he (lauMkE i (pos + 1) vp.1 vp.2.1 (by omega) (by omega)) = lauELab P.k P.n i (pos + 1) := by
    change lauELab P.k P.n (lauEUnidx P.k P.n _).1 (lauEUnidx P.k P.n _).2 = _
    rw [lauUnidx_mkE (by omega) vp.1 vp.2.1 (by omega) (by omega)]
  rw [he1, he2]
  have hp1 : 1 ≤ pos := vp.2.2.1
  by_cases ho : pos % 2 = 1
  · rw [ite_eq_left ho]
    have hsum := lau_odd_weight_eq P.k P.n i ((pos + 1) / 2) vp.1 vp.2.1 (by omega) (by omega)
    have hp_e : 2 * ((pos + 1) / 2) - 1 = pos := by omega
    have hp1_e : 2 * ((pos + 1) / 2) = pos + 1 := by omega
    rw [hp_e, hp1_e] at hsum
    change ((lauVLab P.k P.n (lauUnidx P.k P.n P.d (σ _).val).1 (lauUnidx P.k P.n P.d (σ _).val).2 +
      (lauELab P.k P.n i pos + lauELab P.k P.n i (pos + 1)) : ℕ) : ℤ) = _
    unfold c2StarW1; push_cast; linarith
  · rw [ite_eq_right ho]
    have hsum := lau_even_weight_eq P.k P.n i (pos / 2) vp.1 vp.2.1 (by omega) (by omega)
    have hp_e : 2 * (pos / 2) = pos := by omega
    rw [hp_e] at hsum
    change ((lauVLab P.k P.n (lauUnidx P.k P.n P.d (σ _).val).1 (lauUnidx P.k P.n P.d (σ _).val).2 +
      (lauELab P.k P.n i pos + lauELab P.k P.n i (pos + 1)) : ℕ) : ℤ) = _
    unfold c2StarW2; push_cast; linarith

/-- Helper: `lauVLab` step formula along `c2WalkOdd`. -/
private theorem c2Star_vlab_step_odd {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {p0 t r0 : ℕ} (hp1 : 1 ≤ p0) (hp2 : p0 ≤ P.k)
    (hlo : 1 ≤ r0 + t * P.u + (c2WalkOdd P.h t p0).2)
    (hhi : r0 + (t + 1) * P.u + (c2WalkOdd P.h (t + 1) p0).2 ≤ P.n - 1) :
    let pb0 := c2WalkOdd P.h t p0
    let pb1 := c2WalkOdd P.h (t + 1) p0
    (lauVLab P.k P.n pb0.1 (2 * (r0 + t * P.u + pb0.2) - 1) : ℤ) -
    (lauVLab P.k P.n pb1.1 (2 * (r0 + (t + 1) * P.u + pb1.2) - 1) : ℤ) =
      (2 * (P.u : ℤ) + 1) * (P.k : ℤ) + 1 := by
  have _ := hℓ
  have hk_odd := c2Star_k_odd P
  have hb0 := c2WalkOdd_bounds P.h t p0 hp1 (by omega)
  have hb1 := c2WalkOdd_bounds P.h (t + 1) p0 hp1 (by omega)
  have hst := c2SuccPath_step_odd hb0.1 hb0.2
  rw [← hk_odd] at hst
  have hr_diff : (r0 + (t + 1) * P.u + (c2WalkOdd P.h (t + 1) p0).2) =
      (r0 + t * P.u + (c2WalkOdd P.h t p0).2) + P.u + c2Bias P.h (c2SuccPath P.h (c2WalkOdd P.h t p0).1) := by
    simp only [c2WalkOdd]; ring
  dsimp only
  have hB_le : (c2WalkOdd P.h t p0).2 ≤ (c2WalkOdd P.h (t + 1) p0).2 := by simp [c2WalkOdd]
  rw [lauVLab_odd P.k P.n _ _ hlo (by omega), lauVLab_odd P.k P.n _ _ (by omega) hhi]
  have hs0 : 2 * (c2WalkOdd P.h t p0).1 ≤ (4 * P.n - 2 * (r0 + t * P.u + (c2WalkOdd P.h t p0).2) - 1) * P.k + 1 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (r0 + t * P.u + (c2WalkOdd P.h t p0).2) - 1 by omega); omega
  have hs1 : 2 * (c2WalkOdd P.h (t + 1) p0).1 ≤ (4 * P.n - 2 * (r0 + (t + 1) * P.u + (c2WalkOdd P.h (t + 1) p0).2) - 1) * P.k + 1 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (r0 + (t + 1) * P.u + (c2WalkOdd P.h (t + 1) p0).2) - 1 by omega); omega
  zify [hs0, hs1]
  have h1z : (4 * P.n - 2 * (r0 + t * P.u + (c2WalkOdd P.h t p0).2) - 1 : ℕ) =
      (4 * (P.n : ℤ) - 2 * ((r0 + t * P.u + (c2WalkOdd P.h t p0).2 : ℕ) : ℤ) - 1) := by omega
  have h2z : (4 * P.n - 2 * (r0 + (t + 1) * P.u + (c2WalkOdd P.h (t + 1) p0).2) - 1 : ℕ) =
      (4 * (P.n : ℤ) - 2 * ((r0 + (t + 1) * P.u + (c2WalkOdd P.h (t + 1) p0).2 : ℕ) : ℤ) - 1) := by omega
  rw [h1z, h2z]
  have hstz : ((c2WalkOdd P.h (t + 1) p0).1 : ℤ) + (P.k : ℤ) * (c2Bias P.h (c2SuccPath P.h (c2WalkOdd P.h t p0).1) : ℤ) =
      ((c2WalkOdd P.h t p0).1 : ℤ) + ((P.h : ℤ) + 1) := by
    simp only [c2WalkOdd]; exact_mod_cast hst
  have hrz : ((r0 + (t + 1) * P.u + (c2WalkOdd P.h (t + 1) p0).2 : ℕ) : ℤ) -
      ((r0 + t * P.u + (c2WalkOdd P.h t p0).2 : ℕ) : ℤ) =
      (P.u : ℤ) + (c2Bias P.h (c2SuccPath P.h (c2WalkOdd P.h t p0).1) : ℤ) := by
    have hnat : r0 + (t + 1) * P.u + (c2WalkOdd P.h (t + 1) p0).2 =
        (r0 + t * P.u + (c2WalkOdd P.h t p0).2) + (P.u + c2Bias P.h (c2SuccPath P.h (c2WalkOdd P.h t p0).1)) := by omega
    have hz : ((r0 + (t + 1) * P.u + (c2WalkOdd P.h (t + 1) p0).2 : ℕ) : ℤ) =
        ((r0 + t * P.u + (c2WalkOdd P.h t p0).2 : ℕ) : ℤ) + ((P.u : ℤ) + (c2Bias P.h (c2SuccPath P.h (c2WalkOdd P.h t p0).1) : ℤ)) := by
      exact_mod_cast hnat
    linarith
  nlinarith only [hstz, hrz, hk_odd]

/-- Helper: `lauVLab` step formula along `c2WalkAlt` (odd index `2*t + 1` getting `2*t`). -/
private theorem c2Star_vlab_step_alt_odd {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N)
    {p0 t r0 : ℕ} (hp1 : 1 ≤ p0) (hp2 : p0 ≤ P.k)
    (hlo0 : 1 ≤ r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2)
    (hhi1 : r0 + (2 * t + 1) * P.u - (c2WalkAlt P.h (t + 1) p0).2 ≤ P.n - 1)
    (hsub0 : (c2WalkAlt P.h t p0).2 ≤ r0 + 2 * t * P.u)
    (hsub1 : (c2WalkAlt P.h (t + 1) p0).2 ≤ r0 + (2 * t + 1) * P.u) :
    let pd0 := c2WalkAlt P.h t p0
    let pd1 := c2WalkAlt P.h (t + 1) p0
    (lauVLab P.k P.n pd0.1 (2 * (r0 + 2 * t * P.u - pd0.2) - 1) : ℤ) -
    (lauVLab P.k P.n pd1.1 (2 * (r0 + (2 * t + 1) * P.u - pd1.2)) : ℤ) =
      2 * (P.u : ℤ) * (P.k : ℤ) - (P.k : ℤ) := by
  have hk_odd := c2Star_k_odd P
  have hu := P.hu_ge
  have hb0 := c2WalkAlt_bounds P.h t p0 hp1 (by omega)
  have hb1 := c2WalkAlt_bounds P.h (t + 1) p0 hp1 (by omega)
  have hst := c2SuccPath_step_alt hb0.1 hb0.2
  rw [← hk_odd] at hst
  have hD_step : (c2WalkAlt P.h (t + 1) p0).2 =
      (c2WalkAlt P.h t p0).2 + c2EBias P.h (c2SuccPath P.h (c2WalkAlt P.h t p0).1) := rfl
  have hE_le : c2EBias P.h (c2SuccPath P.h (c2WalkAlt P.h t p0).1) ≤ 1 := by
    unfold c2EBias; split_ifs <;> omega
  have hlo1 : 1 ≤ r0 + (2 * t + 1) * P.u - (c2WalkAlt P.h (t + 1) p0).2 := by
    have : (2 * t + 1) * P.u = 2 * t * P.u + P.u := by ring
    omega
  have hhi0 : r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2 ≤ P.n - 1 := by
    have : (2 * t + 1) * P.u = 2 * t * P.u + P.u := by ring
    omega
  dsimp only
  rw [lauVLab_odd P.k P.n _ _ hlo0 hhi0, lauVLab_even P.k P.n _ _ hlo1 hhi1]
  have hs0 : 2 * (c2WalkAlt P.h t p0).1 ≤ (4 * P.n - 2 * (r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2) - 1) * P.k + 1 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2) - 1 by omega); omega
  have hs1 : 2 * (c2WalkAlt P.h (t + 1) p0).1 ≤ (4 * P.n - 2 * (r0 + (2 * t + 1) * P.u - (c2WalkAlt P.h (t + 1) p0).2) - 1) * P.k + 2 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (r0 + (2 * t + 1) * P.u - (c2WalkAlt P.h (t + 1) p0).2) - 1 by omega); omega
  zify [hs0, hs1]
  have h1z : ((4 * P.n - 2 * (r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2) - 1 : ℕ) : ℤ) =
      4 * (P.n : ℤ) - 2 * ((r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2 : ℕ) : ℤ) - 1 := by omega
  have h2z : ((4 * P.n - 2 * (r0 + (2 * t + 1) * P.u - (c2WalkAlt P.h (t + 1) p0).2) - 1 : ℕ) : ℤ) =
      4 * (P.n : ℤ) - 2 * ((r0 + (2 * t + 1) * P.u - (c2WalkAlt P.h (t + 1) p0).2 : ℕ) : ℤ) - 1 := by omega
  rw [h1z, h2z]
  have hrz : ((r0 + (2 * t + 1) * P.u - (c2WalkAlt P.h (t + 1) p0).2 : ℕ) : ℤ) -
      ((r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2 : ℕ) : ℤ) =
      (P.u : ℤ) - (c2EBias P.h (c2SuccPath P.h (c2WalkAlt P.h t p0).1) : ℤ) := by
    zify [hsub0, hsub1]; rw [hD_step]; push_cast; ring
  have hstz : ((c2WalkAlt P.h (t + 1) p0).1 : ℤ) - (P.k : ℤ) * (c2EBias P.h (c2SuccPath P.h (c2WalkAlt P.h t p0).1) : ℤ) =
      ((c2WalkAlt P.h t p0).1 : ℤ) - (P.h : ℤ) := hst
  nlinarith only [hstz, hrz, hk_odd]

/-- Helper: `lauVLab` step formula along `c2WalkAlt` (even index `2*t ≥ 2` getting `2*t - 1`). -/
private theorem c2Star_vlab_step_alt_even {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N)
    {p0 t r0 : ℕ} (ht : 1 ≤ t) (hp1 : 1 ≤ p0) (hp2 : p0 ≤ P.k)
    (hlo0 : 1 ≤ r0 + (2 * t - 1) * P.u - (c2WalkAlt P.h t p0).2)
    (hhi1 : r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2 ≤ P.n - 1)
    (hsub0 : (c2WalkAlt P.h t p0).2 ≤ r0 + (2 * t - 1) * P.u)
    (hsub1 : (c2WalkAlt P.h t p0).2 ≤ r0 + 2 * t * P.u) :
    let pd := c2WalkAlt P.h t p0
    (lauVLab P.k P.n pd.1 (2 * (r0 + (2 * t - 1) * P.u - pd.2)) : ℤ) -
    (lauVLab P.k P.n pd.1 (2 * (r0 + 2 * t * P.u - pd.2) - 1) : ℤ) =
      2 * (P.u : ℤ) * (P.k : ℤ) + 1 := by
  have hb := c2WalkAlt_bounds P.h t p0 hp1 (by rw [c2Star_k_odd P] at hp2; omega)
  have hmul : 2 * t * P.u = (2 * t - 1) * P.u + P.u := by
    calc 2 * t * P.u = ((2 * t - 1) + 1) * P.u := by rw [Nat.sub_add_cancel (by omega)]
      _ = (2 * t - 1) * P.u + P.u := by ring
  have hlo1 : 1 ≤ r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2 := by omega
  have hhi0 : r0 + (2 * t - 1) * P.u - (c2WalkAlt P.h t p0).2 ≤ P.n - 1 := by omega
  dsimp only
  rw [lauVLab_even P.k P.n _ _ hlo0 hhi0, lauVLab_odd P.k P.n _ _ hlo1 hhi1]
  have hs0 : 2 * (c2WalkAlt P.h t p0).1 ≤ (4 * P.n - 2 * (r0 + (2 * t - 1) * P.u - (c2WalkAlt P.h t p0).2) - 1) * P.k + 2 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (r0 + (2 * t - 1) * P.u - (c2WalkAlt P.h t p0).2) - 1 by omega)
    have hk_odd := c2Star_k_odd P; nlinarith only [this, hb.2, hk_odd]
  have hs1 : 2 * (c2WalkAlt P.h t p0).1 ≤ (4 * P.n - 2 * (r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2) - 1) * P.k + 1 := by
    have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2) - 1 by omega)
    have hk_odd := c2Star_k_odd P; nlinarith only [this, hb.2, hk_odd]
  zify [hs0, hs1]
  have h1z : ((4 * P.n - 2 * (r0 + (2 * t - 1) * P.u - (c2WalkAlt P.h t p0).2) - 1 : ℕ) : ℤ) =
      4 * (P.n : ℤ) - 2 * ((r0 + (2 * t - 1) * P.u - (c2WalkAlt P.h t p0).2 : ℕ) : ℤ) - 1 := by omega
  have h2z : ((4 * P.n - 2 * (r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2) - 1 : ℕ) : ℤ) =
      4 * (P.n : ℤ) - 2 * ((r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2 : ℕ) : ℤ) - 1 := by omega
  rw [h1z, h2z]
  have hrz : ((r0 + 2 * t * P.u - (c2WalkAlt P.h t p0).2 : ℕ) : ℤ) -
      ((r0 + (2 * t - 1) * P.u - (c2WalkAlt P.h t p0).2 : ℕ) : ℤ) = (P.u : ℤ) := by omega
  nlinarith only [hrz]

/-- Every vertex in `loopA` has weight `c2StarW3 P`. -/
private theorem c2StarG_weightOf_loopA_zero {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (a : Fin P.q) (hidx : 0 < c2StarLoopALen P) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk)
      (c2StarLoopACoord P a.val 0).1 (c2StarLoopACoord P a.val 0).2
      (c2StarLoopA_vp P hℓ a.isLt hidx)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x = c2StarW3 P := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hst_eq := c2Star_step_eq P
  have hst := c2Star_step_ge P hℓ
  have hlt1 := c2Star_rH_lt_top P hℓ P.hd_pos (show a.val + 1 ≤ P.q by omega)
  have hlt0 := c2Star_rH_lt_top P hℓ P.hd_pos (show a.val ≤ P.q by omega)
  have hrtop_hi : c2StarRTop P (a.val + 1) + c2P P.useAlt P.k P.h P.u ≤ P.n := by
    unfold c2StarRTop
    have h1 : (a.val + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
    have h2 : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
    have h3 : c2P P.useAlt P.k P.h P.u ≤ (a.val + 1) * c2StepCut P.useAlt P.k P.u := by
      have : 1 * c2StepCut P.useAlt P.k P.u ≤ (a.val + 1) * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega); omega
    omega
  have hlen_pos : 0 < c2StarLoopALen P := hidx
  have hperm : c2StarPerm P hℓ
      (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopACoord P a.val 0).1 (c2StarLoopACoord P a.val 0).2 (c2StarLoopA_vp P hℓ a.isLt hidx)) =
      mkLauV (by omega) (Nat.le_of_lt hdk)
        (c2StarLoopACoord P a.val ((0 + c2StarLoopALen P - 1) % c2StarLoopALen P)).1
        (c2StarLoopACoord P a.val ((0 + c2StarLoopALen P - 1) % c2StarLoopALen P)).2
        (c2StarLoopA_vp P hℓ a.isLt (Nat.mod_lt _ hlen_pos)) := by
    have hprev_lt : (0 + c2StarLoopALen P - 1) % c2StarLoopALen P < c2StarLoopALen P := Nat.mod_lt _ hlen_pos
    have hstep := c2StarPerm_loopA P hℓ a ((0 + c2StarLoopALen P - 1) % c2StarLoopALen P) hprev_lt
    have hmod_back : ((0 + c2StarLoopALen P - 1) % c2StarLoopALen P + 1) % c2StarLoopALen P = 0 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : c2StarLoopALen P - 1 < c2StarLoopALen P),
          Nat.sub_add_cancel hlen_pos, Nat.mod_self]
    convert hstep using 2; simp [Nat.sub_add_cancel hlen_pos]
  have hcoord0 : c2StarLoopACoord P a.val 0 = (1, 2 * c2StarRTop P (a.val + 1) - 1) := by
    unfold c2StarLoopACoord; cases P.useAlt <;> simp [c2WalkOdd, c2WalkAlt]
  have hinc := c2StarG_cut_inc P hℓ (c2StarPerm P hℓ) a.val a.isLt
  have htop_le1 : c2StarRTop P (a.val + 1) ≤ P.n - 1 := by
    unfold c2StarRTop; have : 1 * c2StepCut P.useAlt P.k P.u ≤ (a.val + 1) * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega); omega
  have htop_le0 : c2StarRTop P a.val ≤ P.n := by unfold c2StarRTop; omega
  have hx_eq : mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopACoord P a.val 0).1 (c2StarLoopACoord P a.val 0).2 (c2StarLoopA_vp P hℓ a.isLt hidx) =
      mkLauV (by omega) (Nat.le_of_lt hdk) 1 (2 * c2StarRTop P (a.val + 1) - 1)
        (c2Star_vp P hℓ 1 _ le_rfl (by omega) (by omega) (by split_ifs <;> omega)) :=
    Fin.ext (by simp [hcoord0])
  have hne : lauMkE (k := P.k) (n := P.n) 1 (2 * c2StarRTop P a.val - 1) le_rfl (by omega) (by omega) (by omega) ≠
      lauMkE 1 (2 * c2StarRTop P (a.val + 1)) le_rfl (by omega) (by omega) (by omega) := by
    apply lauMkE_ne_of_snd (by omega)
    have : (a.val + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
    have : (a.val + 1) * c2StepCut P.useAlt P.k P.u = a.val * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by ring
    have : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
    unfold c2StarRTop; omega
  have hweq := weightOf_eq_of_mem_iff (c2StarG P hℓ (c2StarPerm P hℓ)) _
    {lauMkE 1 (2 * c2StarRTop P a.val - 1) le_rfl (by omega) (by omega) (by omega),
     lauMkE 1 (2 * c2StarRTop P (a.val + 1)) le_rfl (by omega) (by omega) (by omega)}
    (fun e => by simpa [Finset.mem_insert, Finset.mem_singleton] using hinc e)
  rw [hx_eq, hweq, Finset.sum_pair hne]
  have heA : (c2StarG P hℓ (c2StarPerm P hℓ)).he (lauMkE 1 (2 * c2StarRTop P a.val - 1) le_rfl (by omega) (by omega) (by omega)) =
      lauELab P.k P.n 1 (2 * c2StarRTop P a.val - 1) := by
    change lauELab P.k P.n (lauEUnidx P.k P.n _).1 (lauEUnidx P.k P.n _).2 = _
    rw [lauUnidx_mkE (by omega) le_rfl (by omega) (by omega) (by omega)]
  have heB : (c2StarG P hℓ (c2StarPerm P hℓ)).he (lauMkE 1 (2 * c2StarRTop P (a.val + 1)) le_rfl (by omega) (by omega) (by omega)) =
      lauELab P.k P.n 1 (2 * c2StarRTop P (a.val + 1)) := by
    change lauELab P.k P.n (lauEUnidx P.k P.n _).1 (lauEUnidx P.k P.n _).2 = _
    rw [lauUnidx_mkE (by omega) le_rfl (by omega) (by omega) (by omega)]
  have hstep_top : c2StarRTop P a.val = c2StarRTop P (a.val + 1) + c2StepCut P.useAlt P.k P.u := by
    unfold c2StarRTop
    have : (a.val + 1) * c2StepCut P.useAlt P.k P.u = a.val * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by ring
    have : (a.val + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
    have : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
    omega
  have he_gain : lauELab P.k P.n 1 (2 * c2StarRTop P a.val - 1) + lauELab P.k P.n 1 (2 * c2StarRTop P (a.val + 1)) =
      (lauELab P.k P.n 1 (2 * c2StarRTop P (a.val + 1) - 1) + lauELab P.k P.n 1 (2 * c2StarRTop P (a.val + 1))) +
      c2StepCut P.useAlt P.k P.u * P.k := by
    rw [lauELab_odd P.k P.n 1 _ (by omega), lauELab_odd P.k P.n 1 _ (by omega), hstep_top]
    have : c2StarRTop P (a.val + 1) + c2StepCut P.useAlt P.k P.u - 1 =
        (c2StarRTop P (a.val + 1) - 1) + c2StepCut P.useAlt P.k P.u := by omega
    rw [this]; ring
  have hw_odd := lau_odd_weight_eq P.k P.n 1 (c2StarRTop P (a.val + 1)) le_rfl (by omega) (by omega) htop_le1
  have hhv : (c2StarG P hℓ (c2StarPerm P hℓ)).hv
      (mkLauV (by omega) (Nat.le_of_lt hdk) 1 (2 * c2StarRTop P (a.val + 1) - 1)
        (c2Star_vp P hℓ 1 _ le_rfl (by omega) (by omega) (by split_ifs <;> omega))) =
      lauVLab P.k P.n (c2StarLoopACoord P a.val (c2StarLoopALen P - 1)).1 (c2StarLoopACoord P a.val (c2StarLoopALen P - 1)).2 := by
    rw [← hx_eq]
    change lauVLab P.k P.n (lauUnidx P.k P.n P.d (c2StarPerm P hℓ _).val).1 (lauUnidx P.k P.n P.d (c2StarPerm P hℓ _).val).2 = _
    rw [hperm]; dsimp only [mkLauV]
    have hu_m := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk)
      (i := (c2StarLoopACoord P a.val ((0 + c2StarLoopALen P - 1) % c2StarLoopALen P)).1)
      (pos := (c2StarLoopACoord P a.val ((0 + c2StarLoopALen P - 1) % c2StarLoopALen P)).2)
      (c2StarLoopA_vp P hℓ a.isLt (Nat.mod_lt _ hlen_pos))
    rw [hu_m]
    have hidx_l : (0 + c2StarLoopALen P - 1) % c2StarLoopALen P = c2StarLoopALen P - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    simp only [hidx_l]
  rw [heA, heB, hhv, he_gain]
  have hgoal_z : ((lauVLab P.k P.n (c2StarLoopACoord P a.val (c2StarLoopALen P - 1)).1
      (c2StarLoopACoord P a.val (c2StarLoopALen P - 1)).2 : ℤ) +
      (lauW1 P.k P.n : ℤ) - (lauVLab P.k P.n 1 (2 * c2StarRTop P (a.val + 1) - 1) : ℤ) +
      (c2StepCut P.useAlt P.k P.u : ℤ) * (P.k : ℤ)) = (c2StarW3 P : ℤ) := by
    have hv0 := lauVLab_odd P.k P.n 1 (c2StarRTop P (a.val + 1)) (by omega) htop_le1
    have hs0 : 2 * 1 ≤ (4 * P.n - 2 * c2StarRTop P (a.val + 1) - 1) * P.k + 1 := by
      have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * c2StarRTop P (a.val + 1) - 1 by omega); omega
    unfold c2StarW3 c2StarLoopALen c2StarLoopACoord
    cases hua : P.useAlt
    · simp only [ite_true]
      rw [hua] at hrtop_hi hst_eq
      rw [show P.k - 1 = 2 * P.h by omega, c2StarWalkOdd_k_sub_1 P.h]
      have hr_hi : c2StarRTop P (a.val + 1) + 2 * P.h * P.u + P.h ≤ P.n - 1 := by
        have : 2 * P.h * P.u + P.h < c2P false P.k P.h P.u := by unfold c2P; simp only [ite_true]; nlinarith only [hk_odd, hu]
        omega
      rw [lauVLab_odd P.k P.n (P.h + 1) _ (by omega) hr_hi, hv0]
      have hs1 : 2 * (P.h + 1) ≤ (4 * P.n - 2 * (c2StarRTop P (a.val + 1) + 2 * P.h * P.u + P.h) - 1) * P.k + 1 := by
        have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (c2StarRTop P (a.val + 1) + 2 * P.h * P.u + P.h) - 1 by omega)
        nlinarith only [this, hk_odd]
      rw [hst_eq]; unfold c2P; simp only [ite_true]
      zify [hs0, hs1]
      have hz0 : ((4 * P.n - 2 * c2StarRTop P (a.val + 1) - 1 : ℕ) : ℤ) =
          4 * (P.n : ℤ) - 2 * (c2StarRTop P (a.val + 1) : ℤ) - 1 := by omega
      have hz1 : ((4 * P.n - 2 * (c2StarRTop P (a.val + 1) + 2 * P.h * P.u + P.h) - 1 : ℕ) : ℤ) =
          4 * (P.n : ℤ) - 2 * ((c2StarRTop P (a.val + 1) : ℤ) + 2 * (P.h : ℤ) * (P.u : ℤ) + (P.h : ℤ)) - 1 := by
        have hle0 : 2 * (c2StarRTop P (a.val + 1) + 2 * P.h * P.u + P.h) ≤ 4 * P.n := by omega
        have hle1 : 1 ≤ 4 * P.n - 2 * (c2StarRTop P (a.val + 1) + 2 * P.h * P.u + P.h) := by omega
        zify [hle1, hle0]
      rw [hz0, hz1, hk_odd]; push_cast; ring
    · simp only [Bool.true_eq_false, ite_false]
      rw [hua] at hrtop_hi hst_eq
      have hdiv_last : (2 * P.k - 1) / 2 = P.k - 1 := by omega
      rw [ite_eq_right (by omega : ¬ ((2 * P.k - 1) % 2 = 0)), hdiv_last,
          show P.k - 1 + 1 = P.k by omega, show 2 * (P.k - 1) + 1 = 2 * P.k - 1 by omega,
          hk_odd, c2StarWalkAlt_k P.h (by omega)]
      rw [← hk_odd]
      have hk_le : P.k ≤ 2 * P.k - 1 := by omega
      have hsub_u : P.h ≤ (2 * P.k - 1) * P.u := by nlinarith only [hk_odd, hk_le, hu]
      have hsub : P.h ≤ c2StarRTop P (a.val + 1) + (2 * P.k - 1) * P.u := by omega
      have hP_sub : P.h ≤ 2 * P.k * P.u := by nlinarith only [hk_odd, hu]
      have hr_hi : c2StarRTop P (a.val + 1) + (2 * P.k - 1) * P.u - P.h ≤ P.n - 1 := by
        have : (2 * P.k - 1) * P.u - P.h < c2P true P.k P.h P.u := by
          unfold c2P; simp only [Bool.true_eq_false, ite_false]
          have hadd_u : (2 * P.k - 1) * P.u + P.u = 2 * P.k * P.u := by
            calc (2 * P.k - 1) * P.u + P.u = ((2 * P.k - 1) + 1) * P.u := by ring
              _ = 2 * P.k * P.u := by rw [Nat.sub_add_cancel (by omega)]
          omega
        omega
      rw [lauVLab_even P.k P.n 1 _ (by omega) hr_hi, hv0]
      have hs1 : 2 * 1 ≤ (4 * P.n - 2 * (c2StarRTop P (a.val + 1) + (2 * P.k - 1) * P.u - P.h) - 1) * P.k + 2 := by
        have := Nat.mul_le_mul_right P.k (show 2 ≤ 4 * P.n - 2 * (c2StarRTop P (a.val + 1) + (2 * P.k - 1) * P.u - P.h) - 1 by omega); omega
      rw [hst_eq]; unfold c2P; simp only [Bool.true_eq_false, ite_false]
      zify [hs0, hs1, hsub, hP_sub]
      have hz1 : ((4 * P.n - 2 * (c2StarRTop P (a.val + 1) + (2 * P.k - 1) * P.u - P.h) - 1 : ℕ) : ℤ) =
          4 * (P.n : ℤ) - 2 * ((c2StarRTop P (a.val + 1) : ℤ) + (2 * (P.k : ℤ) - 1) * (P.u : ℤ) - (P.h : ℤ)) - 1 := by
        have hle0 : 2 * (c2StarRTop P (a.val + 1) + (2 * P.k - 1) * P.u - P.h) ≤ 4 * P.n := by omega
        have hle1 : 1 ≤ 4 * P.n - 2 * (c2StarRTop P (a.val + 1) + (2 * P.k - 1) * P.u - P.h) := by omega
        have h2k : 1 ≤ 2 * P.k := by omega
        zify [hle1, hle0, hsub, h2k]
      have hz0 : ((4 * P.n - 2 * c2StarRTop P (a.val + 1) - 1 : ℕ) : ℤ) =
          4 * (P.n : ℤ) - 2 * (c2StarRTop P (a.val + 1) : ℤ) - 1 := by omega
      rw [hz0, hz1]; push_cast; ring
  exact Int.natCast_inj.mp (by push_cast; linarith [hw_odd, hgoal_z])

private theorem c2StarG_weightOf_loopA_step {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (a : Fin P.q) (idx : ℕ) (h0 : 1 ≤ idx) (hidx : idx < c2StarLoopALen P) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk)
      (c2StarLoopACoord P a.val idx).1 (c2StarLoopACoord P a.val idx).2
      (c2StarLoopA_vp P hℓ a.isLt hidx)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x = c2StarW3 P := by
  dsimp only
  have hn10 := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hst_eq := c2Star_step_eq P
  have hst := c2Star_step_ge P hℓ
  have hlt1 := c2Star_rH_lt_top P hℓ P.hd_pos (show a.val + 1 ≤ P.q by omega)
  have hba := c2StarLoopA_r_band P hℓ a.isLt hidx
  have hrtop_hi : c2StarRTop P (a.val + 1) + c2P P.useAlt P.k P.h P.u ≤ P.n := by
    unfold c2StarRTop
    have h1 : (a.val + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
    have h2 : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
    have h3 : c2P P.useAlt P.k P.h P.u ≤ (a.val + 1) * c2StepCut P.useAlt P.k P.u := by
      have : 1 * c2StepCut P.useAlt P.k P.u ≤ (a.val + 1) * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega); omega
    omega
  have hlen_pos : 0 < c2StarLoopALen P := by unfold c2StarLoopALen; split_ifs <;> omega
  have hperm : c2StarPerm P hℓ
      (mkLauV (by omega) (Nat.le_of_lt hdk) (c2StarLoopACoord P a.val idx).1 (c2StarLoopACoord P a.val idx).2 (c2StarLoopA_vp P hℓ a.isLt hidx)) =
      mkLauV (by omega) (Nat.le_of_lt hdk)
        (c2StarLoopACoord P a.val ((idx + c2StarLoopALen P - 1) % c2StarLoopALen P)).1
        (c2StarLoopACoord P a.val ((idx + c2StarLoopALen P - 1) % c2StarLoopALen P)).2
        (c2StarLoopA_vp P hℓ a.isLt (Nat.mod_lt _ hlen_pos)) := by
    have hprev_lt : (idx + c2StarLoopALen P - 1) % c2StarLoopALen P < c2StarLoopALen P := Nat.mod_lt _ hlen_pos
    have hstep := c2StarPerm_loopA P hℓ a ((idx + c2StarLoopALen P - 1) % c2StarLoopALen P) hprev_lt
    have hmod_back : ((idx + c2StarLoopALen P - 1) % c2StarLoopALen P + 1) % c2StarLoopALen P = idx := by
      have : idx + c2StarLoopALen P - 1 = (idx - 1) + c2StarLoopALen P := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show idx - 1 < c2StarLoopALen P by omega),
          Nat.sub_add_cancel h0, Nat.mod_eq_of_lt hidx]
    convert hstep using 2; simp [hmod_back]
  have hvp := c2StarLoopA_vp P hℓ a.isLt hidx
  have hnot_hub : ∀ j < P.d, c2StarHubKey P j ≠ c2StarLoopACoord P a.val idx := by
    intro j hj heq
    have hs := congrArg Prod.snd heq; unfold c2StarHubKey at hs
    have hlt_j := c2Star_rH_lt_top P hℓ hj le_rfl
    have hr_lo : c2StarRTop P P.q ≤ c2StarRTop P (a.val + 1) := by
      unfold c2StarRTop
      have := Nat.mul_le_mul_right (c2StepCut P.useAlt P.k P.u) (show a.val + 1 ≤ P.q by omega); omega
    split_ifs at hs <;> omega
  have hnot_cut : ¬ ((c2StarLoopACoord P a.val idx).1 = 1 ∧ ∃ b < P.q, (c2StarLoopACoord P a.val idx).2 = 2 * c2StarRTop P (b + 1) - 1) := by
    rintro ⟨_, b, hb, hpos⟩
    have hgt0 := c2StarLoopA_r_strictMono P a.val (by omega : 0 < idx)
    have hcoord0 : (c2StarLoopACoord P a.val 0).2 = 2 * c2StarRTop P (a.val + 1) - 1 := by
      unfold c2StarLoopACoord; cases P.useAlt <;> simp [c2WalkOdd, c2WalkAlt]
    rw [hcoord0, hpos] at hgt0
    have hgap : c2StarRTop P (a.val + 1) + c2P P.useAlt P.k P.h P.u < c2StarRTop P (b + 1) := by
      unfold c2StarRTop
      have hlt_ba : b < a.val := by
        by_contra hge
        have hmul_le : (a.val + 1) * c2StepCut P.useAlt P.k P.u ≤ (b + 1) * c2StepCut P.useAlt P.k P.u :=
          Nat.mul_le_mul_right _ (by omega)
        unfold c2StarRTop at hgt0; omega
      have h1 : (b + 2) * c2StepCut P.useAlt P.k P.u ≤ (a.val + 1) * c2StepCut P.useAlt P.k P.u :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (a.val + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
      have h4 : (b + 2) * c2StepCut P.useAlt P.k P.u = (b + 1) * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by ring
      have h5 : 1 ≤ c2P P.useAlt P.k P.h P.u := by have := c2Star_P_ge P hℓ; nlinarith
      omega
    omega
  have hnot_leaf : ¬ (P.d + 1 ≤ (c2StarLoopACoord P a.val idx).1 ∧ (c2StarLoopACoord P a.val idx).1 ≤ P.d + ℓ ∧ (c2StarLoopACoord P a.val idx).2 = 2 * P.n - 1) := by
    rintro ⟨_, _, hpos⟩; omega
  have hrw := c2StarG_reg_weight P hℓ (c2StarPerm P hℓ) (c2StarLoopACoord P a.val idx).1 (c2StarLoopACoord P a.val idx).2 hvp hnot_hub hnot_cut hnot_leaf
  dsimp only at hrw
  have hidx_l : (idx + c2StarLoopALen P - 1) % c2StarLoopALen P = idx - 1 := by
    have : idx + c2StarLoopALen P - 1 = (idx - 1) + c2StarLoopALen P := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show idx - 1 < c2StarLoopALen P by omega)]
  rw [hperm] at hrw; dsimp only [mkLauV] at hrw
  have hu_m := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk)
    (i := (c2StarLoopACoord P a.val ((idx + c2StarLoopALen P - 1) % c2StarLoopALen P)).1)
    (pos := (c2StarLoopACoord P a.val ((idx + c2StarLoopALen P - 1) % c2StarLoopALen P)).2)
    (c2StarLoopA_vp P hℓ a.isLt (Nat.mod_lt _ hlen_pos))
  rw [hu_m] at hrw; simp only [hidx_l] at hrw
  apply Int.natCast_inj.mp; dsimp only [mkLauV]; rw [hrw]
  have hidx_eq : idx = (idx - 1) + 1 := by omega
  unfold c2StarW3
  cases hua : P.useAlt
  · have hpo : (c2StarLoopACoord P a.val idx).2 % 2 = 1 := by
      unfold c2StarLoopACoord; simp only [hua, ite_true]
      have : 1 ≤ c2StarRTop P (a.val + 1) + idx * P.u + (c2WalkOdd P.h idx 1).2 := by omega
      omega
    rw [ite_eq_left hpo]; simp only [ite_true]
    have hst_v := c2Star_vlab_step_odd P hℓ (p0 := 1) (t := idx - 1) (r0 := c2StarRTop P (a.val + 1)) le_rfl (by omega)
      (by omega)
      (by have hb' := c2StarLoopA_r_band P hℓ a.isLt hidx; unfold c2StarLoopACoord at hb'; simp only [hua, ite_true] at hb' hrtop_hi; rw [← hidx_eq]; omega)
    have hc0 : c2StarLoopACoord P a.val (idx - 1) =
        ((c2WalkOdd P.h (idx - 1) 1).1, 2 * (c2StarRTop P (a.val + 1) + (idx - 1) * P.u + (c2WalkOdd P.h (idx - 1) 1).2) - 1) := by
      unfold c2StarLoopACoord; simp [hua]
    have hc1 : c2StarLoopACoord P a.val idx =
        ((c2WalkOdd P.h ((idx - 1) + 1) 1).1, 2 * (c2StarRTop P (a.val + 1) + ((idx - 1) + 1) * P.u + (c2WalkOdd P.h ((idx - 1) + 1) 1).2) - 1) := by
      conv_lhs => rw [hidx_eq]; unfold c2StarLoopACoord; simp [hua]
    rw [hc0, hc1]; unfold c2StarW1
    dsimp only at hst_v ⊢
    rw [show ((lauW1 P.k P.n + (2 * P.u + 1) * P.k + 1 : ℕ) : ℤ) =
        (lauW1 P.k P.n : ℤ) + (2 * (P.u : ℤ) + 1) * (P.k : ℤ) + 1 by push_cast; ring]
    linarith [hst_v]
  · simp only [Bool.true_eq_false, ite_false]
    by_cases he : idx % 2 = 0
    · have hpos_d : 1 ≤ idx / 2 := by omega
      have hd_e := c2WalkAlt_D_le P.h (idx / 2) 1
      have hpo : (c2StarLoopACoord P a.val idx).2 % 2 = 1 := by
        unfold c2StarLoopACoord; simp only [hua, Bool.true_eq_false, ite_false, ite_eq_left he]
        have : (c2WalkAlt P.h (idx / 2) 1).2 < 2 * (idx / 2) * P.u := by nlinarith only [hd_e, hu, hpos_d]
        omega
      rw [ite_eq_left hpo]
      have h1m : idx / 2 < (2 * (idx / 2) - 1) * P.u := by
        have : idx / 2 ≤ 2 * (idx / 2) - 1 := by omega
        nlinarith only [this, hu, hpos_d]
      have h2m : (c2WalkAlt P.h (idx / 2) 1).2 < 2 * (idx / 2) * P.u := by nlinarith only [hd_e, hu, hpos_d]
      have hst_v := c2Star_vlab_step_alt_even P (p0 := 1) (t := idx / 2) (r0 := c2StarRTop P (a.val + 1)) hpos_d le_rfl (by omega)
        (by omega)
        (by have hb' := c2StarLoopA_r_band P hℓ a.isLt hidx; unfold c2StarLoopACoord at hb'; simp only [hua, Bool.true_eq_false, ite_false, ite_eq_left he] at hb' hrtop_hi; omega)
        (by omega)
        (by omega)
      have hc0 : c2StarLoopACoord P a.val (idx - 1) =
          ((c2WalkAlt P.h (idx / 2) 1).1, 2 * (c2StarRTop P (a.val + 1) + (2 * (idx / 2) - 1) * P.u - (c2WalkAlt P.h (idx / 2) 1).2)) := by
        unfold c2StarLoopACoord; simp only [hua, Bool.true_eq_false, ite_false]
        rw [ite_eq_right (by omega : ¬ (idx - 1) % 2 = 0), show (idx - 1) / 2 + 1 = idx / 2 by omega,
            show 2 * ((idx - 1) / 2) + 1 = 2 * (idx / 2) - 1 by omega]
      have hc1 : c2StarLoopACoord P a.val idx =
          ((c2WalkAlt P.h (idx / 2) 1).1, 2 * (c2StarRTop P (a.val + 1) + 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) 1).2) - 1) := by
        unfold c2StarLoopACoord; simp only [hua, Bool.true_eq_false, ite_false, ite_eq_left he]
      rw [hc0, hc1]; unfold c2StarW1
      dsimp only at hst_v ⊢
      rw [show ((lauW1 P.k P.n + 2 * P.u * P.k + 1 : ℕ) : ℤ) =
          (lauW1 P.k P.n : ℤ) + 2 * (P.u : ℤ) * (P.k : ℤ) + 1 by push_cast; ring]
      linarith [hst_v]
    · have hpe : (c2StarLoopACoord P a.val idx).2 % 2 ≠ 1 := by
        unfold c2StarLoopACoord; simp only [hua, Bool.true_eq_false, ite_false, ite_eq_right he]; omega
      rw [ite_eq_right hpe]
      have hd0 := c2WalkAlt_D_le P.h (idx / 2) 1
      have hd1 := c2WalkAlt_D_le P.h (idx / 2 + 1) 1
      have h0m : (c2WalkAlt P.h (idx / 2) 1).2 ≤ 2 * (idx / 2) * P.u := by
        nlinarith only [hd0, hu, Nat.zero_le (idx / 2)]
      have h1m : (c2WalkAlt P.h (idx / 2 + 1) 1).2 ≤ (2 * (idx / 2) + 1) * P.u := by
        nlinarith only [hd1, hu, Nat.zero_le (idx / 2)]
      have hst_v := c2Star_vlab_step_alt_odd P (p0 := 1) (t := idx / 2) (r0 := c2StarRTop P (a.val + 1)) le_rfl (by omega)
        (by omega)
        (by have hb' := c2StarLoopA_r_band P hℓ a.isLt hidx; unfold c2StarLoopACoord at hb'; simp only [hua, Bool.true_eq_false, ite_false, ite_eq_right he] at hb' hrtop_hi; omega)
        (by omega)
        (by omega)
      have hc0 : c2StarLoopACoord P a.val (idx - 1) =
          ((c2WalkAlt P.h (idx / 2) 1).1, 2 * (c2StarRTop P (a.val + 1) + 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) 1).2) - 1) := by
        unfold c2StarLoopACoord; simp only [hua, Bool.true_eq_false, ite_false]
        rw [ite_eq_left (by omega : (idx - 1) % 2 = 0), show (idx - 1) / 2 = idx / 2 by omega]
      have hc1 : c2StarLoopACoord P a.val idx =
          ((c2WalkAlt P.h (idx / 2 + 1) 1).1, 2 * (c2StarRTop P (a.val + 1) + (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) 1).2)) := by
        unfold c2StarLoopACoord; simp only [hua, Bool.true_eq_false, ite_false, ite_eq_right he]
      rw [hc0, hc1]; unfold c2StarW2; rw [lauW2_eq_W1_add P.k P.n (by omega)]
      dsimp only at hst_v ⊢
      rw [show ((lauW1 P.k P.n + 2 * P.u * P.k + 1 : ℕ) : ℤ) =
          (lauW1 P.k P.n : ℤ) + 2 * (P.u : ℤ) * (P.k : ℤ) + 1 by push_cast; ring,
          show ((lauW1 P.k P.n + P.k + 1 : ℕ) : ℤ) = (lauW1 P.k P.n : ℤ) + (P.k : ℤ) + 1 by push_cast; ring]
      linarith [hst_v]

theorem c2StarG_weightOf_loopA {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (a : Fin P.q) (idx : ℕ) (hidx : idx < c2StarLoopALen P) :
    let hn10 := c2Star_n_ge_10 P hℓ
    let hdk := c2Star_d_lt_k P hℓ
    let x := mkLauV (by omega) (Nat.le_of_lt hdk)
      (c2StarLoopACoord P a.val idx).1 (c2StarLoopACoord P a.val idx).2
      (c2StarLoopA_vp P hℓ a.isLt hidx)
    (c2StarG P hℓ (c2StarPerm P hℓ)).weightOf x = c2StarW3 P := by
  by_cases h0 : idx = 0
  · subst h0; exact c2StarG_weightOf_loopA_zero P hℓ a hidx
  · exact c2StarG_weightOf_loopA_step P hℓ a idx (by omega) hidx

end FA1D
