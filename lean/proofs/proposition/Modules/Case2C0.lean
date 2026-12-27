import Case2B

namespace FA1D

/-! ### Case 2 permutation: target weights, `loopA`, `loopB`, `Nodup`, and disjointness -/

def c2StarW1 {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) : ℕ := lauW1 P.k P.n
def c2StarW2 {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) : ℕ := lauW2 P.k P.n
def c2StarW3 {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) : ℕ :=
  if P.useAlt = false then lauW1 P.k P.n + (2 * P.u + 1) * P.k + 1
  else lauW1 P.k P.n + 2 * P.u * P.k + 1

theorem c2Star_coprime_k_P {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    Nat.Coprime P.k (c2P P.useAlt P.k P.h P.u) := by
  have hk_odd := c2Star_k_odd P
  have hu := P.hu_ge
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd P.k (c2P P.useAlt P.k P.h P.u)
  have hgk : (g : ℤ) ∣ (P.k : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hgP : (g : ℤ) ∣ (c2P P.useAlt P.k P.h P.u : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hg1 : (g : ℤ) ∣ 1 := by
    cases ha : P.useAlt
    · have hPz : (c2P P.useAlt P.k P.h P.u : ℤ) = (P.k : ℤ) * (P.u : ℤ) + (P.h : ℤ) + 1 := by
        rw [ha]; unfold c2P; simp
      have hlin : 2 * (c2P P.useAlt P.k P.h P.u : ℤ) - (2 * (P.u : ℤ) + 1) * (P.k : ℤ) = 1 := by
        rw [hPz]; nlinarith only [hk_odd]
      rw [← hlin]; exact dvd_sub (dvd_mul_of_dvd_right hgP 2) (dvd_mul_of_dvd_right hgk _)
    · have hle : P.h ≤ 2 * P.k * P.u := by nlinarith only [hk_odd, hu]
      have hPz : (c2P P.useAlt P.k P.h P.u : ℤ) = 2 * (P.k : ℤ) * (P.u : ℤ) - (P.h : ℤ) := by
        rw [ha]; unfold c2P; simp only [Bool.true_eq_false, ite_false]; zify [hle]
      have hlin : 2 * (c2P P.useAlt P.k P.h P.u : ℤ) - (4 * (P.u : ℤ) - 1) * (P.k : ℤ) = 1 := by
        rw [hPz]; nlinarith only [hk_odd]
      rw [← hlin]; exact dvd_sub (dvd_mul_of_dvd_right hgP 2) (dvd_mul_of_dvd_right hgk _)
  have hle1 : g ≤ 1 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hg1)
  have hpos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by have := c2Star_k_ge_3 P hℓ; omega)
  exact le_antisymm hle1 hpos

theorem c2StarW_distinct {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    c2StarW1 P ≠ c2StarW2 P ∧ c2StarW1 P ≠ c2StarW3 P ∧ c2StarW2 P ≠ c2StarW3 P := by
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hn10 := c2Star_n_ge_10 P hℓ
  have h5 : 5 * P.n - 2 = (5 * P.n - 3) + 1 := by omega
  unfold c2StarW1 c2StarW2 c2StarW3 lauW1 lauW2
  cases P.useAlt <;> simp only [ite_true, Bool.true_eq_false, ite_false] <;>
    exact ⟨by rw [h5]; nlinarith only [hk3], by nlinarith only [hk3, hu], by rw [h5]; nlinarith only [hk3, hu]⟩

/-! ### `loopA`: `q` disjoint cycles for the cut vertices on path `1` -/

def c2StarLoopALen {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) : ℕ :=
  if P.useAlt = false then P.k else 2 * P.k

def c2StarLoopACoord {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (a idx : ℕ) : ℕ × ℕ :=
  let r0 := c2StarRTop P (a + 1)
  if P.useAlt = false then
    let pb := c2WalkOdd P.h idx 1
    (pb.1, 2 * (r0 + idx * P.u + pb.2) - 1)
  else
    let t := idx / 2
    if idx % 2 = 0 then
      let pd := c2WalkAlt P.h t 1
      (pd.1, 2 * (r0 + 2 * t * P.u - pd.2) - 1)
    else
      let pd := c2WalkAlt P.h (t + 1) 1
      (pd.1, 2 * (r0 + (2 * t + 1) * P.u - pd.2))

theorem c2StarLoopA_r_strictMono {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N)
    (a : ℕ) {idx₁ idx₂ : ℕ} (hlt : idx₁ < idx₂) :
    (c2StarLoopACoord P a idx₁).2 < (c2StarLoopACoord P a idx₂).2 := by
  have hu := P.hu_ge
  have hr_step : ∀ idx : ℕ, (c2StarLoopACoord P a idx).2 < (c2StarLoopACoord P a (idx + 1)).2 := by
    intro idx
    unfold c2StarLoopACoord; dsimp only
    cases P.useAlt
    · simp only [ite_true]
      have h1 : (c2WalkOdd P.h idx 1).2 ≤ (c2WalkOdd P.h (idx + 1) 1).2 := by
        simp [c2WalkOdd]
      have h2 : idx * P.u + P.u = (idx + 1) * P.u := by ring
      have hpos : 1 ≤ c2StarRTop P (a + 1) + (idx + 1) * P.u + (c2WalkOdd P.h (idx + 1) 1).2 := by omega
      omega
    · simp only [Bool.true_eq_false, ite_false]
      by_cases he : idx % 2 = 0
      · have hne : (idx + 1) % 2 ≠ 0 := by omega
        have ht : (idx + 1) / 2 = idx / 2 := by omega
        rw [ite_eq_left he, ite_eq_right hne, ht]
        have hd_le := c2WalkAlt_D_le P.h (idx / 2) 1
        have hd_step : (c2WalkAlt P.h (idx / 2 + 1) 1).2 ≤ (c2WalkAlt P.h (idx / 2) 1).2 + 1 := by
          simp only [c2WalkAlt]; unfold c2EBias; split_ifs <;> omega
        have h1 : idx / 2 ≤ 2 * (idx / 2) * P.u := by nlinarith only [hu, Nat.zero_le (idx / 2)]
        have h2 : (c2WalkAlt P.h (idx / 2 + 1) 1).2 ≤ (2 * (idx / 2) + 1) * P.u := by
          nlinarith only [hd_le, hd_step, hu, Nat.zero_le (idx / 2)]
        have h3 : (2 * (idx / 2) + 1) * P.u = 2 * (idx / 2) * P.u + P.u := by ring
        omega
      · have he1 : (idx + 1) % 2 = 0 := by omega
        have ht : (idx + 1) / 2 = idx / 2 + 1 := by omega
        rw [ite_eq_right he, ite_eq_left he1, ht]
        have hd_le := c2WalkAlt_D_le P.h (idx / 2 + 1) 1
        have h1 : (c2WalkAlt P.h (idx / 2 + 1) 1).2 ≤ (2 * (idx / 2) + 1) * P.u := by
          nlinarith only [hd_le, hu, Nat.zero_le (idx / 2)]
        have h2 : 2 * (idx / 2 + 1) * P.u = (2 * (idx / 2) + 1) * P.u + P.u := by ring
        omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show idx₁ + 1 ≤ idx₂ by omega)
  induction m with
  | zero => simpa using hr_step idx₁
  | succ m ih =>
    have := hr_step (idx₁ + 1 + m)
    exact lt_trans (ih (by omega)) (by simpa [Nat.add_assoc] using this)

theorem c2StarLoopA_r_band {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {a idx : ℕ} (ha : a < P.q) (hidx : idx < c2StarLoopALen P) :
    let r0 := c2StarRTop P (a + 1)
    let pv := c2P P.useAlt P.k P.h P.u
    2 * r0 - 1 ≤ (c2StarLoopACoord P a idx).2 ∧
    (c2StarLoopACoord P a idx).2 ≤ 2 * (r0 + pv - 1) ∧
    1 ≤ (c2StarLoopACoord P a idx).1 ∧ (c2StarLoopACoord P a idx).1 ≤ P.k := by
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  have hlt_top := c2Star_rH_lt_top P hℓ P.hd_pos (show a + 1 ≤ P.q by omega)
  have hst := c2Star_step_ge P hℓ
  dsimp only
  unfold c2StarLoopALen at hidx
  unfold c2StarLoopACoord; dsimp only
  cases hua : P.useAlt
  · simp only [hua, ite_true] at hidx ⊢
    have hpb := c2WalkOdd_bounds P.h idx 1 le_rfl (by omega)
    have hinv := c2WalkOdd_inv P.h idx 1 le_rfl (by omega)
    have hBle : (c2WalkOdd P.h idx 1).2 ≤ P.h := by
      rw [← hk_odd] at hinv
      have h1 : idx ≤ 2 * P.h := by omega
      have h2 : idx * (P.h + 1) ≤ (2 * P.h) * (P.h + 1) := Nat.mul_le_mul_right _ h1
      have h3 : (2 * P.h + 1) * P.h = 2 * P.h * (P.h + 1) - P.h := by
        zify [show P.h ≤ 2 * P.h * (P.h + 1) by nlinarith]; ring
      nlinarith only [hinv, hpb.1, h2, hk_odd]
    have hPv : c2P false P.k P.h P.u = P.k * P.u + P.h + 1 := rfl
    have htop : idx * P.u + (c2WalkOdd P.h idx 1).2 ≤ P.k * P.u + P.h := by
      have : idx * P.u ≤ (P.k - 1) * P.u := Nat.mul_le_mul_right _ (by omega)
      have : (P.k - 1) * P.u + P.u = P.k * P.u := by
        calc (P.k - 1) * P.u + P.u = ((P.k - 1) + 1) * P.u := by ring
          _ = P.k * P.u := by rw [Nat.sub_add_cancel (by omega)]
      omega
    exact ⟨by omega, by rw [hPv]; omega, hpb.1, by omega⟩
  · simp only [hua, Bool.true_eq_false, ite_false] at hidx ⊢
    have hPv : c2P true P.k P.h P.u = 2 * P.k * P.u - P.h := rfl
    have hDk_eq : (c2WalkAlt P.h P.k 1).2 = P.h := by
      have hinv := c2WalkAlt_inv P.h P.k 1 le_rfl (by omega)
      have hpb := c2WalkAlt_bounds P.h P.k 1 le_rfl (by omega)
      rw [← hk_odd] at hinv
      have hdiff : ((c2WalkAlt P.h P.k 1).1 : ℤ) - 1 = (P.k : ℤ) * (((c2WalkAlt P.h P.k 1).2 : ℤ) - (P.h : ℤ)) := by
        push_cast at hinv; linarith
      by_contra hne
      have : (((c2WalkAlt P.h P.k 1).2 : ℤ) - (P.h : ℤ)) ≠ 0 := by omega
      rcases lt_or_gt_of_ne this with hn | hp
      · nlinarith only [hdiff, hpb.1, hpb.2, hk_odd, hk3, show ((c2WalkAlt P.h P.k 1).2 : ℤ) - (P.h : ℤ) ≤ -1 by omega]
      · nlinarith only [hdiff, hpb.1, hpb.2, hk_odd, hk3, show 1 ≤ ((c2WalkAlt P.h P.k 1).2 : ℤ) - (P.h : ℤ) by omega]
    have hD_gap : ∀ s₁ s₂, s₁ ≤ s₂ → (c2WalkAlt P.h s₂ 1).2 ≤ (c2WalkAlt P.h s₁ 1).2 + (s₂ - s₁) := by
      intro s₁ s₂ hle; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : (c2WalkAlt P.h (s₁ + m + 1) 1).2 ≤ (c2WalkAlt P.h (s₁ + m) 1).2 + 1 := by
          simp only [c2WalkAlt]; unfold c2EBias; split_ifs <;> omega
        have := ih (by omega)
        rw [show s₁ + (m + 1) = s₁ + m + 1 by omega]; omega
    have h1_P : P.h + 1 ≤ 2 * P.k * P.u := by nlinarith only [hk_odd, hk3, hu]
    by_cases he : idx % 2 = 0
    · rw [ite_eq_left he]
      have hpb := c2WalkAlt_bounds P.h (idx / 2) 1 le_rfl (by omega)
      have hD_le_t := c2WalkAlt_D_le P.h (idx / 2) 1
      have hgap : P.h ≤ (c2WalkAlt P.h (idx / 2) 1).2 + (P.k - idx / 2) := by
        simpa [hDk_eq] using hD_gap (idx / 2) P.k (by omega)
      have hsub_ok : (c2WalkAlt P.h (idx / 2) 1).2 ≤ 2 * (idx / 2) * P.u := by nlinarith only [hD_le_t, hu, Nat.zero_le (idx / 2)]
      have hhi : 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) 1).2 ≤ 2 * P.k * P.u - P.h - 1 := by
        have h1 : (P.k - idx / 2) + 1 ≤ 2 * (P.k - idx / 2) * P.u := by nlinarith only [hu, show 1 ≤ P.k - idx / 2 by omega]
        have h2 : 2 * (idx / 2) * P.u + 2 * (P.k - idx / 2) * P.u = 2 * P.k * P.u := by
          have : idx / 2 + (P.k - idx / 2) = P.k := by omega
          nlinarith only [this]
        omega
      exact ⟨by omega, by rw [hPv]; omega, hpb.1, by omega⟩
    · rw [ite_eq_right he]
      have hpb := c2WalkAlt_bounds P.h (idx / 2 + 1) 1 le_rfl (by omega)
      have hD_le_t := c2WalkAlt_D_le P.h (idx / 2 + 1) 1
      have hgap : P.h ≤ (c2WalkAlt P.h (idx / 2 + 1) 1).2 + (P.k - (idx / 2 + 1)) := by
        simpa [hDk_eq] using hD_gap (idx / 2 + 1) P.k (by omega)
      have hsub_ok : (c2WalkAlt P.h (idx / 2 + 1) 1).2 ≤ (2 * (idx / 2) + 1) * P.u := by
        nlinarith only [hD_le_t, hu, Nat.zero_le (idx / 2)]
      have hhi : (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) 1).2 ≤ 2 * P.k * P.u - P.h - 1 := by
        have h1 : (P.k - (idx / 2 + 1)) + 1 ≤ (2 * (P.k - (idx / 2 + 1)) + 1) * P.u := by
          nlinarith only [hu, Nat.zero_le (P.k - (idx / 2 + 1))]
        have h2 : (2 * (idx / 2) + 1) * P.u + (2 * (P.k - (idx / 2 + 1)) + 1) * P.u = 2 * P.k * P.u := by
          have : (idx / 2 + 1) + (P.k - (idx / 2 + 1)) = P.k := by omega
          nlinarith only [this]
        omega
      exact ⟨by omega, by rw [hPv]; omega, hpb.1, by omega⟩

theorem c2StarLoopA_vp {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {a idx : ℕ} (ha : a < P.q) (hidx : idx < c2StarLoopALen P) :
    LauVertProp P.k P.n P.d (c2StarLoopACoord P a idx) := by
  have hb := c2StarLoopA_r_band P hℓ ha hidx
  have hst := c2Star_step_eq P
  have htop_le : c2StarRTop P (a + 1) + c2P P.useAlt P.k P.h P.u ≤ P.n := by
    unfold c2StarRTop
    have h1 : (a + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
    have h3 : c2P P.useAlt P.k P.h P.u ≤ (a + 1) * c2StepCut P.useAlt P.k P.u := by
      have : 1 * c2StepCut P.useAlt P.k P.u ≤ (a + 1) * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hP_pos : 1 ≤ c2P P.useAlt P.k P.h P.u := by
    have := c2Star_P_ge P hℓ; have := c2Star_k_ge_3 P hℓ; have := P.hu_ge; nlinarith
  have hpos_ge : 1 ≤ 2 * c2StarRTop P (a + 1) - 1 := by
    have := c2Star_rH_lt_top P hℓ P.hd_pos (show a + 1 ≤ P.q by omega); omega
  exact ⟨hb.2.2.1, hb.2.2.2, by omega, by split_ifs <;> omega⟩

def c2StarLoopACycle {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (a : Fin P.q) : List (Fin (lauVertCount P.k P.n P.d)) :=
  List.ofFn fun idx : Fin (c2StarLoopALen P) =>
    mkLauV (by have := c2Star_n_ge_10 P hℓ; omega) (Nat.le_of_lt (c2Star_d_lt_k P hℓ))
      (c2StarLoopACoord P a.val idx.val).1 (c2StarLoopACoord P a.val idx.val).2
      (c2StarLoopA_vp P hℓ a.isLt idx.isLt)

theorem c2StarLoopACycle_nodup {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    (a : Fin P.q) : (c2StarLoopACycle P hℓ a).Nodup := by
  unfold c2StarLoopACycle; rw [List.nodup_ofFn]
  intro i j heq
  have hn := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hu := congrArg (lauUnidx P.k P.n P.d) (congrArg Fin.val heq)
  dsimp only [mkLauV] at hu
  have hi := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := (c2StarLoopACoord P a.val i.val).1) (pos := (c2StarLoopACoord P a.val i.val).2) (c2StarLoopA_vp P hℓ a.isLt i.isLt)
  have hj := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := (c2StarLoopACoord P a.val j.val).1) (pos := (c2StarLoopACoord P a.val j.val).2) (c2StarLoopA_vp P hℓ a.isLt j.isLt)
  rw [hi, hj] at hu
  have hs := congrArg Prod.snd hu; dsimp only at hs
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact absurd hs (ne_of_lt (c2StarLoopA_r_strictMono P a.val hlt))
  · exact absurd hs.symm (ne_of_lt (c2StarLoopA_r_strictMono P a.val hgt))

def c2StarLoopAList {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    List (List (Fin (lauVertCount P.k P.n P.d))) :=
  List.ofFn (c2StarLoopACycle P hℓ)

theorem c2StarLoopAList_disj {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ) :
    (c2StarLoopAList P hℓ).Pairwise (fun A B => ∀ x, x ∈ A → x ∉ B) := by
  have hn := c2Star_n_ge_10 P hℓ
  have hdk := c2Star_d_lt_k P hℓ
  have hst := c2Star_step_eq P
  unfold c2StarLoopAList; rw [List.pairwise_ofFn]
  intro a₁ a₂ hlt x hx1 hx2
  rw [c2StarLoopACycle, List.mem_ofFn] at hx1 hx2
  obtain ⟨i₁, rfl⟩ := hx1; obtain ⟨i₂, heq⟩ := hx2
  have hu := congrArg (lauUnidx P.k P.n P.d) (congrArg Fin.val heq)
  dsimp only [mkLauV] at hu
  have hi1 := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := (c2StarLoopACoord P a₁.val i₁.val).1) (pos := (c2StarLoopACoord P a₁.val i₁.val).2) (c2StarLoopA_vp P hℓ a₁.isLt i₁.isLt)
  have hi2 := lauUnidx_idx (k := P.k) (n := P.n) (d := P.d) (by omega) (Nat.le_of_lt hdk) (i := (c2StarLoopACoord P a₂.val i₂.val).1) (pos := (c2StarLoopACoord P a₂.val i₂.val).2) (c2StarLoopA_vp P hℓ a₂.isLt i₂.isLt)
  rw [hi1, hi2] at hu
  have hs := congrArg Prod.snd hu; dsimp only at hs
  have hb1 := c2StarLoopA_r_band P hℓ a₁.isLt i₁.isLt
  have hb2 := c2StarLoopA_r_band P hℓ a₂.isLt i₂.isLt
  have hgap : c2StarRTop P (a₂.val + 1) + c2P P.useAlt P.k P.h P.u < c2StarRTop P (a₁.val + 1) := by
    unfold c2StarRTop
    have h1 : (a₁.val + 2) * c2StepCut P.useAlt P.k P.u ≤ (a₂.val + 1) * c2StepCut P.useAlt P.k P.u :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (a₂.val + 1) * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : P.q * c2StepCut P.useAlt P.k P.u < P.n := by have := P.hn_sep 0 P.hd_pos; omega
    have h4 : (a₁.val + 2) * c2StepCut P.useAlt P.k P.u = (a₁.val + 1) * c2StepCut P.useAlt P.k P.u + c2StepCut P.useAlt P.k P.u := by ring
    have h5 : 1 ≤ c2P P.useAlt P.k P.h P.u := by
      have := c2Star_P_ge P hℓ; have := c2Star_k_ge_3 P hℓ; have := P.hu_ge; nlinarith
    omega
  omega

/-! ### `loopB`: single cycle connecting all `d` hubs -/

def c2StarLoopBSegLen {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (i : ℕ) : ℕ :=
  let Li := P.LBase i + P.wOf i * P.k
  if P.useAlt = false then Li
  else 2 * Li + 1 - c2StarEb (P.isW3 ((i + 1) % P.d)) (c2StarSHub P.d ℓ ((i + 1) % P.d))

def c2StarLoopBSegCoord {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (i idx : ℕ) : ℕ × ℕ :=
  if idx = 0 then c2StarHubKey P i
  else if P.useAlt = false then
    let pb := c2WalkOdd P.h idx P.k
    (pb.1, 2 * (P.rH i + idx * P.u + pb.2) - 1)
  else
    let t := idx / 2
    if idx % 2 = 0 then
      let pd := c2WalkAlt P.h t P.k
      (pd.1, 2 * (P.rH i + 2 * t * P.u - pd.2) - 1)
    else
      let pd := c2WalkAlt P.h (t + 1) P.k
      (pd.1, 2 * (P.rH i + (2 * t + 1) * P.u - pd.2))

theorem c2StarLoopBSegLen_ge_2 {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) {i : ℕ} (hi : i < P.d) :
    2 ≤ c2StarLoopBSegLen P i := by
  have hlo := P.hL_lo i hi
  unfold c2StarLoopBSegLen; dsimp only
  cases hua : P.useAlt
  · simp only [hua, ite_true] at hlo ⊢; omega
  · simp only [hua, Bool.true_eq_false, ite_false] at hlo ⊢
    have : c2StarEb (P.isW3 ((i + 1) % P.d)) (c2StarSHub P.d ℓ ((i + 1) % P.d)) ≤ 1 := by
      unfold c2StarEb; split_ifs <;> omega
    omega

theorem c2StarLoopB_r_strictMono {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i idx₁ idx₂ : ℕ} (hi : i < P.d) (h1 : 1 ≤ idx₁) (hlt : idx₁ < idx₂) :
    (c2StarLoopBSegCoord P i idx₁).2 < (c2StarLoopBSegCoord P i idx₂).2 := by
  have _ := hℓ; have _ := hi
  have hu := P.hu_ge
  have hstep : ∀ idx, 1 ≤ idx → (c2StarLoopBSegCoord P i idx).2 < (c2StarLoopBSegCoord P i (idx + 1)).2 := by
    intro idx hidx1
    unfold c2StarLoopBSegCoord
    rw [ite_eq_right (by omega : idx ≠ 0), ite_eq_right (by omega : idx + 1 ≠ 0)]
    cases P.useAlt
    · simp only [ite_true]
      have hb : (c2WalkOdd P.h idx P.k).2 ≤ (c2WalkOdd P.h (idx + 1) P.k).2 := by simp [c2WalkOdd]
      have hmul : idx * P.u + P.u = (idx + 1) * P.u := by ring
      omega
    · simp only [Bool.true_eq_false, ite_false]
      by_cases he : idx % 2 = 0
      · have hne : (idx + 1) % 2 ≠ 0 := by omega
        have ht : (idx + 1) / 2 = idx / 2 := by omega
        rw [ite_eq_left he, ite_eq_right hne, ht]
        have hd_le := c2WalkAlt_D_le P.h (idx / 2) P.k
        have hd_step : (c2WalkAlt P.h (idx / 2 + 1) P.k).2 ≤ (c2WalkAlt P.h (idx / 2) P.k).2 + 1 := by
          simp only [c2WalkAlt]; unfold c2EBias; split_ifs <;> omega
        have h1' : (c2WalkAlt P.h (idx / 2) P.k).2 ≤ 2 * (idx / 2) * P.u := by nlinarith only [hd_le, hu, Nat.zero_le (idx / 2)]
        have h2' : (c2WalkAlt P.h (idx / 2 + 1) P.k).2 ≤ (2 * (idx / 2) + 1) * P.u := by
          nlinarith only [hd_le, hd_step, hu, Nat.zero_le (idx / 2)]
        have h3' : (2 * (idx / 2) + 1) * P.u = 2 * (idx / 2) * P.u + P.u := by ring
        omega
      · have he1 : (idx + 1) % 2 = 0 := by omega
        have ht : (idx + 1) / 2 = idx / 2 + 1 := by omega
        rw [ite_eq_right he, ite_eq_left he1, ht]
        have hd_le := c2WalkAlt_D_le P.h (idx / 2 + 1) P.k
        have h1' : (c2WalkAlt P.h (idx / 2 + 1) P.k).2 ≤ (2 * (idx / 2) + 1) * P.u := by
          nlinarith only [hd_le, hu, Nat.zero_le (idx / 2)]
        have h2' : 2 * (idx / 2 + 1) * P.u = (2 * (idx / 2) + 1) * P.u + P.u := by ring
        omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show idx₁ + 1 ≤ idx₂ by omega)
  induction m with
  | zero => simpa using hstep idx₁ h1
  | succ m ih =>
    have := hstep (idx₁ + 1 + m) (by omega)
    exact lt_trans (ih (by omega)) (by simpa [Nat.add_assoc] using this)

theorem c2StarLoopB_r_lt_top {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i idx : ℕ} (hi : i < P.d) (hidx1 : 1 ≤ idx) (hidx2 : idx < c2StarLoopBSegLen P i) :
    (c2StarLoopBSegCoord P i idx).2 < 2 * c2StarRTop P P.q - 1 ∧
    (¬ (i = 0 ∧ P.tTerm = 1) → 2 * P.rH i - 1 < (c2StarLoopBSegCoord P i idx).2) ∧
    1 ≤ (c2StarLoopBSegCoord P i idx).1 ∧ (c2StarLoopBSegCoord P i idx).1 ≤ P.k := by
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
    have hpb := c2WalkOdd_bounds P.h idx P.k (by omega) (by omega)
    have hBLi := c2WalkOdd_B_le P.h idx P.k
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
    have hiu : 1 ≤ idx * P.u := by nlinarith only [hidx1, hu]
    refine ⟨by omega, fun ht => by have := c2Star_rH_pos P hi ht; omega, hpb.1, by omega⟩
  · simp only [hua, Bool.true_eq_false, ite_false] at hidx2 hlt_top hL_hi ⊢
    have hPv : c2P true P.k P.h P.u = 2 * P.k * P.u - P.h := rfl
    have hku_P : P.k * P.u ≤ c2P true P.k P.h P.u := by rw [← hua]; exact c2Star_P_ge P hℓ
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
      have hr_u : 2 * (t % P.k) * P.u < 2 * P.k * P.u := by nlinarith only [hmod_lt, hu]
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
      rw [hlin, hstep_sub]
      nlinarith only [hq_le, h2_P]
    by_cases he : idx % 2 = 0
    · rw [ite_eq_left he]
      have hpb := c2WalkAlt_bounds P.h (idx / 2) P.k (by omega) (by omega)
      have hb := hbound (idx / 2) (by omega)
      have hpos_r : 0 < 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2 := by
        have := c2WalkAlt_D_le P.h (idx / 2) P.k
        have hpos_d : 1 ≤ idx / 2 := by omega
        exact Nat.sub_pos_of_lt (by nlinarith only [this, hu, hpos_d])
      exact ⟨by omega, fun ht => by have := c2Star_rH_pos P hi ht; omega, hpb.1, by omega⟩
    · rw [ite_eq_right he]
      have hpb := c2WalkAlt_bounds P.h (idx / 2 + 1) P.k (by omega) (by omega)
      have hb := hbound (idx / 2 + 1) (by omega)
      have hD_le := c2WalkAlt_D_le P.h (idx / 2 + 1) P.k
      have hle_b : (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2 ≤
          2 * (idx / 2 + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2 := by
        have : (2 * (idx / 2) + 1) * P.u ≤ 2 * (idx / 2 + 1) * P.u := by nlinarith
        omega
      have hpos_r : 0 < (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2 :=
        Nat.sub_pos_of_lt (by nlinarith only [hD_le, hu, Nat.zero_le (idx / 2)])
      exact ⟨by omega, fun ht => by have := c2Star_rH_pos P hi ht; omega, hpb.1, by omega⟩

theorem c2StarLoopBSeg_vp {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i idx : ℕ} (hi : i < P.d) (hidx : idx < c2StarLoopBSegLen P i) :
    LauVertProp P.k P.n P.d (c2StarLoopBSegCoord P i idx) := by
  by_cases h0 : idx = 0
  · subst h0; unfold c2StarLoopBSegCoord; simp only [ite_true]; exact c2Star_hubKey_vp P hℓ hi
  · have hb := c2StarLoopB_r_lt_top P hℓ hi (by omega) hidx
    have htop_lt : c2StarRTop P P.q ≤ P.n - 1 := by
      unfold c2StarRTop
      have := c2Star_step_ge P hℓ
      have : 1 * c2StepCut P.useAlt P.k P.u ≤ P.q * c2StepCut P.useAlt P.k P.u := Nat.mul_le_mul_right _ P.hq_pos
      omega
    have hpos1 : 1 ≤ (c2StarLoopBSegCoord P i idx).2 := by
      unfold c2StarLoopBSegCoord; rw [ite_eq_right h0]
      cases P.useAlt
      · simp only [ite_true]
        have hu := P.hu_ge; have : 1 ≤ idx * P.u := by nlinarith only [hu, Nat.pos_of_ne_zero h0]
        omega
      · simp only [Bool.true_eq_false, ite_false]
        have hu := P.hu_ge
        split_ifs
        · have hd := c2WalkAlt_D_le P.h (idx / 2) P.k
          have hpos_d : 1 ≤ idx / 2 := by omega
          have hlt_u : (c2WalkAlt P.h (idx / 2) P.k).2 < 2 * (idx / 2) * P.u := by nlinarith only [hd, hu, hpos_d]
          omega
        · have hd := c2WalkAlt_D_le P.h (idx / 2 + 1) P.k
          have hlt_u : (c2WalkAlt P.h (idx / 2 + 1) P.k).2 < (2 * (idx / 2) + 1) * P.u := by nlinarith only [hd, hu, Nat.zero_le (idx / 2)]
          omega
    exact ⟨hb.2.2.1, hb.2.2.2, hpos1, by split_ifs <;> omega⟩

/-- Key congruence relating `r` and `p` inside any `loopB` segment. -/
theorem c2StarLoopB_congr {c μ ℓ N : ℕ} (P : C2StarParams c μ ℓ N) (hℓ : 1 ≤ ℓ)
    {i idx : ℕ} (hi : i < P.d) (hidx : idx < c2StarLoopBSegLen P i) :
    let cr := c2StarLoopBSegCoord P i idx
    let rz : ℤ := if i = 0 ∧ P.tTerm = 1 ∧ idx = 0 then 0 else ((cr.2 + 1) / 2 : ℕ)
    if P.useAlt = false then
      (P.k : ℤ) * (rz - (P.rH i : ℤ)) = (idx : ℤ) * (c2P false P.k P.h P.u : ℤ) + ((P.k : ℤ) - (cr.1 : ℤ))
    else if idx % 2 = 0 then
      (P.k : ℤ) * (rz - (P.rH i : ℤ)) = ((idx / 2 : ℕ) : ℤ) * (c2P true P.k P.h P.u : ℤ) + ((P.k : ℤ) - (cr.1 : ℤ))
    else
      2 * (P.k : ℤ) * (rz - (P.rH i : ℤ)) = (idx : ℤ) * (c2P true P.k P.h P.u : ℤ) + (2 * ((P.k : ℤ) - (cr.1 : ℤ)) - (P.h : ℤ)) := by
  have hk_odd := c2Star_k_odd P
  have hk3 := c2Star_k_ge_3 P hℓ
  have hu := P.hu_ge
  dsimp only
  by_cases h0 : idx = 0
  · subst h0
    have hcr : c2StarLoopBSegCoord P i 0 = c2StarHubKey P i := rfl
    have hrz : (if i = 0 ∧ P.tTerm = 1 ∧ 0 = 0 then (0 : ℤ) else (((c2StarHubKey P i).2 + 1) / 2 : ℕ)) = (P.rH i : ℤ) := by
      by_cases ht : i = 0 ∧ P.tTerm = 1
      · simp [ht, P.hrH_0, c2R0]
      · simp only [ht, and_true, ite_false, c2StarHubKey]
        have := c2Star_rH_pos P hi ht; omega
    have hfst : (c2StarHubKey P i).1 = P.k := by unfold c2StarHubKey; split_ifs <;> rfl
    rw [hcr, hrz, hfst]
    split_ifs <;> simp_all
  · have hno : ¬ (i = 0 ∧ P.tTerm = 1 ∧ idx = 0) := by intro h; exact h0 h.2.2
    rw [ite_eq_right hno]
    unfold c2StarLoopBSegCoord; rw [ite_eq_right h0]
    cases hua : P.useAlt
    · simp only [ite_true]
      have hinv := c2WalkOdd_inv P.h idx P.k (by omega) (by omega)
      rw [← hk_odd] at hinv
      have hdiv : (2 * (P.rH i + idx * P.u + (c2WalkOdd P.h idx P.k).2) - 1 + 1) / 2 =
          P.rH i + idx * P.u + (c2WalkOdd P.h idx P.k).2 := by
        have : 1 ≤ idx * P.u := by nlinarith only [hu, Nat.pos_of_ne_zero h0]
        omega
      rw [hdiv]; unfold c2P; simp only [ite_true]
      have hinv_z : ((c2WalkOdd P.h idx P.k).1 : ℤ) + (P.k : ℤ) * ((c2WalkOdd P.h idx P.k).2 : ℤ) =
          (P.k : ℤ) + (idx : ℤ) * ((P.h : ℤ) + 1) := by exact_mod_cast hinv
      push_cast; linarith
    · simp only [Bool.true_eq_false, ite_false]
      have hPv : (c2P true P.k P.h P.u : ℤ) = 2 * (P.k : ℤ) * (P.u : ℤ) - (P.h : ℤ) := by
        unfold c2P; simp only [Bool.true_eq_false, ite_false]; zify [show P.h ≤ 2 * P.k * P.u by nlinarith only [hk_odd, hu]]
      by_cases he : idx % 2 = 0
      · simp only [he, ite_true]
        have hinv := c2WalkAlt_inv P.h (idx / 2) P.k (by omega) (by omega)
        rw [← hk_odd] at hinv
        have hD_le := c2WalkAlt_D_le P.h (idx / 2) P.k
        have hsub : (c2WalkAlt P.h (idx / 2) P.k).2 ≤ 2 * (idx / 2) * P.u := by
          nlinarith only [hD_le, hu, Nat.zero_le (idx / 2)]
        have hdiv : (2 * (P.rH i + 2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2) - 1 + 1) / 2 =
            P.rH i + (2 * (idx / 2) * P.u - (c2WalkAlt P.h (idx / 2) P.k).2) := by
          have hpos_d : 1 ≤ idx / 2 := by omega
          have : (c2WalkAlt P.h (idx / 2) P.k).2 < 2 * (idx / 2) * P.u := by nlinarith only [hD_le, hu, hpos_d]
          omega
        rw [hdiv, hPv]
        simp only [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat]
        nlinarith only [hinv]
      · simp only [he, ite_false]
        have hinv := c2WalkAlt_inv P.h (idx / 2 + 1) P.k (by omega) (by omega)
        rw [← hk_odd] at hinv
        have hD_le := c2WalkAlt_D_le P.h (idx / 2 + 1) P.k
        have hsub : (c2WalkAlt P.h (idx / 2 + 1) P.k).2 ≤ (2 * (idx / 2) + 1) * P.u := by
          nlinarith only [hD_le, hu, Nat.zero_le (idx / 2)]
        have hdiv : (2 * (P.rH i + (2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2) + 1) / 2 =
            P.rH i + ((2 * (idx / 2) + 1) * P.u - (c2WalkAlt P.h (idx / 2 + 1) P.k).2) := by omega
        have hidx_eq : (idx : ℤ) = 2 * ((idx / 2 : ℕ) : ℤ) + 1 := by omega
        rw [hdiv, hPv, hidx_eq]
        simp only [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hinv ⊢
        nlinarith only [hinv]

end FA1D