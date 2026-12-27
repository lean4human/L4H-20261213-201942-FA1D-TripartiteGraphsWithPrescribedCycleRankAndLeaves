import CaseUnicyclicA

namespace FA1D

/-- Exact inverse identities between `c3SuccOdd` and `c3PredEven`. -/
theorem c3PredEven_succOdd {k delta p : ℕ} (_hd1 : 1 ≤ delta) (hdk : delta < k)
    (hp1 : 1 ≤ p) (hp2 : p ≤ k) :
    c3PredEven k delta (c3SuccOdd k delta p) = p ∧
    c3WrapEven k delta (c3SuccOdd k delta p) = c3WrapOdd k delta p := by
  unfold c3PredEven c3SuccOdd c3WrapEven c3WrapOdd
  split_ifs <;> omega

theorem c3SuccOdd_predEven {k delta p : ℕ} (_hd1 : 1 ≤ delta) (hdk : delta < k)
    (hp1 : 1 ≤ p) (hp2 : p ≤ k) :
    c3SuccOdd k delta (c3PredEven k delta p) = p ∧
    c3WrapOdd k delta (c3PredEven k delta p) = c3WrapEven k delta p := by
  unfold c3PredEven c3SuccOdd c3WrapEven c3WrapOdd
  split_ifs <;> omega

/-- Uniqueness of `(p, s)` from `s * k + p` when `1 ≤ p ≤ k`. -/
theorem c3_pack_inj {k p₁ s₁ p₂ s₂ : ℕ}
    (h1a : 1 ≤ p₁) (h1b : p₁ ≤ k) (h2a : 1 ≤ p₂) (h2b : p₂ ≤ k)
    (heq : s₁ * k + p₁ = s₂ * k + p₂) : p₁ = p₂ ∧ s₁ = s₂ := by
  have hs : s₁ = s₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right k (by omega : s₁ + 1 ≤ s₂)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have := Nat.mul_le_mul_right k (by omega : s₂ + 1 ≤ s₁)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  subst hs
  exact ⟨by omega, rfl⟩

/-- Terminal label permutation for Subcase 3B. -/
def c3TermTarget : ℕ → ℕ → ℕ
  | 1, 5 => 1 | 1, 6 => 5 | 1, 1 => 6 | 1, 3 => 2 | 1, 7 => 3 | 1, 2 => 7
  | 2, 10 => 5 | 2, 3 => 10 | 2, 5 => 3 | 2, 2 => 7 | 2, 9 => 2 | 2, 7 => 9
  | _, x => x

def c3TermPerm : ℕ → ℕ → ℕ
  | 1, 1 => 2 | 1, 5 => 7 | 1, 6 => 3 | 1, 2 => 1 | 1, 3 => 6 | 1, 7 => 5
  | 2, 5 => 9 | 2, 10 => 7 | 2, 3 => 2 | 2, 7 => 3 | 2, 2 => 5 | 2, 9 => 10
  | _, x => x

def c3TermPermInv : ℕ → ℕ → ℕ
  | 1, 2 => 1 | 1, 7 => 5 | 1, 3 => 6 | 1, 1 => 2 | 1, 6 => 3 | 1, 5 => 7
  | 2, 9 => 5 | 2, 7 => 10 | 2, 2 => 3 | 2, 3 => 7 | 2, 5 => 2 | 2, 10 => 9
  | _, x => x

def c3TermNext : ℕ → ℕ → ℕ
  | 1, 1 => 5 | 1, 5 => 6 | 1, 6 => 1 | 1, 2 => 3 | 1, 3 => 7 | 1, 7 => 2
  | 2, 5 => 10 | 2, 10 => 3 | 2, 3 => 5 | 2, 7 => 2 | 2, 2 => 9 | 2, 9 => 7
  | _, x => x

def c3TermComp : ℕ → ℕ → ℕ
  | 1, 1 => 1 | 1, 5 => 1 | 1, 6 => 1 | 1, 2 => 2 | 1, 3 => 2 | 1, 7 => 2
  | 2, 5 => 1 | 2, 10 => 1 | 2, 3 => 1 | 2, 7 => 2 | 2, 2 => 2 | 2, 9 => 2
  | _, _ => 0

theorem c3TermPerm_inv {mode i : ℕ} :
    c3TermPermInv mode (c3TermPerm mode i) = i ∧
    c3TermPerm mode (c3TermPermInv mode i) = i := by
  by_cases h1 : mode = 1
  · subst h1
    by_cases hi : i < 8
    · exact (by decide : ∀ j : Fin 8, c3TermPermInv 1 (c3TermPerm 1 j.val) = j.val ∧ c3TermPerm 1 (c3TermPermInv 1 j.val) = j.val) ⟨i, hi⟩
    · match i, hi with | n + 8, _ => simp [c3TermPerm, c3TermPermInv]
  · by_cases h2 : mode = 2
    · subst h2
      by_cases hi : i < 12
      · exact (by decide : ∀ j : Fin 12, c3TermPermInv 2 (c3TermPerm 2 j.val) = j.val ∧ c3TermPerm 2 (c3TermPermInv 2 j.val) = j.val) ⟨i, hi⟩
      · match i, hi with | n + 12, _ => simp [c3TermPerm, c3TermPermInv]
    · simp [c3TermPerm, c3TermPermInv, h1, h2]

theorem c3TermPerm_bounds {mode k i : ℕ}
    (hmode : (mode = 0) ∨ (mode = 1 ∧ k = 7) ∨ (mode = 2 ∧ k = 11))
    (hi1 : 1 ≤ i) (hi2 : i ≤ k) :
    1 ≤ c3TermPerm mode i ∧ c3TermPerm mode i ≤ k ∧
    1 ≤ c3TermPermInv mode i ∧ c3TermPermInv mode i ≤ k := by
  rcases hmode with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [c3TermPerm, c3TermPermInv, hi1, hi2]
  · exact (by decide : ∀ j : Fin 8, 1 ≤ j.val → 1 ≤ c3TermPerm 1 j.val ∧ c3TermPerm 1 j.val ≤ 7 ∧ 1 ≤ c3TermPermInv 1 j.val ∧ c3TermPermInv 1 j.val ≤ 7) ⟨i, by omega⟩ hi1
  · exact (by decide : ∀ j : Fin 12, 1 ≤ j.val → 1 ≤ c3TermPerm 2 j.val ∧ c3TermPerm 2 j.val ≤ 11 ∧ 1 ≤ c3TermPermInv 2 j.val ∧ c3TermPermInv 2 j.val ≤ 11) ⟨i, by omega⟩ hi1

theorem c3Term_in_cycle_iff {mode i : ℕ} :
    c3TermTarget mode i ≠ i ↔ c3TermPerm mode i ≠ i := by
  by_cases h1 : mode = 1
  · subst h1
    by_cases hi : i < 8
    · exact (by decide : ∀ j : Fin 8, c3TermTarget 1 j.val ≠ j.val ↔ c3TermPerm 1 j.val ≠ j.val) ⟨i, hi⟩
    · match i, hi with | n + 8, _ => simp [c3TermTarget, c3TermPerm]
  · by_cases h2 : mode = 2
    · subst h2
      by_cases hi : i < 12
      · exact (by decide : ∀ j : Fin 12, c3TermTarget 2 j.val ≠ j.val ↔ c3TermPerm 2 j.val ≠ j.val) ⟨i, hi⟩
      · match i, hi with | n + 12, _ => simp [c3TermTarget, c3TermPerm]
    · simp [c3TermTarget, c3TermPerm, h1, h2]

theorem c3TermTarget_of_next {mode i : ℕ}
    (hmode : (mode = 0) ∨ (mode = 1 ∧ i ≤ 7) ∨ (mode = 2 ∧ i ≤ 11)) :
    c3TermTarget mode (c3TermNext mode i) = i ∧ c3TermNext mode (c3TermTarget mode i) = i := by
  rcases hmode with rfl | ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · simp [c3TermTarget, c3TermNext]
  · exact (by decide : ∀ j : Fin 8, c3TermTarget 1 (c3TermNext 1 j.val) = j.val ∧ c3TermNext 1 (c3TermTarget 1 j.val) = j.val) ⟨i, by omega⟩
  · exact (by decide : ∀ j : Fin 12, c3TermTarget 2 (c3TermNext 2 j.val) = j.val ∧ c3TermNext 2 (c3TermTarget 2 j.val) = j.val) ⟨i, by omega⟩

theorem c3Term_balance {mode step i : ℕ}
    (hms : (mode = 1 ∧ step = 4) ∨ (mode = 2 ∧ step = 6))
    (hcyc : c3TermPerm mode i ≠ i) :
    i + c3TermNext mode i = c3TermPerm mode i + step := by
  rcases hms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hi : i < 8 := by by_contra hge; apply hcyc; match i, hge with | n + 8, _ => simp [c3TermPerm]
    exact (by decide : ∀ j : Fin 8, c3TermPerm 1 j.val ≠ j.val → j.val + c3TermNext 1 j.val = c3TermPerm 1 j.val + 4) ⟨i, hi⟩ hcyc
  · have hi : i < 12 := by by_contra hge; apply hcyc; match i, hge with | n + 12, _ => simp [c3TermPerm]
    exact (by decide : ∀ j : Fin 12, c3TermPerm 2 j.val ≠ j.val → j.val + c3TermNext 2 j.val = c3TermPerm 2 j.val + 6) ⟨i, hi⟩ hcyc

theorem c3TermTarget_bounds {mode k i : ℕ}
    (hmode : (mode = 0) ∨ (mode = 1 ∧ k = 7) ∨ (mode = 2 ∧ k = 11))
    (hi1 : 1 ≤ i) (hi2 : i ≤ k) :
    1 ≤ c3TermTarget mode i ∧ c3TermTarget mode i ≤ k := by
  rcases hmode with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [c3TermTarget, hi1, hi2]
  · exact (by decide : ∀ j : Fin 8, 1 ≤ j.val → 1 ≤ c3TermTarget 1 j.val ∧ c3TermTarget 1 j.val ≤ 7) ⟨i, by omega⟩ hi1
  · exact (by decide : ∀ j : Fin 12, 1 ≤ j.val → 1 ≤ c3TermTarget 2 j.val ∧ c3TermTarget 2 j.val ≤ 11) ⟨i, by omega⟩ hi1

theorem c3Term_no_self {mode i : ℕ} (hcyc : c3TermPerm mode i ≠ i) :
    c3TermTarget mode i ≠ i := c3Term_in_cycle_iff.mpr hcyc

theorem c3TermNext_in_cycle {mode i : ℕ}
    (hmode : (mode = 0) ∨ (mode = 1 ∧ i ≤ 7) ∨ (mode = 2 ∧ i ≤ 11))
    (hcyc : c3TermPerm mode i ≠ i) :
    c3TermPerm mode (c3TermNext mode i) ≠ c3TermNext mode i := by
  rcases hmode with rfl | ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · simp [c3TermPerm] at hcyc
  · exact (by decide : ∀ j : Fin 8, c3TermPerm 1 j.val ≠ j.val → c3TermPerm 1 (c3TermNext 1 j.val) ≠ c3TermNext 1 j.val) ⟨i, by omega⟩ hcyc
  · exact (by decide : ∀ j : Fin 12, c3TermPerm 2 j.val ≠ j.val → c3TermPerm 2 (c3TermNext 2 j.val) ≠ c3TermNext 2 j.val) ⟨i, by omega⟩ hcyc

theorem c3TermNext_bounds {mode k i : ℕ}
    (hmode : (mode = 0) ∨ (mode = 1 ∧ k = 7) ∨ (mode = 2 ∧ k = 11))
    (hi1 : 1 ≤ i) (hi2 : i ≤ k) :
    1 ≤ c3TermNext mode i ∧ c3TermNext mode i ≤ k := by
  rcases hmode with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [c3TermNext, hi1, hi2]
  · exact (by decide : ∀ j : Fin 8, 1 ≤ j.val → 1 ≤ c3TermNext 1 j.val ∧ c3TermNext 1 j.val ≤ 7) ⟨i, by omega⟩ hi1
  · exact (by decide : ∀ j : Fin 12, 1 ≤ j.val → 1 ≤ c3TermNext 2 j.val ∧ c3TermNext 2 j.val ≤ 11) ⟨i, by omega⟩ hi1

theorem c3Term_perm_not_zero_mode {mode i : ℕ} (hcyc : c3TermPerm mode i ≠ i) :
    mode = 1 ∨ mode = 2 := by
  by_contra h
  push Not at h
  simp [c3TermPerm, h.1, h.2] at hcyc


theorem c3TermPerm_target_ne {mode i : ℕ} (hcyc : c3TermPerm mode i ≠ i) :
    c3TermPerm mode (c3TermTarget mode i) ≠ c3TermTarget mode i := by
  rcases c3Term_perm_not_zero_mode hcyc with hm1 | hm2
  · rw [hm1] at hcyc ⊢
    have hi : i < 8 := by by_contra hge; apply hcyc; match i, hge with | n + 8, _ => simp [c3TermPerm]
    exact (by decide : ∀ j : Fin 8, c3TermPerm 1 j.val ≠ j.val → c3TermPerm 1 (c3TermTarget 1 j.val) ≠ c3TermTarget 1 j.val) ⟨i, hi⟩ hcyc
  · rw [hm2] at hcyc ⊢
    have hi : i < 12 := by by_contra hge; apply hcyc; match i, hge with | n + 12, _ => simp [c3TermPerm]
    exact (by decide : ∀ j : Fin 12, c3TermPerm 2 j.val ≠ j.val → c3TermPerm 2 (c3TermTarget 2 j.val) ≠ c3TermTarget 2 j.val) ⟨i, hi⟩ hcyc

theorem c3B_mkE_eq {k n i epos : ℕ} (e : Fin (lauEdgeCount k n)) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ k) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * n - 1)
    (h1 : (lauEUnidx k n e.val).1 = i) (h2 : (lauEUnidx k n e.val).2 = epos) :
    e = lauMkE i epos hi1 hi2 he1 he2 := by
  apply Fin.ext
  change e.val = lauEIdx k n i epos
  rw [← (lauEIdx_unidx hn e.isLt).2.2.2.2, h1, h2]

theorem c3TermComp_eq_zero_iff {mode i : ℕ} :
    c3TermComp mode i = 0 ↔ c3TermPerm mode i = i := by
  by_cases h1 : mode = 1
  · subst h1
    by_cases hi : i < 8
    · exact (by decide : ∀ j : Fin 8, c3TermComp 1 j.val = 0 ↔ c3TermPerm 1 j.val = j.val) ⟨i, hi⟩
    · match i, hi with | n + 8, _ => simp [c3TermComp, c3TermPerm]
  · by_cases h2 : mode = 2
    · subst h2
      by_cases hi : i < 12
      · exact (by decide : ∀ j : Fin 12, c3TermComp 2 j.val = 0 ↔ c3TermPerm 2 j.val = j.val) ⟨i, hi⟩
      · match i, hi with | n + 12, _ => simp [c3TermComp, c3TermPerm]
    · simp [c3TermComp, c3TermPerm, h1, h2]

theorem c3TermComp_target {mode i : ℕ} (hcyc : c3TermPerm mode i ≠ i) :
    c3TermComp mode (c3TermTarget mode i) = c3TermComp mode i := by
  by_cases h1 : mode = 1
  · subst h1
    have hi : i < 8 := by by_contra hge; apply hcyc; match i, hge with | n + 8, _ => simp [c3TermPerm]
    exact (by decide : ∀ j : Fin 8, c3TermPerm 1 j.val ≠ j.val → c3TermComp 1 (c3TermTarget 1 j.val) = c3TermComp 1 j.val) ⟨i, hi⟩ hcyc
  · by_cases h2 : mode = 2
    · subst h2
      have hi : i < 12 := by by_contra hge; apply hcyc; match i, hge with | n + 12, _ => simp [c3TermPerm]
      exact (by decide : ∀ j : Fin 12, c3TermPerm 2 j.val ≠ j.val → c3TermComp 2 (c3TermTarget 2 j.val) = c3TermComp 2 j.val) ⟨i, hi⟩ hcyc
    · simp [c3TermPerm, h1, h2] at hcyc

theorem c3TermComp_chain_eq {mode i : ℕ} (hcyc : c3TermPerm mode i ≠ i) :
    ∃ a b c : ℕ, c3TermTarget mode a = b ∧ c3TermTarget mode b = c ∧ c3TermTarget mode c = a ∧
      c3TermPerm mode a ≠ a ∧ c3TermPerm mode b ≠ b ∧ c3TermPerm mode c ≠ c ∧
      (i = a ∨ i = b ∨ i = c) ∧
      ((c3TermComp mode i = 1 ∧ a = if mode = 1 then 1 else 5) ∨
       (c3TermComp mode i = 2 ∧ a = if mode = 1 then 2 else 7)) := by
  by_cases h1 : mode = 1
  · subst h1
    have hi : i < 8 := by by_contra hge; apply hcyc; match i, hge with | n + 8, _ => simp [c3TermPerm]
    have hc := c3TermComp_eq_zero_iff.not.mpr hcyc
    have hi_cases : i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 2 ∨ i = 3 ∨ i = 7 :=
      (by decide : ∀ j : Fin 8, c3TermComp 1 j.val ≠ 0 →
        j.val = 1 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 7) ⟨i, hi⟩ hc
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 6, 5, by decide, by decide, by decide, by decide, by decide, by decide, Or.inl rfl, Or.inl (by decide)⟩
    · exact ⟨1, 6, 5, by decide, by decide, by decide, by decide, by decide, by decide, Or.inr (Or.inr rfl), Or.inl (by decide)⟩
    · exact ⟨1, 6, 5, by decide, by decide, by decide, by decide, by decide, by decide, Or.inr (Or.inl rfl), Or.inl (by decide)⟩
    · exact ⟨2, 7, 3, by decide, by decide, by decide, by decide, by decide, by decide, Or.inl rfl, Or.inr (by decide)⟩
    · exact ⟨2, 7, 3, by decide, by decide, by decide, by decide, by decide, by decide, Or.inr (Or.inr rfl), Or.inr (by decide)⟩
    · exact ⟨2, 7, 3, by decide, by decide, by decide, by decide, by decide, by decide, Or.inr (Or.inl rfl), Or.inr (by decide)⟩
  · have h2 : mode = 2 := (c3Term_perm_not_zero_mode hcyc).resolve_left h1
    subst h2
    have hi : i < 12 := by by_contra hge; apply hcyc; match i, hge with | n + 12, _ => simp [c3TermPerm]
    have hc := c3TermComp_eq_zero_iff.not.mpr hcyc
    have hi_cases : i = 5 ∨ i = 10 ∨ i = 3 ∨ i = 7 ∨ i = 2 ∨ i = 9 :=
      (by decide : ∀ j : Fin 12, c3TermComp 2 j.val ≠ 0 →
        j.val = 5 ∨ j.val = 10 ∨ j.val = 3 ∨ j.val = 7 ∨ j.val = 2 ∨ j.val = 9) ⟨i, hi⟩ hc
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨5, 3, 10, by decide, by decide, by decide, by decide, by decide, by decide, Or.inl rfl, Or.inl (by decide)⟩
    · exact ⟨5, 3, 10, by decide, by decide, by decide, by decide, by decide, by decide, Or.inr (Or.inr rfl), Or.inl (by decide)⟩
    · exact ⟨5, 3, 10, by decide, by decide, by decide, by decide, by decide, by decide, Or.inr (Or.inl rfl), Or.inl (by decide)⟩
    · exact ⟨7, 9, 2, by decide, by decide, by decide, by decide, by decide, by decide, Or.inl rfl, Or.inr (by decide)⟩
    · exact ⟨7, 9, 2, by decide, by decide, by decide, by decide, by decide, by decide, Or.inr (Or.inr rfl), Or.inr (by decide)⟩
    · exact ⟨7, 9, 2, by decide, by decide, by decide, by decide, by decide, by decide, Or.inr (Or.inl rfl), Or.inr (by decide)⟩

/-- Unified Subcase 3B configuration. -/
structure C3BCfg (c ℓ : ℕ) where
  m : ℕ
  mode : ℕ
  pCut : ℕ
  qCuts : ℕ
  hubPath : ℕ
  oddLen : ℕ
  leafTarget : ℕ → ℕ
  hubInit : ℕ → Bool
  hk_eq : (mode = 0) ∨ (mode = 1 ∧ m = 1) ∨ (mode = 2 ∧ m = 2)
  hpCut_lo : 1 ≤ pCut
  hpCut_hi : pCut ≤ 4 * m + 3
  hHub_lo : 1 ≤ hubPath
  hHub_hi : hubPath ≤ 4 * m + 3
  hoddLen_pos : 1 ≤ oddLen
  hhub_odd : hubInit hubPath = true ∨ (qCuts ≥ 1 ∧ pCut = hubPath)
  hlt_bounds : ∀ a, 1 ≤ a → a ≤ 4 * m + 3 →
    leafTarget a = 0 ∨ (1 ≤ leafTarget a ∧ leafTarget a ≤ 4 * m + 3)
  hlt_disj_term : ∀ a, 1 ≤ a → a ≤ 4 * m + 3 →
    leafTarget a ≠ 0 → c3TermPerm mode a = a ∧ c3TermPerm mode (leafTarget a) = leafTarget a
  hlt_disj_hub : ∀ a, 1 ≤ a → a ≤ 4 * m + 3 →
    leafTarget a ≠ 0 → hubInit a = false
  hlt_disj_cut : ∀ a, 1 ≤ a → a ≤ 4 * m + 3 →
    qCuts ≥ 1 → a = pCut → leafTarget a = 0 ∧ hubInit a = false ∧ c3TermPerm mode a = a
  hlt_no_self : ∀ a, 1 ≤ a → a ≤ 4 * m + 3 → leafTarget a ≠ a
  hlt_not_target : ∀ a, 1 ≤ a → a ≤ 4 * m + 3 → leafTarget a ≠ 0 → leafTarget (leafTarget a) = 0
  hlt_sum : ∀ tp, 1 ≤ tp → tp ≤ 4 * m + 3 →
    (∑ a ∈ (Finset.Icc 1 (4 * m + 3)).filter (fun a => leafTarget a = tp), a) = 0 ∨
    (∑ a ∈ (Finset.Icc 1 (4 * m + 3)).filter (fun a => leafTarget a = tp), a) = 2 * m + 2
  hinit_cover : ∀ a, 1 ≤ a → a ≤ 4 * m + 3 →
    (c3TermPerm mode a ≠ a) ∨
    (leafTarget a ≠ 0) ∨
    (hubInit a = true) ∨
    (qCuts ≥ 1 ∧ a = pCut)
  hinit_hub_disj_term : ∀ a, 1 ≤ a → a ≤ 4 * m + 3 → hubInit a = true → c3TermPerm mode a = a
  hhub_sum :
    (∑ a ∈ (Finset.Icc 1 (4 * m + 3)).filter (fun a => hubInit a = true), a) +
    (if qCuts ≥ 1 then qCuts * (2 * m + 2) * (4 * m + 3) + pCut else 0) =
    oddLen * (2 * m + 2)
  hcomp_cnt :
    (if mode = 0 then 0 else 2) + qCuts + 1 = c
  hleaf_cnt :
    ((Finset.Icc 1 (4 * m + 3)).filter (fun i =>
      c3TermPerm mode i = i ∧ (Finset.Icc 1 (4 * m + 3)).filter (fun a => leafTarget a = i) = ∅)).card = ℓ

/-! ### Helper definitions for `case_unicyclic_of_cfg` -/

abbrev c3B_k {c ℓ : ℕ} (cfg : C3BCfg c ℓ) : ℕ := 4 * cfg.m + 3
def c3B_d {c ℓ : ℕ} (cfg : C3BCfg c ℓ) : ℕ := cfg.m + 1
def c3B_step {c ℓ : ℕ} (cfg : C3BCfg c ℓ) : ℕ := 2 * cfg.m + 2
def c3B_rH {c ℓ : ℕ} (cfg : C3BCfg c ℓ) : ℕ := cfg.qCuts * c3B_step cfg + 3

theorem c3B_mode_bound {c ℓ : ℕ} (cfg : C3BCfg c ℓ) :
    (cfg.mode = 0) ∨ (cfg.mode = 1 ∧ c3B_k cfg = 7) ∨ (cfg.mode = 2 ∧ c3B_k cfg = 11) := by
  dsimp only [c3B_k]
  rcases cfg.hk_eq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, by omega⟩)
  · exact Or.inr (Or.inr ⟨h1, by omega⟩)

private theorem c3B_mode_step {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (h : cfg.mode ≠ 0) :
    (cfg.mode = 1 ∧ c3B_step cfg = 4) ∨ (cfg.mode = 2 ∧ c3B_step cfg = 6) := by
  unfold c3B_step
  rcases cfg.hk_eq with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h0 h
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h1, by omega⟩

theorem c3B_vp {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n i pos : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg) (hp1 : 1 ≤ pos) (hp2 : pos ≤ 2 * n - 1) :
    LauVertProp (c3B_k cfg) n 0 (i, pos) :=
  ⟨hi1, hi2, hp1, by dsimp only; split_ifs <;> omega⟩

def c3B_eu_coord {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ)
    (e : Fin (lauEdgeCount (c3B_k cfg) n)) : ℕ × ℕ :=
  let ie := lauEUnidx (c3B_k cfg) n e.val
  let i := ie.1; let epos := ie.2
  let step := c3B_step cfg; let rH := c3B_rH cfg
  if epos = 1 then
    if c3TermPerm cfg.mode i ≠ i then (c3TermTarget cfg.mode i, 2 * n - 1)
    else if cfg.leafTarget i ≠ 0 then (cfg.leafTarget i, 2 * n - 1)
    else if cfg.hubInit i = true then (cfg.hubPath, 2 * rH - 1)
    else (cfg.pCut, 2 * step)
  else if cfg.qCuts ≥ 1 ∧ i = cfg.pCut ∧ epos % (2 * step) = 1 ∧
      1 ≤ epos / (2 * step) ∧ epos / (2 * step) ≤ cfg.qCuts then
    let a := epos / (2 * step) - 1
    if a + 1 < cfg.qCuts then (cfg.pCut, 2 * (a + 2) * step)
    else (cfg.hubPath, 2 * rH - 1)
  else (i, epos - 1)

def c3B_ev_coord {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ)
    (e : Fin (lauEdgeCount (c3B_k cfg) n)) : ℕ × ℕ :=
  lauEUnidx (c3B_k cfg) n e.val

theorem c3B_heu_prop {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (e : Fin (lauEdgeCount (c3B_k cfg) n)) :
    LauVertProp (c3B_k cfg) n 0 (c3B_eu_coord cfg n e) := by
  have h := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
  unfold c3B_eu_coord; dsimp only
  split_ifs with he1 ht hl hh hc hlt
  · have hb := c3TermTarget_bounds (c3B_mode_bound cfg) h.1 h.2.1
    exact c3B_vp cfg n _ _ hb.1 hb.2 (by omega) le_rfl
  · have hb := (cfg.hlt_bounds _ h.1 h.2.1).resolve_left hl
    exact c3B_vp cfg n _ _ hb.1 hb.2 (by omega) le_rfl
  · exact c3B_vp cfg n _ _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)
  · rcases cfg.hinit_cover _ h.1 h.2.1 with h1 | h2 | h3 | ⟨hq, _⟩
    · exact absurd h1 ht
    · exact absurd h2 hl
    · exact absurd h3 hh
    · have hle : c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.le_mul_of_pos_left _ (by omega)
      exact c3B_vp cfg n _ _ cfg.hpCut_lo cfg.hpCut_hi (by omega) (by omega)
  · have hpos_q : 1 ≤ (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2 := by omega
    have hmul : ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg ≤
        cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    have hpos2 : 2 ≤ ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg :=
      Nat.le_trans hst (Nat.le_mul_of_pos_left _ (by omega))
    have hassoc : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg =
        2 * (((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg) := by ring
    exact c3B_vp cfg n _ _ cfg.hpCut_lo cfg.hpCut_hi (by rw [hassoc]; omega) (by rw [hassoc]; omega)
  · exact c3B_vp cfg n _ _ cfg.hHub_lo cfg.hHub_hi (by omega) (by omega)
  · exact c3B_vp cfg n _ _ h.1 h.2.1 (by omega) (by omega)

theorem c3B_hev_prop {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ)
    (hn : 2 ≤ n) (e : Fin (lauEdgeCount (c3B_k cfg) n)) :
    LauVertProp (c3B_k cfg) n 0 (c3B_ev_coord cfg n e) := by
  have h := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
  exact c3B_vp cfg n _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1

private theorem c3B_hne_coord {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (e : Fin (lauEdgeCount (c3B_k cfg) n)) :
    c3B_eu_coord cfg n e ≠ c3B_ev_coord cfg n e := by
  have h := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
  unfold c3B_eu_coord c3B_ev_coord; dsimp only
  split_ifs with he1 ht hl hh hc hlt
  · intro heq; have := congrArg Prod.snd heq; dsimp only at this; omega
  · intro heq; have := congrArg Prod.snd heq; dsimp only at this; omega
  · intro heq; have := congrArg Prod.snd heq; dsimp only at this; omega
  · intro heq; have := congrArg Prod.snd heq; dsimp only at this; omega
  · intro heq
    have h2 := congrArg Prod.snd heq; dsimp only at h2
    have hdm := Nat.div_add_mod (lauEUnidx (c3B_k cfg) n e.val).2 (2 * c3B_step cfg)
    rw [hc.2.2.1] at hdm
    have hmul : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg =
        2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) + 2 * c3B_step cfg := by
      have : (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2 =
          (lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) + 1 := by omega
      rw [this]; ring
    omega
  · intro heq
    have h2 := congrArg Prod.snd heq; dsimp only at h2
    have hdm := Nat.div_add_mod (lauEUnidx (c3B_k cfg) n e.val).2 (2 * c3B_step cfg)
    rw [hc.2.2.1] at hdm
    have hle : 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) ≤
        2 * (cfg.qCuts * c3B_step cfg) := by
      calc 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg))
          ≤ 2 * c3B_step cfg * cfg.qCuts := Nat.mul_le_mul_left _ hc.2.2.2.2
        _ = 2 * (cfg.qCuts * c3B_step cfg) := by ring
    omega
  · intro heq; have := congrArg Prod.snd heq; dsimp only at this; omega

private theorem c3B_eu_class {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (e : Fin (lauEdgeCount (c3B_k cfg) n)) :
    let ie := lauEUnidx (c3B_k cfg) n e.val
    let u := c3B_eu_coord cfg n e
    (u.2 + 1 = ie.2) ∨
    (ie.2 = 1 ∧ (u.2 = 2 * n - 1 ∨ u.2 = 2 * c3B_rH cfg - 1 ∨ u.2 = 2 * c3B_step cfg)) ∨
    (ie.2 % (2 * c3B_step cfg) = 1 ∧ ie.2 ≤ 2 * (cfg.qCuts * c3B_step cfg) + 1 ∧
      (u.2 % (2 * c3B_step cfg) = 0 ∨ u.2 = 2 * c3B_rH cfg - 1)) := by
  have he := lauEIdx_unidx (by omega : 1 ≤ n) e.isLt
  have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
  unfold c3B_eu_coord; dsimp only
  split_ifs with he1 ht hl hh hc hlt
  · exact Or.inr (Or.inl ⟨he1, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨he1, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨he1, Or.inr (Or.inl rfl)⟩)
  · exact Or.inr (Or.inl ⟨he1, Or.inr (Or.inr rfl)⟩)
  · right; right
    have hdm := Nat.div_add_mod (lauEUnidx (c3B_k cfg) n e.val).2 (2 * c3B_step cfg)
    have hle : 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) ≤
        2 * (cfg.qCuts * c3B_step cfg) := by
      calc 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg))
          ≤ 2 * c3B_step cfg * cfg.qCuts := Nat.mul_le_mul_left _ hc.2.2.2.2
        _ = 2 * (cfg.qCuts * c3B_step cfg) := by ring
    refine ⟨hc.2.2.1, by omega, Or.inl ?_⟩
    have hrw : 2 * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * c3B_step cfg =
        ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg) - 1 + 2) * (2 * c3B_step cfg) := by ring
    rw [hrw, Nat.mul_mod_left]
  · right; right
    have hdm := Nat.div_add_mod (lauEUnidx (c3B_k cfg) n e.val).2 (2 * c3B_step cfg)
    have hle : 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg)) ≤
        2 * (cfg.qCuts * c3B_step cfg) := by
      calc 2 * c3B_step cfg * ((lauEUnidx (c3B_k cfg) n e.val).2 / (2 * c3B_step cfg))
          ≤ 2 * c3B_step cfg * cfg.qCuts := Nat.mul_le_mul_left _ hc.2.2.2.2
        _ = 2 * (cfg.qCuts * c3B_step cfg) := by ring
    exact ⟨hc.2.2.1, by omega, Or.inr rfl⟩
  · left; omega

private theorem c3B_hinj_coord {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (e₁ e₂ : Fin (lauEdgeCount (c3B_k cfg) n))
    (h : (c3B_eu_coord cfg n e₁ = c3B_eu_coord cfg n e₂ ∧ c3B_ev_coord cfg n e₁ = c3B_ev_coord cfg n e₂) ∨
         (c3B_eu_coord cfg n e₁ = c3B_ev_coord cfg n e₂ ∧ c3B_ev_coord cfg n e₁ = c3B_eu_coord cfg n e₂)) :
    e₁ = e₂ := by
  have h1 := lauEIdx_unidx (by omega : 1 ≤ n) e₁.isLt
  have h2 := lauEIdx_unidx (by omega : 1 ≤ n) e₂.isLt
  rcases h with ⟨_, hev⟩ | ⟨h12, h21⟩
  · unfold c3B_ev_coord at hev
    apply Fin.ext; rw [← h1.2.2.2.2, ← h2.2.2.2.2, hev]
  · exfalso
    have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
    have hst : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
    have hs1 := congrArg Prod.snd h12; have hs2 := congrArg Prod.snd h21
    unfold c3B_ev_coord at hs1 hs2
    have hc1 := c3B_eu_class cfg n hn_rH e₁
    have hc2 := c3B_eu_class cfg n hn_rH e₂
    dsimp only at hc1 hc2
    have h4mod : (2 * c3B_rH cfg - 2) % (2 * c3B_step cfg) ≠ 1 := by
      rw [hrH]
      have hrewrite : 2 * (cfg.qCuts * c3B_step cfg + 3) - 2 = 4 + cfg.qCuts * (2 * c3B_step cfg) := by
        have : 2 * (cfg.qCuts * c3B_step cfg) = cfg.qCuts * (2 * c3B_step cfg) := by ring
        omega
      rw [hrewrite, Nat.add_mul_mod_self_right]
      by_cases hs2' : c3B_step cfg = 2
      · rw [hs2']; decide
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hmod_ne : ∀ x y : ℕ, x + 1 = y → x % (2 * c3B_step cfg) = 1 → y % (2 * c3B_step cfg) ≠ 0 := by
      intro x y hxy hx hy; subst hxy
      rw [Nat.add_mod, hx, Nat.mod_eq_of_lt (by omega : 1 < 2 * c3B_step cfg), Nat.mod_eq_of_lt (by omega : 1 + 1 < 2 * c3B_step cfg)] at hy
      omega
    have hmod_2 : ∀ x : ℕ, x = 2 * c3B_step cfg → x % (2 * c3B_step cfg) = 0 := by
      intro x hx; rw [hx, Nat.mod_self]
    have hmod_1 : ∀ x : ℕ, x = 1 → x % (2 * c3B_step cfg) = 1 := by
      intro x hx; rw [hx, Nat.mod_eq_of_lt (by omega)]
    have hodd_ev : ∀ x : ℕ, x % (2 * c3B_step cfg) = 0 → (x + 1) % (2 * c3B_step cfg) = 1 := by
      intro x hx
      rw [Nat.add_mod, hx, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * c3B_step cfg), Nat.mod_eq_of_lt (by omega : 1 < 2 * c3B_step cfg)]
    rcases hc1 with a1 | ⟨a1, b1⟩ | ⟨a1, a1le, b1⟩ <;> rcases hc2 with a2 | ⟨a2, b2⟩ | ⟨a2, a2le, b2⟩
    · omega
    · rcases b2 with b2 | b2 | b2
      · omega
      · omega
      · have h0 := hmod_2 _ b2; omega
    · rcases b2 with b2 | b2
      · have h1m := hmod_1 _ (show (lauEUnidx (c3B_k cfg) n e₂.val).2 % (2 * c3B_step cfg) = 1 from a2)
        have : (lauEUnidx (c3B_k cfg) n e₁.val).2 % (2 * c3B_step cfg) = 0 := hs2 ▸ b2
        have hstep : (c3B_eu_coord cfg n e₁).2 + 1 = (lauEUnidx (c3B_k cfg) n e₁).2 := a1
        rw [hs1] at hstep
        exact hmod_ne _ _ hstep a2 this
      · have heq : (lauEUnidx (c3B_k cfg) n e₁.val).2 = 2 * c3B_rH cfg - 1 := by rw [hs2, b2]
        have : (lauEUnidx (c3B_k cfg) n e₁.val).2 - 1 = (c3B_eu_coord cfg n e₁).2 := by omega
        have heq2 : (lauEUnidx (c3B_k cfg) n e₂.val).2 = 2 * c3B_rH cfg - 2 := by rw [← hs1]; omega
        rw [heq2] at a2; exact h4mod a2
    · rcases b1 with b1 | b1 | b1
      · omega
      · omega
      · have h0 := hmod_2 _ b1; omega
    · rcases b1 with b1 | b1 | b1 <;> rcases b2 with b2 | b2 | b2 <;> omega
    · rcases b1 with b1 | b1 | b1
      · omega
      · omega
      · have h0 : (lauEUnidx (c3B_k cfg) n e₂.val).2 % (2 * c3B_step cfg) = 0 := hmod_2 _ (hs1.symm.trans b1)
        omega
    · rcases b1 with b1 | b1
      · have : (lauEUnidx (c3B_k cfg) n e₂.val).2 % (2 * c3B_step cfg) = 0 := hs1 ▸ b1
        have hstep : (c3B_eu_coord cfg n e₂).2 + 1 = (lauEUnidx (c3B_k cfg) n e₂).2 := a2
        rw [← hs2] at hstep
        exact hmod_ne _ _ hstep a1 this
      · have heq : (lauEUnidx (c3B_k cfg) n e₂.val).2 = 2 * c3B_rH cfg - 1 := by rw [← hs1, b1]
        have heq1 : (lauEUnidx (c3B_k cfg) n e₁.val).2 = 2 * c3B_rH cfg - 2 := by rw [hs2]; omega
        rw [heq1] at a1; exact h4mod a1
    · rcases b2 with b2 | b2 | b2
      · omega
      · omega
      · have h0 : (lauEUnidx (c3B_k cfg) n e₁.val).2 % (2 * c3B_step cfg) = 0 := hmod_2 _ (hs2.trans b2)
        omega
    · rcases b1 with b1 | b1
      · have : (lauEUnidx (c3B_k cfg) n e₂.val).2 % (2 * c3B_step cfg) = 0 := hs1 ▸ b1
        omega
      · omega

/-- Terminal permutation on `Fin (lauVertCount k n 0)`. -/
private def c3BTermFun {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (v : Fin (lauVertCount (c3B_k cfg) n 0)) : Fin (lauVertCount (c3B_k cfg) n 0) :=
  let ip := lauUnidx (c3B_k cfg) n 0 v.val
  if _hp : ip.2 = 2 * n - 1 then
    let hv := (lauIdx_unidx hn (Nat.zero_le _) v.isLt).1
    let hb := c3TermPerm_bounds (c3B_mode_bound cfg) hv.1 hv.2.1
    mkLauV hn (Nat.zero_le _) (c3TermPerm cfg.mode ip.1) (2 * n - 1) (c3B_vp cfg n _ _ hb.1 hb.2.1 (by omega) le_rfl)
  else v

private def c3BTermInv {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (v : Fin (lauVertCount (c3B_k cfg) n 0)) : Fin (lauVertCount (c3B_k cfg) n 0) :=
  let ip := lauUnidx (c3B_k cfg) n 0 v.val
  if _hp : ip.2 = 2 * n - 1 then
    let hv := (lauIdx_unidx hn (Nat.zero_le _) v.isLt).1
    let hb := c3TermPerm_bounds (c3B_mode_bound cfg) hv.1 hv.2.1
    mkLauV hn (Nat.zero_le _) (c3TermPermInv cfg.mode ip.1) (2 * n - 1) (c3B_vp cfg n _ _ hb.2.2.1 hb.2.2.2 (by omega) le_rfl)
  else v

private def c3BTermPerm {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n) :
    Equiv.Perm (Fin (lauVertCount (c3B_k cfg) n 0)) where
  toFun := c3BTermFun cfg n hn
  invFun := c3BTermInv cfg n hn
  left_inv v := by
    unfold c3BTermInv c3BTermFun; dsimp only
    by_cases hp : (lauUnidx (c3B_k cfg) n 0 v.val).2 = 2 * n - 1
    · rw [dite_eq_left hp]
      have hv := lauIdx_unidx hn (Nat.zero_le _) v.isLt
      have hb := c3TermPerm_bounds (c3B_mode_bound cfg) hv.1.1 hv.1.2.1
      have hvp := c3B_vp cfg n (c3TermPerm cfg.mode (lauUnidx (c3B_k cfg) n 0 v.val).1) (2 * n - 1) hb.1 hb.2.1 (by omega) le_rfl
      have hu : lauUnidx (c3B_k cfg) n 0 (mkLauV hn (Nat.zero_le _) _ _ hvp).val =
          (c3TermPerm cfg.mode (lauUnidx (c3B_k cfg) n 0 v.val).1, 2 * n - 1) :=
        lauUnidx_idx hn (Nat.zero_le _) hvp
      simp only [hu, dite_true, (c3TermPerm_inv).1]
      apply Fin.ext
      change lauIdx (c3B_k cfg) n 0 (lauUnidx (c3B_k cfg) n 0 v.val).1 (2 * n - 1) = v.val
      rw [← hp]; exact hv.2
    · rw [dite_eq_right hp, dite_eq_right hp]
  right_inv v := by
    unfold c3BTermInv c3BTermFun; dsimp only
    by_cases hp : (lauUnidx (c3B_k cfg) n 0 v.val).2 = 2 * n - 1
    · rw [dite_eq_left hp]
      have hv := lauIdx_unidx hn (Nat.zero_le _) v.isLt
      have hb := c3TermPerm_bounds (c3B_mode_bound cfg) hv.1.1 hv.1.2.1
      have hvp := c3B_vp cfg n (c3TermPermInv cfg.mode (lauUnidx (c3B_k cfg) n 0 v.val).1) (2 * n - 1) hb.2.2.1 hb.2.2.2 (by omega) le_rfl
      have hu : lauUnidx (c3B_k cfg) n 0 (mkLauV hn (Nat.zero_le _) _ _ hvp).val =
          (c3TermPermInv cfg.mode (lauUnidx (c3B_k cfg) n 0 v.val).1, 2 * n - 1) :=
        lauUnidx_idx hn (Nat.zero_le _) hvp
      simp only [hu, dite_true, (c3TermPerm_inv).2]
      apply Fin.ext
      change lauIdx (c3B_k cfg) n 0 (lauUnidx (c3B_k cfg) n 0 v.val).1 (2 * n - 1) = v.val
      rw [← hp]; exact hv.2
    · rw [dite_eq_right hp, dite_eq_right hp]

private theorem c3BTermPerm_at_term {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg) :
    let hb := c3TermPerm_bounds (c3B_mode_bound cfg) hi1 hi2
    c3BTermPerm cfg n hn (mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl)) =
    mkLauV hn (Nat.zero_le _) (c3TermPerm cfg.mode i) (2 * n - 1) (c3B_vp cfg n _ _ hb.1 hb.2.1 (by omega) le_rfl) := by
  dsimp only [c3BTermPerm, c3BTermFun, Equiv.coe_fn_mk]
  have hvp := c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl
  have hu : lauUnidx (c3B_k cfg) n 0 (mkLauV hn (Nat.zero_le _) i (2 * n - 1) hvp).val = (i, 2 * n - 1) :=
    lauUnidx_idx hn (Nat.zero_le _) hvp
  simp only [hu, dite_true]

private theorem c3BTermPerm_of_lt {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (v : Fin (lauVertCount (c3B_k cfg) n 0))
    (hlt : (lauUnidx (c3B_k cfg) n 0 v.val).2 < 2 * n - 1) :
    c3BTermPerm cfg n hn v = v := by
  dsimp only [c3BTermPerm, c3BTermFun, Equiv.coe_fn_mk]
  rw [dite_eq_right (by omega)]

theorem c3BEven_sb {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (a j : ℕ) (hj : j ≤ c3B_k cfg) :
    let ps := c3EvenIter (c3B_k cfg) (c3B_d cfg) j (cfg.pCut, (a + 1) * c3B_step cfg)
    1 ≤ ps.1 ∧ ps.1 ≤ c3B_k cfg ∧
    (a + 1) * c3B_step cfg - c3B_d cfg ≤ ps.2 ∧
    ps.2 ≤ (a + 1) * c3B_step cfg ∧
    ps.2 * c3B_k cfg + ps.1 + j * c3B_d cfg = ((a + 1) * c3B_step cfg) * c3B_k cfg + cfg.pCut := by
  have hsb := c3EvenIter_step_bounds (m := cfg.m) (p₀ := cfg.pCut) (s₀ := (a + 1) * c3B_step cfg) (j := j)
    cfg.hpCut_lo cfg.hpCut_hi (by
      have : 1 * c3B_step cfg ≤ (a + 1) * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
      unfold c3B_step at this ⊢; omega) (by unfold c3B_k at hj; omega)
  exact hsb

theorem c3BEven_vp {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (a : ℕ) (ha : a < cfg.qCuts) (j : Fin (c3B_k cfg)) :
    let ps := c3EvenIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.pCut, (a + 1) * c3B_step cfg)
    LauVertProp (c3B_k cfg) n 0 (ps.1, 2 * ps.2) := by
  have hsb := c3BEven_sb cfg a j.val (Nat.le_of_lt j.isLt)
  have hle : (a + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hst : (a + 1) * c3B_step cfg ≥ 2 * c3B_d cfg := by
    have : 1 * c3B_step cfg ≤ (a + 1) * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    have hst_eq : c3B_step cfg = 2 * c3B_d cfg := by unfold c3B_step c3B_d; ring
    have : 1 * c3B_step cfg ≤ (a + 1) * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpos : 1 ≤ (c3EvenIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.pCut, (a + 1) * c3B_step cfg)).2 := by
    have h1 := hsb.2.2.1; have hd_pos : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
    omega
  exact c3B_vp cfg n _ _ hsb.1 hsb.2.1 (by omega) (by omega)

/-- Even cycle `a` (`0 ≤ a < qCuts`) on `pos = 2*s`. -/
def c3BEvenVert {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (a : ℕ) (ha : a < cfg.qCuts) (j : Fin (c3B_k cfg)) :
    Fin (lauVertCount (c3B_k cfg) n 0) :=
  let ps := c3EvenIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.pCut, (a + 1) * c3B_step cfg)
  mkLauV hn (Nat.zero_le _) ps.1 (2 * ps.2) (c3BEven_vp cfg n hn_rH a ha j)

def c3BEvenCycle {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (a : Fin cfg.qCuts) :
    List (Fin (lauVertCount (c3B_k cfg) n 0)) :=
  List.ofFn (c3BEvenVert cfg n hn hn_rH a.val a.isLt)

theorem c3BEvenVert_unidx {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (a : ℕ) (ha : a < cfg.qCuts) (j : Fin (c3B_k cfg)) :
    let ps := c3EvenIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.pCut, (a + 1) * c3B_step cfg)
    lauUnidx (c3B_k cfg) n 0 (c3BEvenVert cfg n hn hn_rH a ha j).val = (ps.1, 2 * ps.2) := by
  unfold c3BEvenVert
  exact lauUnidx_idx hn (Nat.zero_le _) (c3BEven_vp cfg n hn_rH a ha j)

private theorem c3BEvenCycle_nodup {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (a : Fin cfg.qCuts) :
    (c3BEvenCycle cfg n hn hn_rH a).Nodup := by
  unfold c3BEvenCycle
  rw [List.nodup_ofFn]
  intro j₁ j₂ heq
  have hu := congrArg (lauUnidx (c3B_k cfg) n 0) (congrArg Fin.val heq)
  rw [c3BEvenVert_unidx, c3BEvenVert_unidx] at hu
  have hu' := Prod.mk.inj hu
  have hpe : c3EvenIter (c3B_k cfg) (c3B_d cfg) j₁.val (cfg.pCut, (a.val + 1) * c3B_step cfg) =
      c3EvenIter (c3B_k cfg) (c3B_d cfg) j₂.val (cfg.pCut, (a.val + 1) * c3B_step cfg) :=
    Prod.ext hu'.1 (by omega)
  exact Fin.ext (c3EvenIter_inj (m := cfg.m) (p₀ := cfg.pCut) (s₀ := (a.val + 1) * c3B_step cfg)
    cfg.hpCut_lo cfg.hpCut_hi (by
      have : 1 * c3B_step cfg ≤ (a.val + 1) * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
      unfold c3B_step at this ⊢; omega)
    (by have := j₁.isLt; dsimp only [c3B_k] at this; omega)
    (by have := j₂.isLt; dsimp only [c3B_k] at this; omega) hpe)

def c3BEvenList {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) : List (List (Fin (lauVertCount (c3B_k cfg) n 0))) :=
  List.ofFn (c3BEvenCycle cfg n hn hn_rH)

private theorem c3BEvenList_disj {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) :
    (c3BEvenList cfg n hn hn_rH).Pairwise (fun A B => ∀ x, x ∈ A → x ∉ B) := by
  unfold c3BEvenList
  rw [List.pairwise_ofFn]
  intro a₁ a₂ hlt x hx1 hx2
  rw [c3BEvenCycle, List.mem_ofFn] at hx1 hx2
  obtain ⟨j₁, rfl⟩ := hx1
  obtain ⟨j₂, heq⟩ := hx2
  have hu := congrArg (lauUnidx (c3B_k cfg) n 0) (congrArg Fin.val heq)
  rw [c3BEvenVert_unidx, c3BEvenVert_unidx] at hu
  have hs : (c3EvenIter (c3B_k cfg) (c3B_d cfg) j₁.val (cfg.pCut, (a₁.val + 1) * c3B_step cfg)).2 =
      (c3EvenIter (c3B_k cfg) (c3B_d cfg) j₂.val (cfg.pCut, (a₂.val + 1) * c3B_step cfg)).2 := by
    have := (Prod.mk.inj hu).2; omega
  have h1 := (c3BEven_sb cfg a₁.val j₁.val (Nat.le_of_lt j₁.isLt)).2.2.2.1
  have h2 := (c3BEven_sb cfg a₂.val j₂.val (Nat.le_of_lt j₂.isLt)).2.2.1
  have hgap : (a₁.val + 1) * c3B_step cfg + c3B_step cfg ≤ (a₂.val + 1) * c3B_step cfg := by
    calc (a₁.val + 1) * c3B_step cfg + c3B_step cfg
        = (a₁.val + 2) * c3B_step cfg := by ring
      _ ≤ (a₂.val + 1) * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
  have hst : c3B_step cfg = 2 * c3B_d cfg := by unfold c3B_step c3B_d; ring
  have hd_pos : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
  omega

private def c3BEvenPerm {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) : Equiv.Perm (Fin (lauVertCount (c3B_k cfg) n 0)) :=
  cyclesShift (c3BEvenList cfg n hn hn_rH)

private theorem c3BEvenPerm_not_mem {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n) (v : Fin (lauVertCount (c3B_k cfg) n 0))
    (h : (lauUnidx (c3B_k cfg) n 0 v.val).2 % 2 = 1 ∨
         2 * (cfg.qCuts * c3B_step cfg) < (lauUnidx (c3B_k cfg) n 0 v.val).2) :
    c3BEvenPerm cfg n hn hn_rH v = v := by
  apply cyclesShift_not_mem
  intro L hL hv
  rw [c3BEvenList, List.mem_ofFn] at hL
  obtain ⟨a, rfl⟩ := hL
  rw [c3BEvenCycle, List.mem_ofFn] at hv
  obtain ⟨j, heq⟩ := hv
  have hu := congrArg (lauUnidx (c3B_k cfg) n 0) (congrArg Fin.val heq)
  rw [c3BEvenVert_unidx] at hu
  have h1 := c3BEven_sb cfg a.val j.val (Nat.le_of_lt j.isLt)
  have hle : (a.val + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
  have hs := congrArg Prod.snd hu; dsimp only at hs
  omega

theorem c3BOdd_vp {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (j : Fin cfg.oddLen) :
    let ps := c3OddIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.hubPath, c3B_rH cfg)
    LauVertProp (c3B_k cfg) n 0 (ps.1, 2 * ps.2 - 1) := by
  have hd1 : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
  have hdk : c3B_d cfg < c3B_k cfg := by dsimp only [c3B_k]; unfold c3B_d; omega
  have hb := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j.val
  have hsu := c3OddIter_s_le (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j.val
  have hq : j.val / c3B_k cfg ≤ cfg.oddLen / c3B_k cfg := Nat.div_le_div_right (by omega)
  have hmul : (j.val / c3B_k cfg + 2) * c3B_d cfg ≤ (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg :=
    Nat.mul_le_mul_right _ (by omega)
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  exact c3B_vp cfg n _ _ hb.1 hb.2.1 (by omega) (by omega)

/-- Odd loop of length `oddLen` starting at `(hubPath, rH)` on `pos = 2*s - 1`. -/
def c3BOddVert {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (j : Fin cfg.oddLen) : Fin (lauVertCount (c3B_k cfg) n 0) :=
  let ps := c3OddIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.hubPath, c3B_rH cfg)
  mkLauV hn (Nat.zero_le _) ps.1 (2 * ps.2 - 1) (c3BOdd_vp cfg n hn_odd j)

theorem c3BOddVert_unidx {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) (j : Fin cfg.oddLen) :
    let ps := c3OddIter (c3B_k cfg) (c3B_d cfg) j.val (cfg.hubPath, c3B_rH cfg)
    lauUnidx (c3B_k cfg) n 0 (c3BOddVert cfg n hn hn_odd j).val = (ps.1, 2 * ps.2 - 1) := by
  unfold c3BOddVert
  exact lauUnidx_idx hn (Nat.zero_le _) (c3BOdd_vp cfg n hn_odd j)

def c3BOddList {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) :
    List (Fin (lauVertCount (c3B_k cfg) n 0)) :=
  if cfg.oddLen ≤ 1 then [] else List.ofFn (c3BOddVert cfg n hn hn_odd)

private theorem c3BOddList_nodup {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) :
    (c3BOddList cfg n hn hn_odd).Nodup := by
  unfold c3BOddList
  split_ifs
  · exact List.nodup_nil
  · rw [List.nodup_ofFn]
    intro j₁ j₂ heq
    have hu := congrArg (lauUnidx (c3B_k cfg) n 0) (congrArg Fin.val heq)
    rw [c3BOddVert_unidx, c3BOddVert_unidx] at hu
    have hd1 : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
    have hdk : c3B_d cfg < c3B_k cfg := by dsimp only [c3B_k]; unfold c3B_d; omega
    have hb1 := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j₁.val
    have hb2 := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j₂.val
    have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
    have hu' := Prod.mk.inj hu
    have hpe : c3OddIter (c3B_k cfg) (c3B_d cfg) j₁.val (cfg.hubPath, c3B_rH cfg) =
        c3OddIter (c3B_k cfg) (c3B_d cfg) j₂.val (cfg.hubPath, c3B_rH cfg) :=
      Prod.ext hu'.1 (by omega)
    exact Fin.ext (c3OddIter_inj hd1 hdk hpe)

private def c3BOddPerm {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) :
    Equiv.Perm (Fin (lauVertCount (c3B_k cfg) n 0)) :=
  cycleShift (c3BOddList cfg n hn hn_odd)

private theorem c3BOddPerm_not_mem {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (v : Fin (lauVertCount (c3B_k cfg) n 0))
    (h : (lauUnidx (c3B_k cfg) n 0 v.val).2 % 2 = 0 ∨
         (lauUnidx (c3B_k cfg) n 0 v.val).2 < 2 * c3B_rH cfg - 1 ∨
         (lauUnidx (c3B_k cfg) n 0 v.val).2 = 2 * n - 1) :
    c3BOddPerm cfg n hn hn_odd v = v := by
  apply cycleShift_not_mem
  unfold c3BOddList
  split_ifs
  · simp
  · intro hv
    rw [List.mem_ofFn] at hv
    obtain ⟨j, heq⟩ := hv
    have hu := congrArg (lauUnidx (c3B_k cfg) n 0) (congrArg Fin.val heq)
    rw [c3BOddVert_unidx] at hu
    have hd1 : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
    have hdk : c3B_d cfg < c3B_k cfg := by dsimp only [c3B_k]; unfold c3B_d; omega
    have hb := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j.val
    have hsu := c3OddIter_s_le (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j.val
    have hq : j.val / c3B_k cfg ≤ cfg.oddLen / c3B_k cfg := Nat.div_le_div_right (by omega)
    have hmul : (j.val / c3B_k cfg + 2) * c3B_d cfg ≤ (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg :=
      Nat.mul_le_mul_right _ (by omega)
    have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
    have hs := congrArg Prod.snd hu; dsimp only at hs
    omega

def c3BSigma {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) :
    Equiv.Perm (Fin (lauVertCount (c3B_k cfg) n 0)) :=
  c3BTermPerm cfg n hn * (c3BEvenPerm cfg n hn hn_rH * c3BOddPerm cfg n hn hn_odd)

theorem c3BSigma_term {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ c3B_k cfg) :
    let hb := c3TermPerm_bounds (c3B_mode_bound cfg) hi1 hi2
    c3BSigma cfg n hn hn_rH hn_odd
      (mkLauV hn (Nat.zero_le _) i (2 * n - 1) (c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl)) =
    mkLauV hn (Nat.zero_le _) (c3TermPerm cfg.mode i) (2 * n - 1) (c3B_vp cfg n _ _ hb.1 hb.2.1 (by omega) le_rfl) := by
  change c3BTermPerm cfg n hn (c3BEvenPerm cfg n hn hn_rH (c3BOddPerm cfg n hn hn_odd _)) = _
  have hvp := c3B_vp cfg n i (2 * n - 1) hi1 hi2 (by omega) le_rfl
  have hu : lauUnidx (c3B_k cfg) n 0 (mkLauV hn (Nat.zero_le _) i (2 * n - 1) hvp).val = (i, 2 * n - 1) :=
    lauUnidx_idx hn (Nat.zero_le _) hvp
  rw [c3BOddPerm_not_mem cfg n hn hn_odd _ (Or.inr (Or.inr (by rw [hu])))]
  rw [c3BEvenPerm_not_mem cfg n hn hn_rH _ (Or.inl (by rw [hu]; dsimp only; omega))]
  exact c3BTermPerm_at_term cfg n hn i hi1 hi2

theorem c3BSigma_even {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (v : Fin (lauVertCount (c3B_k cfg) n 0))
    (hev : (lauUnidx (c3B_k cfg) n 0 v.val).2 % 2 = 0) :
    c3BSigma cfg n hn hn_rH hn_odd v = c3BEvenPerm cfg n hn hn_rH v := by
  change c3BTermPerm cfg n hn (c3BEvenPerm cfg n hn hn_rH (c3BOddPerm cfg n hn hn_odd v)) = _
  rw [c3BOddPerm_not_mem cfg n hn hn_odd v (Or.inl hev)]
  apply c3BTermPerm_of_lt
  by_cases hmem : ∃ L ∈ c3BEvenList cfg n hn hn_rH, v ∈ L
  · obtain ⟨L, hL, hvL⟩ := hmem
    have hres : c3BEvenPerm cfg n hn hn_rH v ∈ L := by
      rw [c3BEvenPerm, cyclesShift_apply_of_mem
        (fun M hM => by rw [c3BEvenList, List.mem_ofFn] at hM; obtain ⟨a, rfl⟩ := hM; exact c3BEvenCycle_nodup _ _ _ _ _)
        (c3BEvenList_disj cfg n hn hn_rH) hL hvL]
      exact cycleShift_mem hvL
    rw [c3BEvenList, List.mem_ofFn] at hL; obtain ⟨a, rfl⟩ := hL
    rw [c3BEvenCycle, List.mem_ofFn] at hres; obtain ⟨j, heq⟩ := hres
    rw [← heq, c3BEvenVert_unidx]
    have h1 := c3BEven_sb cfg a.val j.val (Nat.le_of_lt j.isLt)
    have hle : (a.val + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
    dsimp only; omega
  · push Not at hmem
    rw [c3BEvenPerm, cyclesShift_not_mem hmem]
    have := (lauIdx_unidx hn (Nat.zero_le _) v.isLt).1
    have hp_le : (lauUnidx (c3B_k cfg) n 0 v.val).2 ≤ 2 * n - 1 := by
      have hp := this.2.2.2; split_ifs at hp <;> omega
    omega

theorem c3BSigma_odd {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (v : Fin (lauVertCount (c3B_k cfg) n 0))
    (hodd : (lauUnidx (c3B_k cfg) n 0 v.val).2 % 2 = 1)
    (hlt : (lauUnidx (c3B_k cfg) n 0 v.val).2 < 2 * n - 1) :
    c3BSigma cfg n hn hn_rH hn_odd v = c3BOddPerm cfg n hn hn_odd v := by
  change c3BTermPerm cfg n hn (c3BEvenPerm cfg n hn hn_rH (c3BOddPerm cfg n hn hn_odd v)) = _
  have hres_prop : (lauUnidx (c3B_k cfg) n 0 (c3BOddPerm cfg n hn hn_odd v).val).2 % 2 = 1 ∧
      (lauUnidx (c3B_k cfg) n 0 (c3BOddPerm cfg n hn hn_odd v).val).2 < 2 * n - 1 := by
    by_cases hv : v ∈ c3BOddList cfg n hn hn_odd
    · have hmem : c3BOddPerm cfg n hn hn_odd v ∈ c3BOddList cfg n hn hn_odd := cycleShift_mem hv
      unfold c3BOddList at hmem; split_ifs at hmem
      · cases hmem
      · rw [List.mem_ofFn] at hmem; obtain ⟨j, heq⟩ := hmem
        rw [← heq, c3BOddVert_unidx]
        have hd1 : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
        have hdk : c3B_d cfg < c3B_k cfg := by dsimp only [c3B_k]; unfold c3B_d; omega
        have hb := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j.val
        have hsu := c3OddIter_s_le (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j.val
        have hq : j.val / c3B_k cfg ≤ cfg.oddLen / c3B_k cfg := Nat.div_le_div_right (by omega)
        have hmul : (j.val / c3B_k cfg + 2) * c3B_d cfg ≤ (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg :=
          Nat.mul_le_mul_right _ (by omega)
        have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
        dsimp only; omega
    · rw [c3BOddPerm, cycleShift_not_mem hv]; exact ⟨hodd, hlt⟩
  rw [c3BEvenPerm_not_mem cfg n hn hn_rH _ (Or.inl hres_prop.1)]
  exact c3BTermPerm_of_lt cfg n hn _ hres_prop.2

abbrev c3BG {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n) :
    ExplicitGraph (lauVertCount (c3B_k cfg) n 0) (lauEdgeCount (c3B_k cfg) n) :=
  lauBuildGraph hn (Nat.zero_le _)
    (c3B_eu_coord cfg n) (c3B_ev_coord cfg n)
    (c3B_heu_prop cfg n hn_rH) (c3B_hev_prop cfg n hn)
    (c3B_hne_coord cfg n hn_rH) (c3B_hinj_coord cfg n hn_rH)
    (c3BSigma cfg n hn hn_rH hn_odd)

theorem c3BG_hv_eq {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (v : Fin (lauVertCount (c3B_k cfg) n 0)) (p pos : ℕ)
    (hp : LauVertProp (c3B_k cfg) n 0 (p, pos))
    (hσ : c3BSigma cfg n hn hn_rH hn_odd v = mkLauV hn (Nat.zero_le _) p pos hp) :
    (c3BG cfg n hn hn_rH hn_odd).hv v = lauVLab (c3B_k cfg) n p pos := by
  change lauVLab (c3B_k cfg) n
    (lauUnidx (c3B_k cfg) n 0 (c3BSigma cfg n hn hn_rH hn_odd v).val).1
    (lauUnidx (c3B_k cfg) n 0 (c3BSigma cfg n hn hn_rH hn_odd v).val).2 = _
  rw [hσ]
  change lauVLab (c3B_k cfg) n
    (lauUnidx (c3B_k cfg) n 0 (lauIdx (c3B_k cfg) n 0 p pos)).1
    (lauUnidx (c3B_k cfg) n 0 (lauIdx (c3B_k cfg) n 0 p pos)).2 = _
  rw [lauUnidx_idx hn (Nat.zero_le _) hp]

theorem c3B_k_add_1 {c ℓ : ℕ} (cfg : C3BCfg c ℓ) :
    c3B_k cfg + 1 = 2 * c3B_step cfg := by dsimp only [c3B_k]; unfold c3B_step; ring

theorem c3B_k_ge_3 {c ℓ : ℕ} (cfg : C3BCfg c ℓ) : 3 ≤ c3B_k cfg := by dsimp only [c3B_k]; omega
theorem c3B_step_ge_2 {c ℓ : ℕ} (cfg : C3BCfg c ℓ) : 2 ≤ c3B_step cfg := by unfold c3B_step; omega
theorem c3B_d_ge_1 {c ℓ : ℕ} (cfg : C3BCfg c ℓ) : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
theorem c3B_d_lt_k {c ℓ : ℕ} (cfg : C3BCfg c ℓ) : c3B_d cfg < c3B_k cfg := by dsimp only [c3B_k]; unfold c3B_d; omega

theorem c3B_W3_eq {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 1 ≤ n) :
    lauW2 (c3B_k cfg) n - c3B_step cfg = lauW1 (c3B_k cfg) n + c3B_step cfg := by
  have h := lauW2_eq_W1_add (c3B_k cfg) n hn
  have hk := c3B_k_add_1 cfg
  omega


/-! ### Membership in even / odd loops and exact `σ` values -/

private theorem c3B_even_sigma_at {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (a : Fin cfg.qCuts) (j : ℕ) (hj : j < c3B_k cfg) :
    let jp := if j = 0 then c3B_k cfg - 1 else j - 1
    c3BSigma cfg n hn hn_rH hn_odd (c3BEvenVert cfg n hn hn_rH a.val a.isLt ⟨j, hj⟩) =
    c3BEvenVert cfg n hn hn_rH a.val a.isLt ⟨jp, by dsimp only [jp, c3B_k] at hj ⊢; split_ifs <;> omega⟩ := by
  dsimp only
  have hu := c3BEvenVert_unidx cfg n hn hn_rH a.val a.isLt ⟨j, hj⟩
  rw [c3BSigma_even cfg n hn hn_rH hn_odd _ (by rw [hu]; dsimp only; omega)]
  have hnd : ∀ L ∈ c3BEvenList cfg n hn hn_rH, L.Nodup := fun L hL => by
    rw [c3BEvenList, List.mem_ofFn] at hL; obtain ⟨b, rfl⟩ := hL; exact c3BEvenCycle_nodup _ _ _ _ b
  have hL : c3BEvenCycle cfg n hn hn_rH a ∈ c3BEvenList cfg n hn hn_rH := by
    rw [c3BEvenList, List.mem_ofFn]; exact ⟨a, rfl⟩
  let jp := if j = 0 then c3B_k cfg - 1 else j - 1
  have hjp : jp < c3B_k cfg := by dsimp only [jp, c3B_k] at hj ⊢; split_ifs <;> omega
  have hlen : (c3BEvenCycle cfg n hn hn_rH a).length = c3B_k cfg := by simp [c3BEvenCycle]
  have hget := cyclesShift_get_elem hnd (c3BEvenList_disj cfg n hn hn_rH) hL jp (by rw [hlen]; exact hjp)
  have hmod_eq : (jp + 1) % (c3BEvenCycle cfg n hn hn_rH a).length = j := by
    rw [hlen]; dsimp [jp]
    split_ifs with hz
    · subst hz; dsimp only [c3B_k]; rw [show 4 * cfg.m + 2 + 1 = 4 * cfg.m + 3 by omega, Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]
  have h1 : (c3BEvenCycle cfg n hn hn_rH a)[(jp + 1) % (c3BEvenCycle cfg n hn hn_rH a).length]'(Nat.mod_lt _ (by omega)) =
      c3BEvenVert cfg n hn hn_rH a.val a.isLt ⟨j, hj⟩ := by
    simp only [c3BEvenCycle, List.getElem_ofFn]; congr 1; apply Fin.ext; simpa [hlen] using hmod_eq
  have h2 : (c3BEvenCycle cfg n hn hn_rH a)[jp]'(by rw [hlen]; exact hjp) =
      c3BEvenVert cfg n hn hn_rH a.val a.isLt ⟨jp, hjp⟩ := by
    simp only [c3BEvenCycle, List.getElem_ofFn]
  rw [h1, h2] at hget
  exact hget

private theorem c3B_odd_sigma_at {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (j : ℕ) (hj : j < cfg.oddLen) :
    let jp := if j = 0 then cfg.oddLen - 1 else j - 1
    c3BSigma cfg n hn hn_rH hn_odd (c3BOddVert cfg n hn hn_odd ⟨j, hj⟩) =
    c3BOddVert cfg n hn hn_odd ⟨jp, by have := cfg.hoddLen_pos; dsimp [jp]; split_ifs <;> omega⟩ := by
  dsimp only
  have hu := c3BOddVert_unidx cfg n hn hn_odd ⟨j, hj⟩
  have hd1 : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
  have hdk : c3B_d cfg < c3B_k cfg := by dsimp only [c3B_k]; unfold c3B_d; omega
  have hb := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j
  have hsu := c3OddIter_s_le (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j
  have hq : j / c3B_k cfg ≤ cfg.oddLen / c3B_k cfg := Nat.div_le_div_right (by omega)
  have hmul : (j / c3B_k cfg + 2) * c3B_d cfg ≤ (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg :=
    Nat.mul_le_mul_right _ (by omega)
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  rw [c3BSigma_odd cfg n hn hn_rH hn_odd _ (by rw [hu]; dsimp only; omega) (by rw [hu]; dsimp only; omega)]
  by_cases h1 : cfg.oddLen ≤ 1
  · have hlen1 : cfg.oddLen = 1 := by have := cfg.hoddLen_pos; omega
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [c3BOddPerm, c3BOddList, ite_true, hlen1, Nat.sub_self]
    exact cycleShift_not_mem (by simp)
  · let jp := if j = 0 then cfg.oddLen - 1 else j - 1
    have hjp : jp < cfg.oddLen := by have := cfg.hoddLen_pos; dsimp [jp]; split_ifs <;> omega
    have hlen : (c3BOddList cfg n hn hn_odd).length = cfg.oddLen := by
      unfold c3BOddList; simp [h1]
    have hget := cycleShift_get (c3BOddList_nodup cfg n hn hn_odd) jp (by rw [hlen]; exact hjp)
    have hmod_eq : (jp + 1) % (c3BOddList cfg n hn hn_odd).length = j := by
      rw [hlen]; dsimp [jp]
      split_ifs with hz
      · subst hz; rw [Nat.sub_add_cancel cfg.hoddLen_pos, Nat.mod_self]
      · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]
    have he1 : (c3BOddList cfg n hn hn_odd)[(jp + 1) % (c3BOddList cfg n hn hn_odd).length]'(Nat.mod_lt _ (by omega)) =
        c3BOddVert cfg n hn hn_odd ⟨j, hj⟩ := by
      simp only [c3BOddList, h1, ite_false, List.getElem_ofFn]; congr 1; apply Fin.ext; simpa [hlen] using hmod_eq
    have he2 : (c3BOddList cfg n hn hn_odd)[jp]'(by rw [hlen]; exact hjp) =
        c3BOddVert cfg n hn hn_odd ⟨jp, hjp⟩ := by
      unfold c3BOddList; simp [h1]
    rw [he1, he2] at hget
    exact hget

/-- Characterize `c3B_even_hv` value. -/
theorem c3BG_hv_even_loop {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (a : Fin cfg.qCuts) (j : ℕ) (hj : j < c3B_k cfg) :
    let ps := c3EvenIter (c3B_k cfg) (c3B_d cfg) j (cfg.pCut, (a.val + 1) * c3B_step cfg)
    (c3BG cfg n hn hn_rH hn_odd).hv (c3BEvenVert cfg n hn hn_rH a.val a.isLt ⟨j, hj⟩) +
    (lauELab (c3B_k cfg) n ps.1 (2 * ps.2) + lauELab (c3B_k cfg) n ps.1 (2 * ps.2 + 1)) =
    if j = 0 then lauW2 (c3B_k cfg) n + (c3B_k cfg - 1) * c3B_step cfg
    else lauW2 (c3B_k cfg) n - c3B_step cfg := by
  dsimp only
  let jp := if j = 0 then c3B_k cfg - 1 else j - 1
  have hjp : jp < c3B_k cfg := by dsimp only [jp, c3B_k] at hj ⊢; split_ifs <;> omega
  have hσ := c3B_even_sigma_at cfg n hn hn_rH hn_odd a j hj
  have hhv := c3BG_hv_eq cfg n hn hn_rH hn_odd _ _ _ (c3BEven_vp cfg n hn_rH a.val a.isLt ⟨jp, hjp⟩) hσ
  rw [hhv]
  have hsb := c3BEven_sb cfg a.val j (Nat.le_of_lt hj)
  have hsp := c3BEven_sb cfg a.val jp (Nat.le_of_lt hjp)
  have hst_eq : c3B_step cfg = 2 * c3B_d cfg := by unfold c3B_step c3B_d; ring
  have hle : (a.val + 1) * c3B_step cfg ≤ cfg.qCuts * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hpos_j : 1 ≤ (c3EvenIter (c3B_k cfg) (c3B_d cfg) j (cfg.pCut, (a.val + 1) * c3B_step cfg)).2 := by
    have : 1 * c3B_step cfg ≤ (a.val + 1) * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    have h1 := hsb.2.2.1; have hd_pos := c3B_d_ge_1 cfg; omega
  have hpos_jp : 1 ≤ (c3EvenIter (c3B_k cfg) (c3B_d cfg) jp (cfg.pCut, (a.val + 1) * c3B_step cfg)).2 := by
    have : 1 * c3B_step cfg ≤ (a.val + 1) * c3B_step cfg := Nat.mul_le_mul_right _ (by omega)
    have h1 := hsp.2.2.1; have hd_pos := c3B_d_ge_1 cfg; omega
  have hv_j := lauVLab_even (c3B_k cfg) n
    (c3EvenIter (c3B_k cfg) (c3B_d cfg) j (cfg.pCut, (a.val + 1) * c3B_step cfg)).1
    (c3EvenIter (c3B_k cfg) (c3B_d cfg) j (cfg.pCut, (a.val + 1) * c3B_step cfg)).2 hpos_j (by omega)
  have hv_jp := lauVLab_even (c3B_k cfg) n
    (c3EvenIter (c3B_k cfg) (c3B_d cfg) jp (cfg.pCut, (a.val + 1) * c3B_step cfg)).1
    (c3EvenIter (c3B_k cfg) (c3B_d cfg) jp (cfg.pCut, (a.val + 1) * c3B_step cfg)).2 hpos_jp (by omega)
  have hw2 := lau_even_weight_eq (c3B_k cfg) n
    (c3EvenIter (c3B_k cfg) (c3B_d cfg) j (cfg.pCut, (a.val + 1) * c3B_step cfg)).1
    (c3EvenIter (c3B_k cfg) (c3B_d cfg) j (cfg.pCut, (a.val + 1) * c3B_step cfg)).2 hsb.1 hsb.2.1 hpos_j (by omega)
  have hpack_j := hsb.2.2.2.2
  have hpack_jp := hsp.2.2.2.2
  set p := (c3EvenIter (c3B_k cfg) (c3B_d cfg) j (cfg.pCut, (a.val + 1) * c3B_step cfg)).1
  set s := (c3EvenIter (c3B_k cfg) (c3B_d cfg) j (cfg.pCut, (a.val + 1) * c3B_step cfg)).2
  set pp := (c3EvenIter (c3B_k cfg) (c3B_d cfg) jp (cfg.pCut, (a.val + 1) * c3B_step cfg)).1
  set sp := (c3EvenIter (c3B_k cfg) (c3B_d cfg) jp (cfg.pCut, (a.val + 1) * c3B_step cfg)).2
  have hv_eq_sub : ∀ x y : ℕ, 1 ≤ x → x ≤ c3B_k cfg → 1 ≤ y → y ≤ n - 1 →
      lauVLab (c3B_k cfg) n x (2 * y) = (4 * n - 1) * c3B_k cfg + 2 - 2 * (y * c3B_k cfg + x) := by
    intro x y _ hx2 _ hy2
    rw [lauVLab_even _ _ _ _ ‹1 ≤ y› hy2]
    have hmul : (4 * n - 2 * y - 1) * c3B_k cfg + 2 * (y * c3B_k cfg) = (4 * n - 1) * c3B_k cfg := by
      have : (4 * n - 2 * y - 1) + 2 * y = 4 * n - 1 := by omega
      calc (4 * n - 2 * y - 1) * c3B_k cfg + 2 * (y * c3B_k cfg)
          = ((4 * n - 2 * y - 1) + 2 * y) * c3B_k cfg := by ring
        _ = (4 * n - 1) * c3B_k cfg := by rw [this]
    omega
  have hb_j : 2 * (s * c3B_k cfg + p) ≤ (4 * n - 1) * c3B_k cfg + 2 := by
    have h1 : 2 * (s + 1) ≤ 4 * n - 1 := by omega
    have h2 : (2 * (s + 1)) * c3B_k cfg ≤ (4 * n - 1) * c3B_k cfg := Nat.mul_le_mul_right _ h1
    have h3 : 2 * (s * c3B_k cfg + p) ≤ (2 * (s + 1)) * c3B_k cfg := by
      have : (2 * (s + 1)) * c3B_k cfg = 2 * (s * c3B_k cfg + c3B_k cfg) := by ring
      omega
    omega
  have hb_jp : 2 * (sp * c3B_k cfg + pp) ≤ (4 * n - 1) * c3B_k cfg + 2 := by
    have h1 : 2 * (sp + 1) ≤ 4 * n - 1 := by omega
    have h2 : (2 * (sp + 1)) * c3B_k cfg ≤ (4 * n - 1) * c3B_k cfg := Nat.mul_le_mul_right _ h1
    have h3 : 2 * (sp * c3B_k cfg + pp) ≤ (2 * (sp + 1)) * c3B_k cfg := by
      have : (2 * (sp + 1)) * c3B_k cfg = 2 * (sp * c3B_k cfg + c3B_k cfg) := by ring
      omega
    omega
  rw [hv_eq_sub pp sp hsp.1 hsp.2.1 hpos_jp (by omega)]
  have hj_sub := hv_eq_sub p s hsb.1 hsb.2.1 hpos_j (by omega)
  split_ifs with hz
  · have hjp_eq : jp = c3B_k cfg - 1 := by dsimp [jp]; simp [hz]
    have hdiff : s * c3B_k cfg + p = sp * c3B_k cfg + pp + (c3B_k cfg - 1) * c3B_d cfg := by
      rw [hz, Nat.zero_mul, Nat.add_zero] at hpack_j
      rw [hjp_eq] at hpack_jp
      omega
    have h2d : 2 * ((c3B_k cfg - 1) * c3B_d cfg) = (c3B_k cfg - 1) * c3B_step cfg := by
      rw [hst_eq]; ring
    omega
  · have hjp_eq : jp = j - 1 := by dsimp [jp]; simp [hz]
    have hdiff : sp * c3B_k cfg + pp = s * c3B_k cfg + p + c3B_d cfg := by
      rw [hjp_eq] at hpack_jp
      have hmul : j * c3B_d cfg = (j - 1) * c3B_d cfg + c3B_d cfg := by
        calc j * c3B_d cfg = ((j - 1) + 1) * c3B_d cfg := by rw [Nat.sub_add_cancel (by omega)]
          _ = (j - 1) * c3B_d cfg + c3B_d cfg := by ring
      omega
    have hst_le : c3B_step cfg ≤ lauW2 (c3B_k cfg) n := by
      unfold lauW2 c3B_k c3B_step
      have : 1 ≤ 5 * n - 2 := by omega
      have hmul := Nat.mul_le_mul_right (4 * cfg.m + 3) this
      omega
    omega

theorem c3BG_hv_odd_loop {c ℓ : ℕ} (cfg : C3BCfg c ℓ) (n : ℕ) (hn : 2 ≤ n)
    (hn_rH : c3B_rH cfg + 2 ≤ n)
    (hn_odd : c3B_rH cfg + (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg + 3 ≤ n)
    (j : ℕ) (hj : j < cfg.oddLen) :
    let ps := c3OddIter (c3B_k cfg) (c3B_d cfg) j (cfg.hubPath, c3B_rH cfg)
    (c3BG cfg n hn hn_rH hn_odd).hv (c3BOddVert cfg n hn hn_odd ⟨j, hj⟩) +
    (lauELab (c3B_k cfg) n ps.1 (2 * ps.2 - 1) + lauELab (c3B_k cfg) n ps.1 (2 * ps.2)) =
    if j = 0 then lauW1 (c3B_k cfg) n - (cfg.oddLen - 1) * c3B_step cfg
    else lauW1 (c3B_k cfg) n + c3B_step cfg := by
  dsimp only
  let jp := if j = 0 then cfg.oddLen - 1 else j - 1
  have hjp : jp < cfg.oddLen := by have := cfg.hoddLen_pos; dsimp [jp]; split_ifs <;> omega
  have hσ := c3B_odd_sigma_at cfg n hn hn_rH hn_odd j hj
  have hhv := c3BG_hv_eq cfg n hn hn_rH hn_odd _ _ _ (c3BOdd_vp cfg n hn_odd ⟨jp, hjp⟩) hσ
  rw [hhv]
  have hd1 : 1 ≤ c3B_d cfg := by unfold c3B_d; omega
  have hdk : c3B_d cfg < c3B_k cfg := by dsimp only [c3B_k]; unfold c3B_d; omega
  have hst_eq : c3B_step cfg = 2 * c3B_d cfg := by unfold c3B_step c3B_d; ring
  have hbj := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j
  have hbp := c3OddIter_bounds (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi jp
  have hsuj := c3OddIter_s_le (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi j
  have hsup := c3OddIter_s_le (s₀ := c3B_rH cfg) hd1 hdk cfg.hHub_lo cfg.hHub_hi jp
  have hqj : (j / c3B_k cfg + 2) * c3B_d cfg ≤ (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2)
  have hqp : (jp / c3B_k cfg + 2) * c3B_d cfg ≤ (cfg.oddLen / c3B_k cfg + 2) * c3B_d cfg :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2)
  have hrH : c3B_rH cfg = cfg.qCuts * c3B_step cfg + 3 := rfl
  have hpack_j := c3OddIter_s_upper hdk cfg.hubPath (c3B_rH cfg) j
  have hpack_jp := c3OddIter_s_upper hdk cfg.hubPath (c3B_rH cfg) jp
  set p := (c3OddIter (c3B_k cfg) (c3B_d cfg) j (cfg.hubPath, c3B_rH cfg)).1
  set s := (c3OddIter (c3B_k cfg) (c3B_d cfg) j (cfg.hubPath, c3B_rH cfg)).2
  set pp := (c3OddIter (c3B_k cfg) (c3B_d cfg) jp (cfg.hubPath, c3B_rH cfg)).1
  set sp := (c3OddIter (c3B_k cfg) (c3B_d cfg) jp (cfg.hubPath, c3B_rH cfg)).2
  have hw1 := lau_odd_weight_eq (c3B_k cfg) n p s hbj.1 hbj.2.1 (by omega) (by omega)
  have hv_eq_sub : ∀ x y : ℕ, 1 ≤ x → x ≤ c3B_k cfg → 1 ≤ y → y ≤ n - 1 →
      lauVLab (c3B_k cfg) n x (2 * y - 1) = (4 * n - 1) * c3B_k cfg + 1 - 2 * (y * c3B_k cfg + x) := by
    intro x y _ hx2 hy1 hy2
    rw [lauVLab_odd _ _ _ _ hy1 hy2]
    have hmul : (4 * n - 2 * y - 1) * c3B_k cfg + 2 * (y * c3B_k cfg) = (4 * n - 1) * c3B_k cfg := by
      have : (4 * n - 2 * y - 1) + 2 * y = 4 * n - 1 := by omega
      calc (4 * n - 2 * y - 1) * c3B_k cfg + 2 * (y * c3B_k cfg)
          = ((4 * n - 2 * y - 1) + 2 * y) * c3B_k cfg := by ring
        _ = (4 * n - 1) * c3B_k cfg := by rw [this]
    omega
  have hb_j : 2 * (s * c3B_k cfg + p) ≤ (4 * n - 1) * c3B_k cfg + 1 := by
    have h1 : 2 * (s + 1) ≤ 4 * n - 1 := by omega
    have h2 : (2 * (s + 1)) * c3B_k cfg ≤ (4 * n - 1) * c3B_k cfg := Nat.mul_le_mul_right _ h1
    have h3 : 2 * (s * c3B_k cfg + p) ≤ (2 * (s + 1)) * c3B_k cfg := by
      have : (2 * (s + 1)) * c3B_k cfg = 2 * (s * c3B_k cfg + c3B_k cfg) := by ring
      omega
    omega
  have hb_jp : 2 * (sp * c3B_k cfg + pp) ≤ (4 * n - 1) * c3B_k cfg + 1 := by
    have h1 : 2 * (sp + 1) ≤ 4 * n - 1 := by omega
    have h2 : (2 * (sp + 1)) * c3B_k cfg ≤ (4 * n - 1) * c3B_k cfg := Nat.mul_le_mul_right _ h1
    have h3 : 2 * (sp * c3B_k cfg + pp) ≤ (2 * (sp + 1)) * c3B_k cfg := by
      have : (2 * (sp + 1)) * c3B_k cfg = 2 * (sp * c3B_k cfg + c3B_k cfg) := by ring
      omega
    omega
  rw [hv_eq_sub pp sp hbp.1 hbp.2.1 (by omega) (by omega)]
  have hj_sub := hv_eq_sub p s hbj.1 hbj.2.1 (by omega) (by omega)
  split_ifs with hz
  · have hjp_eq : jp = cfg.oddLen - 1 := by dsimp [jp]; simp [hz]
    have hdiff : sp * c3B_k cfg + pp = s * c3B_k cfg + p + (cfg.oddLen - 1) * c3B_d cfg := by
      rw [hz, Nat.zero_mul, Nat.add_zero] at hpack_j
      rw [hjp_eq] at hpack_jp
      omega
    have h2d : 2 * ((cfg.oddLen - 1) * c3B_d cfg) = (cfg.oddLen - 1) * c3B_step cfg := by
      rw [hst_eq]; ring
    have hle_w : (cfg.oddLen - 1) * c3B_step cfg ≤ lauW1 (c3B_k cfg) n := by
      have h1 : (cfg.oddLen - 1) * c3B_d cfg ≤ (sp * c3B_k cfg + pp) := by omega
      have h2 : 2 * ((cfg.oddLen - 1) * c3B_d cfg) ≤ 2 * (sp * c3B_k cfg + pp) := Nat.mul_le_mul_left 2 h1
      have hw1_eq : lauW1 (c3B_k cfg) n = (5 * n - 3) * c3B_k cfg + 1 := rfl
      have h5 : (4 * n - 1) * c3B_k cfg ≤ (5 * n - 3) * c3B_k cfg := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  · have hjp_eq : jp = j - 1 := by dsimp [jp]; simp [hz]
    have hdiff : s * c3B_k cfg + p = sp * c3B_k cfg + pp + c3B_d cfg := by
      rw [hjp_eq] at hpack_jp
      have hmul : j * c3B_d cfg = (j - 1) * c3B_d cfg + c3B_d cfg := by
        calc j * c3B_d cfg = ((j - 1) + 1) * c3B_d cfg := by rw [Nat.sub_add_cancel (by omega)]
          _ = (j - 1) * c3B_d cfg + c3B_d cfg := by ring
      omega
    omega


end FA1D
