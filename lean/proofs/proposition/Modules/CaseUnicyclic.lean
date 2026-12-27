import CaseUnicyclicC

namespace FA1D

/-! ### Three explicit `C3BCfg` branch instances covering ALL Subcase 3B pairs -/

/-- Branch 1: `ℓ = 1`, `c ≥ 3` (`m = 1, mode = 1, k = 7, pCut = 4, qCuts = c - 3`). -/
private def cfg3B_ell1 (c : ℕ) (hc : 3 ≤ c) : C3BCfg c 1 where
  m := 1
  mode := 1
  pCut := 4
  qCuts := c - 3
  hubPath := 4
  oddLen := (c - 3) * 7 + 1
  leafTarget := fun _ => 0
  hubInit := fun a => decide (c = 3 ∧ a = 4)
  hk_eq := Or.inr (Or.inl ⟨rfl, rfl⟩)
  hpCut_lo := by omega
  hpCut_hi := by omega
  hHub_lo := by omega
  hHub_hi := by omega
  hoddLen_pos := by omega
  hhub_odd := by
    by_cases h3 : c = 3
    · left; simp [h3]
    · right; exact ⟨by omega, rfl⟩
  hlt_bounds := fun _ _ _ => Or.inl rfl
  hlt_disj_term := fun _ _ _ h => absurd rfl h
  hlt_disj_hub := fun _ _ _ h => absurd rfl h
  hlt_disj_cut := fun a _ _ hq ha => ⟨rfl, by simp [show c ≠ 3 by omega], by rw [ha]; decide⟩
  hlt_no_self := fun a ha1 _ => by omega
  hlt_not_target := fun _ _ _ h => absurd rfl h
  hlt_sum := fun tp htp1 _ => Or.inl (by simp [show (0 : ℕ) ≠ tp by omega])
  hinit_cover := fun a ha1 ha2 => by
    by_cases h4 : a = 4
    · subst h4
      by_cases h3 : c = 3
      · right; right; left; simp [h3]
      · right; right; right; exact ⟨by omega, rfl⟩
    · left
      exact (by decide : ∀ j : Fin 8, 1 ≤ j.val → j.val ≠ 4 → c3TermPerm 1 j.val ≠ j.val) ⟨a, by omega⟩ ha1 h4
  hinit_hub_disj_term := fun a _ _ hh => by
    simp only [decide_eq_true_eq] at hh; rw [hh.2]; decide
  hhub_sum := by
    by_cases h3 : c = 3
    · subst h3; decide
    · have hf : (Finset.Icc 1 7).filter (fun a => decide (c = 3 ∧ a = 4)) = ∅ := by
        ext a; simp [h3]
      change (∑ a ∈ (Finset.Icc 1 7).filter (fun a => decide (c = 3 ∧ a = 4)), a) +
        (if c - 3 ≥ 1 then (c - 3) * 4 * 7 + 4 else 0) = ((c - 3) * 7 + 1) * 4
      rw [hf, Finset.sum_empty, Nat.zero_add, ite_eq_left (by omega)]
      ring
  hcomp_cnt := by simp; omega
  hleaf_cnt := by decide

/-- Branch 2: `ℓ = 4`, `c ≥ 3` (`m = 2, mode = 2, k = 11, pCut = 1, qCuts = c - 3`). -/
private def cfg3B_ell4 (c : ℕ) (hc : 3 ≤ c) : C3BCfg c 4 where
  m := 2
  mode := 2
  pCut := 1
  qCuts := c - 3
  hubPath := 11
  oddLen := (c - 3) * 11 + 4
  leafTarget := fun a => if a = 6 then 8 else 0
  hubInit := fun a => decide ((c = 3 ∧ a = 1) ∨ a = 4 ∨ a = 8 ∨ a = 11)
  hk_eq := Or.inr (Or.inr ⟨rfl, rfl⟩)
  hpCut_lo := by omega
  hpCut_hi := by omega
  hHub_lo := by omega
  hHub_hi := by omega
  hoddLen_pos := by omega
  hhub_odd := Or.inl (by simp)
  hlt_bounds := fun a _ _ => by split_ifs <;> [right; left] <;> omega
  hlt_disj_term := fun a _ _ h => by
    have h6 : a = 6 := by split_ifs at h with h6 <;> [exact h6; exact absurd rfl h]
    subst h6; exact ⟨by decide, by decide⟩
  hlt_disj_hub := fun a _ _ h => by
    have h6 : a = 6 := by split_ifs at h with h6 <;> [exact h6; exact absurd rfl h]
    subst h6; simp
  hlt_disj_cut := fun a _ _ hq ha => by subst ha; exact ⟨by simp, by simp [show c ≠ 3 by omega], by decide⟩
  hlt_no_self := fun a ha1 _ => by split_ifs <;> omega
  hlt_not_target := fun a _ _ h => by split_ifs at h ⊢ <;> omega
  hlt_sum := fun tp h1 h2 => by
    have h : ∀ j : Fin 12, 1 ≤ j.val →
        (∑ a ∈ (Finset.Icc 1 11).filter (fun a => (if a = 6 then 8 else 0) = j.val), a) = 0 ∨
        (∑ a ∈ (Finset.Icc 1 11).filter (fun a => (if a = 6 then 8 else 0) = j.val), a) = 6 := by decide
    exact h ⟨tp, by omega⟩ h1
  hinit_cover := fun a ha1 ha2 => by
    by_cases h6 : a = 6
    · right; left; simp [h6]
    · by_cases h1 : a = 1
      · subst h1
        by_cases h3 : c = 3
        · right; right; left; simp [h3]
        · right; right; right; exact ⟨by omega, rfl⟩
      · by_cases hhub : a = 4 ∨ a = 8 ∨ a = 11
        · right; right; left; simp [hhub]
        · left
          exact (by decide : ∀ j : Fin 12, 1 ≤ j.val → j.val ≠ 6 → j.val ≠ 1 →
            j.val ≠ 4 → j.val ≠ 8 → j.val ≠ 11 → c3TermPerm 2 j.val ≠ j.val)
            ⟨a, by omega⟩ ha1 h6 h1 (fun h => hhub (Or.inl h)) (fun h => hhub (Or.inr (Or.inl h))) (fun h => hhub (Or.inr (Or.inr h)))
  hinit_hub_disj_term := fun a ha1 ha2 hh => by
    simp only [decide_eq_true_eq] at hh
    rcases hh with ⟨_, rfl⟩ | rfl | rfl | rfl <;> decide
  hhub_sum := by
    by_cases h3 : c = 3
    · subst h3; decide
    · have hf : (Finset.Icc 1 11).filter (fun a => decide ((c = 3 ∧ a = 1) ∨ a = 4 ∨ a = 8 ∨ a = 11)) = {4, 8, 11} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_Icc, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton, h3, false_and, false_or]
        omega
      change (∑ a ∈ (Finset.Icc 1 11).filter (fun a => decide ((c = 3 ∧ a = 1) ∨ a = 4 ∨ a = 8 ∨ a = 11)), a) +
        (if c - 3 ≥ 1 then (c - 3) * 6 * 11 + 1 else 0) = ((c - 3) * 11 + 4) * 6
      rw [hf, ite_eq_left (by omega)]
      have h23 : ∑ a ∈ ({4, 8, 11} : Finset ℕ), a = 23 := by decide
      rw [h23]; ring
  hcomp_cnt := by simp; omega
  hleaf_cnt := by decide

/-- Branch 3: `ℓ ∉ {1, 4}`, `c ≥ 2`, `ℓ ≥ 1` (`m = ℓ / 4, mode = 0, k = 4*m + 3, qCuts = c - 1`). -/
private def c3B_b3_pCut (m : ℕ) : ℕ :=
  match m with | 0 => 1 | 1 => 2 | 2 => 7 | _ + 3 => 2

private def c3B_b3_lt (m t a : ℕ) : ℕ :=
  let k := 4 * m + 3
  match m with
  | 0 => if 1 ≤ t ∧ a = 2 then 3 else 0
  | 1 => if 1 ≤ t ∧ a = 4 then 5
         else if 2 ≤ t ∧ (a = 1 ∨ a = 3) then 6
         else 0
  | 2 => if 1 ≤ t ∧ a = 6 then 10
         else if 2 ≤ t ∧ (a = 1 ∨ a = 5) then 9
         else if 3 ≤ t ∧ (a = 2 ∨ a = 4) then 8
         else 0
  | _ + 3 =>
    if 1 ≤ t ∧ a = 2 * m + 2 then k - 1
    else if 2 ≤ t ∧ (a = 1 ∨ a = 2 * m + 1) then k - 2
    else if 3 ≤ t ∧ (a = 3 ∨ a = 2 * m - 1) then k - 3
    else 0

private theorem c3B_b3_lt_sum_i (m t tp : ℕ) (htp1 : 1 ≤ tp) (_htp2 : tp ≤ 4 * m + 3) :
    (∑ a ∈ (Finset.Icc 1 (4 * m + 3)).filter (fun a => c3B_b3_lt m t a = tp), a) = 0 ∨
    (∑ a ∈ (Finset.Icc 1 (4 * m + 3)).filter (fun a => c3B_b3_lt m t a = tp), a) = 2 * m + 2 := by
  match m with
  | 0 =>
    by_cases h : 1 ≤ t ∧ tp = 3
    · right
      have hf : (Finset.Icc 1 3).filter (fun a => c3B_b3_lt 0 t a = tp) = {2} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, c3B_b3_lt, h.1, true_and, h.2]
        constructor
        · intro ⟨_, he⟩; split_ifs at he; omega
        · rintro rfl; exact ⟨by omega, rfl⟩
      rw [hf]; simp
    · left
      rw [Finset.sum_eq_zero]
      intro a ha; exfalso; rw [Finset.mem_filter] at ha; dsimp [c3B_b3_lt] at ha; split_ifs at ha <;> omega
  | 1 =>
    by_cases h1t : 1 ≤ t ∧ tp = 5
    · right
      have hf : (Finset.Icc 1 7).filter (fun a => c3B_b3_lt 1 t a = tp) = {4} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, c3B_b3_lt, h1t.1, true_and, h1t.2]
        constructor
        · intro ⟨_, he⟩; split_ifs at he <;> omega
        · rintro rfl; exact ⟨by omega, rfl⟩
      rw [hf]; simp
    · by_cases h2t : 2 ≤ t ∧ tp = 6
      · right
        have hf : (Finset.Icc 1 7).filter (fun a => c3B_b3_lt 1 t a = tp) = {1, 3} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, c3B_b3_lt, h2t.2]
          constructor
          · intro ⟨_, he⟩; split_ifs at he <;> omega
          · rintro (rfl | rfl) <;> exact ⟨by omega, by simp [h2t.1]⟩
        rw [hf]; decide
      · left
        rw [Finset.sum_eq_zero]
        intro a ha; exfalso; rw [Finset.mem_filter] at ha; dsimp [c3B_b3_lt] at ha; split_ifs at ha <;> omega
  | 2 =>
    by_cases h1t : 1 ≤ t ∧ tp = 10
    · right
      have hf : (Finset.Icc 1 11).filter (fun a => c3B_b3_lt 2 t a = tp) = {6} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, c3B_b3_lt, h1t.1, true_and, h1t.2]
        constructor
        · intro ⟨_, he⟩; split_ifs at he <;> omega
        · rintro rfl; exact ⟨by omega, rfl⟩
      rw [hf]; simp
    · by_cases h2t : 2 ≤ t ∧ tp = 9
      · right
        have hf : (Finset.Icc 1 11).filter (fun a => c3B_b3_lt 2 t a = tp) = {1, 5} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, c3B_b3_lt, h2t.2]
          constructor
          · intro ⟨_, he⟩; split_ifs at he <;> omega
          · rintro (rfl | rfl) <;> exact ⟨by omega, by simp [h2t.1]⟩
        rw [hf]; decide
      · by_cases h3t : 3 ≤ t ∧ tp = 8
        · right
          have hf : (Finset.Icc 1 11).filter (fun a => c3B_b3_lt 2 t a = tp) = {2, 4} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, c3B_b3_lt, h3t.2]
            constructor
            · intro ⟨_, he⟩; split_ifs at he <;> omega
            · rintro (rfl | rfl) <;> exact ⟨by omega, by simp [h3t.1]⟩
          rw [hf]; decide
        · left
          rw [Finset.sum_eq_zero]
          intro a ha; exfalso; rw [Finset.mem_filter] at ha; dsimp [c3B_b3_lt] at ha; split_ifs at ha <;> omega
  | m' + 3 =>
    let k := 4 * (m' + 3) + 3
    by_cases h1t : 1 ≤ t ∧ tp = k - 1
    · right
      have hf : (Finset.Icc 1 k).filter (fun a => c3B_b3_lt (m' + 3) t a = tp) = {2 * (m' + 3) + 2} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, c3B_b3_lt, h1t.2]
        constructor
        · intro ⟨_, he⟩; dsimp [k] at h1t he ⊢; split_ifs at he <;> omega
        · rintro rfl; dsimp [k] at h1t ⊢; exact ⟨by omega, by simp [h1t.1]⟩
      rw [hf]; simp
    · by_cases h2t : 2 ≤ t ∧ tp = k - 2
      · right
        have hf : (Finset.Icc 1 k).filter (fun a => c3B_b3_lt (m' + 3) t a = tp) = {1, 2 * (m' + 3) + 1} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, c3B_b3_lt, h2t.2]
          constructor
          · intro ⟨_, he⟩; dsimp [k] at h2t he ⊢; split_ifs at he <;> omega
          · rintro (rfl | rfl) <;> dsimp [k] at h2t ⊢ <;> exact ⟨by omega, by split_ifs <;> omega⟩
        rw [hf, Finset.sum_pair (by omega)]; omega
      · by_cases h3t : 3 ≤ t ∧ tp = k - 3
        · right
          have hf : (Finset.Icc 1 k).filter (fun a => c3B_b3_lt (m' + 3) t a = tp) = {3, 2 * (m' + 3) - 1} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, c3B_b3_lt, h3t.2]
            constructor
            · intro ⟨_, he⟩; dsimp [k] at h3t he ⊢; split_ifs at he <;> omega
            · rintro (rfl | rfl) <;> dsimp [k] at h3t ⊢ <;> exact ⟨by omega, by split_ifs <;> omega⟩
          rw [hf, Finset.sum_pair (by omega)]; omega
        · left
          rw [Finset.sum_eq_zero]
          intro a ha; exfalso; rw [Finset.mem_filter] at ha; dsimp [c3B_b3_lt] at ha; dsimp [k] at h1t h2t h3t ha; split_ifs at ha <;> omega

private theorem c3B_b3_lt_count (m t : ℕ) (ht_le : t ≤ 3) (ht_m0 : m = 0 → t ≤ 1) (ht_m1 : m = 1 → t ≤ 2) :
    ((Finset.Icc 1 (4 * m + 3)).filter (fun i =>
      (Finset.Icc 1 (4 * m + 3)).filter (fun a => c3B_b3_lt m t a = i) ≠ ∅)).card = t := by
  have hmem : ∀ (k : ℕ) (f : ℕ → ℕ) (i a : ℕ), 1 ≤ a → a ≤ k → f a = i →
      (Finset.Icc 1 k).filter (fun x => f x = i) ≠ ∅ := by
    intro k f i a h1 h2 hf he
    have : a ∈ (Finset.Icc 1 k).filter (fun x => f x = i) := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hf⟩
    rw [he] at this; cases this
  match m with
  | 0 =>
    have ht1 : t ≤ 1 := ht_m0 rfl
    have heq : (Finset.Icc 1 3).filter (fun i => (Finset.Icc 1 3).filter (fun a => c3B_b3_lt 0 t a = i) ≠ ∅) =
        if 1 ≤ t then {3} else ∅ := by
      ext i; split_ifs with h1
      · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hne⟩; obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          rw [Finset.mem_filter] at ha; dsimp [c3B_b3_lt] at ha; split_ifs at ha <;> omega
        · rintro rfl; exact ⟨by omega, hmem 3 (c3B_b3_lt 0 t) 3 2 (by omega) (by omega) (by simp [c3B_b3_lt, h1])⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨_, hne⟩; apply hne; rw [Finset.filter_eq_empty_iff]
        intro a _ he; dsimp [c3B_b3_lt] at he; split_ifs at he <;> omega
    rw [heq]; split_ifs <;> simp <;> omega
  | 1 =>
    have ht2 : t ≤ 2 := ht_m1 rfl
    have heq : (Finset.Icc 1 7).filter (fun i => (Finset.Icc 1 7).filter (fun a => c3B_b3_lt 1 t a = i) ≠ ∅) =
        (if 1 ≤ t then {5} else ∅) ∪ (if 2 ≤ t then {6} else ∅) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨⟨hi1, _⟩, hne⟩; obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        rw [Finset.mem_filter] at ha; dsimp [c3B_b3_lt] at ha
        split_ifs at ha with h1 h2
        · left; simp [h1.1, show i = 5 by omega]
        · right; simp [h2.1, show i = 6 by omega]
        · omega
      · rintro (h | h)
        · split_ifs at h with h1
          · rw [Finset.mem_singleton.mp h]; exact ⟨by omega, hmem 7 (c3B_b3_lt 1 t) 5 4 (by omega) (by omega) (by simp [c3B_b3_lt, h1])⟩
          · cases h
        · split_ifs at h with h2
          · rw [Finset.mem_singleton.mp h]; exact ⟨by omega, hmem 7 (c3B_b3_lt 1 t) 6 1 (by omega) (by omega) (by simp [c3B_b3_lt, h2])⟩
          · cases h
    rw [heq]
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht_cases with rfl | rfl | rfl <;> decide
  | 2 =>
    have heq : (Finset.Icc 1 11).filter (fun i => (Finset.Icc 1 11).filter (fun a => c3B_b3_lt 2 t a = i) ≠ ∅) =
        (if 1 ≤ t then {10} else ∅) ∪ ((if 2 ≤ t then {9} else ∅) ∪ (if 3 ≤ t then {8} else ∅)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨⟨hi1, _⟩, hne⟩; obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        rw [Finset.mem_filter] at ha; dsimp [c3B_b3_lt] at ha
        split_ifs at ha with h1 h2 h3
        · left; simp [h1.1, show i = 10 by omega]
        · right; left; simp [h2.1, show i = 9 by omega]
        · right; right; simp [h3.1, show i = 8 by omega]
        · omega
      · rintro (h | h | h)
        · split_ifs at h with h1
          · rw [Finset.mem_singleton.mp h]; exact ⟨by omega, hmem 11 (c3B_b3_lt 2 t) 10 6 (by omega) (by omega) (by simp [c3B_b3_lt, h1])⟩
          · cases h
        · split_ifs at h with h2
          · rw [Finset.mem_singleton.mp h]; exact ⟨by omega, hmem 11 (c3B_b3_lt 2 t) 9 1 (by omega) (by omega) (by simp [c3B_b3_lt, h2])⟩
          · cases h
        · split_ifs at h with h3
          · rw [Finset.mem_singleton.mp h]; exact ⟨by omega, hmem 11 (c3B_b3_lt 2 t) 8 2 (by omega) (by omega) (by simp [c3B_b3_lt, h3])⟩
          · cases h
    rw [heq]
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl <;> decide
  | m' + 3 =>
    let k := 4 * (m' + 3) + 3
    have heq : (Finset.Icc 1 k).filter (fun i => (Finset.Icc 1 k).filter (fun a => c3B_b3_lt (m' + 3) t a = i) ≠ ∅) =
        (if 1 ≤ t then {k - 1} else ∅) ∪ ((if 2 ≤ t then {k - 2} else ∅) ∪ (if 3 ≤ t then {k - 3} else ∅)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨⟨hi1, _⟩, hne⟩; obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        rw [Finset.mem_filter] at ha; dsimp [c3B_b3_lt] at ha
        split_ifs at ha with h1 h2 h3
        · left; simp [h1.1, show i = k - 1 by dsimp [k]; omega]
        · right; left; simp [h2.1, show i = k - 2 by dsimp [k]; omega]
        · right; right; simp [h3.1, show i = k - 3 by dsimp [k]; omega]
        · omega
      · rintro (h | h | h)
        · split_ifs at h with h1
          · rw [Finset.mem_singleton.mp h]; exact ⟨by dsimp [k]; omega, hmem k (c3B_b3_lt (m' + 3) t) (k - 1) (2 * (m' + 3) + 2) (by omega) (by dsimp [k]; omega) (by simp [c3B_b3_lt, k, h1])⟩
          · cases h
        · split_ifs at h with h2
          · rw [Finset.mem_singleton.mp h]; exact ⟨by dsimp [k]; omega, hmem k (c3B_b3_lt (m' + 3) t) (k - 2) 1 (by omega) (by dsimp [k]; omega) (by simp [c3B_b3_lt, k, h2])⟩
          · cases h
        · split_ifs at h with h3
          · rw [Finset.mem_singleton.mp h]; exact ⟨by dsimp [k]; omega, hmem k (c3B_b3_lt (m' + 3) t) (k - 3) 3 (by omega) (by dsimp [k]; omega) (by simp [c3B_b3_lt, k, h3])⟩
          · cases h
    rw [heq]
    by_cases h3 : t = 3
    · subst h3; simp only [show 1 ≤ 3 by omega, show 2 ≤ 3 by omega, show 3 ≤ 3 by omega, ite_true]
      rw [Finset.card_union_of_disjoint (by simp; dsimp [k]; omega), Finset.card_union_of_disjoint (by simp; dsimp [k]; omega)]; simp
    · by_cases h2 : t = 2
      · subst h2; simp only [show 1 ≤ 2 by omega, show 2 ≤ 2 by omega, show ¬ (3 ≤ 2) by omega, ite_true, ite_false, Finset.union_empty]
        rw [Finset.card_union_of_disjoint (by simp; dsimp [k]; omega)]; simp
      · by_cases h1 : t = 1
        · subst h1; simp
        · have h0 : t = 0 := by omega
          subst h0; simp

private def cfg3B_general (c ℓ : ℕ) (hc : 2 ≤ c) (hℓ : 1 ≤ ℓ) (h1 : ℓ ≠ 1) (h4 : ℓ ≠ 4) : C3BCfg c ℓ :=
  let m := ℓ / 4
  let k := 4 * m + 3
  let t := k - ℓ
  let pCut := c3B_b3_pCut m
  let lt := c3B_b3_lt m t
  let hi := fun a => decide (a ≠ pCut ∧ lt a = 0)
  have ht_le : t ≤ 3 := by dsimp [t, k, m]; omega
  have ht_m0 : m = 0 → t ≤ 1 := by dsimp [t, k, m]; omega
  have ht_m1 : m = 1 → t ≤ 2 := by dsimp [t, k, m]; omega
  have hpCut_b : 1 ≤ pCut ∧ pCut ≤ k := by
    dsimp [pCut, c3B_b3_pCut, k]
    cases hm : m with
    | zero => dsimp; omega
    | succ m1 => cases m1 with
      | zero => dsimp; omega
      | succ m2 => cases m2 with
        | zero => dsimp; omega
        | succ m3 => dsimp; omega
  have hlt_b : ∀ a, 1 ≤ a → a ≤ k → lt a = 0 ∨ (1 ≤ lt a ∧ lt a ≤ k) := by
    intro a _ _
    dsimp [lt, c3B_b3_lt, k]
    cases hm : m with
    | zero => dsimp; split_ifs <;> [exact Or.inr (by omega); exact Or.inl rfl]
    | succ m1 => cases m1 with
      | zero => dsimp; split_ifs <;> first | exact Or.inr (by omega) | exact Or.inl rfl
      | succ m2 => cases m2 with
        | zero => dsimp; split_ifs <;> first | exact Or.inr (by omega) | exact Or.inl rfl
        | succ m3 => dsimp; split_ifs <;> first | exact Or.inr (by omega) | exact Or.inl rfl
  have hlt_disj_p : lt pCut = 0 := by
    dsimp [lt, pCut, c3B_b3_lt, c3B_b3_pCut]
    cases hm : m with
    | zero => simp
    | succ m1 => cases m1 with
      | zero => simp
      | succ m2 => cases m2 with
        | zero => simp
        | succ m3 => dsimp; split_ifs <;> omega
  have hlt_ns : ∀ a, 1 ≤ a → a ≤ k → lt a ≠ a := by
    intro a _ _
    dsimp [lt, c3B_b3_lt, k]
    cases hm : m with
    | zero => dsimp; split_ifs <;> omega
    | succ m1 => cases m1 with
      | zero => dsimp; split_ifs <;> omega
      | succ m2 => cases m2 with
        | zero => dsimp; split_ifs <;> omega
        | succ m3 => dsimp; split_ifs <;> omega
  have hlt_nt : ∀ a, 1 ≤ a → a ≤ k → lt a ≠ 0 → lt (lt a) = 0 := by
    intro a _ _ h
    dsimp [lt, c3B_b3_lt, k] at h ⊢
    cases hm : m with
    | zero => simp only [hm] at h ⊢; split_ifs at h ⊢ <;> omega
    | succ m1 => cases m1 with
      | zero => simp only [hm] at h ⊢; split_ifs at h ⊢ <;> omega
      | succ m2 => cases m2 with
        | zero => simp only [hm] at h ⊢; split_ifs at h ⊢ <;> omega
        | succ m3 => simp only [hm] at h ⊢; split_ifs at h ⊢ <;> omega
  have hlt_sum_i : ∀ tp, 1 ≤ tp → tp ≤ k →
      (∑ a ∈ (Finset.Icc 1 k).filter (fun a => lt a = tp), a) = 0 ∨
      (∑ a ∈ (Finset.Icc 1 k).filter (fun a => lt a = tp), a) = 2 * m + 2 :=
    fun tp htp1 htp2 => c3B_b3_lt_sum_i m t tp htp1 htp2
  have hlt_count : ((Finset.Icc 1 k).filter (fun i =>
      (Finset.Icc 1 k).filter (fun a => lt a = i) ≠ ∅)).card = t :=
    c3B_b3_lt_count m t ht_le ht_m0 ht_m1
  have hsum_all : ∑ a ∈ Finset.Icc 1 k, a = k * (2 * m + 2) := by
    have h := two_mul_sum_Icc_nat k
    have hk1 : k + 1 = 2 * (2 * m + 2) := by dsimp [k]; ring
    rw [hk1] at h
    have : 2 * (k * (2 * m + 2)) = k * (2 * (2 * m + 2)) := by ring
    omega
  have hsum_lt_tot : ∑ a ∈ (Finset.Icc 1 k).filter (fun a => lt a ≠ 0), a = t * (2 * m + 2) := by
    let targets := (Finset.Icc 1 k).filter (fun i => (Finset.Icc 1 k).filter (fun a => lt a = i) ≠ ∅)
    have hpart : ∑ a ∈ (Finset.Icc 1 k).filter (fun a => lt a ≠ 0), a =
        ∑ tp ∈ targets, ∑ a ∈ (Finset.Icc 1 k).filter (fun a => lt a = tp), a := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, targets]
        constructor
        · intro ⟨⟨ha1, ha2⟩, hne⟩
          have hb := (hlt_b a ha1 ha2).resolve_left hne
          refine ⟨lt a, ⟨hb, ?_⟩, ⟨ha1, ha2⟩, rfl⟩
          intro he; have : a ∈ (Finset.Icc 1 k).filter (fun x => lt x = lt a) := by simp [ha1, ha2]
          rw [he] at this; cases this
        · rintro ⟨tp, ⟨⟨htp1, _⟩, _⟩, ⟨ha1, ha2⟩, heq⟩; exact ⟨⟨ha1, ha2⟩, by omega⟩
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a ha1 ha2
        simp only [Finset.mem_filter] at ha1 ha2; exact hij (ha1.2.symm.trans ha2.2)
    rw [hpart]
    calc ∑ tp ∈ targets, ∑ a ∈ (Finset.Icc 1 k).filter (fun a => lt a = tp), a
        = ∑ _tp ∈ targets, (2 * m + 2) := by
            apply Finset.sum_congr rfl; intro tp htp
            have htm := Finset.mem_Icc.mp (Finset.mem_filter.mp htp).1
            have hne := (Finset.mem_filter.mp htp).2
            rcases hlt_sum_i tp htm.1 htm.2 with hz | hst
            · exfalso; rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨a, ha⟩
              have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
              rw [← Finset.add_sum_erase _ _ ha] at hz; omega
            · exact hst
      _ = targets.card * (2 * m + 2) := by simp
      _ = t * (2 * m + 2) := by rw [hlt_count]
  have hhub_sum_eq : (∑ a ∈ (Finset.Icc 1 k).filter (fun a => hi a = true), a) + pCut +
      t * (2 * m + 2) = k * (2 * m + 2) := by
    have hp_mem : pCut ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr hpCut_b
    have hdisj1 : Disjoint ((Finset.Icc 1 k).filter (fun a => hi a = true))
        ((Finset.Icc 1 k).filter (fun a => lt a ≠ 0)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Finset.mem_filter, hi, decide_eq_true_eq] at h1 h2
      exact h2.2 h1.2.2
    have hnot_p : pCut ∉ ((Finset.Icc 1 k).filter (fun a => hi a = true) ∪
        (Finset.Icc 1 k).filter (fun a => lt a ≠ 0)) := by
      simp only [Finset.mem_union, Finset.mem_filter, hi, decide_eq_true_eq, hlt_disj_p]; omega
    have hunion : insert pCut ((Finset.Icc 1 k).filter (fun a => hi a = true) ∪
        (Finset.Icc 1 k).filter (fun a => lt a ≠ 0)) = Finset.Icc 1 k := by
      ext a; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, hi, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨ha, _⟩ | ⟨ha, _⟩) <;> [exact hp_mem; exact ha; exact ha]
      · intro ha; by_cases hp : a = pCut
        · exact Or.inl hp
        · by_cases hl : lt a = 0
          · exact Or.inr (Or.inl ⟨ha, hp, hl⟩)
          · exact Or.inr (Or.inr ⟨ha, hl⟩)
    have hsum_u := Finset.sum_insert (f := fun x : ℕ => x) hnot_p
    rw [hunion, Finset.sum_union hdisj1, hsum_all, hsum_lt_tot] at hsum_u
    omega
  { m := m
    mode := 0
    pCut := pCut
    qCuts := c - 1
    hubPath := k
    oddLen := c * k - t
    leafTarget := lt
    hubInit := hi
    hk_eq := Or.inl rfl
    hpCut_lo := hpCut_b.1
    hpCut_hi := hpCut_b.2
    hHub_lo := by dsimp [k]; omega
    hHub_hi := le_rfl
    hoddLen_pos := by have : 2 * 3 ≤ c * k := Nat.mul_le_mul hc (by dsimp [k]; omega); omega
    hhub_odd := Or.inl (by
      simp only [hi, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · dsimp [k, pCut, c3B_b3_pCut]
        cases hm : m with
        | zero => dsimp; omega
        | succ m1 => cases m1 with
          | zero => dsimp; omega
          | succ m2 => cases m2 with
            | zero => dsimp; omega
            | succ m3 => dsimp; omega
      · dsimp [k, lt, c3B_b3_lt]
        cases hm : m with
        | zero => dsimp; split_ifs <;> omega
        | succ m1 => cases m1 with
          | zero => dsimp; split_ifs <;> omega
          | succ m2 => cases m2 with
            | zero => dsimp; split_ifs <;> omega
            | succ m3 => dsimp; split_ifs <;> omega)
    hlt_bounds := hlt_b
    hlt_disj_term := fun _ _ _ _ => ⟨rfl, rfl⟩
    hlt_disj_hub := fun a _ _ h => by simp [hi, h]
    hlt_disj_cut := fun a _ _ _ ha => by subst ha; exact ⟨hlt_disj_p, by simp [hi], rfl⟩
    hlt_no_self := hlt_ns
    hlt_not_target := hlt_nt
    hlt_sum := hlt_sum_i
    hinit_cover := fun a _ _ => by
      by_cases hp : a = pCut
      · right; right; right; exact ⟨by omega, hp⟩
      · by_cases hl : lt a = 0
        · right; right; left; simp [hi, hp, hl]
        · right; left; exact hl
    hinit_hub_disj_term := fun _ _ _ _ => rfl
    hhub_sum := by
      change (∑ a ∈ (Finset.Icc 1 k).filter (fun a => hi a = true), a) +
        (if c - 1 ≥ 1 then (c - 1) * (2 * m + 2) * k + pCut else 0) = (c * k - t) * (2 * m + 2)
      rw [ite_eq_left (by omega)]
      have htk : t ≤ k := by dsimp [t, k]; omega
      have h1 : c * k = (c - 1) * k + k := by
        calc c * k = ((c - 1) + 1) * k := by rw [Nat.sub_add_cancel (by omega)]
          _ = (c - 1) * k + k := by ring
      have h2 : (c * k - t) * (2 * m + 2) + t * (2 * m + 2) = c * k * (2 * m + 2) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h3 : (c - 1) * (2 * m + 2) * k + k * (2 * m + 2) = c * k * (2 * m + 2) := by
        rw [h1]; ring
      omega
    hcomp_cnt := by simp; omega
    hleaf_cnt := by
      classical
      have hpart := Finset.card_filter_add_card_filter_not
        (s := Finset.Icc 1 k) (p := fun i => (Finset.Icc 1 k).filter (fun a => lt a = i) ≠ ∅)
      have hcard_k : (Finset.Icc 1 k).card = k := by simp
      have h_eq : (Finset.Icc 1 k).filter (fun i => c3TermPerm 0 i = i ∧ (Finset.Icc 1 k).filter (fun a => lt a = i) = ∅) =
          (Finset.Icc 1 k).filter (fun i => ¬ ((Finset.Icc 1 k).filter (fun a => lt a = i) ≠ ∅)) := by
        ext i; simp [c3TermPerm]
      change ((Finset.Icc 1 k).filter (fun i => c3TermPerm 0 i = i ∧ (Finset.Icc 1 k).filter (fun a => lt a = i) = ∅)).card = ℓ
      rw [h_eq]; omega }

/-- Complete Case 3 (`c ≥ 2, μ = c, ℓ ≥ 1`). -/
theorem case_unicyclic (c ℓ N : ℕ) (hc : 2 ≤ c) (hℓ : 1 ≤ ℓ) :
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
  by_cases h1 : ℓ = 1
  · subst h1
    by_cases h2 : c = 2
    · subst h2; exact case_unicyclic_sub3A 1 N (Or.inl rfl)
    · exact case_unicyclic_of_cfg (cfg3B_ell1 c (by omega))
  · by_cases h4 : ℓ = 4
    · subst h4
      by_cases h2 : c = 2
      · subst h2; exact case_unicyclic_sub3A 4 N (Or.inr rfl)
      · exact case_unicyclic_of_cfg (cfg3B_ell4 c (by omega))
    · exact case_unicyclic_of_cfg (cfg3B_general c ℓ hc hℓ h1 h4)

end FA1D
