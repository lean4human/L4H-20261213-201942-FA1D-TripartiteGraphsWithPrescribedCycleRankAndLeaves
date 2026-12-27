import GraphBase
import Mathlib.Data.List.Nodup

namespace FA1D

/-- Lau's base path vertex count with `d` discarded terminals on paths `1..d`. -/
def lauVertCount (k n d : ℕ) : ℕ := (2 * n - 1) * k - d

/-- Lau's base edge count. -/
def lauEdgeCount (k n : ℕ) : ℕ := (2 * n - 1) * k

/-- Total label count `p + m` for Lau's `k P_{2n}` with `d` discarded terminals. -/
def lauTotalCount (k n d : ℕ) : ℕ := lauVertCount k n d + lauEdgeCount k n

theorem lauTotalCount_eq (k n d : ℕ) (hd : d ≤ (2 * n - 1) * k) :
    lauTotalCount k n d = (4 * n - 2) * k - d := by
  unfold lauTotalCount lauVertCount lauEdgeCount
  have h2 : (2 * n - 1) * k + (2 * n - 1) * k = (4 * n - 2) * k := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

/-- Valid 1-indexed vertex coordinates `(path i, pos)` in Lau's `k P_{2n}` minus top `d` terminals. -/
def LauVertProp (k n d : ℕ) (ip : ℕ × ℕ) : Prop :=
  1 ≤ ip.1 ∧ ip.1 ≤ k ∧ 1 ≤ ip.2 ∧ ip.2 ≤ if ip.1 ≤ d then 2 * n - 2 else 2 * n - 1

/-- Index of vertex `(i, pos)`: internal positions first, then remaining terminals `d+1..k`. -/
def lauIdx (_k n d : ℕ) (i pos : ℕ) : ℕ :=
  if pos ≤ 2 * n - 2 then (i - 1) * (2 * n - 2) + (pos - 1)
  else _k * (2 * n - 2) + (i - d - 1)

def lauUnidx (k n d : ℕ) (idx : ℕ) : ℕ × ℕ :=
  if idx < k * (2 * n - 2) then
    (idx / (2 * n - 2) + 1, idx % (2 * n - 2) + 1)
  else
    (idx - k * (2 * n - 2) + d + 1, 2 * n - 1)

theorem lauIdx_lt {k n d i pos : ℕ} (hn : 2 ≤ n) (__hd : d ≤ k)
    (hi1 : 1 ≤ i) (hi2 : i ≤ k) (hp1 : 1 ≤ pos)
    (hp2 : pos ≤ if i ≤ d then 2 * n - 2 else 2 * n - 1) :
    lauIdx k n d i pos < lauVertCount k n d := by
  unfold lauIdx lauVertCount
  have hmul : (i - 1) * (2 * n - 2) + (2 * n - 2) ≤ k * (2 * n - 2) := by
    have h1 : (i - 1 + 1) * (2 * n - 2) ≤ k * (2 * n - 2) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact h1
  have htot : (2 * n - 1) * k = k * (2 * n - 2) + k := by
    have h : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  by_cases hp : pos ≤ 2 * n - 2
  · simp only [hp, ite_true]
    omega
  · simp only [hp, ite_false]
    have hnd : ¬ (i ≤ d) := by
      intro hle
      simp only [hle, ite_true] at hp2
      omega
    omega

theorem lauIdx_unidx {k n d idx : ℕ} (hn : 2 ≤ n) (__hd : d ≤ k)
    (hidx : idx < lauVertCount k n d) :
    let ip := lauUnidx k n d idx
    LauVertProp k n d ip ∧ lauIdx k n d ip.1 ip.2 = idx := by
  unfold lauVertCount at hidx
  have h2n2 : 0 < 2 * n - 2 := by omega
  have htot : (2 * n - 1) * k = k * (2 * n - 2) + k := by
    have h : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  dsimp only [lauUnidx, lauIdx, LauVertProp]
  by_cases hlt : idx < k * (2 * n - 2)
  · simp only [hlt, ite_true]
    have hq : idx / (2 * n - 2) < k := (Nat.div_lt_iff_lt_mul h2n2).mpr hlt
    have hq1 : idx / (2 * n - 2) + 1 ≤ k := Nat.succ_le_of_lt hq
    have hr : idx % (2 * n - 2) < 2 * n - 2 := Nat.mod_lt _ h2n2
    have hdivmod : idx / (2 * n - 2) * (2 * n - 2) + idx % (2 * n - 2) = idx := by
      have h := Nat.div_add_mod idx (2 * n - 2)
      rw [Nat.mul_comm] at h
      exact h
    have hpos_le : idx % (2 * n - 2) + 1 ≤ 2 * n - 2 := by omega
    refine ⟨⟨Nat.succ_pos _, hq1, Nat.succ_pos _, ?_⟩, ?_⟩
    · by_cases hle : idx / (2 * n - 2) + 1 ≤ d
      · simp only [hle, ite_true]; exact hpos_le
      · simp only [hle, ite_false]; omega
    · simp only [hpos_le, ite_true, Nat.add_sub_cancel]
      exact hdivmod
  · simp only [hlt, ite_false]
    have hgt : d < idx - k * (2 * n - 2) + d + 1 := by omega
    have hle : idx - k * (2 * n - 2) + d + 1 ≤ k := by omega
    have hnotd : ¬ (idx - k * (2 * n - 2) + d + 1 ≤ d) := by omega
    have hnotp : ¬ (2 * n - 1 ≤ 2 * n - 2) := by omega
    refine ⟨⟨by omega, hle, by omega, ?_⟩, ?_⟩
    · simp only [hnotd, ite_false, le_refl]
    · simp only [hnotp, ite_false]
      omega

theorem lauUnidx_idx {k n d i pos : ℕ} (hn : 2 ≤ n) (__hd : d ≤ k)
    (h : LauVertProp k n d (i, pos)) :
    lauUnidx k n d (lauIdx k n d i pos) = (i, pos) := by
  rcases h with ⟨hi1, hi2, hp1, hp2⟩
  have h2n2 : 0 < 2 * n - 2 := by omega
  unfold lauUnidx lauIdx
  by_cases hp : pos ≤ 2 * n - 2
  · simp only [hp, ite_true]
    have hlt : (i - 1) * (2 * n - 2) + (pos - 1) < k * (2 * n - 2) := by
      have h1 : (i - 1 + 1) * (2 * n - 2) ≤ k * (2 * n - 2) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    simp only [hlt, ite_true]
    have hdiv : ((i - 1) * (2 * n - 2) + (pos - 1)) / (2 * n - 2) = i - 1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2n2, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : ((i - 1) * (2 * n - 2) + (pos - 1)) % (2 * n - 2) = pos - 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod]
    ext <;> dsimp only <;> omega
  · simp only [hp, ite_false]
    have hnd : ¬ (i ≤ d) := by
      intro hle
      simp only [hle, ite_true] at hp2
      omega
    have hpeq : pos = 2 * n - 1 := by
      simp only [hnd, ite_false] at hp2
      omega
    have hnlt : ¬ (k * (2 * n - 2) + (i - d - 1) < k * (2 * n - 2)) := by omega
    simp only [hnlt, ite_false]
    ext <;> dsimp only <;> omega

theorem lauIdx_inj {k n d i₁ pos₁ i₂ pos₂ : ℕ} (hn : 2 ≤ n) (hd : d ≤ k)
    (h₁ : LauVertProp k n d (i₁, pos₁)) (h₂ : LauVertProp k n d (i₂, pos₂))
    (heq : lauIdx k n d i₁ pos₁ = lauIdx k n d i₂ pos₂) :
    i₁ = i₂ ∧ pos₁ = pos₂ := by
  have h := congrArg (lauUnidx k n d) heq
  rw [lauUnidx_idx hn hd h₁, lauUnidx_idx hn hd h₂] at h
  exact Prod.mk.inj h

/-- Construct a `Fin (lauVertCount k n d)` from valid coordinates. -/
def mkLauV {k n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ k) (i pos : ℕ)
    (h : LauVertProp k n d (i, pos)) : Fin (lauVertCount k n d) :=
  ⟨lauIdx k n d i pos, lauIdx_lt hn hd h.1 h.2.1 h.2.2.1 h.2.2.2⟩

/-- Edge index `(i, epos)` for `1 ≤ i ≤ k, 1 ≤ epos ≤ 2n-1`. -/
def lauEIdx (_k n : ℕ) (i epos : ℕ) : ℕ :=
  (i - 1) * (2 * n - 1) + (epos - 1)

def lauEUnidx (_k n : ℕ) (idx : ℕ) : ℕ × ℕ :=
  (idx / (2 * n - 1) + 1, idx % (2 * n - 1) + 1)

theorem lauEIdx_lt {k n i epos : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * n - 1) :
    lauEIdx k n i epos < lauEdgeCount k n := by
  unfold lauEIdx lauEdgeCount
  have h1 : (i - 1 + 1) * (2 * n - 1) ≤ k * (2 * n - 1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [Nat.mul_comm (2 * n - 1) k]
  omega

theorem lauEIdx_unidx {k n idx : ℕ} (hn : 1 ≤ n) (hidx : idx < lauEdgeCount k n) :
    let ie := lauEUnidx k n idx
    1 ≤ ie.1 ∧ ie.1 ≤ k ∧ 1 ≤ ie.2 ∧ ie.2 ≤ 2 * n - 1 ∧ lauEIdx k n ie.1 ie.2 = idx := by
  unfold lauEdgeCount at hidx
  have h2n1 : 0 < 2 * n - 1 := by omega
  have hq : idx / (2 * n - 1) < k := (Nat.div_lt_iff_lt_mul h2n1).mpr (by rw [Nat.mul_comm]; exact hidx)
  have hr : idx % (2 * n - 1) < 2 * n - 1 := Nat.mod_lt _ h2n1
  have hdm : idx / (2 * n - 1) * (2 * n - 1) + idx % (2 * n - 1) = idx := by
    have h := Nat.div_add_mod idx (2 * n - 1)
    rw [Nat.mul_comm] at h
    exact h
  dsimp only [lauEUnidx, lauEIdx]
  have hq1 : idx / (2 * n - 1) + 1 ≤ k := Nat.succ_le_of_lt hq
  refine ⟨Nat.succ_pos _, hq1, Nat.succ_pos _, Nat.succ_le_of_lt hr, ?_⟩
  simp only [Nat.add_sub_cancel]
  exact hdm

theorem lauEUnidx_idx {k n i epos : ℕ} (_hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * n - 1) :
    lauEUnidx k n (lauEIdx k n i epos) = (i, epos) := by
  have h2n1 : 0 < 2 * n - 1 := by omega
  unfold lauEUnidx lauEIdx
  have hdiv : ((i - 1) * (2 * n - 1) + (epos - 1)) / (2 * n - 1) = i - 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2n1, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : ((i - 1) * (2 * n - 1) + (epos - 1)) % (2 * n - 1) = epos - 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv, hmod]
  ext <;> dsimp only <;> omega

theorem lauEIdx_inj {k n i₁ e₁ i₂ e₂ : ℕ} (hn : 1 ≤ n)
    (hi₁ : 1 ≤ i₁) (he₁1 : 1 ≤ e₁) (he₁2 : e₁ ≤ 2 * n - 1)
    (hi₂ : 1 ≤ i₂) (he₂1 : 1 ≤ e₂) (he₂2 : e₂ ≤ 2 * n - 1)
    (heq : lauEIdx k n i₁ e₁ = lauEIdx k n i₂ e₂) :
    i₁ = i₂ ∧ e₁ = e₂ := by
  have h := congrArg (lauEUnidx k n) heq
  rw [lauEUnidx_idx hn hi₁ he₁1 he₁2, lauEUnidx_idx hn hi₂ he₂1 he₂2] at h
  exact Prod.mk.inj h

/-- Lau's base edge label on path `i`, edge position `epos`. -/
def lauELab (k n i epos : ℕ) : ℕ :=
  if epos % 2 = 1 then ((epos - 1) / 2) * k + i
  else (n + epos / 2 - 1) * k + i

/-- Lau's base vertex label on path `i`, vertex position `pos`. -/
def lauVLab (k n i pos : ℕ) : ℕ :=
  if pos = 2 * n - 1 then (4 * n - 2) * k + 1 - i
  else if pos % 2 = 1 then (4 * n - 2 * ((pos + 1) / 2) - 1) * k + 1 - 2 * i
  else (4 * n - 2 * (pos / 2) - 1) * k + 2 - 2 * i

def lauW1 (k n : ℕ) : ℕ := (5 * n - 3) * k + 1
def lauW2 (k n : ℕ) : ℕ := (5 * n - 2) * k + 2

theorem lauW1_lt_W2 (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : lauW1 k n < lauW2 k n := by
  unfold lauW1 lauW2
  have h1 : 5 * n - 2 = (5 * n - 3) + 1 := by omega
  rw [h1, Nat.add_mul, Nat.one_mul]
  omega

theorem lauW2_eq_W1_add (k n : ℕ) (hn : 1 ≤ n) : lauW2 k n = lauW1 k n + k + 1 := by
  unfold lauW1 lauW2
  have h1 : 5 * n - 2 = (5 * n - 3) + 1 := by omega
  rw [h1, Nat.add_mul, Nat.one_mul]
  omega

theorem lauELab_odd (k n i r : ℕ) (hr : 1 ≤ r) :
    lauELab k n i (2 * r - 1) = (r - 1) * k + i := by
  unfold lauELab
  have hodd : (2 * r - 1) % 2 = 1 := by omega
  have hq : (2 * r - 1 - 1) / 2 = r - 1 := by omega
  simp only [hodd, ite_true, hq]

theorem lauELab_even (k n i r : ℕ) (_hr : 1 ≤ r) :
    lauELab k n i (2 * r) = (n + r - 1) * k + i := by
  unfold lauELab
  have hev : ¬ ((2 * r) % 2 = 1) := by omega
  have hq : (2 * r) / 2 = r := by omega
  simp only [hev, ite_false, hq]

theorem lauVLab_term (k n i : ℕ) :
    lauVLab k n i (2 * n - 1) = (4 * n - 2) * k + 1 - i := by
  unfold lauVLab
  simp only [ite_true]

theorem lauVLab_odd (k n i r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    lauVLab k n i (2 * r - 1) = (4 * n - 2 * r - 1) * k + 1 - 2 * i := by
  unfold lauVLab
  have hnt : ¬ (2 * r - 1 = 2 * n - 1) := by omega
  have hodd : (2 * r - 1) % 2 = 1 := by omega
  have hq : (2 * r - 1 + 1) / 2 = r := by omega
  simp only [hnt, ite_false, hodd, ite_true, hq]

theorem lauVLab_even (k n i r : ℕ) (hr1 : 1 ≤ r) (_hr2 : r ≤ n - 1) :
    lauVLab k n i (2 * r) = (4 * n - 2 * r - 1) * k + 2 - 2 * i := by
  unfold lauVLab
  have hnt : ¬ (2 * r = 2 * n - 1) := by omega
  have hev : ¬ ((2 * r) % 2 = 1) := by omega
  have hq : (2 * r) / 2 = r := by omega
  simp only [hnt, ite_false, hev, hq]

theorem lau_odd_edge_sum (k n i r : ℕ) (hr1 : 1 ≤ r) (_hr2 : r ≤ n - 1) :
    lauELab k n i (2 * r - 1) + lauELab k n i (2 * r) = (n + 2 * r - 2) * k + 2 * i := by
  rw [lauELab_odd k n i r hr1, lauELab_even k n i r hr1]
  have h : (r - 1) + (n + r - 1) = n + 2 * r - 2 := by omega
  calc (r - 1) * k + i + ((n + r - 1) * k + i)
      = ((r - 1) + (n + r - 1)) * k + 2 * i := by ring
    _ = (n + 2 * r - 2) * k + 2 * i := by rw [h]

theorem lau_odd_weight_eq (k n i r : ℕ) (_hi1 : 1 ≤ i) (hi2 : i ≤ k) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    lauVLab k n i (2 * r - 1) + (lauELab k n i (2 * r - 1) + lauELab k n i (2 * r)) = lauW1 k n := by
  rw [lau_odd_edge_sum k n i r hr1 hr2, lauVLab_odd k n i r hr1 hr2]
  unfold lauW1
  have hsub : 2 * i ≤ (4 * n - 2 * r - 1) * k + 1 := by
    have h := Nat.mul_le_mul_right k (show 2 ≤ 4 * n - 2 * r - 1 by omega)
    omega
  have hadd : (4 * n - 2 * r - 1) + (n + 2 * r - 2) = 5 * n - 3 := by omega
  calc (4 * n - 2 * r - 1) * k + 1 - 2 * i + ((n + 2 * r - 2) * k + 2 * i)
      = (4 * n - 2 * r - 1) * k + (n + 2 * r - 2) * k + 1 := by omega
    _ = ((4 * n - 2 * r - 1) + (n + 2 * r - 2)) * k + 1 := by rw [Nat.add_mul]
    _ = (5 * n - 3) * k + 1 := by rw [hadd]

theorem lau_even_edge_sum (k n i r : ℕ) (hr1 : 1 ≤ r) (_hr2 : r ≤ n - 1) :
    lauELab k n i (2 * r) + lauELab k n i (2 * r + 1) = (n + 2 * r - 1) * k + 2 * i := by
  rw [lauELab_even k n i r hr1]
  have he2 : lauELab k n i (2 * r + 1) = r * k + i := by
    have h := lauELab_odd k n i (r + 1) (by omega)
    simpa [show 2 * (r + 1) - 1 = 2 * r + 1 by omega] using h
  rw [he2]
  have h : (n + r - 1) + r = n + 2 * r - 1 := by omega
  calc (n + r - 1) * k + i + (r * k + i)
      = ((n + r - 1) + r) * k + 2 * i := by ring
    _ = (n + 2 * r - 1) * k + 2 * i := by rw [h]

theorem lau_even_weight_eq (k n i r : ℕ) (_hi1 : 1 ≤ i) (hi2 : i ≤ k) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    lauVLab k n i (2 * r) + (lauELab k n i (2 * r) + lauELab k n i (2 * r + 1)) = lauW2 k n := by
  rw [lau_even_edge_sum k n i r hr1 hr2, lauVLab_even k n i r hr1 hr2]
  unfold lauW2
  have hsub : 2 * i ≤ (4 * n - 2 * r - 1) * k + 2 := by
    have h := Nat.mul_le_mul_right k (show 2 ≤ 4 * n - 2 * r - 1 by omega)
    omega
  have hadd : (4 * n - 2 * r - 1) + (n + 2 * r - 1) = 5 * n - 2 := by omega
  calc (4 * n - 2 * r - 1) * k + 2 - 2 * i + ((n + 2 * r - 1) * k + 2 * i)
      = (4 * n - 2 * r - 1) * k + (n + 2 * r - 1) * k + 2 := by omega
    _ = ((4 * n - 2 * r - 1) + (n + 2 * r - 1)) * k + 2 := by rw [Nat.add_mul]
    _ = (5 * n - 2) * k + 2 := by rw [hadd]

theorem lau_term_weight_eq (k n i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i ≤ k) (hn : 1 ≤ n) :
    lauVLab k n i (2 * n - 1) + lauELab k n i (2 * n - 1) = lauW1 k n := by
  rw [lauVLab_term, lauELab_odd k n i n hn]
  unfold lauW1
  have hsub : i ≤ (4 * n - 2) * k + 1 := by
    have h := Nat.mul_le_mul_right k (show 1 ≤ 4 * n - 2 by omega)
    omega
  have hadd : (4 * n - 2) + (n - 1) = 5 * n - 3 := by omega
  calc (4 * n - 2) * k + 1 - i + ((n - 1) * k + i)
      = (4 * n - 2) * k + (n - 1) * k + 1 := by omega
    _ = ((4 * n - 2) + (n - 1)) * k + 1 := by rw [Nat.add_mul]
    _ = (5 * n - 3) * k + 1 := by rw [hadd]

theorem lauELab_term_k (k n : ℕ) (hn : 1 ≤ n) :
    lauELab k n k (2 * n - 1) = n * k := by
  rw [lauELab_odd k n k n hn]
  have h : n - 1 + 1 = n := by omega
  calc (n - 1) * k + k = (n - 1 + 1) * k := by ring
    _ = n * k := by rw [h]

theorem lauVLab_term_k (k n : ℕ) (hn : 1 ≤ n) :
    lauVLab k n k (2 * n - 1) = (4 * n - 3) * k + 1 := by
  rw [lauVLab_term]
  have h : 4 * n - 2 = (4 * n - 3) + 1 := by omega
  rw [h, Nat.add_mul, Nat.one_mul]
  omega

theorem lauELab_bounds {k n i epos : ℕ} (_hk : 1 ≤ k) (hn : 2 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ k) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * n - 1) :
    1 ≤ lauELab k n i epos ∧ lauELab k n i epos ≤ (2 * n - 1) * k := by
  unfold lauELab
  by_cases hodd : epos % 2 = 1
  · simp only [hodd, ite_true]
    have hmul : (epos - 1) / 2 * k + k ≤ n * k := by
      calc (epos - 1) / 2 * k + k = ((epos - 1) / 2 + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k (by omega)
    have hnk : n * k ≤ (2 * n - 1) * k := Nat.mul_le_mul_right k (by omega)
    omega
  · simp only [hodd, ite_false]
    have hmul : (n + epos / 2 - 1) * k + k ≤ (2 * n - 1) * k := by
      have h : (n + epos / 2 - 1) + 1 = n + epos / 2 := by omega
      calc (n + epos / 2 - 1) * k + k = ((n + epos / 2 - 1) + 1) * k := by ring
        _ = (n + epos / 2) * k := by rw [h]
        _ ≤ (2 * n - 1) * k := Nat.mul_le_mul_right k (by omega)
    omega

theorem lauVLab_bounds {k n d i pos : ℕ} (_hk : 1 ≤ k) (hn : 2 ≤ n) (hd : d ≤ k)
    (hv : LauVertProp k n d (i, pos)) :
    (2 * n - 1) * k + 1 ≤ lauVLab k n i pos ∧ lauVLab k n i pos ≤ lauTotalCount k n d := by
  rcases hv with ⟨hi1, hi2, hp1, hp2⟩
  have hp_le : pos ≤ 2 * n - 1 := by
    dsimp only at hp2; by_cases h : i ≤ d
    · simp only [h, ite_true] at hp2; omega
    · simp only [h, ite_false] at hp2; omega
  rw [lauTotalCount_eq k n d (Nat.le_trans hd (Nat.le_mul_of_pos_left k (by omega)))]
  have hgap : (4 * n - 2) * k = (4 * n - 3) * k + k := by
    have h : 4 * n - 2 = (4 * n - 3) + 1 := by omega
    rw [h, Nat.add_mul, Nat.one_mul]
  have hcmp : (2 * n - 1) * k ≤ (4 * n - 3) * k := Nat.mul_le_mul_right k (by omega)
  unfold lauVLab
  by_cases hterm : pos = 2 * n - 1
  · simp only [hterm, ite_true]
    have hnd : d < i := by
      by_contra hle
      dsimp only at hp2
      simp only [show i ≤ d by omega, ite_true] at hp2
      omega
    omega
  · simp only [hterm, ite_false]
    by_cases hodd : pos % 2 = 1
    · simp only [hodd, ite_true]
      have h1 : (4 * n - 2 * ((pos + 1) / 2) - 1) * k =
          (4 * n - 2 * ((pos + 1) / 2) - 3) * k + 2 * k := by
        have h : 4 * n - 2 * ((pos + 1) / 2) - 1 = (4 * n - 2 * ((pos + 1) / 2) - 3) + 2 := by omega
        rw [h, Nat.add_mul]
      have hlo : (2 * n - 1) * k ≤ (4 * n - 2 * ((pos + 1) / 2) - 3) * k :=
        Nat.mul_le_mul_right k (by omega)
      have hhi : (4 * n - 2 * ((pos + 1) / 2) - 1) * k ≤ (4 * n - 3) * k :=
        Nat.mul_le_mul_right k (by omega)
      omega
    · simp only [hodd, ite_false]
      have h1 : (4 * n - 2 * (pos / 2) - 1) * k = (4 * n - 2 * (pos / 2) - 3) * k + 2 * k := by
        have h : 4 * n - 2 * (pos / 2) - 1 = (4 * n - 2 * (pos / 2) - 3) + 2 := by omega
        rw [h, Nat.add_mul]
      have hlo : (2 * n - 1) * k ≤ (4 * n - 2 * (pos / 2) - 3) * k :=
        Nat.mul_le_mul_right k (by omega)
      have hhi : (4 * n - 2 * (pos / 2) - 1) * k ≤ (4 * n - 3) * k :=
        Nat.mul_le_mul_right k (by omega)
      omega

theorem lauELab_inj {k n i₁ e₁ i₂ e₂ : ℕ} (_hk : 1 ≤ k) (_hn : 2 ≤ n)
    (hi₁1 : 1 ≤ i₁) (hi₁2 : i₁ ≤ k) (he₁1 : 1 ≤ e₁) (he₁2 : e₁ ≤ 2 * n - 1)
    (hi₂1 : 1 ≤ i₂) (hi₂2 : i₂ ≤ k) (he₂1 : 1 ≤ e₂) (he₂2 : e₂ ≤ 2 * n - 1)
    (heq : lauELab k n i₁ e₁ = lauELab k n i₂ e₂) :
    i₁ = i₂ ∧ e₁ = e₂ := by
  have hstrip : ∀ a b : ℕ, a * k + i₁ = b * k + i₂ → a = b ∧ i₁ = i₂ := by
    intro a b hab
    by_cases h : a = b
    · subst h; exact ⟨rfl, by omega⟩
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have h1 : (a + 1) * k ≤ b * k := Nat.mul_le_mul_right k hlt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · have h1 : (b + 1) * k ≤ a * k := Nat.mul_le_mul_right k hgt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
  unfold lauELab at heq
  by_cases h1 : e₁ % 2 = 1 <;> by_cases h2 : e₂ % 2 = 1
  · simp only [h1, h2, ite_true] at heq
    have ⟨hq, hi⟩ := hstrip _ _ heq
    exact ⟨hi, by omega⟩
  · simp only [h1, h2, ite_true, ite_false] at heq
    have ⟨hq, _⟩ := hstrip _ _ heq
    omega
  · simp only [h1, h2, ite_true, ite_false] at heq
    have ⟨hq, _⟩ := hstrip _ _ heq
    omega
  · simp only [h1, h2, ite_false] at heq
    have ⟨hq, hi⟩ := hstrip _ _ heq
    exact ⟨hi, by omega⟩

theorem lauVLab_inj {k n d i₁ p₁ i₂ p₂ : ℕ} (_hk : 1 ≤ k) (hn : 2 ≤ n) (__hd : d ≤ k)
    (h₁ : LauVertProp k n d (i₁, p₁)) (h₂ : LauVertProp k n d (i₂, p₂))
    (heq : lauVLab k n i₁ p₁ = lauVLab k n i₂ p₂) :
    i₁ = i₂ ∧ p₁ = p₂ := by
  rcases h₁ with ⟨hi₁1, hi₁2, hp₁1, hp₁2⟩
  rcases h₂ with ⟨hi₂1, hi₂2, hp₂1, hp₂2⟩
  have hp₁_le : p₁ ≤ 2 * n - 1 := by
    dsimp only at hp₁2; by_cases h : i₁ ≤ d
    · simp only [h, ite_true] at hp₁2; omega
    · simp only [h, ite_false] at hp₁2; omega
  have hp₂_le : p₂ ≤ 2 * n - 1 := by
    dsimp only at hp₂2; by_cases h : i₂ ≤ d
    · simp only [h, ite_true] at hp₂2; omega
    · simp only [h, ite_false] at hp₂2; omega
  have hstrip2 : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ 2 * k → 1 ≤ c₂ → c₂ ≤ 2 * k →
      a * k + c₁ = b * k + c₂ →
      (a = b ∧ c₁ = c₂) ∨
      (a + 1 = b ∧ c₁ = c₂ + k) ∨
      (b + 1 = a ∧ c₂ = c₁ + k) := by
    intro a b _ _ c₁ c₂ _ hc₁2 hc₂1 hc₂2 hab
    by_cases h : a = b
    · subst h; exact Or.inl ⟨rfl, by omega⟩
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · by_cases h1 : a + 1 = b
        · subst h1; rw [Nat.add_mul, Nat.one_mul] at hab; exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · have h3 : a * k + 2 * k ≤ b * k := by
            have := Nat.mul_le_mul_right k (show a + 2 ≤ b by omega)
            rwa [Nat.add_mul] at this
          have hlt2 : a * k + c₁ < b * k + c₂ :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_left hc₁2 _)
              (Nat.lt_of_le_of_lt h3 (Nat.lt_add_of_pos_right (by omega)))
          exact absurd hab (ne_of_lt hlt2)
      · by_cases h1 : b + 1 = a
        · subst h1; rw [Nat.add_mul, Nat.one_mul] at hab; exact Or.inr (Or.inr ⟨rfl, by omega⟩)
        · have h3 : b * k + 2 * k ≤ a * k := by
            have := Nat.mul_le_mul_right k (show b + 2 ≤ a by omega)
            rwa [Nat.add_mul] at this
          have hlt2 : b * k + c₂ < a * k + c₁ :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_left hc₂2 _)
              (Nat.lt_of_le_of_lt h3 (Nat.lt_add_of_pos_right (by omega)))
          exact absurd hab.symm (ne_of_lt hlt2)
  have hgap : (4 * n - 2) * k = (4 * n - 3) * k + k := by
    have h : 4 * n - 2 = (4 * n - 3) + 1 := by omega
    rw [h, Nat.add_mul, Nat.one_mul]
  unfold lauVLab at heq
  by_cases ht1 : p₁ = 2 * n - 1 <;> by_cases ht2 : p₂ = 2 * n - 1
  · simp only [ht1, ht2, ite_true] at heq
    have hs1 : i₁ ≤ (4 * n - 2) * k + 1 := by
      have h := Nat.mul_le_mul_right k (show 1 ≤ 4 * n - 2 by omega); omega
    have hs2 : i₂ ≤ (4 * n - 2) * k + 1 := by
      have h := Nat.mul_le_mul_right k (show 1 ≤ 4 * n - 2 by omega); omega
    exact ⟨by omega, by omega⟩
  · simp only [ht1, ht2, ite_true, ite_false] at heq
    by_cases hodd2 : p₂ % 2 = 1
    · simp only [hodd2, ite_true] at heq
      have hhi : (4 * n - 2 * ((p₂ + 1) / 2) - 1) * k ≤ (4 * n - 3) * k :=
        Nat.mul_le_mul_right k (by omega)
      omega
    · simp only [hodd2, ite_false] at heq
      have hhi : (4 * n - 2 * (p₂ / 2) - 1) * k ≤ (4 * n - 3) * k :=
        Nat.mul_le_mul_right k (by omega)
      omega
  · simp only [ht1, ht2, ite_true, ite_false] at heq
    by_cases hodd1 : p₁ % 2 = 1
    · simp only [hodd1, ite_true] at heq
      have hhi : (4 * n - 2 * ((p₁ + 1) / 2) - 1) * k ≤ (4 * n - 3) * k :=
        Nat.mul_le_mul_right k (by omega)
      omega
    · simp only [hodd1, ite_false] at heq
      have hhi : (4 * n - 2 * (p₁ / 2) - 1) * k ≤ (4 * n - 3) * k :=
        Nat.mul_le_mul_right k (by omega)
      omega
  · simp only [ht1, ht2, ite_false] at heq
    by_cases hodd1 : p₁ % 2 = 1 <;> by_cases hodd2 : p₂ % 2 = 1
    · simp only [hodd1, hodd2, ite_true] at heq
      have hs1 : 2 * i₁ ≤ (4 * n - 2 * ((p₁ + 1) / 2) - 1) * k + 1 := by
        have h := Nat.mul_le_mul_right k (show 2 ≤ 4 * n - 2 * ((p₁ + 1) / 2) - 1 by omega); omega
      have hs2 : 2 * i₂ ≤ (4 * n - 2 * ((p₂ + 1) / 2) - 1) * k + 1 := by
        have h := Nat.mul_le_mul_right k (show 2 ≤ 4 * n - 2 * ((p₂ + 1) / 2) - 1 by omega); omega
      have hsum : (4 * n - 2 * ((p₁ + 1) / 2) - 1) * k + (2 * i₂) =
          (4 * n - 2 * ((p₂ + 1) / 2) - 1) * k + (2 * i₁) := by omega
      rcases hstrip2 _ _ (by omega) (by omega) _ _ (by omega) (by omega) (by omega) (by omega) hsum with
        ⟨ha, hc⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
      · exact ⟨by omega, by omega⟩
      · omega
      · omega
    · simp only [hodd1, hodd2, ite_true, ite_false] at heq
      have hs1 : 2 * i₁ ≤ (4 * n - 2 * ((p₁ + 1) / 2) - 1) * k + 1 := by
        have h := Nat.mul_le_mul_right k (show 2 ≤ 4 * n - 2 * ((p₁ + 1) / 2) - 1 by omega); omega
      have hs2 : 2 * i₂ ≤ (4 * n - 2 * (p₂ / 2) - 1) * k + 2 := by
        have h := Nat.mul_le_mul_right k (show 2 ≤ 4 * n - 2 * (p₂ / 2) - 1 by omega); omega
      have hsum : (4 * n - 2 * ((p₁ + 1) / 2) - 1) * k + (2 * i₂ + 1) =
          (4 * n - 2 * (p₂ / 2) - 1) * k + (2 * i₁ + 2) := by omega
      by_cases hrow : (p₁ + 1) / 2 = p₂ / 2
      · rw [hrow] at hsum; omega
      · rcases lt_or_gt_of_ne hrow with hlt | hgt
        · have h2 : (4 * n - 2 * (p₂ / 2) - 1 + 2) * k ≤ (4 * n - 2 * ((p₁ + 1) / 2) - 1) * k :=
            Nat.mul_le_mul_right k (by omega)
          rw [Nat.add_mul] at h2; omega
        · have h2 : (4 * n - 2 * ((p₁ + 1) / 2) - 1 + 2) * k ≤ (4 * n - 2 * (p₂ / 2) - 1) * k :=
            Nat.mul_le_mul_right k (by omega)
          rw [Nat.add_mul] at h2; omega
    · simp only [hodd1, hodd2, ite_true, ite_false] at heq
      have hs1 : 2 * i₁ ≤ (4 * n - 2 * (p₁ / 2) - 1) * k + 2 := by
        have h := Nat.mul_le_mul_right k (show 2 ≤ 4 * n - 2 * (p₁ / 2) - 1 by omega); omega
      have hs2 : 2 * i₂ ≤ (4 * n - 2 * ((p₂ + 1) / 2) - 1) * k + 1 := by
        have h := Nat.mul_le_mul_right k (show 2 ≤ 4 * n - 2 * ((p₂ + 1) / 2) - 1 by omega); omega
      have hsum : (4 * n - 2 * (p₁ / 2) - 1) * k + (2 * i₂ + 2) =
          (4 * n - 2 * ((p₂ + 1) / 2) - 1) * k + (2 * i₁ + 1) := by omega
      by_cases hrow : p₁ / 2 = (p₂ + 1) / 2
      · rw [hrow] at hsum; omega
      · rcases lt_or_gt_of_ne hrow with hlt | hgt
        · have h2 : (4 * n - 2 * ((p₂ + 1) / 2) - 1 + 2) * k ≤ (4 * n - 2 * (p₁ / 2) - 1) * k :=
            Nat.mul_le_mul_right k (by omega)
          rw [Nat.add_mul] at h2; omega
        · have h2 : (4 * n - 2 * (p₁ / 2) - 1 + 2) * k ≤ (4 * n - 2 * ((p₂ + 1) / 2) - 1) * k :=
            Nat.mul_le_mul_right k (by omega)
          rw [Nat.add_mul] at h2; omega
    · simp only [hodd1, hodd2, ite_false] at heq
      have hs1 : 2 * i₁ ≤ (4 * n - 2 * (p₁ / 2) - 1) * k + 2 := by
        have h := Nat.mul_le_mul_right k (show 2 ≤ 4 * n - 2 * (p₁ / 2) - 1 by omega); omega
      have hs2 : 2 * i₂ ≤ (4 * n - 2 * (p₂ / 2) - 1) * k + 2 := by
        have h := Nat.mul_le_mul_right k (show 2 ≤ 4 * n - 2 * (p₂ / 2) - 1 by omega); omega
      have hsum : (4 * n - 2 * (p₁ / 2) - 1) * k + (2 * i₂) =
          (4 * n - 2 * (p₂ / 2) - 1) * k + (2 * i₁) := by omega
      rcases hstrip2 _ _ (by omega) (by omega) _ _ (by omega) (by omega) (by omega) (by omega) hsum with
        ⟨ha, hc⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
      · exact ⟨by omega, by omega⟩
      · omega
      · omega

theorem lau_perm_labeling_inj {k n d : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hd : d ≤ k)
    (σ : Equiv.Perm (Fin (lauVertCount k n d))) :
    let hv : Fin (lauVertCount k n d) → ℕ := fun v =>
      let ip := lauUnidx k n d (σ v).val
      lauVLab k n ip.1 ip.2
    let he : Fin (lauEdgeCount k n) → ℕ := fun e =>
      let ie := lauEUnidx k n e.val
      lauELab k n ie.1 ie.2
    Function.Injective (Sum.elim hv he) := by
  intro hv he a b hab
  cases a with
  | inl v₁ =>
    cases b with
    | inl v₂ =>
      dsimp only [Sum.elim_inl, hv] at hab
      have h1 := lauIdx_unidx hn hd (σ v₁).isLt
      have h2 := lauIdx_unidx hn hd (σ v₂).isLt
      have ⟨hi, hp⟩ := lauVLab_inj hk hn hd h1.1 h2.1 hab
      have heq_p : lauUnidx k n d (σ v₁).val = lauUnidx k n d (σ v₂).val := Prod.ext hi hp
      have hidx : (σ v₁).val = (σ v₂).val := by
        calc (σ v₁).val = lauIdx k n d (lauUnidx k n d (σ v₁).val).1 (lauUnidx k n d (σ v₁).val).2 := h1.2.symm
          _ = lauIdx k n d (lauUnidx k n d (σ v₂).val).1 (lauUnidx k n d (σ v₂).val).2 := by rw [heq_p]
          _ = (σ v₂).val := h2.2
      exact congrArg Sum.inl (σ.injective (Fin.ext hidx))
    | inr e₂ =>
      dsimp only [Sum.elim_inl, Sum.elim_inr, hv, he] at hab
      have h1 := lauIdx_unidx hn hd (σ v₁).isLt
      have h2 := lauEIdx_unidx (by omega) e₂.isLt
      have hvlo := (lauVLab_bounds hk hn hd h1.1).1
      have hehi := (lauELab_bounds hk hn h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1).2
      exact absurd (hab ▸ hvlo) (by omega)
  | inr e₁ =>
    cases b with
    | inl v₂ =>
      dsimp only [Sum.elim_inl, Sum.elim_inr, hv, he] at hab
      have h1 := lauEIdx_unidx (by omega) e₁.isLt
      have h2 := lauIdx_unidx hn hd (σ v₂).isLt
      have hvlo := (lauVLab_bounds hk hn hd h2.1).1
      have hehi := (lauELab_bounds hk hn h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1).2
      exact absurd (hab.symm ▸ hvlo) (by omega)
    | inr e₂ =>
      dsimp only [Sum.elim_inr, he] at hab
      have h1 := lauEIdx_unidx (by omega) e₁.isLt
      have h2 := lauEIdx_unidx (by omega) e₂.isLt
      have ⟨hi, heq⟩ := lauELab_inj hk hn h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 hab
      have heq_p : lauEUnidx k n e₁.val = lauEUnidx k n e₂.val := Prod.ext hi heq
      have hidx : e₁.val = e₂.val := by
        calc e₁.val = lauEIdx k n (lauEUnidx k n e₁.val).1 (lauEUnidx k n e₁.val).2 := h1.2.2.2.2.symm
          _ = lauEIdx k n (lauEUnidx k n e₂.val).1 (lauEUnidx k n e₂.val).2 := by rw [heq_p]
          _ = e₂.val := h2.2.2.2.2
      exact congrArg Sum.inr (Fin.ext hidx)

/-- Self-contained cycle shift on a `Nodup` list: sends `L[(j + 1) % L.length]` to `L[j]`,
    and fixes elements outside `L`. -/
def listShiftFun {α : Type*} [DecidableEq α] (L : List α) (x : α) : α :=
  match L.idxOf? x with
  | none => x
  | some j =>
    if h : L.length = 0 then x
    else L[(j + L.length - 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))

def listShiftInv {α : Type*} [DecidableEq α] (L : List α) (x : α) : α :=
  match L.idxOf? x with
  | none => x
  | some j =>
    if h : L.length = 0 then x
    else L[(j + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))

theorem idxOf?_getElem_of_nodup {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (j : ℕ) (hj : j < L.length) :
    L.idxOf? (L[j]'hj) = some j := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨hj, rfl, ?_⟩
  intro k hk heq
  have hlt : k < L.length := lt_trans hk hj
  have := (List.Nodup.getElem_inj_iff hnd).mp heq
  omega

theorem listShiftFun_not_mem {α : Type*} [DecidableEq α] {L : List α} {x : α} (hx : x ∉ L) :
    listShiftFun L x = x := by
  unfold listShiftFun
  rw [List.idxOf?_eq_none_iff.mpr hx]

theorem listShiftInv_not_mem {α : Type*} [DecidableEq α] {L : List α} {x : α} (hx : x ∉ L) :
    listShiftInv L x = x := by
  unfold listShiftInv
  rw [List.idxOf?_eq_none_iff.mpr hx]

theorem listShiftFun_get {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (j : ℕ) (hj : j < L.length) :
    listShiftFun L (L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))) = L[j] := by
  have hlen : ¬ (L.length = 0) := by omega
  unfold listShiftFun
  rw [idxOf?_getElem_of_nodup hnd _ _]; simp only [hlen, dite_false]
  congr 1
  have h1 : ((j + 1) % L.length + L.length - 1) % L.length = j := by
    by_cases hlast : j + 1 = L.length
    · rw [hlast, Nat.mod_self, Nat.zero_add]
      have : L.length - 1 = j := by omega
      rw [this, Nat.mod_eq_of_lt hj]
    · have hlt : j + 1 < L.length := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : j + 1 + L.length - 1 = j + L.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  exact h1

theorem listShiftInv_get {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (j : ℕ) (hj : j < L.length) :
    listShiftInv L (L[j]'hj) = L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  have hlen : ¬ (L.length = 0) := by omega
  unfold listShiftInv
  rw [idxOf?_getElem_of_nodup hnd j hj]; simp only [hlen, dite_false]

theorem listShiftFun_mem {α : Type*} [DecidableEq α] {L : List α} {x : α} (hx : x ∈ L) :
    listShiftFun L x ∈ L := by
  unfold listShiftFun
  cases h : L.idxOf? x with
  | none => exact hx
  | some j =>
    split_ifs with hl
    · exact hx
    · exact List.getElem_mem _

def cycleShift {α : Type*} [DecidableEq α] (L : List α) : Equiv.Perm α :=
  if hnd : L.Nodup then
    { toFun := listShiftFun L
      invFun := listShiftInv L
      left_inv := by
        intro x
        by_cases hx : x ∈ L
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
          have hpos : 0 < L.length := by omega
          have hk_eq : k = ((k + L.length - 1) % L.length + 1) % L.length := by
            by_cases hk0 : k = 0
            · subst hk0
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length),
                  Nat.sub_add_cancel hpos, Nat.mod_self]
            · have : k + L.length - 1 = (k - 1) + L.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < L.length),
                  Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_eq_of_lt hk]
          have hstep := listShiftFun_get hnd ((k + L.length - 1) % L.length) (Nat.mod_lt _ hpos)
          have hidx_eq : L[((k + L.length - 1) % L.length + 1) % L.length]'(Nat.mod_lt _ hpos) = L[k]'hk := by
            congr 1; exact hk_eq.symm
          rw [hidx_eq] at hstep
          rw [hstep, listShiftInv_get hnd _ _, ← hidx_eq]
        · rw [listShiftFun_not_mem hx, listShiftInv_not_mem hx]
      right_inv := by
        intro x
        by_cases hx : x ∈ L
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          rw [listShiftInv_get hnd j hj, listShiftFun_get hnd j hj]
        · rw [listShiftInv_not_mem hx, listShiftFun_not_mem hx] }
  else Equiv.refl α

def cyclesShift {α : Type*} [DecidableEq α] : List (List α) → Equiv.Perm α
  | [] => Equiv.refl α
  | L :: rest => cycleShift L * cyclesShift rest

theorem cycleShift_not_mem {α : Type*} [DecidableEq α] {L : List α} {x : α} (hx : x ∉ L) :
    cycleShift L x = x := by
  unfold cycleShift
  split_ifs with hnd
  · exact listShiftFun_not_mem hx
  · rfl

theorem cycleShift_get {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (j : ℕ) (hj : j < L.length) :
    cycleShift L (L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))) = L[j] := by
  unfold cycleShift
  simp only [hnd, dite_true]
  exact listShiftFun_get hnd j hj

theorem cycleShift_mem {α : Type*} [DecidableEq α] {L : List α} {x : α} (hx : x ∈ L) :
    cycleShift L x ∈ L := by
  unfold cycleShift
  split_ifs with hnd
  · exact listShiftFun_mem hx
  · exact hx

theorem cyclesShift_not_mem {α : Type*} [DecidableEq α] {Ls : List (List α)} {x : α}
    (hx : ∀ L ∈ Ls, x ∉ L) :
    cyclesShift Ls x = x := by
  induction Ls with
  | nil => rfl
  | cons L rest ih =>
    change cycleShift L (cyclesShift rest x) = x
    rw [ih (fun M hM => hx M (List.mem_cons_of_mem _ hM))]
    exact cycleShift_not_mem (hx L List.mem_cons_self)

theorem cyclesShift_apply_of_mem {α : Type*} [DecidableEq α] {Ls : List (List α)}
    (hnd : ∀ L ∈ Ls, L.Nodup)
    (hdisj : Ls.Pairwise (fun A B => ∀ x, x ∈ A → x ∉ B))
    {L : List α} (hL : L ∈ Ls) {x : α} (hx : x ∈ L) :
    cyclesShift Ls x = cycleShift L x := by
  induction Ls with
  | nil => cases hL
  | cons M rest ih =>
    rw [List.pairwise_cons] at hdisj
    change cycleShift M (cyclesShift rest x) = cycleShift L x
    rcases List.mem_cons.mp hL with rfl | hrest
    · have hnotin : ∀ N ∈ rest, x ∉ N := fun N hN => hdisj.1 N hN x hx
      rw [cyclesShift_not_mem hnotin]
    · have hres_mem : cycleShift L x ∈ L := cycleShift_mem hx
      have hres_notM : cycleShift L x ∉ M := fun hM => hdisj.1 L hrest _ hM hres_mem
      rw [ih (fun N hN => hnd N (List.mem_cons_of_mem _ hN)) hdisj.2 hrest]
      exact cycleShift_not_mem hres_notM

theorem cyclesShift_get_elem {α : Type*} [DecidableEq α] {Ls : List (List α)}
    (hnd : ∀ L ∈ Ls, L.Nodup)
    (hdisj : Ls.Pairwise (fun A B => ∀ x, x ∈ A → x ∉ B))
    {L : List α} (hL : L ∈ Ls) (j : ℕ) (hj : j < L.length) :
    cyclesShift Ls (L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))) = L[j] := by
  have hx : L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈ L := List.getElem_mem _
  rw [cyclesShift_apply_of_mem hnd hdisj hL hx]
  exact cycleShift_get (hnd L hL) j hj

theorem reachable_of_chain {p m : ℕ} (G : ExplicitGraph p m)
    (f : ℕ → Fin p) (a b : ℕ) (hab : a ≤ b)
    (hstep : ∀ t, a ≤ t → t < b → G.toSimpleGraph.Adj (f t) (f (t + 1))) :
    G.toSimpleGraph.Reachable (f a) (f b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega) (fun t h1 h2 => hstep t h1 (by omega))
    have h2 : G.toSimpleGraph.Reachable (f (a + k)) (f (a + k + 1)) :=
      (hstep (a + k) (by omega) (by omega)).reachable
    exact h1.trans (by simpa [Nat.add_assoc] using h2)

theorem weightOf_eq_of_mem_iff {p m : ℕ} (G : ExplicitGraph p m) (x : Fin p)
    (S : Finset (Fin m)) (hS : ∀ e : Fin m, (G.eu e = x ∨ G.ev e = x) ↔ e ∈ S) :
    G.weightOf x = G.hv x + ∑ e ∈ S, G.he e := by
  unfold ExplicitGraph.weightOf ExplicitGraph.incEdges
  congr 1
  have hEq : Finset.univ.filter (fun e : Fin m => G.eu e = x ∨ G.ev e = x) = S := by
    ext e; simp [hS e]
  rw [hEq]

theorem card_incEdges_eq_of_mem_iff {p m : ℕ} (G : ExplicitGraph p m) (x : Fin p)
    (S : Finset (Fin m)) (hS : ∀ e : Fin m, (G.eu e = x ∨ G.ev e = x) ↔ e ∈ S) :
    (G.incEdges x).card = S.card := by
  unfold ExplicitGraph.incEdges
  have hEq : Finset.univ.filter (fun e : Fin m => G.eu e = x ∨ G.ev e = x) = S := by
    ext e; simp [hS e]
  rw [hEq]

end FA1D
