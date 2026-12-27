import LauRewire

namespace FA1D

/-- Step functions for Case 3: `k = 4*m + 3`, `delta = m + 1`, `step = 2*m + 2`. -/
def c3SuccOdd (k delta p : ℕ) : ℕ :=
  if p + delta ≤ k then p + delta else p + delta - k

def c3WrapOdd (k delta p : ℕ) : ℕ :=
  if p + delta ≤ k then 0 else 1

def c3PredEven (k delta p : ℕ) : ℕ :=
  if delta < p then p - delta else p + k - delta

def c3WrapEven (_k delta p : ℕ) : ℕ :=
  if delta < p then 0 else 1

theorem c3SuccOdd_bounds {k delta p : ℕ} (hd1 : 1 ≤ delta) (hdk : delta < k)
    (hp1 : 1 ≤ p) (hp2 : p ≤ k) :
    1 ≤ c3SuccOdd k delta p ∧ c3SuccOdd k delta p ≤ k := by
  unfold c3SuccOdd; split_ifs <;> omega

theorem c3PredEven_bounds {k delta p : ℕ} (hd1 : 1 ≤ delta) (hdk : delta < k)
    (hp1 : 1 ≤ p) (hp2 : p ≤ k) :
    1 ≤ c3PredEven k delta p ∧ c3PredEven k delta p ≤ k := by
  unfold c3PredEven; split_ifs <;> omega

theorem c3SuccOdd_inv {k delta p : ℕ} (_hdk : delta ≤ k) :
    c3SuccOdd k delta p + c3WrapOdd k delta p * k = p + delta := by
  unfold c3SuccOdd c3WrapOdd; split_ifs <;> omega

theorem c3PredEven_inv {k delta p : ℕ} (_hdk : delta ≤ k) (_hp : p ≤ k) :
    c3PredEven k delta p + delta = p + c3WrapEven k delta p * k := by
  unfold c3PredEven c3WrapEven; split_ifs <;> omega

def c3OddIter (k delta : ℕ) : ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | 0, ps => ps
  | j + 1, ps =>
    let q := c3OddIter k delta j ps
    (c3SuccOdd k delta q.1, q.2 + c3WrapOdd k delta q.1)

def c3EvenIter (k delta : ℕ) : ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | 0, ps => ps
  | j + 1, ps =>
    let q := c3EvenIter k delta j ps
    (c3PredEven k delta q.1, q.2 - c3WrapEven k delta q.1)

theorem c3OddIter_bounds {k delta : ℕ} (hd1 : 1 ≤ delta) (hdk : delta < k)
    {p₀ s₀ : ℕ} (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ k) (j : ℕ) :
    1 ≤ (c3OddIter k delta j (p₀, s₀)).1 ∧
    (c3OddIter k delta j (p₀, s₀)).1 ≤ k ∧
    s₀ ≤ (c3OddIter k delta j (p₀, s₀)).2 ∧
    (c3OddIter k delta j (p₀, s₀)).2 ≤ s₀ + j := by
  induction j with
  | zero => simp [c3OddIter, hp1, hp2]
  | succ j ih =>
    dsimp only [c3OddIter]
    have hb := c3SuccOdd_bounds hd1 hdk ih.1 ih.2.1
    have hw : c3WrapOdd k delta (c3OddIter k delta j (p₀, s₀)).1 ≤ 1 := by
      unfold c3WrapOdd; split_ifs <;> omega
    exact ⟨hb.1, hb.2, by omega, by omega⟩

theorem c3OddIter_s_upper {k delta : ℕ} (hdk : delta < k)
    (p₀ s₀ : ℕ) (j : ℕ) :
    (c3OddIter k delta j (p₀, s₀)).2 * k + (c3OddIter k delta j (p₀, s₀)).1 =
      s₀ * k + p₀ + j * delta := by
  induction j with
  | zero => simp [c3OddIter]
  | succ j ih =>
    dsimp only [c3OddIter]
    have hinv := c3SuccOdd_inv (p := (c3OddIter k delta j (p₀, s₀)).1) (Nat.le_of_lt hdk)
    have hadd := Nat.add_mul (c3OddIter k delta j (p₀, s₀)).2
      (c3WrapOdd k delta (c3OddIter k delta j (p₀, s₀)).1) k
    have hmul := Nat.add_mul j 1 delta
    omega

theorem c3OddIter_s_le {k delta : ℕ} (hd1 : 1 ≤ delta) (hdk : delta < k)
    {p₀ s₀ : ℕ} (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ k) (j : ℕ) :
    (c3OddIter k delta j (p₀, s₀)).2 ≤ s₀ + (j / k + 2) * delta := by
  have h := c3OddIter_s_upper hdk p₀ s₀ j
  have hdm : j = (j / k) * k + j % k := by
    have := Nat.div_add_mod j k
    rw [Nat.mul_comm] at this
    exact this.symm
  have hmod : j % k < k := Nat.mod_lt j (by omega)
  have hj_le : j ≤ (j / k + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h1 : j * delta ≤ (j / k + 1) * delta * k := by
    calc j * delta ≤ ((j / k + 1) * k) * delta := Nat.mul_le_mul_right delta hj_le
      _ = (j / k + 1) * delta * k := by ring
  have hp_lt : p₀ ≤ delta * k := by
    calc p₀ ≤ k := hp2
      _ = 1 * k := by ring
      _ ≤ delta * k := Nat.mul_le_mul_right k hd1
  have hbound : (c3OddIter k delta j (p₀, s₀)).2 * k ≤ (s₀ + (j / k + 2) * delta) * k := by
    have hpos : (c3OddIter k delta j (p₀, s₀)).1 ≥ 1 := (c3OddIter_bounds hd1 hdk hp1 hp2 j).1
    have hrhs : (s₀ + (j / k + 2) * delta) * k = s₀ * k + (j / k + 1) * delta * k + delta * k := by ring
    omega
  exact Nat.le_of_mul_le_mul_right hbound (by omega)

theorem c3OddIter_inj {k delta : ℕ} (hd1 : 1 ≤ delta) (hdk : delta < k)
    {p₀ s₀ : ℕ} {i j : ℕ}
    (heq : c3OddIter k delta i (p₀, s₀) = c3OddIter k delta j (p₀, s₀)) :
    i = j := by
  have hi := c3OddIter_s_upper hdk p₀ s₀ i
  have hj := c3OddIter_s_upper hdk p₀ s₀ j
  rw [heq] at hi
  have hmul : i * delta = j * delta := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

theorem c3EvenIter_bounds_inv {k delta : ℕ} (hd1 : 1 ≤ delta) (hdk : delta < k)
    {p₀ s₀ : ℕ} (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ k) (j : ℕ) (hs : j ≤ s₀) :
    1 ≤ (c3EvenIter k delta j (p₀, s₀)).1 ∧
    (c3EvenIter k delta j (p₀, s₀)).1 ≤ k ∧
    s₀ - j ≤ (c3EvenIter k delta j (p₀, s₀)).2 ∧
    (c3EvenIter k delta j (p₀, s₀)).2 ≤ s₀ ∧
    (c3EvenIter k delta j (p₀, s₀)).2 * k + (c3EvenIter k delta j (p₀, s₀)).1 + j * delta =
      s₀ * k + p₀ := by
  induction j with
  | zero => simp only [c3EvenIter, Nat.zero_mul, Nat.add_zero]; exact ⟨hp1, hp2, by omega, le_rfl, trivial⟩
  | succ j ih =>
    have ih' := ih (by omega)
    dsimp only [c3EvenIter]
    have hb := c3PredEven_bounds hd1 hdk ih'.1 ih'.2.1
    have hw : c3WrapEven k delta (c3EvenIter k delta j (p₀, s₀)).1 ≤ 1 := by
      unfold c3WrapEven; split_ifs <;> omega
    have hs_ge : 1 ≤ (c3EvenIter k delta j (p₀, s₀)).2 := by omega
    have hinv := c3PredEven_inv (p := (c3EvenIter k delta j (p₀, s₀)).1) (Nat.le_of_lt hdk) ih'.2.1
    have hsub : ((c3EvenIter k delta j (p₀, s₀)).2 - c3WrapEven k delta (c3EvenIter k delta j (p₀, s₀)).1) * k +
        c3WrapEven k delta (c3EvenIter k delta j (p₀, s₀)).1 * k =
        (c3EvenIter k delta j (p₀, s₀)).2 * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hmul := Nat.add_mul j 1 delta
    refine ⟨hb.1, hb.2, by omega, by omega, by omega⟩

/-- Direct bound for `c3EvenIter` when `k = 4*m + 3`, `delta = m + 1`, `j < k`, `s₀ ≥ 2*delta`. -/
theorem c3EvenIter_step_bounds {m p₀ s₀ j : ℕ}
    (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 4 * m + 3)
    (hs : 2 * (m + 1) ≤ s₀) (hj : j ≤ 4 * m + 3) :
    let k := 4 * m + 3
    let delta := m + 1
    1 ≤ (c3EvenIter k delta j (p₀, s₀)).1 ∧
    (c3EvenIter k delta j (p₀, s₀)).1 ≤ k ∧
    s₀ - delta ≤ (c3EvenIter k delta j (p₀, s₀)).2 ∧
    (c3EvenIter k delta j (p₀, s₀)).2 ≤ s₀ ∧
    (c3EvenIter k delta j (p₀, s₀)).2 * k + (c3EvenIter k delta j (p₀, s₀)).1 + j * delta =
      s₀ * k + p₀ := by
  intro k delta
  have hd1 : 1 ≤ delta := by omega
  have hdk : delta < k := by omega
  induction j with
  | zero => simp only [c3EvenIter, Nat.zero_mul, Nat.add_zero]; exact ⟨hp1, hp2, by omega, le_rfl, trivial⟩
  | succ j ih =>
    have ih' := ih (by omega)
    dsimp only [c3EvenIter]
    have hb := c3PredEven_bounds hd1 hdk ih'.1 ih'.2.1
    have hw : c3WrapEven k delta (c3EvenIter k delta j (p₀, s₀)).1 ≤ 1 := by
      unfold c3WrapEven; split_ifs <;> omega
    have hs_ge : 1 ≤ (c3EvenIter k delta j (p₀, s₀)).2 := by omega
    have hinv := c3PredEven_inv (p := (c3EvenIter k delta j (p₀, s₀)).1) (Nat.le_of_lt hdk) ih'.2.1
    have hsub : ((c3EvenIter k delta j (p₀, s₀)).2 - c3WrapEven k delta (c3EvenIter k delta j (p₀, s₀)).1) * k +
        c3WrapEven k delta (c3EvenIter k delta j (p₀, s₀)).1 * k =
        (c3EvenIter k delta j (p₀, s₀)).2 * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hmul : (j + 1) * delta = j * delta + delta := by ring
    have heq : ((c3EvenIter k delta j (p₀, s₀)).2 - c3WrapEven k delta (c3EvenIter k delta j (p₀, s₀)).1) * k +
        c3PredEven k delta (c3EvenIter k delta j (p₀, s₀)).1 + (j + 1) * delta = s₀ * k + p₀ := by
      omega
    have hlow : s₀ - delta ≤ (c3EvenIter k delta j (p₀, s₀)).2 - c3WrapEven k delta (c3EvenIter k delta j (p₀, s₀)).1 := by
      have h1 : (j + 1) * delta ≤ k * delta := Nat.mul_le_mul_right delta hj
      have h2 : (s₀ - delta) * k + delta * k = s₀ * k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h3 : k * delta = delta * k := Nat.mul_comm k delta
      have h4 : (s₀ - delta) * k ≤
          ((c3EvenIter k delta j (p₀, s₀)).2 - c3WrapEven k delta (c3EvenIter k delta j (p₀, s₀)).1) * k + (k - 1) := by
        have := ih'.2.1; omega
      by_contra hlt
      have hle : (c3EvenIter k delta j (p₀, s₀)).2 - c3WrapEven k delta (c3EvenIter k delta j (p₀, s₀)).1 + 1 ≤ s₀ - delta := by omega
      have h5 := Nat.mul_le_mul_right k hle
      rw [Nat.add_mul, Nat.one_mul] at h5
      omega
    exact ⟨hb.1, hb.2, hlow, by omega, heq⟩

theorem c3EvenIter_full_cycle {m p₀ s₀ : ℕ}
    (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 4 * m + 3) (hs : 2 * (m + 1) ≤ s₀) :
    c3EvenIter (4 * m + 3) (m + 1) (4 * m + 3) (p₀, s₀) = (p₀, s₀ - (m + 1)) := by
  have hb := c3EvenIter_step_bounds hp1 hp2 hs (le_refl (4 * m + 3))
  let res := c3EvenIter (4 * m + 3) (m + 1) (4 * m + 3) (p₀, s₀)
  have hsub : (s₀ - (m + 1)) * (4 * m + 3) + (4 * m + 3) * (m + 1) = s₀ * (4 * m + 3) := by
    rw [Nat.mul_comm (4 * m + 3) (m + 1), ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hres : res.2 * (4 * m + 3) + res.1 + (4 * m + 3) * (m + 1) = s₀ * (4 * m + 3) + p₀ := hb.2.2.2.2
  have heq : res.2 * (4 * m + 3) + res.1 = (s₀ - (m + 1)) * (4 * m + 3) + p₀ := by omega
  have h1 : res.2 = s₀ - (m + 1) := by
    have hr1 : 1 ≤ res.1 := hb.1
    have hr2 : res.1 ≤ 4 * m + 3 := hb.2.1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right (4 * m + 3) (by omega : res.2 + 1 ≤ s₀ - (m + 1))
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have := Nat.mul_le_mul_right (4 * m + 3) (by omega : s₀ - (m + 1) + 1 ≤ res.2)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : res.1 = p₀ := by rw [h1] at heq; omega
  exact Prod.ext h2 h1

theorem c3EvenIter_inj {m p₀ s₀ i j : ℕ}
    (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 4 * m + 3) (hs : 2 * (m + 1) ≤ s₀)
    (hi : i ≤ 4 * m + 3) (hj : j ≤ 4 * m + 3)
    (heq : c3EvenIter (4 * m + 3) (m + 1) i (p₀, s₀) =
      c3EvenIter (4 * m + 3) (m + 1) j (p₀, s₀)) :
    i = j := by
  have hi' := (c3EvenIter_step_bounds hp1 hp2 hs hi).2.2.2.2
  have hj' := (c3EvenIter_step_bounds hp1 hp2 hs hj).2.2.2.2
  rw [heq] at hi'
  have hmul : i * (m + 1) = j * (m + 1) := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- Subcase 3A: `c = 2`, `μ = 2`, `ℓ ∈ {1, 4}` (Lau Thm 2.2 on `k = 2*ℓ + 1`). -/
def c3AInitTarget (k ℓ i : ℕ) : ℕ :=
  if i = k then k
  else if i = 1 ∨ i = k - 1 then 1
  else if i ≤ ℓ then k + 1 - i
  else i + 1

private def c3Aeu (k n ℓ : ℕ) (e : Fin (lauEdgeCount k n)) : ℕ × ℕ :=
  let ie := lauEUnidx k n e.val
  if ie.2 = 1 then (c3AInitTarget k ℓ ie.1, 2 * n - 1) else (ie.1, ie.2 - 1)

private def c3Aev (k n : ℕ) (e : Fin (lauEdgeCount k n)) : ℕ × ℕ :=
  lauEUnidx k n e.val

private theorem c3A_T_bounds {k ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (_hℓ : ℓ = 1 ∨ ℓ = 4)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k) :
    1 ≤ c3AInitTarget k ℓ i ∧ c3AInitTarget k ℓ i ≤ k := by
  unfold c3AInitTarget; split_ifs <;> omega

private theorem c3Aeu_prop {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (e : Fin (lauEdgeCount k n)) : LauVertProp k n 0 (c3Aeu k n ℓ e) := by
  have h := lauEIdx_unidx (by omega) e.isLt; dsimp only [c3Aeu]
  split_ifs with he1
  · have hb := c3A_T_bounds hk_eq hℓ h.1 h.2.1
    exact lauVertProp_of hb.1 hb.2 (by omega) (Or.inr ⟨by omega, rfl⟩)
  · exact lauVertProp_of h.1 h.2.1 (by have := h.2.2.1; omega) (Or.inl (by have := h.2.2.2.1; omega))

private theorem c3Aev_prop {k n : ℕ} (hn : 4 ≤ n)
    (e : Fin (lauEdgeCount k n)) : LauVertProp k n 0 (c3Aev k n e) := by
  have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
  dsimp only [c3Aev]
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [ite_eq_right (by have := h.1; omega)]
  exact h.2.2.2.1

private theorem c3A_ne {k n ℓ : ℕ} (hn : 4 ≤ n) (e : Fin (lauEdgeCount k n)) :
    c3Aeu k n ℓ e ≠ c3Aev k n e := by
  intro hc; have h := lauEIdx_unidx (by omega) e.isLt
  have h2 := congrArg Prod.snd hc
  dsimp only [c3Aeu, c3Aev] at h2
  split_ifs at h2 <;> omega

private theorem c3A_inj {k n ℓ : ℕ} (hn : 4 ≤ n) (e₁ e₂ : Fin (lauEdgeCount k n))
    (hor : (c3Aeu k n ℓ e₁ = c3Aeu k n ℓ e₂ ∧ c3Aev k n e₁ = c3Aev k n e₂) ∨
           (c3Aeu k n ℓ e₁ = c3Aev k n e₂ ∧ c3Aev k n e₁ = c3Aeu k n ℓ e₂)) :
    e₁ = e₂ := by
  have h1 := lauEIdx_unidx (by omega) e₁.isLt
  have h2 := lauEIdx_unidx (by omega) e₂.isLt
  rcases hor with ⟨_, hv⟩ | ⟨huv, hvu⟩
  · have f1 := congrArg Prod.fst hv; have f2 := congrArg Prod.snd hv
    apply Fin.ext
    calc e₁.val = lauEIdx k n (lauEUnidx k n e₁.val).1 (lauEUnidx k n e₁.val).2 := h1.2.2.2.2.symm
      _ = lauEIdx k n (lauEUnidx k n e₂.val).1 (lauEUnidx k n e₂.val).2 := congrArg₂ (lauEIdx k n) f1 f2
      _ = e₂.val := h2.2.2.2.2
  · have s1 := congrArg Prod.snd huv; have s2 := congrArg Prod.snd hvu
    dsimp only [c3Aeu, c3Aev] at s1 s2
    split_ifs at s1 s2 <;> omega

private abbrev c3AG {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n) :
    ExplicitGraph (lauVertCount k n 0) (lauEdgeCount k n) :=
  lauBuildGraph (by omega) (Nat.zero_le k) (c3Aeu k n ℓ) (c3Aev k n)
    (c3Aeu_prop hk_eq hℓ hn) (c3Aev_prop hn) (c3A_ne hn) (c3A_inj hn) (Equiv.refl _)

private theorem c3AP {k n : ℕ} {i a : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k) (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * n - 1) :
    LauVertProp k n 0 (i, a) := by
  refine ⟨hi1, hi2, ha1, ?_⟩
  change a ≤ if i ≤ 0 then 2 * n - 2 else 2 * n - 1
  rw [ite_eq_right (by omega)]
  exact ha2

private theorem c3A_eu_iff {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (e : Fin (lauEdgeCount k n)) (i pos : ℕ) (hp : LauVertProp k n 0 (i, pos)) :
    (c3AG hk_eq hℓ hn).eu e = mkLauV (by omega) (Nat.zero_le k) i pos hp ↔ c3Aeu k n ℓ e = (i, pos) :=
  lauBuildGraph_eu_iff (by omega) (Nat.zero_le k) _ _ _ _ _ _ _ e i pos hp

private theorem c3A_ev_iff {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (e : Fin (lauEdgeCount k n)) (i pos : ℕ) (hp : LauVertProp k n 0 (i, pos)) :
    (c3AG hk_eq hℓ hn).ev e = mkLauV (by omega) (Nat.zero_le k) i pos hp ↔ c3Aev k n e = (i, pos) :=
  lauBuildGraph_ev_iff (by omega) (Nat.zero_le k) _ _ _ _ _ _ _ e i pos hp

private theorem c3A_mem_int {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (i pos : ℕ) (hp : LauVertProp k n 0 (i, pos)) (hple : pos ≤ 2 * n - 2) (e : Fin (lauEdgeCount k n)) :
    ((c3AG hk_eq hℓ hn).eu e = mkLauV (by omega) (Nat.zero_le k) i pos hp ∨
     (c3AG hk_eq hℓ hn).ev e = mkLauV (by omega) (Nat.zero_le k) i pos hp) ↔
    e ∈ ({lauMkE i pos hp.1 hp.2.1 hp.2.2.1 (by omega),
          lauMkE i (pos + 1) hp.1 hp.2.1 (by omega) (by omega)} : Finset _) := by
  have h := lauEIdx_unidx (by omega) e.isLt
  rw [c3A_eu_iff hk_eq hℓ hn e i pos hp, c3A_ev_iff hk_eq hℓ hn e i pos hp]
  constructor
  · rintro (hu | hv)
    · dsimp only [c3Aeu] at hu; split_ifs at hu with he1
      · have := (Prod.mk.inj hu).2; omega
      · have ⟨h1, h2⟩ := Prod.mk.inj hu
        have h2' : (lauEUnidx k n e.val).2 = pos + 1 := by have := hp.2.2.1; have := h.2.2.1; omega
        rw [lauMkE_eq (by omega) e hp.1 hp.2.1 (by omega) (by omega) h1 h2']
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · dsimp only [c3Aev] at hv
      rw [lauMkE_eq (by omega) e hp.1 hp.2.1 hp.2.2.1 (by omega) (congrArg Prod.fst hv) (congrArg Prod.snd hv)]
      exact Finset.mem_insert_self _ _
  · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · right; dsimp only [c3Aev]; exact lauUnidx_mkE (by omega) hp.1 hp.2.1 hp.2.2.1 (by omega)
    · left; dsimp only [c3Aeu]
      rw [lauUnidx_mkE (by omega) hp.1 hp.2.1 (by omega) (by omega)]
      simp only [show pos + 1 ≠ 1 by have := hp.2.2.1; omega, ite_false, Nat.add_sub_cancel]

private theorem c3A_mem_term_leaf {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (t : ℕ) (ht : 2 ≤ t ∧ t ≤ ℓ + 1) (e : Fin (lauEdgeCount k n)) :
    ((c3AG hk_eq hℓ hn).eu e = mkLauV (by omega) (Nat.zero_le k) t (2 * n - 1) (c3AP (by omega) (by omega) (by omega) le_rfl) ∨
     (c3AG hk_eq hℓ hn).ev e = mkLauV (by omega) (Nat.zero_le k) t (2 * n - 1) (c3AP (by omega) (by omega) (by omega) le_rfl)) ↔
    e ∈ ({lauMkE t (2 * n - 1) (by omega) (by omega) (by omega) le_rfl} : Finset _) := by
  have h := lauEIdx_unidx (by omega) e.isLt
  rw [c3A_eu_iff, c3A_ev_iff]
  constructor
  · rintro (hu | hv)
    · dsimp only [c3Aeu] at hu; split_ifs at hu with he1
      · have h1 := (Prod.mk.inj hu).1; unfold c3AInitTarget at h1; split_ifs at h1 <;> omega
      · have := (Prod.mk.inj hu).2; omega
    · dsimp only [c3Aev] at hv
      rw [lauMkE_eq (by omega) e (by omega) (by omega) (by omega) le_rfl (congrArg Prod.fst hv) (congrArg Prod.snd hv)]
      exact Finset.mem_singleton_self _
  · intro hm; rw [Finset.mem_singleton] at hm; subst hm
    right; dsimp only [c3Aev]; exact lauUnidx_mkE (by omega) (by omega) (by omega) (by omega) le_rfl

private theorem c3A_mem_term_k {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (e : Fin (lauEdgeCount k n)) :
    ((c3AG hk_eq hℓ hn).eu e = mkLauV (by omega) (Nat.zero_le k) k (2 * n - 1) (c3AP (by omega) le_rfl (by omega) le_rfl) ∨
     (c3AG hk_eq hℓ hn).ev e = mkLauV (by omega) (Nat.zero_le k) k (2 * n - 1) (c3AP (by omega) le_rfl (by omega) le_rfl)) ↔
    e ∈ ({lauMkE k (2 * n - 1) (by omega) le_rfl (by omega) le_rfl,
          lauMkE k 1 (by omega) le_rfl le_rfl (by omega)} : Finset _) := by
  have h := lauEIdx_unidx (by omega) e.isLt
  rw [c3A_eu_iff, c3A_ev_iff]
  constructor
  · rintro (hu | hv)
    · dsimp only [c3Aeu] at hu; split_ifs at hu with he1
      · have h1 := (Prod.mk.inj hu).1; unfold c3AInitTarget at h1
        have hk1 : (lauEUnidx k n e.val).1 = k := by split_ifs at h1 <;> omega
        rw [lauMkE_eq (by omega) e (by omega) le_rfl le_rfl (by omega) hk1 he1]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · have := (Prod.mk.inj hu).2; omega
    · dsimp only [c3Aev] at hv
      rw [lauMkE_eq (by omega) e (by omega) le_rfl (by omega) le_rfl (congrArg Prod.fst hv) (congrArg Prod.snd hv)]
      exact Finset.mem_insert_self _ _
  · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · right; dsimp only [c3Aev]; exact lauUnidx_mkE (by omega) (by omega) le_rfl (by omega) le_rfl
    · left; dsimp only [c3Aeu]
      rw [lauUnidx_mkE (by omega) (by omega) le_rfl le_rfl (by omega)]
      simp [c3AInitTarget]

private theorem c3A_mem_term_pair {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (t : ℕ) (ht : t = 1 ∨ (ℓ + 2 ≤ t ∧ t ≤ k - 1))
    (a b : ℕ) (ha_eq : a = if t = 1 then 1 else k + 1 - t) (hb_eq : b = k - a)
    (ha1 : 1 ≤ a) (ha2 : a ≤ k) (hb1 : 1 ≤ b) (hb2 : b ≤ k) (e : Fin (lauEdgeCount k n)) :
    ((c3AG hk_eq hℓ hn).eu e = mkLauV (by omega) (Nat.zero_le k) t (2 * n - 1) (c3AP (by omega) (by omega) (by omega) le_rfl) ∨
     (c3AG hk_eq hℓ hn).ev e = mkLauV (by omega) (Nat.zero_le k) t (2 * n - 1) (c3AP (by omega) (by omega) (by omega) le_rfl)) ↔
    e ∈ ({lauMkE t (2 * n - 1) (by omega) (by omega) (by omega) le_rfl,
          lauMkE a 1 ha1 ha2 le_rfl (by omega),
          lauMkE b 1 hb1 hb2 le_rfl (by omega)} : Finset _) := by
  have h := lauEIdx_unidx (by omega) e.isLt
  rw [c3A_eu_iff, c3A_ev_iff]
  constructor
  · rintro (hu | hv)
    · dsimp only [c3Aeu] at hu; split_ifs at hu with he1
      · have h1 := (Prod.mk.inj hu).1; unfold c3AInitTarget at h1
        have hab : (lauEUnidx k n e.val).1 = a ∨ (lauEUnidx k n e.val).1 = b := by
          rcases ht with rfl | hrange <;> split_ifs at h1 ha_eq <;> omega
        rcases hab with ha' | hb'
        · rw [lauMkE_eq (by omega) e ha1 ha2 le_rfl (by omega) ha' he1]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [lauMkE_eq (by omega) e hb1 hb2 le_rfl (by omega) hb' he1]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · have := (Prod.mk.inj hu).2; omega
    · dsimp only [c3Aev] at hv
      rw [lauMkE_eq (by omega) e (by omega) (by omega) (by omega) le_rfl (congrArg Prod.fst hv) (congrArg Prod.snd hv)]
      exact Finset.mem_insert_self _ _
  · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · right; dsimp only [c3Aev]; exact lauUnidx_mkE (by omega) (by omega) (by omega) (by omega) le_rfl
    · left; dsimp only [c3Aeu]
      rw [lauUnidx_mkE (by omega) ha1 ha2 le_rfl (by omega)]
      simp only [ite_true]; congr 1
      rcases ht with rfl | hrange <;> unfold c3AInitTarget <;> split_ifs at ha_eq ⊢ <;> omega
    · left; dsimp only [c3Aeu]
      rw [lauUnidx_mkE (by omega) hb1 hb2 le_rfl (by omega)]
      simp only [ite_true]; congr 1
      rcases ht with rfl | hrange <;> unfold c3AInitTarget <;> split_ifs at ha_eq ⊢ <;> omega

private theorem c3A_weight {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (v : Fin (lauVertCount k n 0)) :
    (c3AG hk_eq hℓ hn).weightOf v =
      if (lauUnidx k n 0 v.val).2 = 2 * n - 1 then
        if 2 ≤ (lauUnidx k n 0 v.val).1 ∧ (lauUnidx k n 0 v.val).1 ≤ ℓ + 1 then lauW1 k n else lauW1 k n + k
      else if (lauUnidx k n 0 v.val).2 % 2 = 1 then lauW1 k n else lauW2 k n := by
  have hn2 : 2 ≤ n := by omega
  have hd : 0 ≤ k := Nat.zero_le k
  have hvp := lauIdx_unidx hn2 hd v.isLt
  set ip := lauUnidx k n 0 v.val
  have hi1 : 1 ≤ ip.1 := hvp.1.1; have hi2 : ip.1 ≤ k := hvp.1.2.1; have hp1 : 1 ≤ ip.2 := hvp.1.2.2.1
  have hp_le : ip.2 ≤ 2 * n - 1 := by
    have h2 : ip.2 ≤ if ip.1 ≤ 0 then 2 * n - 2 else 2 * n - 1 := hvp.1.2.2.2
    rw [ite_eq_right (by omega)] at h2; exact h2
  have hv_eq : v = mkLauV hn2 hd ip.1 ip.2 hvp.1 := Fin.ext hvp.2.symm
  rw [hv_eq]
  by_cases ht : ip.2 = 2 * n - 1
  · have hv_eq_t : mkLauV hn2 hd ip.1 ip.2 hvp.1 =
        mkLauV hn2 hd ip.1 (2 * n - 1) (c3AP hi1 hi2 (by omega) le_rfl) :=
      Fin.ext (by change lauIdx k n 0 ip.1 ip.2 = lauIdx k n 0 ip.1 (2 * n - 1); rw [ht])
    rw [hv_eq_t]; simp only [ht, ite_true]
    by_cases hl : 2 ≤ ip.1 ∧ ip.1 ≤ ℓ + 1
    · simp only [hl]
      rw [weightOf_eq_of_mem_iff _ _ _ (c3A_mem_term_leaf hk_eq hℓ hn ip.1 hl), Finset.sum_singleton,
          lauBuildGraph_hv_at_id, lauBuildGraph_he_at (by omega) hd _ _ _ _ _ _ _ hi1 hi2 (by omega) le_rfl]
      exact lau_term_weight_eq k n ip.1 hi1 hi2 (by omega)
    · simp only [hl, ite_false]
      by_cases hk' : ip.1 = k
      · have hv_eq_k : mkLauV hn2 hd ip.1 (2 * n - 1) (c3AP hi1 hi2 (by omega) le_rfl) =
            mkLauV hn2 hd k (2 * n - 1) (c3AP (by omega) le_rfl (by omega) le_rfl) :=
          Fin.ext (by change lauIdx k n 0 ip.1 (2 * n - 1) = lauIdx k n 0 k (2 * n - 1); rw [hk'])
        rw [hv_eq_k, weightOf_eq_of_mem_iff _ _ _ (c3A_mem_term_k hk_eq hℓ hn),
            Finset.sum_pair (lauMkE_ne_of_snd (by omega) (by omega)),
            lauBuildGraph_hv_at_id,
            lauBuildGraph_he_at (by omega) hd _ _ _ _ _ _ _ (by omega) le_rfl (by omega) le_rfl,
            lauBuildGraph_he_at (by omega) hd _ _ _ _ _ _ _ (by omega) le_rfl le_rfl (by omega)]
        have hb := lau_term_weight_eq k n k (by omega) le_rfl (by omega)
        have h1 : lauELab k n k 1 = k := by simpa using lauELab_odd k n k 1 (by omega)
        omega
      · have hpair : ip.1 = 1 ∨ (ℓ + 2 ≤ ip.1 ∧ ip.1 ≤ k - 1) := by omega
        let a := if ip.1 = 1 then 1 else k + 1 - ip.1
        let b := k - a
        have ha1 : 1 ≤ a := by dsimp only [a]; split_ifs <;> omega
        have ha2 : a ≤ k := by dsimp only [a]; split_ifs <;> omega
        have hb1 : 1 ≤ b := by dsimp only [a, b]; split_ifs <;> omega
        have hb2 : b ≤ k := by dsimp only [a, b]; split_ifs <;> omega
        have hab_sum : a + b = k := by dsimp only [a, b]; omega
        have hne_ab : a ≠ b := by omega
        rw [weightOf_eq_of_mem_iff _ _ _ (c3A_mem_term_pair hk_eq hℓ hn ip.1 hpair a b rfl rfl ha1 ha2 hb1 hb2)]
        have hne0a : lauMkE ip.1 (2 * n - 1) hi1 hi2 (by omega) le_rfl ≠
            lauMkE a 1 ha1 ha2 le_rfl (by omega) := lauMkE_ne_of_snd (by omega) (by omega)
        have hne0b : lauMkE ip.1 (2 * n - 1) hi1 hi2 (by omega) le_rfl ≠
            lauMkE b 1 hb1 hb2 le_rfl (by omega) := lauMkE_ne_of_snd (by omega) (by omega)
        have hneab : lauMkE a 1 ha1 ha2 le_rfl (show 1 ≤ 2 * n - 1 by omega) ≠
            lauMkE b 1 hb1 hb2 le_rfl (show 1 ≤ 2 * n - 1 by omega) := lauMkE_ne_of_fst (show 1 ≤ n by omega) hne_ab
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne0a, hne0b⟩),
            Finset.sum_pair hneab, lauBuildGraph_hv_at_id,
            lauBuildGraph_he_at (by omega) hd _ _ _ _ _ _ _ hi1 hi2 (by omega) le_rfl,
            lauBuildGraph_he_at (by omega) hd _ _ _ _ _ _ _ ha1 ha2 le_rfl (by omega),
            lauBuildGraph_he_at (by omega) hd _ _ _ _ _ _ _ hb1 hb2 le_rfl (by omega)]
        have hb := lau_term_weight_eq k n ip.1 hi1 hi2 (by omega)
        have ha_lab : lauELab k n a 1 = a := by simpa using lauELab_odd k n a 1 (by omega)
        have hb_lab : lauELab k n b 1 = b := by simpa using lauELab_odd k n b 1 (by omega)
        omega
  · simp only [ht, ite_false]
    have hple : ip.2 ≤ 2 * n - 2 := by omega
    rw [weightOf_eq_of_mem_iff _ _ _ (c3A_mem_int hk_eq hℓ hn ip.1 ip.2 hvp.1 hple),
        Finset.sum_pair (lauMkE_ne_of_snd (by omega) (by omega)), lauBuildGraph_hv_at_id,
        lauBuildGraph_he_at (by omega) hd _ _ _ _ _ _ _ hi1 hi2 hp1 (by omega),
        lauBuildGraph_he_at (by omega) hd _ _ _ _ _ _ _ hi1 hi2 (by omega) (by omega)]
    by_cases hodd : ip.2 % 2 = 1
    · simp only [hodd, ite_true]; let r := (ip.2 + 1) / 2
      rw [show ip.2 = 2 * r - 1 by omega, show 2 * r - 1 + 1 = 2 * r by omega]
      exact lau_odd_weight_eq k n ip.1 r hi1 hi2 (by omega) (by omega)
    · simp only [hodd, ite_false]; let r := ip.2 / 2
      rw [show ip.2 = 2 * r by omega]
      exact lau_even_weight_eq k n ip.1 r hi1 hi2 (by omega) (by omega)

private theorem c3A_reach_path {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ k) (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ 2 * n - 1) (hab : a ≤ b) :
    (c3AG hk_eq hℓ hn).toSimpleGraph.Reachable
      (mkLauV (by omega) (Nat.zero_le k) i a (c3AP hi1 hi2 ha (by omega)))
      (mkLauV (by omega) (Nat.zero_le k) i b (c3AP hi1 hi2 (by omega) hb)) := by
  let f : ℕ → Fin (lauVertCount k n 0) := fun t =>
    if ht1 : 1 ≤ t then if ht2 : t ≤ 2 * n - 1 then mkLauV (by omega) (Nat.zero_le k) i t (c3AP hi1 hi2 ht1 ht2)
      else mkLauV (by omega) (Nat.zero_le k) i a (c3AP hi1 hi2 ha (by omega))
    else mkLauV (by omega) (Nat.zero_le k) i a (c3AP hi1 hi2 ha (by omega))
  have hfa : f a = mkLauV (by omega) (Nat.zero_le k) i a (c3AP hi1 hi2 ha (by omega)) := by
    dsimp only [f]; simp only [ha, dite_true, show a ≤ 2 * n - 1 by omega]
  have hfb : f b = mkLauV (by omega) (Nat.zero_le k) i b (c3AP hi1 hi2 (by omega) hb) := by
    dsimp only [f]; simp only [show 1 ≤ b by omega, dite_true, hb]
  rw [← hfa, ← hfb]
  refine reachable_of_chain (c3AG hk_eq hℓ hn) f a b hab (fun t h1 h2 => ?_)
  refine ⟨lauMkE i (t + 1) hi1 hi2 (by omega) (by omega), ?_⟩
  have heu' : (c3AG hk_eq hℓ hn).eu (lauMkE i (t + 1) hi1 hi2 (by omega) (by omega)) = f t := by
    dsimp only [f]; simp only [show 1 ≤ t by omega, dite_true, show t ≤ 2 * n - 1 by omega]
    exact (c3A_eu_iff hk_eq hℓ hn _ i t _).mpr (by
      dsimp only [c3Aeu]; rw [lauUnidx_mkE (by omega) hi1 hi2 (by omega) (by omega)]
      simp only [show t + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel])
  have hev' : (c3AG hk_eq hℓ hn).ev (lauMkE i (t + 1) hi1 hi2 (by omega) (by omega)) = f (t + 1) := by
    dsimp only [f]; simp only [show 1 ≤ t + 1 by omega, dite_true, show t + 1 ≤ 2 * n - 1 by omega]
    exact (c3A_ev_iff hk_eq hℓ hn _ i (t + 1) _).mpr (by
      dsimp only [c3Aev]; exact lauUnidx_mkE (by omega) hi1 hi2 (by omega) (by omega))
  rw [heu', hev']

private theorem c3A_reach_jump {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ k) :
    (c3AG hk_eq hℓ hn).toSimpleGraph.Reachable
      (mkLauV (by omega) (Nat.zero_le k) (c3AInitTarget k ℓ i) (2 * n - 1)
        (c3AP (c3A_T_bounds hk_eq hℓ hi1 hi2).1 (c3A_T_bounds hk_eq hℓ hi1 hi2).2 (by omega) le_rfl))
      (mkLauV (by omega) (Nat.zero_le k) i (2 * n - 1) (c3AP hi1 hi2 (by omega) le_rfl)) := by
  have hadj : (c3AG hk_eq hℓ hn).toSimpleGraph.Adj
      (mkLauV (by omega) (Nat.zero_le k) (c3AInitTarget k ℓ i) (2 * n - 1)
        (c3AP (c3A_T_bounds hk_eq hℓ hi1 hi2).1 (c3A_T_bounds hk_eq hℓ hi1 hi2).2 (by omega) le_rfl))
      (mkLauV (by omega) (Nat.zero_le k) i 1 (c3AP hi1 hi2 le_rfl (by omega))) := by
    refine ⟨lauMkE i 1 hi1 hi2 le_rfl (by omega), ?_⟩
    have heu' := (c3A_eu_iff hk_eq hℓ hn (lauMkE i 1 hi1 hi2 le_rfl (by omega)) (c3AInitTarget k ℓ i) (2 * n - 1)
      (c3AP (c3A_T_bounds hk_eq hℓ hi1 hi2).1 (c3A_T_bounds hk_eq hℓ hi1 hi2).2 (by omega) le_rfl)).mpr (by
        dsimp only [c3Aeu]; rw [lauUnidx_mkE (by omega) hi1 hi2 le_rfl (by omega)]; simp only [ite_true])
    have hev' := (c3A_ev_iff hk_eq hℓ hn (lauMkE i 1 hi1 hi2 le_rfl (by omega)) i 1
      (c3AP hi1 hi2 le_rfl (by omega))).mpr (by
        dsimp only [c3Aev]; exact lauUnidx_mkE (by omega) hi1 hi2 le_rfl (by omega))
    change s((c3AG hk_eq hℓ hn).eu _, (c3AG hk_eq hℓ hn).ev _) = _
    rw [heu', hev']
  exact hadj.reachable.trans (c3A_reach_path hk_eq hℓ hn i hi1 hi2 1 (2 * n - 1) le_rfl le_rfl (by omega))

private theorem c3A_reach_to_1 {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ k - 1) :
    (c3AG hk_eq hℓ hn).toSimpleGraph.Reachable
      (mkLauV (by omega) (Nat.zero_le k) 1 (2 * n - 1) (c3AP le_rfl (by omega) (by omega) le_rfl))
      (mkLauV (by omega) (Nat.zero_le k) i (2 * n - 1) (c3AP hi1 (by omega) (by omega) le_rfl)) := by
  let vT : ∀ (a : ℕ), 1 ≤ a → a ≤ k → Fin (lauVertCount k n 0) :=
    fun a ha1 ha2 => mkLauV (by omega) (Nat.zero_le k) a (2 * n - 1) (c3AP ha1 ha2 (by omega) le_rfl)
  have hveq : ∀ {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ k) (hb1 : 1 ≤ b) (hb2 : b ≤ k), a = b →
      vT a ha1 ha2 = vT b hb1 hb2 := by
    intro a b _ _ _ _ h; apply Fin.ext; change lauIdx k n 0 a (2 * n - 1) = lauIdx k n 0 b (2 * n - 1); rw [h]
  have hst : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ k) (hb1 : 1 ≤ b) (hb2 : b ≤ k),
      c3AInitTarget k ℓ a = b →
      (c3AG hk_eq hℓ hn).toSimpleGraph.Reachable (vT 1 le_rfl (by omega)) (vT b hb1 hb2) →
      (c3AG hk_eq hℓ hn).toSimpleGraph.Reachable (vT 1 le_rfl (by omega)) (vT a ha1 ha2) := by
    intro a b ha1 ha2 hb1 hb2 htab hr
    have hb := c3A_T_bounds hk_eq hℓ ha1 ha2
    have hmid : vT (c3AInitTarget k ℓ a) hb.1 hb.2 = vT b hb1 hb2 := hveq hb.1 hb.2 hb1 hb2 htab
    rw [← hmid] at hr
    exact hr.trans (c3A_reach_jump hk_eq hℓ hn a ha1 ha2)
  change (c3AG hk_eq hℓ hn).toSimpleGraph.Reachable (vT 1 le_rfl (by omega)) (vT i hi1 (by omega))
  rcases hℓ with hℓ1 | hℓ4
  · have hcs : i = 1 ∨ i = 2 := by omega
    rcases hcs with hi | hi
    · rw [hveq hi1 (by omega) le_rfl (by omega) hi]
    · rw [hveq hi1 (by omega) (by omega) (by omega) hi]
      exact hst 2 1 (by omega) (by omega) le_rfl (by omega)
        (by unfold c3AInitTarget; split_ifs <;> omega) (SimpleGraph.Reachable.refl _)
  · have h8 := hst 8 1 (by omega) (by omega) le_rfl (by omega)
      (by unfold c3AInitTarget; split_ifs <;> omega) (SimpleGraph.Reachable.refl _)
    have h7 := hst 7 8 (by omega) (by omega) (by omega) (by omega)
      (by unfold c3AInitTarget; split_ifs <;> omega) h8
    have h6 := hst 6 7 (by omega) (by omega) (by omega) (by omega)
      (by unfold c3AInitTarget; split_ifs <;> omega) h7
    have hcs : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases hcs with hi | hi | hi | hi | hi | hi | hi | hi
    · rw [hveq hi1 (by omega) le_rfl (by omega) hi]
    · rw [hveq hi1 (by omega) (by omega) (by omega) hi]
      exact hst 2 8 (by omega) (by omega) (by omega) (by omega)
        (by unfold c3AInitTarget; split_ifs <;> omega) h8
    · rw [hveq hi1 (by omega) (by omega) (by omega) hi]
      exact hst 3 7 (by omega) (by omega) (by omega) (by omega)
        (by unfold c3AInitTarget; split_ifs <;> omega) h7
    · rw [hveq hi1 (by omega) (by omega) (by omega) hi]
      exact hst 4 6 (by omega) (by omega) (by omega) (by omega)
        (by unfold c3AInitTarget; split_ifs <;> omega) h6
    · rw [hveq hi1 (by omega) (by omega) (by omega) hi]
      exact hst 5 6 (by omega) (by omega) (by omega) (by omega)
        (by unfold c3AInitTarget; split_ifs <;> omega) h6
    · rw [hveq hi1 (by omega) (by omega) (by omega) hi]; exact h6
    · rw [hveq hi1 (by omega) (by omega) (by omega) hi]; exact h7
    · rw [hveq hi1 (by omega) (by omega) (by omega) hi]; exact h8

private theorem c3A_leaves {k n ℓ : ℕ} (hk_eq : k = 2 * ℓ + 1) (hℓ : ℓ = 1 ∨ ℓ = 4) (hn : 4 ≤ n) :
    (Finset.univ.filter (fun v : Fin (lauVertCount k n 0) => ((c3AG hk_eq hℓ hn).incEdges v).card = 1)).card = ℓ := by
  have hn2 : 2 ≤ n := by omega
  have hd : 0 ≤ k := Nat.zero_le k
  let leafFn : (i : ℕ) → i ∈ Finset.Icc 2 (ℓ + 1) → Fin (lauVertCount k n 0) := fun i hi =>
    let hm := Finset.mem_Icc.mp hi
    mkLauV hn2 hd i (2 * n - 1) (c3AP (by omega) (by omega) (by omega) le_rfl)
  let leafSet := (Finset.Icc 2 (ℓ + 1)).attach.image (fun x => leafFn x.val x.property)
  have heq : Finset.univ.filter (fun v : Fin (lauVertCount k n 0) => ((c3AG hk_eq hℓ hn).incEdges v).card = 1) = leafSet := by
    ext v; have hvp := lauIdx_unidx hn2 hd v.isLt
    set ip := lauUnidx k n 0 v.val
    have hi1 : 1 ≤ ip.1 := hvp.1.1; have hi2 : ip.1 ≤ k := hvp.1.2.1; have hp1 : 1 ≤ ip.2 := hvp.1.2.2.1
    have hp_le : ip.2 ≤ 2 * n - 1 := by
      have h2 : ip.2 ≤ if ip.1 ≤ 0 then 2 * n - 2 else 2 * n - 1 := hvp.1.2.2.2
      rw [ite_eq_right (by omega)] at h2; exact h2
    have hv_eq : v = mkLauV hn2 hd ip.1 ip.2 hvp.1 := Fin.ext hvp.2.symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdeg
      by_cases ht : ip.2 = 2 * n - 1
      · have hv_eq_t : v = mkLauV hn2 hd ip.1 (2 * n - 1) (c3AP hi1 hi2 (by omega) le_rfl) := by
          apply Fin.ext; change v.val = lauIdx k n 0 ip.1 (2 * n - 1); rw [← ht]; exact hvp.2.symm
        by_cases hl : 2 ≤ ip.1 ∧ ip.1 ≤ ℓ + 1
        · simp only [leafSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨ip.1, Finset.mem_Icc.mpr hl, hv_eq_t.symm⟩
        · exfalso; rw [hv_eq_t] at hdeg
          by_cases hk' : ip.1 = k
          · have hv_eq_k : mkLauV hn2 hd ip.1 (2 * n - 1) (c3AP hi1 hi2 (by omega) le_rfl) =
                mkLauV hn2 hd k (2 * n - 1) (c3AP (by omega) le_rfl (by omega) le_rfl) :=
              Fin.ext (by change lauIdx k n 0 ip.1 (2 * n - 1) = lauIdx k n 0 k (2 * n - 1); rw [hk'])
            rw [hv_eq_k, card_incEdges_eq_of_mem_iff _ _ _ (c3A_mem_term_k hk_eq hℓ hn),
                Finset.card_pair (lauMkE_ne_of_snd (by omega) (by omega))] at hdeg; omega
          · have hpair : ip.1 = 1 ∨ (ℓ + 2 ≤ ip.1 ∧ ip.1 ≤ k - 1) := by omega
            let a := if ip.1 = 1 then 1 else k + 1 - ip.1
            let b := k - a
            have ha1 : 1 ≤ a := by dsimp only [a]; split_ifs <;> omega
            have ha2 : a ≤ k := by dsimp only [a]; split_ifs <;> omega
            have hb1 : 1 ≤ b := by dsimp only [a, b]; split_ifs <;> omega
            have hb2 : b ≤ k := by dsimp only [a, b]; split_ifs <;> omega
            have hne_ab : a ≠ b := by
              have : a + b = k := by dsimp only [a, b]; omega
              omega
            rw [card_incEdges_eq_of_mem_iff _ _ _ (c3A_mem_term_pair hk_eq hℓ hn ip.1 hpair a b rfl rfl ha1 ha2 hb1 hb2)] at hdeg
            have hne0a : lauMkE ip.1 (2 * n - 1) hi1 hi2 (by omega) le_rfl ≠
                lauMkE a 1 ha1 ha2 le_rfl (by omega) := lauMkE_ne_of_snd (by omega) (by omega)
            have hne0b : lauMkE ip.1 (2 * n - 1) hi1 hi2 (by omega) le_rfl ≠
                lauMkE b 1 hb1 hb2 le_rfl (by omega) := lauMkE_ne_of_snd (by omega) (by omega)
            have hneab : lauMkE a 1 ha1 ha2 le_rfl (show 1 ≤ 2 * n - 1 by omega) ≠
                lauMkE b 1 hb1 hb2 le_rfl (show 1 ≤ 2 * n - 1 by omega) := lauMkE_ne_of_fst (show 1 ≤ n by omega) hne_ab
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne0a, hne0b⟩),
                Finset.card_pair hneab] at hdeg; omega
      · exfalso
        rw [hv_eq, card_incEdges_eq_of_mem_iff _ _ _ (c3A_mem_int hk_eq hℓ hn ip.1 ip.2 hvp.1 (by omega)),
            Finset.card_pair (lauMkE_ne_of_snd (by omega) (by omega))] at hdeg; omega
    · intro hm
      simp only [leafSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm
      obtain ⟨i, hi, rfl⟩ := hm
      rw [card_incEdges_eq_of_mem_iff _ _ _ (c3A_mem_term_leaf hk_eq hℓ hn i (Finset.mem_Icc.mp hi)), Finset.card_singleton]
  rw [heq]; unfold leafSet; rw [Finset.card_image_of_injective]
  · rw [Finset.card_attach, Nat.card_Icc]; omega
  · intro x y hxy
    have ⟨h1, _⟩ := lauIdx_inj hn2 hd
      (c3AP (by have := (Finset.mem_Icc.mp x.property).1; omega) (by have := (Finset.mem_Icc.mp x.property).2; omega) (by omega) le_rfl)
      (c3AP (by have := (Finset.mem_Icc.mp y.property).1; omega) (by have := (Finset.mem_Icc.mp y.property).2; omega) (by omega) le_rfl)
      (congrArg Fin.val hxy)
    exact Subtype.ext h1

private theorem case_unicyclic_sub3A_aux (ℓ N k n : ℕ)
    (hℓ : ℓ = 1 ∨ ℓ = 4) (hk_eq : k = 2 * ℓ + 1) (hn : 4 ≤ n)
    (hN_raw : N ≤ (2 * n - 1) * k) :
    ∃ (p : ℕ) (G : SimpleGraph (Fin p)),
      N ≤ p ∧
      Nat.card G.ConnectedComponent = 2 ∧
      Nat.card G.edgeSet + 2 = p + 2 ∧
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
  have hk : 1 ≤ k := by omega
  have hn2 : 2 ≤ n := by omega
  have hd : 0 ≤ k := Nat.zero_le k
  have hN : N ≤ lauVertCount k n 0 := by unfold lauVertCount; omega
  let W1 := lauW1 k n
  let W2 := lauW2 k n
  let W3 := W1 + k
  have hW2_eq : W2 = W1 + k + 1 := lauW2_eq_W1_add k n (by omega)
  let compId : Fin (lauVertCount k n 0) → Fin 2 := fun v => if (lauUnidx k n 0 v.val).1 = k then 0 else 1
  let rep : Fin 2 → Fin (lauVertCount k n 0) := fun j =>
    if j.val = 0 then mkLauV hn2 hd k (2 * n - 1) (c3AP hk le_rfl (by omega) le_rfl)
    else mkLauV hn2 hd 1 (2 * n - 1) (c3AP le_rfl hk (by omega) le_rfl)
  have hCompEdge : ∀ e, compId ((c3AG hk_eq hℓ hn).eu e) = compId ((c3AG hk_eq hℓ hn).ev e) := by
    intro e; have h := lauEIdx_unidx (by omega) e.isLt
    dsimp only [compId]
    rw [show lauUnidx k n 0 ((c3AG hk_eq hℓ hn).eu e).val = c3Aeu k n ℓ e from lauUnidx_idx hn2 hd (c3Aeu_prop hk_eq hℓ hn e),
        show lauUnidx k n 0 ((c3AG hk_eq hℓ hn).ev e).val = c3Aev k n e from lauUnidx_idx hn2 hd (c3Aev_prop hn e)]
    dsimp only [c3Aeu, c3Aev]
    by_cases he1 : (lauEUnidx k n e.val).2 = 1
    · simp only [he1, ite_true]
      by_cases hkc : (lauEUnidx k n e.val).1 = k
      · simp only [c3AInitTarget, hkc, ite_true]
      · have hne : c3AInitTarget k ℓ (lauEUnidx k n e.val).1 ≠ k := by unfold c3AInitTarget; split_ifs <;> omega
        simp only [hkc, hne, ite_false]
    · simp only [he1, ite_false]; rfl
  have hCompRep : ∀ j : Fin 2, compId (rep j) = j := by
    intro j; fin_cases j
    · dsimp only [compId, rep]
      change (if (lauUnidx k n 0 (mkLauV hn2 hd k (2 * n - 1) (c3AP hk le_rfl (by omega) le_rfl)).val).1 = k then (0 : Fin 2) else 1) = 0
      change (if (lauUnidx k n 0 (lauIdx k n 0 k (2 * n - 1))).1 = k then (0 : Fin 2) else 1) = 0
      rw [lauUnidx_idx hn2 hd (c3AP hk le_rfl (by omega) le_rfl)]; simp
    · dsimp only [compId, rep]
      change (if (lauUnidx k n 0 (mkLauV hn2 hd 1 (2 * n - 1) (c3AP le_rfl hk (by omega) le_rfl)).val).1 = k then (0 : Fin 2) else 1) = 1
      change (if (lauUnidx k n 0 (lauIdx k n 0 1 (2 * n - 1))).1 = k then (0 : Fin 2) else 1) = 1
      rw [lauUnidx_idx hn2 hd (c3AP le_rfl hk (by omega) le_rfl)]; simp [show (1 : ℕ) ≠ k by omega]
  have hCompReach : ∀ x, (c3AG hk_eq hℓ hn).toSimpleGraph.Reachable (rep (compId x)) x := by
    intro x; have hx := lauIdx_unidx hn2 hd x.isLt
    set ip := lauUnidx k n 0 x.val
    have hi1 : 1 ≤ ip.1 := hx.1.1; have hi2 : ip.1 ≤ k := hx.1.2.1; have hp1 : 1 ≤ ip.2 := hx.1.2.2.1
    have hp_le : ip.2 ≤ 2 * n - 1 := by
      have h2 : ip.2 ≤ if ip.1 ≤ 0 then 2 * n - 2 else 2 * n - 1 := hx.1.2.2.2
      rw [ite_eq_right (by omega)] at h2; exact h2
    have hx_eq : x = mkLauV hn2 hd ip.1 ip.2 hx.1 := Fin.ext hx.2.symm
    have hcid : compId x = if ip.1 = k then 0 else 1 := rfl
    rw [hcid]
    by_cases hk' : ip.1 = k
    · simp only [hk', ite_true, rep, Fin.val_zero]
      have hstep : (c3AG hk_eq hℓ hn).toSimpleGraph.Adj
          (mkLauV hn2 hd k (2 * n - 1) (c3AP hk le_rfl (by omega) le_rfl))
          (mkLauV hn2 hd k 1 (c3AP hk le_rfl le_rfl (by omega))) := by
        refine ⟨lauMkE k 1 hk le_rfl le_rfl (by omega), ?_⟩
        rw [(c3A_eu_iff hk_eq hℓ hn _ k (2 * n - 1) _).mpr (by dsimp only [c3Aeu]; rw [lauUnidx_mkE (by omega) hk le_rfl le_rfl (by omega)]; simp [c3AInitTarget]),
            (c3A_ev_iff hk_eq hℓ hn _ k 1 _).mpr (by dsimp only [c3Aev]; exact lauUnidx_mkE (by omega) hk le_rfl le_rfl (by omega))]
      have heq_p : x = mkLauV hn2 hd k ip.2 (c3AP hk le_rfl hp1 hp_le) := by
        rw [hx_eq]; apply Fin.ext; change lauIdx k n 0 ip.1 ip.2 = lauIdx k n 0 k ip.2; rw [hk']
      rw [heq_p]
      exact hstep.reachable.trans (c3A_reach_path hk_eq hℓ hn k hk le_rfl 1 ip.2 le_rfl hp_le hp1)
    · simp only [hk', ite_false, rep, Fin.val_one, show (1 : ℕ) ≠ 0 by omega]
      have hb := c3A_T_bounds hk_eq hℓ hi1 hi2
      have hT_le : c3AInitTarget k ℓ ip.1 ≤ k - 1 := by unfold c3AInitTarget; split_ifs <;> omega
      have h0 := c3A_reach_to_1 hk_eq hℓ hn (c3AInitTarget k ℓ ip.1) hb.1 hT_le
      have hstep : (c3AG hk_eq hℓ hn).toSimpleGraph.Adj
          (mkLauV hn2 hd (c3AInitTarget k ℓ ip.1) (2 * n - 1) (c3AP hb.1 hb.2 (by omega) le_rfl))
          (mkLauV hn2 hd ip.1 1 (c3AP hi1 hi2 le_rfl (by omega))) := by
        refine ⟨lauMkE ip.1 1 hi1 hi2 le_rfl (by omega), ?_⟩
        rw [(c3A_eu_iff hk_eq hℓ hn _ (c3AInitTarget k ℓ ip.1) (2 * n - 1) _).mpr (by
              dsimp only [c3Aeu]; rw [lauUnidx_mkE (by omega) hi1 hi2 le_rfl (by omega)]; simp only [ite_true]),
            (c3A_ev_iff hk_eq hℓ hn _ ip.1 1 _).mpr (by
              dsimp only [c3Aev]; exact lauUnidx_mkE (by omega) hi1 hi2 le_rfl (by omega))]
      rw [hx_eq]
      exact (h0.trans hstep.reachable).trans (c3A_reach_path hk_eq hℓ hn ip.1 hi1 hi2 1 ip.2 le_rfl hp_le hp1)
  let cyc : Fin (2 * (n - 1) + 1) → Fin (lauVertCount k n 0) := fun t =>
    mkLauV hn2 hd k (t.val + 1) (c3AP hk le_rfl (by omega) (by omega))
  have hCyc : ∀ i : Fin (2 * (n - 1) + 1),
      (c3AG hk_eq hℓ hn).toSimpleGraph.Adj (cyc i) (cyc ⟨(i.val + 1) % (2 * (n - 1) + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlast : i.val = 2 * n - 2
    · refine ⟨lauMkE k 1 hk le_rfl le_rfl (by omega), ?_⟩
      have hmod : (i.val + 1) % (2 * (n - 1) + 1) = 0 := by
        rw [show i.val + 1 = 2 * (n - 1) + 1 by omega]; exact Nat.mod_self _
      change s((c3AG hk_eq hℓ hn).eu _, (c3AG hk_eq hℓ hn).ev _) = _
      rw [(c3A_eu_iff hk_eq hℓ hn _ k (i.val + 1) _).mpr (by
            dsimp only [c3Aeu]; rw [lauUnidx_mkE (by omega) hk le_rfl le_rfl (by omega)]
            simp only [ite_true, c3AInitTarget]; congr 1; omega),
          (c3A_ev_iff hk_eq hℓ hn _ k ((i.val + 1) % (2 * (n - 1) + 1) + 1) _).mpr (by
            dsimp only [c3Aev]; rw [lauUnidx_mkE (by omega) hk le_rfl le_rfl (by omega), hmod])]
    · refine ⟨lauMkE k (i.val + 2) hk le_rfl (by omega) (by omega), ?_⟩
      have hmod : (i.val + 1) % (2 * (n - 1) + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      change s((c3AG hk_eq hℓ hn).eu _, (c3AG hk_eq hℓ hn).ev _) = _
      rw [(c3A_eu_iff hk_eq hℓ hn _ k (i.val + 1) _).mpr (by
            dsimp only [c3Aeu]; rw [lauUnidx_mkE (by omega) hk le_rfl (by omega) (by omega)]
            simp only [show i.val + 2 ≠ 1 by omega, ite_false]; congr 1),
          (c3A_ev_iff hk_eq hℓ hn _ k ((i.val + 1) % (2 * (n - 1) + 1) + 1) _).mpr (by
            dsimp only [c3Aev]; rw [lauUnidx_mkE (by omega) hk le_rfl (by omega) (by omega), hmod])]
  have hw_mem : ∀ x, (c3AG hk_eq hℓ hn).weightOf x = W1 ∨ (c3AG hk_eq hℓ hn).weightOf x = W2 ∨ (c3AG hk_eq hℓ hn).weightOf x = W3 := by
    intro x; rw [c3A_weight hk_eq hℓ hn x]; split_ifs <;> simp [W1, W2, W3]
  have hw_adj : ∀ e, (c3AG hk_eq hℓ hn).weightOf ((c3AG hk_eq hℓ hn).eu e) ≠ (c3AG hk_eq hℓ hn).weightOf ((c3AG hk_eq hℓ hn).ev e) := by
    intro e; have h := lauEIdx_unidx (by omega) e.isLt
    rw [c3A_weight hk_eq hℓ hn, c3A_weight hk_eq hℓ hn,
        show lauUnidx k n 0 ((c3AG hk_eq hℓ hn).eu e).val = c3Aeu k n ℓ e from lauUnidx_idx hn2 hd (c3Aeu_prop hk_eq hℓ hn e),
        show lauUnidx k n 0 ((c3AG hk_eq hℓ hn).ev e).val = c3Aev k n e from lauUnidx_idx hn2 hd (c3Aev_prop hn e)]
    dsimp only [c3Aeu, c3Aev]
    have h2lo : 1 ≤ (lauEUnidx k n e.val).2 := h.2.2.1
    have h2hi : (lauEUnidx k n e.val).2 ≤ 2 * n - 1 := h.2.2.2.1
    have hW1 : lauW1 k n = W1 := rfl
    have hW2 : lauW2 k n = W1 + k + 1 := hW2_eq
    rw [hW1, hW2]
    by_cases h1 : (lauEUnidx k n e.val).2 = 1
    · simp only [h1, ite_true, show ¬(1 = 2 * n - 1) by omega, ite_false, show (1 : ℕ) % 2 = 1 by omega]
      unfold c3AInitTarget; split_ifs <;> omega
    · simp only [h1, ite_false]
      by_cases ht : (lauEUnidx k n e.val).2 = 2 * n - 1
      · simp only [ht, ite_true, show ¬(2 * n - 1 - 1 = 2 * n - 1) by omega, ite_false,
          show ¬((2 * n - 1 - 1) % 2 = 1) by omega]
        by_cases hll : 2 ≤ (lauEUnidx k n e.val).1 ∧ (lauEUnidx k n e.val).1 ≤ ℓ + 1
        · simp only [hll.1, hll.2, and_self, ite_true]; omega
        · simp only [hll, ite_false]; omega
      · simp only [ht, ite_false, show ¬((lauEUnidx k n e.val).2 - 1 = 2 * n - 1) by omega]
        by_cases ho : (lauEUnidx k n e.val).2 % 2 = 1
        · simp only [ho, ite_true, show ¬(((lauEUnidx k n e.val).2 - 1) % 2 = 1) by omega, ite_false]; omega
        · simp only [ho, ite_false, show ((lauEUnidx k n e.val).2 - 1) % 2 = 1 by omega, ite_true]; omega
  have hx1 : ∃ x, (c3AG hk_eq hℓ hn).weightOf x = W1 := by
    have hp := c3AP (k := k) (n := n) (i := 1) (a := 1) le_rfl hk le_rfl (by omega)
    refine ⟨mkLauV hn2 hd 1 1 hp, ?_⟩
    rw [c3A_weight hk_eq hℓ hn, show lauUnidx k n 0 (mkLauV hn2 hd 1 1 hp).val = (1, 1) from lauUnidx_idx hn2 hd hp]
    simp [show (1 : ℕ) ≠ 2 * n - 1 by omega, W1]
  have hx2 : ∃ x, (c3AG hk_eq hℓ hn).weightOf x = W2 := by
    have hp := c3AP (k := k) (n := n) (i := 1) (a := 2) le_rfl hk (by omega) (by omega)
    refine ⟨mkLauV hn2 hd 1 2 hp, ?_⟩
    rw [c3A_weight hk_eq hℓ hn, show lauUnidx k n 0 (mkLauV hn2 hd 1 2 hp).val = (1, 2) from lauUnidx_idx hn2 hd hp]
    simp [show (2 : ℕ) ≠ 2 * n - 1 by omega, W2]
  have hx3 : ∃ x, (c3AG hk_eq hℓ hn).weightOf x = W3 := by
    have hp := c3AP (k := k) (n := n) (i := k) (a := 2 * n - 1) hk le_rfl (by omega) le_rfl
    refine ⟨mkLauV hn2 hd k (2 * n - 1) hp, ?_⟩
    rw [c3A_weight hk_eq hℓ hn, show lauUnidx k n 0 (mkLauV hn2 hd k (2 * n - 1) hp).val = (k, 2 * n - 1) from lauUnidx_idx hn2 hd hp]
    simp [show ¬(2 ≤ k ∧ k ≤ ℓ + 1) by omega, W3, W1]
  exact ⟨lauVertCount k n 0, (c3AG hk_eq hℓ hn).verify_all (r := n - 1) hN
    (lauBuildGraph_rank hn2 hd (by omega))
    compId rep hCompEdge hCompRep hCompReach (c3A_leaves hk_eq hℓ hn) cyc hCyc
    (lauVLab_perm_lo hk hn2 hd (Equiv.refl _))
    (lauVLab_perm_hi hk hn2 hd (Equiv.refl _))
    (lauELab_idx_lo hk hn2)
    (lauELab_idx_hi hk hn2 hd)
    (lauBuildGraph_labeling_inj hk hn2 hd _ _ _ _ _ _ (Equiv.refl _))
    W1 W2 W3 (by omega) (by omega) (by omega) hw_mem hw_adj hx1 hx2 hx3⟩

theorem case_unicyclic_sub3A (ℓ N : ℕ) (hℓ : ℓ = 1 ∨ ℓ = 4) :
    ∃ (p : ℕ) (G : SimpleGraph (Fin p)),
      N ≤ p ∧
      Nat.card G.ConnectedComponent = 2 ∧
      Nat.card G.edgeSet + 2 = p + 2 ∧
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
  let k := 2 * ℓ + 1
  let n := max 4 ((N + k) / (2 * k) + 3)
  have hk : 1 ≤ k := by omega
  have hn : 4 ≤ n := le_max_left _ _
  have hN_raw : N ≤ (2 * n - 1) * k := by
    have hdiv : (N + k) / (2 * k) + 3 ≤ n := le_max_right _ _
    have hpos : 0 < 2 * k := by omega
    have hdm := Nat.div_add_mod (N + k) (2 * k)
    have hmod := Nat.mod_lt (N + k) hpos
    have h1 : N + k ≤ ((N + k) / (2 * k) + 1) * (2 * k) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    have h2 : ((N + k) / (2 * k) + 1) * (2 * k) ≤ (n - 1) * (2 * k) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (n - 1) * (2 * k) = 2 * (n - 1) * k := by ring
    have h4 : 2 * (n - 1) * k ≤ (2 * n - 1) * k := Nat.mul_le_mul_right k (by omega)
    omega
  exact case_unicyclic_sub3A_aux ℓ N k n hℓ rfl hn hN_raw

end FA1D
