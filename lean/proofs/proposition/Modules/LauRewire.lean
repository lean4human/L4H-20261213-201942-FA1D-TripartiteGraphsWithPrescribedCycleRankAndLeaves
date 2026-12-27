import LauBase

namespace FA1D

/-- Construct an edge index `Fin (lauEdgeCount k n)` from `(i, epos)`. -/
def lauMkE {k n : ℕ} (i epos : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ k) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * n - 1) :
    Fin (lauEdgeCount k n) :=
  ⟨lauEIdx k n i epos, lauEIdx_lt hi1 hi2 he1 he2⟩

theorem lauUnidx_mkE {k n i epos : ℕ} (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ k) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * n - 1) :
    lauEUnidx k n (lauMkE i epos hi1 hi2 he1 he2).val = (i, epos) :=
  lauEUnidx_idx hn hi1 he1 he2

theorem lauMkE_eq {k n : ℕ} (hn : 1 ≤ n) (e : Fin (lauEdgeCount k n))
    {i epos : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * n - 1)
    (h1 : (lauEUnidx k n e.val).1 = i) (h2 : (lauEUnidx k n e.val).2 = epos) :
    e = lauMkE i epos hi1 hi2 he1 he2 := by
  have h := lauEIdx_unidx hn e.isLt
  apply Fin.ext
  change e.val = lauEIdx k n i epos
  rw [← h.2.2.2.2, h1, h2]

theorem lauMkE_ne_of_fst {k n i₁ e₁ i₂ e₂ : ℕ} (hn : 1 ≤ n)
    {a1 : 1 ≤ i₁} {b1 : i₁ ≤ k} {c1 : 1 ≤ e₁} {d1 : e₁ ≤ 2 * n - 1}
    {a2 : 1 ≤ i₂} {b2 : i₂ ≤ k} {c2 : 1 ≤ e₂} {d2 : e₂ ≤ 2 * n - 1}
    (hne : i₁ ≠ i₂) :
    lauMkE i₁ e₁ a1 b1 c1 d1 ≠ lauMkE i₂ e₂ a2 b2 c2 d2 := by
  intro hc
  have h := congrArg (fun x : Fin (lauEdgeCount k n) => (lauEUnidx k n x.val).1) hc
  rw [lauUnidx_mkE hn a1 b1 c1 d1, lauUnidx_mkE hn a2 b2 c2 d2] at h
  exact hne h

theorem lauMkE_ne_of_snd {k n i₁ e₁ i₂ e₂ : ℕ} (hn : 1 ≤ n)
    {a1 : 1 ≤ i₁} {b1 : i₁ ≤ k} {c1 : 1 ≤ e₁} {d1 : e₁ ≤ 2 * n - 1}
    {a2 : 1 ≤ i₂} {b2 : i₂ ≤ k} {c2 : 1 ≤ e₂} {d2 : e₂ ≤ 2 * n - 1}
    (hne : e₁ ≠ e₂) :
    lauMkE i₁ e₁ a1 b1 c1 d1 ≠ lauMkE i₂ e₂ a2 b2 c2 d2 := by
  intro hc
  have h := congrArg (fun x : Fin (lauEdgeCount k n) => (lauEUnidx k n x.val).2) hc
  rw [lauUnidx_mkE hn a1 b1 c1 d1, lauUnidx_mkE hn a2 b2 c2 d2] at h
  exact hne h

/-- Lower bound `1 ≤ lauVLab (lauUnidx (σ v))` for any vertex permutation `σ`. -/
theorem lauVLab_perm_lo {k n d : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hd : d ≤ k)
    (σ : Equiv.Perm (Fin (lauVertCount k n d))) (v : Fin (lauVertCount k n d)) :
    1 ≤ lauVLab k n (lauUnidx k n d (σ v).val).1 (lauUnidx k n d (σ v).val).2 := by
  have hx := lauIdx_unidx hn hd (σ v).isLt
  have h1 := (lauVLab_bounds hk hn hd hx.1).1
  exact Nat.le_trans (Nat.le_add_left 1 ((2 * n - 1) * k)) h1

/-- Upper bound `lauVLab (lauUnidx (σ v)) ≤ p + m` for any vertex permutation `σ`. -/
theorem lauVLab_perm_hi {k n d : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hd : d ≤ k)
    (σ : Equiv.Perm (Fin (lauVertCount k n d))) (v : Fin (lauVertCount k n d)) :
    lauVLab k n (lauUnidx k n d (σ v).val).1 (lauUnidx k n d (σ v).val).2 ≤
      lauVertCount k n d + lauEdgeCount k n := by
  have hx := lauIdx_unidx hn hd (σ v).isLt
  exact (lauVLab_bounds hk hn hd hx.1).2

theorem lauELab_idx_lo {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (e : Fin (lauEdgeCount k n)) :
    1 ≤ lauELab k n (lauEUnidx k n e.val).1 (lauEUnidx k n e.val).2 := by
  have h := lauEIdx_unidx (by omega) e.isLt
  exact (lauELab_bounds hk hn h.1 h.2.1 h.2.2.1 h.2.2.2.1).1

theorem lauELab_idx_hi {k n d : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hd : d ≤ k)
    (e : Fin (lauEdgeCount k n)) :
    lauELab k n (lauEUnidx k n e.val).1 (lauEUnidx k n e.val).2 ≤
      lauVertCount k n d + lauEdgeCount k n := by
  have h := lauEIdx_unidx (by omega) e.isLt
  have h1 := (lauELab_bounds hk hn h.1 h.2.1 h.2.2.1 h.2.2.2.1).2
  have hd_le : d ≤ (2 * n - 1) * k := Nat.le_trans hd (Nat.le_mul_of_pos_left k (by omega))
  have h2 : lauTotalCount k n d = (4 * n - 2) * k - d := lauTotalCount_eq k n d hd_le
  have h3 : (2 * n - 1) * k + (2 * n - 1) * k = (4 * n - 2) * k := by
    rw [← Nat.add_mul]
    congr 1
    omega
  change lauELab k n _ _ ≤ lauTotalCount k n d
  rw [h2]
  omega

/-- Reusable rewired Lau graph with optional vertex-label permutation `σ`. -/
def lauBuildGraph {k n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ k)
    (eu_coord ev_coord : Fin (lauEdgeCount k n) → ℕ × ℕ)
    (heu_prop : ∀ e, LauVertProp k n d (eu_coord e))
    (hev_prop : ∀ e, LauVertProp k n d (ev_coord e))
    (hne_coord : ∀ e, eu_coord e ≠ ev_coord e)
    (hinj_coord : ∀ e₁ e₂,
      (eu_coord e₁ = eu_coord e₂ ∧ ev_coord e₁ = ev_coord e₂) ∨
      (eu_coord e₁ = ev_coord e₂ ∧ ev_coord e₁ = eu_coord e₂) → e₁ = e₂)
    (σ : Equiv.Perm (Fin (lauVertCount k n d))) :
    ExplicitGraph (lauVertCount k n d) (lauEdgeCount k n) where
  eu e := mkLauV hn hd (eu_coord e).1 (eu_coord e).2 (heu_prop e)
  ev e := mkLauV hn hd (ev_coord e).1 (ev_coord e).2 (hev_prop e)
  hv v := let ip := lauUnidx k n d (σ v).val; lauVLab k n ip.1 ip.2
  he e := let ie := lauEUnidx k n e.val; lauELab k n ie.1 ie.2
  hne e heq := by
    have ⟨h1, h2⟩ := lauIdx_inj hn hd (heu_prop e) (hev_prop e) (congrArg Fin.val heq)
    exact hne_coord e (Prod.ext h1 h2)
  hinj e₁ e₂ heq := by
    rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨huv, hvu⟩
    · have ⟨u1, u2⟩ := lauIdx_inj hn hd (heu_prop e₁) (heu_prop e₂) (congrArg Fin.val hu)
      have ⟨v1, v2⟩ := lauIdx_inj hn hd (hev_prop e₁) (hev_prop e₂) (congrArg Fin.val hv)
      exact hinj_coord e₁ e₂ (Or.inl ⟨Prod.ext u1 u2, Prod.ext v1 v2⟩)
    · have ⟨u1, u2⟩ := lauIdx_inj hn hd (heu_prop e₁) (hev_prop e₂) (congrArg Fin.val huv)
      have ⟨v1, v2⟩ := lauIdx_inj hn hd (hev_prop e₁) (heu_prop e₂) (congrArg Fin.val hvu)
      exact hinj_coord e₁ e₂ (Or.inr ⟨Prod.ext u1 u2, Prod.ext v1 v2⟩)

theorem lauBuildGraph_eu_iff {k n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ k)
    (eu_coord ev_coord : Fin (lauEdgeCount k n) → ℕ × ℕ)
    (heu_prop : ∀ e, LauVertProp k n d (eu_coord e))
    (hev_prop : ∀ e, LauVertProp k n d (ev_coord e))
    (hne_coord hinj_coord σ)
    (e : Fin (lauEdgeCount k n)) (i pos : ℕ) (hp : LauVertProp k n d (i, pos)) :
    (lauBuildGraph hn hd eu_coord ev_coord heu_prop hev_prop hne_coord hinj_coord σ).eu e =
      mkLauV hn hd i pos hp ↔ eu_coord e = (i, pos) := by
  constructor
  · intro h
    have ⟨h1, h2⟩ := lauIdx_inj hn hd (heu_prop e) hp (congrArg Fin.val h)
    exact Prod.ext h1 h2
  · intro h
    apply Fin.ext
    change lauIdx k n d (eu_coord e).1 (eu_coord e).2 = lauIdx k n d i pos
    rw [h]

theorem lauBuildGraph_ev_iff {k n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ k)
    (eu_coord ev_coord : Fin (lauEdgeCount k n) → ℕ × ℕ)
    (heu_prop : ∀ e, LauVertProp k n d (eu_coord e))
    (hev_prop : ∀ e, LauVertProp k n d (ev_coord e))
    (hne_coord hinj_coord σ)
    (e : Fin (lauEdgeCount k n)) (i pos : ℕ) (hp : LauVertProp k n d (i, pos)) :
    (lauBuildGraph hn hd eu_coord ev_coord heu_prop hev_prop hne_coord hinj_coord σ).ev e =
      mkLauV hn hd i pos hp ↔ ev_coord e = (i, pos) := by
  constructor
  · intro h
    have ⟨h1, h2⟩ := lauIdx_inj hn hd (hev_prop e) hp (congrArg Fin.val h)
    exact Prod.ext h1 h2
  · intro h
    apply Fin.ext
    change lauIdx k n d (ev_coord e).1 (ev_coord e).2 = lauIdx k n d i pos
    rw [h]

theorem lauBuildGraph_hv_at {k n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ k)
    (eu_coord ev_coord : Fin (lauEdgeCount k n) → ℕ × ℕ)
    (heu_prop hev_prop hne_coord hinj_coord)
    (σ : Equiv.Perm (Fin (lauVertCount k n d)))
    (i pos : ℕ) (hp : LauVertProp k n d (i, pos)) :
    (lauBuildGraph hn hd eu_coord ev_coord heu_prop hev_prop hne_coord hinj_coord σ).hv
      (mkLauV hn hd i pos hp) =
    lauVLab k n (lauUnidx k n d (σ (mkLauV hn hd i pos hp)).val).1
      (lauUnidx k n d (σ (mkLauV hn hd i pos hp)).val).2 := rfl

theorem lauBuildGraph_hv_at_id {k n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ k)
    (eu_coord ev_coord : Fin (lauEdgeCount k n) → ℕ × ℕ)
    (heu_prop hev_prop hne_coord hinj_coord)
    (i pos : ℕ) (hp : LauVertProp k n d (i, pos)) :
    (lauBuildGraph hn hd eu_coord ev_coord heu_prop hev_prop hne_coord hinj_coord (Equiv.refl _)).hv
      (mkLauV hn hd i pos hp) = lauVLab k n i pos := by
  change lauVLab k n (lauUnidx k n d (lauIdx k n d i pos)).1
    (lauUnidx k n d (lauIdx k n d i pos)).2 = lauVLab k n i pos
  rw [lauUnidx_idx hn hd hp]

theorem lauBuildGraph_he_at {k n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ k)
    (eu_coord ev_coord : Fin (lauEdgeCount k n) → ℕ × ℕ)
    (heu_prop hev_prop hne_coord hinj_coord σ)
    {i epos : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * n - 1) :
    (lauBuildGraph hn hd eu_coord ev_coord heu_prop hev_prop hne_coord hinj_coord σ).he
      (lauMkE i epos hi1 hi2 he1 he2) = lauELab k n i epos := by
  change lauELab k n (lauEUnidx k n (lauMkE i epos hi1 hi2 he1 he2).val).1
    (lauEUnidx k n (lauMkE i epos hi1 hi2 he1 he2).val).2 = lauELab k n i epos
  rw [lauUnidx_mkE (by omega) hi1 hi2 he1 he2]

theorem lauBuildGraph_rank {k n d c μ : ℕ} (hn : 2 ≤ n) (hd : d ≤ k)
    (h : c + d = μ) :
    lauEdgeCount k n + c = lauVertCount k n d + μ := by
  unfold lauEdgeCount lauVertCount
  have hd_le : d ≤ (2 * n - 1) * k := Nat.le_trans hd (Nat.le_mul_of_pos_left k (by omega))
  have := Nat.sub_add_cancel hd_le
  omega

/-- Helper to build a `LauVertProp k n d (i, pos)` proof. -/
theorem lauVertProp_of {k n d i pos : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k)
    (hp1 : 1 ≤ pos) (hp2 : pos ≤ 2 * n - 2 ∨ (d < i ∧ pos = 2 * n - 1)) :
    LauVertProp k n d (i, pos) := by
  refine ⟨hi1, hi2, hp1, ?_⟩
  change pos ≤ if i ≤ d then 2 * n - 2 else 2 * n - 1
  rcases hp2 with h | ⟨hgt, heq⟩
  · split_ifs <;> omega
  · rw [ite_eq_right (by omega), heq]

/-- Convenience lemma: if `G` uses `lauBuildGraph`, its total labeling is injective. -/
theorem lauBuildGraph_labeling_inj {k n d : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hd : d ≤ k)
    (eu_coord ev_coord : Fin (lauEdgeCount k n) → ℕ × ℕ)
    (heu_prop hev_prop hne_coord hinj_coord)
    (σ : Equiv.Perm (Fin (lauVertCount k n d))) :
    Function.Injective (Sum.elim
      (lauBuildGraph hn hd eu_coord ev_coord heu_prop hev_prop hne_coord hinj_coord σ).hv
      (lauBuildGraph hn hd eu_coord ev_coord heu_prop hev_prop hne_coord hinj_coord σ).he) :=
  lau_perm_labeling_inj hk hn hd σ

/-- Lifting a `Finset.Icc` sum lower bound without `single_le_sum`. -/
theorem mem_le_sum_Icc {a b x : ℕ} (f : ℕ → ℕ) (hx : x ∈ Finset.Icc a b) :
    f x ≤ ∑ i ∈ Finset.Icc a b, f i := by
  have := Finset.add_sum_erase (Finset.Icc a b) f hx
  omega

/-- Standard arithmetic sum identity `2 * ∑_{i=1}^r i = r * (r + 1)`. -/
theorem two_mul_sum_Icc_nat (r : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 r, i = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    calc 2 * (r + 1 + ∑ i ∈ Finset.Icc 1 r, i)
        = 2 * (r + 1) + 2 * ∑ i ∈ Finset.Icc 1 r, i := by ring
      _ = 2 * (r + 1) + r * (r + 1) := by rw [ih]
      _ = (r + 1) * (r + 1 + 1) := by ring

end FA1D
