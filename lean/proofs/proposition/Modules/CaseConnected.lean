import LauBase
import Mathlib.Tactic.Linarith

namespace FA1D

theorem case1B_rank (k n d : ℕ) (hd : d ≤ k) (hn : 2 ≤ n) :
    lauEdgeCount k n + 1 = lauVertCount k n d + (d + 1) := by
  unfold lauEdgeCount lauVertCount
  have hle : d ≤ (2 * n - 1) * k := Nat.le_trans hd (Nat.le_mul_of_pos_left k (by omega))
  omega

/-- Sum of `1..r` as `2 * ∑ = r * (r + 1)`. -/
theorem two_mul_sum_Icc (r : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 r, i = r * (r + 1) := by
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

/-- Subcase 1B: `c = 1`, `μ = d + 1`, `ℓ ≥ 1`, `(d, ℓ) ≠ (0, 2)`.
    Single hub `H = (k, 3)` absorbs all `k` initial ends and all `d` discarded terminal ends. -/
private theorem case_connected_general_aux (d ℓ N k n : ℕ)
    (hℓ : 1 ≤ ℓ) (hnot : ¬ (d = 0 ∧ ℓ = 2))
    (hk_eq : k = d + ℓ) (hn : 4 ≤ n) (hN_raw : N + d ≤ (2 * n - 1) * k) :
    ∃ (p : ℕ) (G : SimpleGraph (Fin p)),
      N ≤ p ∧
      Nat.card G.ConnectedComponent = 1 ∧
      Nat.card G.edgeSet + 1 = p + (d + 1) ∧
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
  have hd : d ≤ k := by omega
  have hdlt : d < k := by omega
  have hn2 : 2 ≤ n := by omega
  let p := lauVertCount k n d
  let m := lauEdgeCount k n
  have hN : N ≤ p := by change N ≤ (2 * n - 1) * k - d; omega
  have hHubProp : LauVertProp k n d (k, 3) := by
    refine ⟨hk, le_refl _, by omega, ?_⟩
    dsimp only; split_ifs <;> omega
  let vH : Fin p := mkLauV hn2 hd k 3 hHubProp
  let eu_coord : Fin m → ℕ × ℕ := fun e =>
    let ie := lauEUnidx k n e.val
    if ie.2 = 1 then (k, 3) else (ie.1, ie.2 - 1)
  let ev_coord : Fin m → ℕ × ℕ := fun e =>
    let ie := lauEUnidx k n e.val
    if ie.2 = 2 * n - 1 ∧ ie.1 ≤ d then (k, 3) else (ie.1, ie.2)
  have heu_prop : ∀ e : Fin m, LauVertProp k n d (eu_coord e) := by
    intro e
    have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
    dsimp only [eu_coord]
    split_ifs with he1
    · exact hHubProp
    · refine ⟨h.1, h.2.1, by omega, ?_⟩
      dsimp only; split_ifs <;> omega
  have hev_prop : ∀ e : Fin m, LauVertProp k n d (ev_coord e) := by
    intro e
    have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
    dsimp only [ev_coord]
    split_ifs with hdisc
    · exact hHubProp
    · refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      dsimp only; split_ifs with hle
      · by_contra hgt; exact hdisc ⟨by omega, hle⟩
      · exact h.2.2.2.1
  let eu : Fin m → Fin p := fun e => mkLauV hn2 hd (eu_coord e).1 (eu_coord e).2 (heu_prop e)
  let ev : Fin m → Fin p := fun e => mkLauV hn2 hd (ev_coord e).1 (ev_coord e).2 (hev_prop e)
  have hne : ∀ e : Fin m, eu e ≠ ev e := by
    intro e heq
    have hpair := lauIdx_inj hn2 hd (heu_prop e) (hev_prop e) (congrArg Fin.val heq)
    have hcoord : eu_coord e = ev_coord e := Prod.ext hpair.1 hpair.2
    have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
    dsimp only [eu_coord, ev_coord] at hcoord
    split_ifs at hcoord with h1 h2 h2
    · omega
    · have := (Prod.mk.inj hcoord).2; omega
    · have := (Prod.mk.inj hcoord).1; omega
    · have := (Prod.mk.inj hcoord).2; omega
  have hinj : ∀ e₁ e₂ : Fin m, s(eu e₁, ev e₁) = s(eu e₂, ev e₂) → e₁ = e₂ := by
    intro e₁ e₂ heq
    have h1 := lauEIdx_unidx (by omega) e₁.isLt
    have h2 := lauEIdx_unidx (by omega) e₂.isLt
    have ev_eq_of : ∀ a b : Fin m, ev_coord a = ev_coord b → eu_coord a = eu_coord b → a = b := by
      intro a b hv_eq hu_eq
      have ha := lauEIdx_unidx (by omega) a.isLt; dsimp only at ha
      have hb := lauEIdx_unidx (by omega) b.isLt; dsimp only at hb
      dsimp only [eu_coord, ev_coord] at hv_eq hu_eq
      have hpa : (lauEUnidx k n a.val) = (lauEUnidx k n b.val) := by
        split_ifs at hv_eq hu_eq <;>
          (try have := (Prod.mk.inj hv_eq).2) <;>
          (try have := (Prod.mk.inj hu_eq).2) <;>
          (try omega)
        · exact Prod.ext (Prod.mk.inj hu_eq).1 (by omega)
      apply Fin.ext
      calc a.val = lauEIdx k n (lauEUnidx k n a.val).1 (lauEUnidx k n a.val).2 := ha.2.2.2.2.symm
        _ = lauEIdx k n (lauEUnidx k n b.val).1 (lauEUnidx k n b.val).2 := by rw [hpa]
        _ = b.val := hb.2.2.2.2
    rcases Sym2.eq_iff.mp heq with ⟨hu, hv'⟩ | ⟨huv, hvu⟩
    · have hu_p := lauIdx_inj hn2 hd (heu_prop e₁) (heu_prop e₂) (congrArg Fin.val hu)
      have hv_p := lauIdx_inj hn2 hd (hev_prop e₁) (hev_prop e₂) (congrArg Fin.val hv')
      exact ev_eq_of e₁ e₂ (Prod.ext hv_p.1 hv_p.2) (Prod.ext hu_p.1 hu_p.2)
    · have hp1 := lauIdx_inj hn2 hd (heu_prop e₁) (hev_prop e₂) (congrArg Fin.val huv)
      have hp2 := lauIdx_inj hn2 hd (hev_prop e₁) (heu_prop e₂) (congrArg Fin.val hvu)
      have hc1 : eu_coord e₁ = ev_coord e₂ := Prod.ext hp1.1 hp1.2
      have hc2 : ev_coord e₁ = eu_coord e₂ := Prod.ext hp2.1 hp2.2
      dsimp only [eu_coord, ev_coord] at hc1 hc2
      split_ifs at hc1 hc2 <;>
        (try have := (Prod.mk.inj hc1).2) <;>
        (try have := (Prod.mk.inj hc2).2) <;>
        omega
  let hv : Fin p → ℕ := fun v =>
    let ip := lauUnidx k n d v.val
    lauVLab k n ip.1 ip.2
  let he : Fin m → ℕ := fun e =>
    let ie := lauEUnidx k n e.val
    lauELab k n ie.1 ie.2
  let G : ExplicitGraph p m := ⟨eu, ev, hv, he, hne, hinj⟩
  let mkE : (i epos : ℕ) → 1 ≤ i → i ≤ k → 1 ≤ epos → epos ≤ 2 * n - 1 → Fin m :=
    fun i epos hi1 hi2 he1 he2 => ⟨lauEIdx k n i epos, lauEIdx_lt hi1 hi2 he1 he2⟩
  have hmkE_unidx : ∀ i epos hi1 hi2 he1 he2,
      lauEUnidx k n (mkE i epos hi1 hi2 he1 he2).val = (i, epos) :=
    fun i epos hi1 _ he1 he2 => lauEUnidx_idx (by omega) hi1 he1 he2
  have heu_iff : ∀ e : Fin m, ∀ i pos : ℕ, ∀ hp : LauVertProp k n d (i, pos),
      (G.eu e = mkLauV hn2 hd i pos hp ↔ eu_coord e = (i, pos)) := by
    intro e i pos hp
    constructor
    · intro h
      have ⟨h1, h2⟩ := lauIdx_inj hn2 hd (heu_prop e) hp (congrArg Fin.val h)
      exact Prod.ext h1 h2
    · intro h; apply Fin.ext; dsimp only [G, eu, mkLauV]; rw [h]
  have hev_iff : ∀ e : Fin m, ∀ i pos : ℕ, ∀ hp : LauVertProp k n d (i, pos),
      (G.ev e = mkLauV hn2 hd i pos hp ↔ ev_coord e = (i, pos)) := by
    intro e i pos hp
    constructor
    · intro h
      have ⟨h1, h2⟩ := lauIdx_inj hn2 hd (hev_prop e) hp (congrArg Fin.val h)
      exact Prod.ext h1 h2
    · intro h; apply Fin.ext; dsimp only [G, ev, mkLauV]; rw [h]
  have hv_at : ∀ i pos : ℕ, ∀ hp : LauVertProp k n d (i, pos),
      G.hv (mkLauV hn2 hd i pos hp) = lauVLab k n i pos := by
    intro i pos hp
    change lauVLab k n (lauUnidx k n d (lauIdx k n d i pos)).1 (lauUnidx k n d (lauIdx k n d i pos)).2 = _
    rw [lauUnidx_idx hn2 hd hp]
  have he_at : ∀ i epos hi1 hi2 he1 he2,
      G.he (mkE i epos hi1 hi2 he1 he2) = lauELab k n i epos := by
    intro i epos hi1 hi2 he1 he2
    change lauELab k n (lauEUnidx k n (mkE i epos hi1 hi2 he1 he2).val).1
      (lauEUnidx k n (mkE i epos hi1 hi2 he1 he2).val).2 = _
    rw [hmkE_unidx i epos hi1 hi2 he1 he2]
  -- Define exact hub incident edge set: {e_{k,3}, e_{k,4}} ∪ {e_{i,1} | 1≤i≤k} ∪ {e_{i,2n-1} | 1≤i≤d}
  let ek3 : Fin m := mkE k 3 hk (le_refl _) (by omega) (by omega)
  let ek4 : Fin m := mkE k 4 hk (le_refl _) (by omega) (by omega)
  let initFn : (i : ℕ) → i ∈ Finset.Icc 1 k → Fin m := fun i hi =>
    mkE i 1 (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 (by omega) (by omega)
  let discFn : (i : ℕ) → i ∈ Finset.Icc 1 d → Fin m := fun i hi =>
    mkE i (2 * n - 1) (Finset.mem_Icc.mp hi).1 (Nat.le_trans (Finset.mem_Icc.mp hi).2 hd) (by omega) (le_refl _)
  let initSet : Finset (Fin m) := (Finset.Icc 1 k).attach.image (fun x => initFn x.val x.property)
  let discSet : Finset (Fin m) := (Finset.Icc 1 d).attach.image (fun x => discFn x.val x.property)
  let hubSet : Finset (Fin m) := insert ek3 (insert ek4 (initSet ∪ discSet))
  have hhub_iff : ∀ e : Fin m, (G.eu e = vH ∨ G.ev e = vH) ↔ e ∈ hubSet := by
    intro e
    have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
    rw [heu_iff e k 3 hHubProp, hev_iff e k 3 hHubProp]
    constructor
    · rintro (hu | hve)
      · dsimp only [eu_coord] at hu
        split_ifs at hu with he1
        · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem; apply Finset.mem_union_left
          simp only [initSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          refine ⟨(lauEUnidx k n e.val).1, Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, ?_⟩
          apply Fin.ext; dsimp only [initFn, mkE]; rw [← he1]; exact h.2.2.2.2
        · have ⟨h1, h2⟩ := Prod.mk.inj hu
          have he_eq : e = ek4 := by
            apply Fin.ext; dsimp only [ek4, mkE]
            have h2' : (lauEUnidx k n e.val).2 = 4 := by omega
            rw [← h.2.2.2.2, h1, h2']
          rw [he_eq]; apply Finset.mem_insert_of_mem; apply Finset.mem_insert_self
      · dsimp only [ev_coord] at hve
        split_ifs at hve with hdisc
        · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem; apply Finset.mem_union_right
          simp only [discSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          refine ⟨(lauEUnidx k n e.val).1, Finset.mem_Icc.mpr ⟨h.1, hdisc.2⟩, ?_⟩
          apply Fin.ext; dsimp only [discFn, mkE]; rw [← hdisc.1]; exact h.2.2.2.2
        · have ⟨h1, h2⟩ := Prod.mk.inj hve
          have he_eq : e = ek3 := by
            apply Fin.ext; dsimp only [ek3, mkE]
            rw [← h.2.2.2.2, h1, h2]
          rw [he_eq]; apply Finset.mem_insert_self
    · intro hmem
      simp only [hubSet, Finset.mem_insert, Finset.mem_union, initSet, discSet,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
      rcases hmem with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · right; dsimp only [ev_coord, ek3]; rw [hmkE_unidx k 3 hk le_rfl (by omega) (by omega)]
        simp [show ¬(3 = 2 * n - 1 ∧ k ≤ d) by omega]
      · left; dsimp only [eu_coord, ek4]; rw [hmkE_unidx k 4 hk le_rfl (by omega) (by omega)]; simp
      · left; dsimp only [eu_coord, initFn]
        have hmem := Finset.mem_Icc.mp hi
        rw [hmkE_unidx i 1 hmem.1 hmem.2 le_rfl (by omega)]; simp
      · right; dsimp only [ev_coord, discFn]
        have hmem := Finset.mem_Icc.mp hi
        rw [hmkE_unidx i (2 * n - 1) hmem.1 (by omega) (by omega) le_rfl]
        simp [hmem.2]
  -- Non-hub vertex incident edges: exact 2-element (internal) or 1-element (terminal) characterization!
  have hnonhub_int : ∀ i pos : ℕ, ∀ hp : LauVertProp k n d (i, pos),
      (i, pos) ≠ (k, 3) → ∀ hp_le : pos ≤ 2 * n - 2,
      let e1 := mkE i pos hp.1 hp.2.1 hp.2.2.1 (by omega)
      let e2 := mkE i (pos + 1) hp.1 hp.2.1 (by omega) (by omega)
      ∀ e : Fin m, (G.eu e = mkLauV hn2 hd i pos hp ∨ G.ev e = mkLauV hn2 hd i pos hp) ↔ e ∈ ({e1, e2} : Finset (Fin m)) := by
    intro i pos hp hneH hp_le e1 e2 e
    have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
    rw [heu_iff e i pos hp, hev_iff e i pos hp]
    constructor
    · rintro (hu | hve)
      · dsimp only [eu_coord] at hu
        split_ifs at hu with he1
        · exact absurd hu.symm hneH
        · have ⟨h1, h2⟩ := Prod.mk.inj hu
          have : e = e2 := by
            apply Fin.ext; dsimp only [e2, mkE]
            rw [← h.2.2.2.2, h1, show (lauEUnidx k n e.val).2 = pos + 1 by omega]
          simp [this]
      · dsimp only [ev_coord] at hve
        split_ifs at hve with hdisc
        · exact absurd hve.symm hneH
        · have ⟨h1, h2⟩ := Prod.mk.inj hve
          have : e = e1 := by
            apply Fin.ext; dsimp only [e1, mkE]; rw [← h.2.2.2.2, h1, h2]
          simp [this]
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · right; dsimp only [ev_coord, e1]; rw [hmkE_unidx i pos hp.1 hp.2.1 hp.2.2.1 (by omega)]
        simp [show ¬(pos = 2 * n - 1 ∧ i ≤ d) by omega]
      · left; dsimp only [eu_coord, e2]; rw [hmkE_unidx i (pos + 1) hp.1 hp.2.1 (by omega) (by omega)]
        simp only [show pos + 1 ≠ 1 by have := hp.2.2.1; omega, ite_false, Nat.add_sub_cancel]
  have hnonhub_term : ∀ i : ℕ, ∀ hp : LauVertProp k n d (i, 2 * n - 1),
      let e1 := mkE i (2 * n - 1) hp.1 hp.2.1 (by omega) (le_refl _)
      ∀ e : Fin m, (G.eu e = mkLauV hn2 hd i (2 * n - 1) hp ∨ G.ev e = mkLauV hn2 hd i (2 * n - 1) hp) ↔ e ∈ ({e1} : Finset (Fin m)) := by
    intro i hp e1 e
    have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
    have hnd : ¬ (i ≤ d) := by
      have hp2 := hp.2.2.2; dsimp only at hp2
      intro hle; simp only [hle, ite_true] at hp2; omega
    rw [heu_iff e i (2 * n - 1) hp, hev_iff e i (2 * n - 1) hp]
    constructor
    · rintro (hu | hve)
      · dsimp only [eu_coord] at hu
        split_ifs at hu with he1
        · have ⟨_, h2⟩ := Prod.mk.inj hu; omega
        · have ⟨_, h2⟩ := Prod.mk.inj hu; omega
      · dsimp only [ev_coord] at hve
        split_ifs at hve with hdisc
        · have ⟨_, h2⟩ := Prod.mk.inj hve; omega
        · have ⟨h1, h2⟩ := Prod.mk.inj hve
          have : e = e1 := by
            apply Fin.ext; dsimp only [e1, mkE]; rw [← h.2.2.2.2, h1, h2]
          simp [this]
    · intro hmem
      rw [Finset.mem_singleton] at hmem; subst hmem
      right; dsimp only [ev_coord, e1]; rw [hmkE_unidx i (2 * n - 1) hp.1 hp.2.1 (by omega) le_rfl]; simp [hnd]
  -- Exact weights!
  let W1 := lauW1 k n
  let W2 := lauW2 k n
  let extra := (∑ i ∈ Finset.Icc 1 k, i) + ∑ i ∈ Finset.Icc 1 d, ((n - 1) * k + i)
  let W3 := W1 + extra
  have hsum_init : ∑ e ∈ initSet, G.he e = ∑ i ∈ Finset.Icc 1 k, i := by
    unfold initSet
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach (Finset.Icc 1 k) (fun i => i)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hx := Finset.mem_Icc.mp x.property
      dsimp only [initFn]; rw [he_at x.val 1 hx.1 hx.2 le_rfl (by omega)]
      simpa using lauELab_odd k n x.val 1 (by omega)
    · intro x _ y _ hxy
      have hx := Finset.mem_Icc.mp x.property; have hy := Finset.mem_Icc.mp y.property
      have h := congrArg (fun e : Fin m => (lauEUnidx k n e.val).1) hxy
      dsimp only [initFn] at h
      rw [hmkE_unidx x.val 1 hx.1 hx.2 le_rfl (by omega), hmkE_unidx y.val 1 hy.1 hy.2 le_rfl (by omega)] at h
      exact Subtype.ext h
  have hsum_disc : ∑ e ∈ discSet, G.he e = ∑ i ∈ Finset.Icc 1 d, ((n - 1) * k + i) := by
    unfold discSet
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach (Finset.Icc 1 d) (fun i => (n - 1) * k + i)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hx := Finset.mem_Icc.mp x.property
      dsimp only [discFn]; rw [he_at x.val (2 * n - 1) hx.1 (by omega) (by omega) le_rfl]
      exact lauELab_odd k n x.val n (by omega)
    · intro x _ y _ hxy
      have hx := Finset.mem_Icc.mp x.property; have hy := Finset.mem_Icc.mp y.property
      have h := congrArg (fun e : Fin m => (lauEUnidx k n e.val).1) hxy
      dsimp only [discFn] at h
      rw [hmkE_unidx x.val (2 * n - 1) hx.1 (by omega) (by omega) le_rfl,
          hmkE_unidx y.val (2 * n - 1) hy.1 (by omega) (by omega) le_rfl] at h
      exact Subtype.ext h
  have hdisj_id : Disjoint initSet discSet := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [initSet, discSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h1 h2
    obtain ⟨i₁, hi₁, rfl⟩ := h1; obtain ⟨i₂, hi₂, heq⟩ := h2
    have h1' := Finset.mem_Icc.mp hi₁; have h2' := Finset.mem_Icc.mp hi₂
    have h := congrArg (fun x : Fin m => (lauEUnidx k n x.val).2) heq
    dsimp only [initFn, discFn] at h
    rw [hmkE_unidx i₂ (2 * n - 1) h2'.1 (by omega) (by omega) le_rfl,
        hmkE_unidx i₁ 1 h1'.1 h1'.2 le_rfl (by omega)] at h; omega
  have hnot_ek4 : ek4 ∉ initSet ∪ discSet := by
    intro hm
    simp only [Finset.mem_union, initSet, discSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm
    rcases hm with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
    · have hi' := Finset.mem_Icc.mp hi
      have h := congrArg (fun x : Fin m => (lauEUnidx k n x.val).2) heq
      dsimp only [initFn, ek4] at h
      rw [hmkE_unidx i 1 hi'.1 hi'.2 le_rfl (by omega), hmkE_unidx k 4 hk le_rfl (by omega) (by omega)] at h; omega
    · have hi' := Finset.mem_Icc.mp hi
      have h := congrArg (fun x : Fin m => (lauEUnidx k n x.val).2) heq
      dsimp only [discFn, ek4] at h
      rw [hmkE_unidx i (2 * n - 1) hi'.1 (by omega) (by omega) le_rfl, hmkE_unidx k 4 hk le_rfl (by omega) (by omega)] at h; omega
  have hnot_ek3 : ek3 ∉ insert ek4 (initSet ∪ discSet) := by
    intro hm
    simp only [Finset.mem_insert, Finset.mem_union, initSet, discSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm
    rcases hm with heq | ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
    · have h := congrArg (fun x : Fin m => (lauEUnidx k n x.val).2) heq
      dsimp only [ek3, ek4] at h
      rw [hmkE_unidx k 3 hk le_rfl (by omega) (by omega), hmkE_unidx k 4 hk le_rfl (by omega) (by omega)] at h; omega
    · have hi' := Finset.mem_Icc.mp hi
      have h := congrArg (fun x : Fin m => (lauEUnidx k n x.val).2) heq
      dsimp only [initFn, ek3] at h
      rw [hmkE_unidx i 1 hi'.1 hi'.2 le_rfl (by omega), hmkE_unidx k 3 hk le_rfl (by omega) (by omega)] at h; omega
    · have hi' := Finset.mem_Icc.mp hi
      have h := congrArg (fun x : Fin m => (lauEUnidx k n x.val).2) heq
      dsimp only [discFn, ek3] at h
      rw [hmkE_unidx i (2 * n - 1) hi'.1 (by omega) (by omega) le_rfl, hmkE_unidx k 3 hk le_rfl (by omega) (by omega)] at h; omega
  have hw_H : G.weightOf vH = W3 := by
    rw [weightOf_eq_of_mem_iff G vH hubSet hhub_iff]
    · simp only [hubSet]
      rw [Finset.sum_insert hnot_ek3, Finset.sum_insert hnot_ek4, Finset.sum_union hdisj_id,
          hsum_init, hsum_disc, hv_at k 3 hHubProp]
      dsimp only [ek3, ek4]; rw [he_at k 3 hk le_rfl (by omega) (by omega), he_at k 4 hk le_rfl (by omega) (by omega)]
      have hbase : lauVLab k n k 3 + (lauELab k n k 3 + lauELab k n k 4) = lauW1 k n :=
        lau_odd_weight_eq k n k 2 hk (le_refl _) (by omega) (by omega)
      change lauVLab k n k 3 + (lauELab k n k 3 + (lauELab k n k 4 + extra)) = lauW1 k n + extra
      omega
  have hw_nonhub : ∀ v : Fin p, v ≠ vH →
      G.weightOf v = if (lauUnidx k n d v.val).2 = 2 * n - 1 then W1
                     else if (lauUnidx k n d v.val).2 % 2 = 1 then W1 else W2 := by
    intro v hvne
    have hvp := lauIdx_unidx hn2 hd v.isLt
    let ip := lauUnidx k n d v.val
    have hv_eq : v = mkLauV hn2 hd ip.1 ip.2 hvp.1 := Fin.ext hvp.2.symm
    have hneH : ip ≠ (k, 3) := by
      intro hc; apply hvne; rw [hv_eq]; apply Fin.ext; dsimp only [vH, mkLauV]; rw [hc]
    rw [hv_eq]
    by_cases hterm : ip.2 = 2 * n - 1
    · have hpt : LauVertProp k n d (ip.1, 2 * n - 1) := by
        refine ⟨hvp.1.1, hvp.1.2.1, by omega, ?_⟩
        have h2 : ip.2 ≤ if ip.1 ≤ d then 2 * n - 2 else 2 * n - 1 := hvp.1.2.2.2
        dsimp only; split_ifs at h2 ⊢ <;> omega
      have hv_eq_t : mkLauV hn2 hd ip.1 ip.2 hvp.1 = mkLauV hn2 hd ip.1 (2 * n - 1) hpt :=
        Fin.ext (by dsimp only [mkLauV]; rw [hterm])
      rw [hv_eq_t, weightOf_eq_of_mem_iff G _ _ (hnonhub_term ip.1 hpt)]
      simp only [Finset.sum_singleton, hv_at, he_at]
      rw [show (lauUnidx k n d (mkLauV hn2 hd ip.1 (2 * n - 1) hpt).val) = (ip.1, 2 * n - 1) from lauUnidx_idx hn2 hd hpt]
      simp only [ite_true]
      exact lau_term_weight_eq k n ip.1 hvp.1.1 hvp.1.2.1 (by omega)
    · have hple : ip.2 ≤ 2 * n - 2 := by
        have hp2 : ip.2 ≤ if ip.1 ≤ d then 2 * n - 2 else 2 * n - 1 := hvp.1.2.2.2
        split_ifs at hp2 <;> omega
      have hmem := hnonhub_int ip.1 ip.2 hvp.1 hneH hple
      have hne_e : mkE ip.1 ip.2 hvp.1.1 hvp.1.2.1 hvp.1.2.2.1 (by omega) ≠
          mkE ip.1 (ip.2 + 1) hvp.1.1 hvp.1.2.1 (by omega) (by omega) := by
        intro hc
        have h := congrArg (fun x : Fin m => (lauEUnidx k n x.val).2) hc
        rw [hmkE_unidx ip.1 ip.2 hvp.1.1 hvp.1.2.1 hvp.1.2.2.1 (by omega),
            hmkE_unidx ip.1 (ip.2 + 1) hvp.1.1 hvp.1.2.1 (by omega) (by omega)] at h; omega
      rw [weightOf_eq_of_mem_iff G _ _ hmem, Finset.sum_pair hne_e, hv_at,
          he_at ip.1 ip.2 hvp.1.1 hvp.1.2.1 hvp.1.2.2.1 (by omega),
          he_at ip.1 (ip.2 + 1) hvp.1.1 hvp.1.2.1 (by omega) (by omega)]
      rw [show (lauUnidx k n d (mkLauV hn2 hd ip.1 ip.2 hvp.1).val) = ip from lauUnidx_idx hn2 hd hvp.1]
      simp only [hterm, ite_false]
      by_cases hodd : ip.2 % 2 = 1
      · simp only [hodd, ite_true]
        let r := (ip.2 + 1) / 2
        have hr1 : 1 ≤ r := by omega
        have hr2 : r ≤ n - 1 := by omega
        have h1 : ip.2 = 2 * r - 1 := by omega
        have h2 : ip.2 + 1 = 2 * r := by omega
        rw [h1, show 2 * r - 1 + 1 = 2 * r by omega]
        exact lau_odd_weight_eq k n ip.1 r hvp.1.1 hvp.1.2.1 hr1 hr2
      · simp only [hodd, ite_false]
        let r := ip.2 / 2
        have hp1 : 1 ≤ ip.2 := hvp.1.2.2.1
        have hr1 : 1 ≤ r := by omega
        have hr2 : r ≤ n - 1 := by omega
        have h1 : ip.2 = 2 * r := by omega
        rw [h1]; exact lau_even_weight_eq k n ip.1 r hvp.1.1 hvp.1.2.1 hr1 hr2
  have h12 : W1 ≠ W2 := ne_of_lt (lauW1_lt_W2 k n hk (by omega))
  have h13 : W1 ≠ W3 := by
    have hpos : 1 ≤ extra := by
      have : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_refl _, hk⟩
      have hle : 1 ≤ ∑ i ∈ Finset.Icc 1 k, i := by
        have := Finset.add_sum_erase (Finset.Icc 1 k) (fun i => i) this; omega
      omega
    dsimp only [W3]; omega
  have h23 : W2 ≠ W3 := by
    have hW2 : W2 = W1 + (k + 1) := by have := lauW2_eq_W1_add k n (by omega); omega
    rw [hW2]; dsimp only [W3]
    have h2sum : 2 * extra = k * (k + 1) + 2 * ∑ i ∈ Finset.Icc 1 d, ((n - 1) * k + i) := by
      dsimp only [extra]; rw [Nat.mul_add, two_mul_sum_Icc]
    by_cases hd0 : d = 0
    · subst hd0
      have hk_ne2 : k ≠ 2 := by intro hc; apply hnot; exact ⟨rfl, by omega⟩
      by_cases hk1 : k = 1
      · simp [extra, hk1]
      · have hk3 : 3 ≤ k := by omega
        have hgt : 2 * (k + 1) < k * (k + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
    · have h1d : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
      have hle : (n - 1) * k + 1 ≤ ∑ i ∈ Finset.Icc 1 d, ((n - 1) * k + i) := by
        have := Finset.add_sum_erase (Finset.Icc 1 d) (fun i => (n - 1) * k + i) h1d; omega
      have h3k : 3 * k ≤ (n - 1) * k := Nat.mul_le_mul_right k (by omega)
      omega
  have hw_mem : ∀ x : Fin p, G.weightOf x = W1 ∨ G.weightOf x = W2 ∨ G.weightOf x = W3 := by
    intro x
    by_cases hx : x = vH
    · right; right; rw [hx, hw_H]
    · rw [hw_nonhub x hx]; split_ifs <;> simp
  have hw_adj : ∀ e : Fin m, G.weightOf (G.eu e) ≠ G.weightOf (G.ev e) := by
    intro e
    have h := lauEIdx_unidx (by omega) e.isLt
    -- Simpler direct split on `eu e = vH` and `ev e = vH`!
    by_cases huH : G.eu e = vH
    · have hv_ne : G.ev e ≠ vH := fun hc => hne e (huH.trans hc.symm)
      rw [huH, hw_H, hw_nonhub _ hv_ne]
      have hidx : lauUnidx k n d (G.ev e).val = ev_coord e := by
        dsimp only [G, ev, mkLauV]; exact lauUnidx_idx hn2 hd (hev_prop e)
      rw [hidx]
      have hnot_disc : ¬((lauEUnidx k n e.val).2 = 2 * n - 1 ∧ (lauEUnidx k n e.val).1 ≤ d) := by
        intro hc
        have : G.ev e = vH := (hev_iff e k 3 hHubProp).mpr (by dsimp only [ev_coord]; simp [hc])
        exact hv_ne this
      dsimp only [ev_coord]; simp only [hnot_disc, ite_false]
      split_ifs <;> [exact h13.symm; exact h13.symm; exact h23.symm]
    · by_cases hvH' : G.ev e = vH
      · rw [hvH', hw_H, hw_nonhub _ huH]
        have hidx : lauUnidx k n d (G.eu e).val = eu_coord e := by
          dsimp only [G, eu, mkLauV]; exact lauUnidx_idx hn2 hd (heu_prop e)
        rw [hidx]
        have he1 : ¬((lauEUnidx k n e.val).2 = 1) := by
          intro hc; exact huH ((heu_iff e k 3 hHubProp).mpr (by dsimp only [eu_coord]; simp [hc]))
        dsimp only [eu_coord]; simp only [he1, ite_false]
        split_ifs <;> [exact h13; exact h13; exact h23]
      · rw [hw_nonhub _ huH, hw_nonhub _ hvH']
        have hidxu : lauUnidx k n d (G.eu e).val = eu_coord e := by
          dsimp only [G, eu, mkLauV]; exact lauUnidx_idx hn2 hd (heu_prop e)
        have hidxv : lauUnidx k n d (G.ev e).val = ev_coord e := by
          dsimp only [G, ev, mkLauV]; exact lauUnidx_idx hn2 hd (hev_prop e)
        have he1 : ¬((lauEUnidx k n e.val).2 = 1) := by
          intro hc; exact huH ((heu_iff e k 3 hHubProp).mpr (by dsimp only [eu_coord]; simp [hc]))
        have hnd : ¬((lauEUnidx k n e.val).2 = 2 * n - 1 ∧ (lauEUnidx k n e.val).1 ≤ d) := by
          intro hc; exact hvH' ((hev_iff e k 3 hHubProp).mpr (by dsimp only [ev_coord]; simp [hc]))
        rw [hidxu, hidxv]; dsimp only [eu_coord, ev_coord]
        simp only [he1, hnd, ite_false]
        by_cases ht : (lauEUnidx k n e.val).2 = 2 * n - 1
        · simp only [ht, ite_true, show ¬(2 * n - 1 - 1 = 2 * n - 1) by omega,
            show ¬((2 * n - 1 - 1) % 2 = 1) by omega, ite_false]
          exact h12.symm
        · simp only [ht, show ¬((lauEUnidx k n e.val).2 - 1 = 2 * n - 1) by omega, ite_false]
          by_cases hodd : (lauEUnidx k n e.val).2 % 2 = 1
          · simp only [hodd, show ¬(((lauEUnidx k n e.val).2 - 1) % 2 = 1) by omega, ite_true, ite_false]
            exact h12.symm
          · simp only [hodd, show ((lauEUnidx k n e.val).2 - 1) % 2 = 1 by omega, ite_true, ite_false]
            exact h12
  -- Reachability to `vH`
  have hReach : ∀ x : Fin p, G.toSimpleGraph.Reachable vH x := by
    intro x
    have hx := lauIdx_unidx hn2 hd x.isLt
    let ip := lauUnidx k n d x.val
    have hpx_le : ip.2 ≤ if ip.1 ≤ d then 2 * n - 2 else 2 * n - 1 := hx.1.2.2.2
    let f : ℕ → Fin p := fun t =>
      if ht : t = 0 then vH
      else if ht2 : t ≤ ip.2 then
        mkLauV hn2 hd ip.1 t ⟨hx.1.1, hx.1.2.1, by omega, by
          dsimp only; split_ifs at hpx_le ⊢ <;> omega⟩
      else x
    have hf0 : f 0 = vH := by simp [f]
    have hft : f ip.2 = x := by
      dsimp only [f]
      have hnz : ip.2 ≠ 0 := by have h1 : 1 ≤ ip.2 := hx.1.2.2.1; omega
      simp only [hnz, dite_false, le_refl, dite_true]
      exact Fin.ext hx.2
    rw [← hf0, ← hft]
    refine reachable_of_chain G f 0 ip.2 (Nat.zero_le _) (fun t _ hlt => ?_)
    have hne_end : ¬(t + 1 = 2 * n - 1 ∧ ip.1 ≤ d) := by
      intro ⟨heq, hle⟩; simp only [hle, ite_true] at hpx_le; omega
    let et : Fin m := mkE ip.1 (t + 1) hx.1.1 hx.1.2.1 (by omega) (by
      split_ifs at hpx_le <;> omega)
    refine ⟨et, ?_⟩
    have heu_t : G.eu et = f t := by
      by_cases ht0 : t = 0
      · subst ht0; simp only [f, dite_true]
        exact (heu_iff et k 3 hHubProp).mpr (by dsimp only [eu_coord, et]; rw [hmkE_unidx ip.1 1 hx.1.1 hx.1.2.1 le_rfl (by omega)]; simp)
      · dsimp only [f]
        simp only [ht0, dite_false, show t ≤ ip.2 by omega, dite_true]
        exact (heu_iff et ip.1 t _).mpr (by dsimp only [eu_coord, et]; rw [hmkE_unidx ip.1 (t + 1) hx.1.1 hx.1.2.1 (by omega) (by split_ifs at hpx_le <;> omega)]; simp [ht0])
    have hev_t : G.ev et = f (t + 1) := by
      dsimp only [f]
      simp only [show ¬(t + 1 = 0) by omega, dite_false, show t + 1 ≤ ip.2 by omega, dite_true]
      exact (hev_iff et ip.1 (t + 1) _).mpr (by dsimp only [ev_coord, et]; rw [hmkE_unidx ip.1 (t + 1) hx.1.1 hx.1.2.1 (by omega) (by split_ifs at hpx_le <;> omega)]; simp [hne_end])
    rw [heu_t, hev_t]
  -- Exact leaf count = `ℓ` (terminals `d + 1 .. k`)
  let leafFn : (i : ℕ) → i ∈ Finset.Icc (d + 1) k → Fin p := fun i hi =>
    mkLauV hn2 hd i (2 * n - 1) ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
      (Finset.mem_Icc.mp hi).2, by omega, by dsimp only; rw [ite_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega)]⟩
  let leafSet : Finset (Fin p) := (Finset.Icc (d + 1) k).attach.image (fun x => leafFn x.val x.property)
  have hleaves_eq : Finset.univ.filter (fun v : Fin p => (G.incEdges v).card = 1) = leafSet := by
    ext v
    have hvp := lauIdx_unidx hn2 hd v.isLt
    let ip := lauUnidx k n d v.val
    have hv_eq : v = mkLauV hn2 hd ip.1 ip.2 hvp.1 := Fin.ext hvp.2.symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdeg
      by_cases hvH' : v = vH
      · exfalso
        rw [hvH', card_incEdges_eq_of_mem_iff G vH hubSet hhub_iff] at hdeg
        have hcard_init : initSet.card = k := by
          unfold initSet; rw [Finset.card_image_of_injective]
          · rw [Finset.card_attach, Nat.card_Icc]; omega
          · intro x y hxy
            have h := congrArg (fun e : Fin m => (lauEUnidx k n e.val).1) hxy
            have hx' := Finset.mem_Icc.mp x.property; have hy' := Finset.mem_Icc.mp y.property
            dsimp only [initFn] at h
            rw [hmkE_unidx x.val 1 hx'.1 hx'.2 le_rfl (by omega),
                hmkE_unidx y.val 1 hy'.1 hy'.2 le_rfl (by omega)] at h
            exact Subtype.ext h
        have hcard_hub : hubSet.card = 2 + k + discSet.card := by
          simp only [hubSet]
          rw [Finset.card_insert_of_notMem hnot_ek3, Finset.card_insert_of_notMem hnot_ek4,
              Finset.card_union_of_disjoint hdisj_id, hcard_init]
          omega
        omega
      · rw [hv_eq] at hdeg
        by_cases hterm : ip.2 = 2 * n - 1
        · have hnd : d + 1 ≤ ip.1 := by
            have hp2 : ip.2 ≤ if ip.1 ≤ d then 2 * n - 2 else 2 * n - 1 := hvp.1.2.2.2
            by_contra hlt
            simp only [show ip.1 ≤ d by omega, ite_true] at hp2; omega
          simp only [leafSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          refine ⟨ip.1, Finset.mem_Icc.mpr ⟨hnd, hvp.1.2.1⟩, ?_⟩
          apply Fin.ext; dsimp only [leafFn, mkLauV]; rw [← hterm]; exact hvp.2
        · exfalso
          have hple : ip.2 ≤ 2 * n - 2 := by
            have hp2 : ip.2 ≤ if ip.1 ≤ d then 2 * n - 2 else 2 * n - 1 := hvp.1.2.2.2
            split_ifs at hp2 <;> omega
          have hneH : ip ≠ (k, 3) := by
            intro hc; apply hvH'; rw [hv_eq]; apply Fin.ext; dsimp only [vH, mkLauV]; rw [hc]
          have hmem := hnonhub_int ip.1 ip.2 hvp.1 hneH hple
          rw [card_incEdges_eq_of_mem_iff G _ _ hmem] at hdeg
          have hne_e : mkE ip.1 ip.2 hvp.1.1 hvp.1.2.1 hvp.1.2.2.1 (by omega) ≠
              mkE ip.1 (ip.2 + 1) hvp.1.1 hvp.1.2.1 (by omega) (by omega) := by
            intro hc
            have h := congrArg (fun x : Fin m => (lauEUnidx k n x.val).2) hc
            rw [hmkE_unidx ip.1 ip.2 hvp.1.1 hvp.1.2.1 hvp.1.2.2.1 (by omega),
                hmkE_unidx ip.1 (ip.2 + 1) hvp.1.1 hvp.1.2.1 (by omega) (by omega)] at h; omega
          rw [Finset.card_pair hne_e] at hdeg; omega
    · intro hmem
      simp only [leafSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨i, hi, rfl⟩ := hmem
      have hcard := card_incEdges_eq_of_mem_iff G (leafFn i hi) _ (hnonhub_term i _)
      rw [hcard, Finset.card_singleton]
  have hLeaves : (Finset.univ.filter (fun v : Fin p => (G.incEdges v).card = 1)).card = ℓ := by
    rw [hleaves_eq]; unfold leafSet
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Icc]; omega
    · intro x y hxy
      have ⟨h1, _⟩ := lauIdx_inj hn2 hd
        (by refine ⟨by have := (Finset.mem_Icc.mp x.property).1; omega, (Finset.mem_Icc.mp x.property).2, by omega, by dsimp only; rw [ite_eq_right (by have := (Finset.mem_Icc.mp x.property).1; omega)]⟩)
        (by refine ⟨by have := (Finset.mem_Icc.mp y.property).1; omega, (Finset.mem_Icc.mp y.property).2, by omega, by dsimp only; rw [ite_eq_right (by have := (Finset.mem_Icc.mp y.property).1; omega)]⟩)
        (congrArg Fin.val hxy)
      exact Subtype.ext h1
  -- Odd 3-cycle: (k, 3) - (k, 1) - (k, 2) - (k, 3)
  have hk1_p : LauVertProp k n d (k, 1) := ⟨hk, le_refl _, by omega, by dsimp only; split_ifs <;> omega⟩
  have hk2_p : LauVertProp k n d (k, 2) := ⟨hk, le_refl _, by omega, by dsimp only; split_ifs <;> omega⟩
  let cyc : Fin 3 → Fin p := fun t =>
    match t.val with
    | 0 => vH
    | 1 => mkLauV hn2 hd k 1 hk1_p
    | _ => mkLauV hn2 hd k 2 hk2_p
  have hCyc : ∀ i : Fin 3, G.toSimpleGraph.Adj (cyc i) (cyc ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    fin_cases i
    · refine ⟨mkE k 1 hk (le_refl _) (by omega) (by omega), ?_⟩
      change s(G.eu _, G.ev _) = s(vH, mkLauV hn2 hd k 1 hk1_p)
      rw [(heu_iff _ k 3 hHubProp).mpr (by dsimp only [eu_coord]; rw [hmkE_unidx k 1 hk le_rfl le_rfl (by omega)]; simp),
          (hev_iff _ k 1 hk1_p).mpr (by dsimp only [ev_coord]; rw [hmkE_unidx k 1 hk le_rfl le_rfl (by omega)]; simp [show ¬(1 = 2 * n - 1 ∧ k ≤ d) by omega])]
    · refine ⟨mkE k 2 hk (le_refl _) (by omega) (by omega), ?_⟩
      change s(G.eu _, G.ev _) = s(mkLauV hn2 hd k 1 hk1_p, mkLauV hn2 hd k 2 hk2_p)
      rw [(heu_iff _ k 1 hk1_p).mpr (by dsimp only [eu_coord]; rw [hmkE_unidx k 2 hk le_rfl (by omega) (by omega)]; simp),
          (hev_iff _ k 2 hk2_p).mpr (by dsimp only [ev_coord]; rw [hmkE_unidx k 2 hk le_rfl (by omega) (by omega)]; simp [show ¬(2 = 2 * n - 1 ∧ k ≤ d) by omega])]
    · refine ⟨mkE k 3 hk (le_refl _) (by omega) (by omega), ?_⟩
      change s(G.eu _, G.ev _) = s(mkLauV hn2 hd k 2 hk2_p, vH)
      rw [(heu_iff _ k 2 hk2_p).mpr (by dsimp only [eu_coord]; rw [hmkE_unidx k 3 hk le_rfl (by omega) (by omega)]; simp),
          (hev_iff _ k 3 hHubProp).mpr (by dsimp only [ev_coord]; rw [hmkE_unidx k 3 hk le_rfl (by omega) (by omega)]; simp [show ¬(3 = 2 * n - 1 ∧ k ≤ d) by omega])]
  -- Witness vertices for W1, W2, W3
  have hx1 : ∃ x : Fin p, G.weightOf x = W1 := by
    refine ⟨mkLauV hn2 hd k 1 hk1_p, ?_⟩
    have hne : mkLauV hn2 hd k 1 hk1_p ≠ vH := by
      intro hc; have ⟨_, h2⟩ := lauIdx_inj hn2 hd hk1_p hHubProp (congrArg Fin.val hc); omega
    rw [hw_nonhub _ hne, show lauUnidx k n d (mkLauV hn2 hd k 1 hk1_p).val = (k, 1) from lauUnidx_idx hn2 hd hk1_p]
    simp [show ¬(1 = 2 * n - 1) by omega]
  have hx2 : ∃ x : Fin p, G.weightOf x = W2 := by
    refine ⟨mkLauV hn2 hd k 2 hk2_p, ?_⟩
    have hne : mkLauV hn2 hd k 2 hk2_p ≠ vH := by
      intro hc; have ⟨_, h2⟩ := lauIdx_inj hn2 hd hk2_p hHubProp (congrArg Fin.val hc); omega
    rw [hw_nonhub _ hne, show lauUnidx k n d (mkLauV hn2 hd k 2 hk2_p).val = (k, 2) from lauUnidx_idx hn2 hd hk2_p]
    simp [show ¬(2 = 2 * n - 1) by omega]
  have hx3 : ∃ x : Fin p, G.weightOf x = W3 := ⟨vH, hw_H⟩
  -- Labeling bounds & injectivity
  have hlo_v : ∀ x : Fin p, 1 ≤ G.hv x := by
    intro x; have hx := lauIdx_unidx hn2 hd x.isLt
    have h1 := (lauVLab_bounds hk hn2 hd hx.1).1; exact Nat.le_trans (by omega : 1 ≤ (2 * n - 1) * k + 1) h1
  have hhi_v : ∀ x : Fin p, G.hv x ≤ p + m := by
    intro x; have hx := lauIdx_unidx hn2 hd x.isLt
    exact (lauVLab_bounds hk hn2 hd hx.1).2
  have hlo_e : ∀ e : Fin m, 1 ≤ G.he e := by
    intro e; have h := lauEIdx_unidx (by omega) e.isLt
    exact (lauELab_bounds hk hn2 h.1 h.2.1 h.2.2.1 h.2.2.2.1).1
  have hhi_e : ∀ e : Fin m, G.he e ≤ p + m := by
    intro e; have h := lauEIdx_unidx (by omega) e.isLt
    have h1 := (lauELab_bounds hk hn2 h.1 h.2.1 h.2.2.1 h.2.2.2.1).2
    have h2 : lauTotalCount k n d = (4 * n - 2) * k - d :=
      lauTotalCount_eq k n d (Nat.le_trans hd (Nat.le_mul_of_pos_left k (by omega)))
    have h3 : (2 * n - 1) * k ≤ (4 * n - 2) * k - d := by
      have h4 : (2 * n - 1) * k + (2 * n - 1) * k = (4 * n - 2) * k := by
        rw [← Nat.add_mul]; congr 1; omega
      have h5 : d ≤ (2 * n - 1) * k := Nat.le_trans hd (Nat.le_mul_of_pos_left k (by omega))
      omega
    change lauELab k n _ _ ≤ lauTotalCount k n d; rw [h2]; omega
  have hinj_lab : Function.Injective (Sum.elim G.hv G.he) :=
    lau_perm_labeling_inj hk hn2 hd (Equiv.refl _)
  exact ⟨p, G.verify_all (r := 1) hN (case1B_rank k n d hd hn2)
    (fun _ => 0) (fun _ => vH) (fun _ => rfl) (fun j => Fin.ext (by omega))
    (fun x => hReach x) hLeaves cyc hCyc hlo_v hhi_v hlo_e hhi_e hinj_lab
    W1 W2 W3 h12 h13 h23 hw_mem hw_adj hx1 hx2 hx3⟩

theorem case_connected_general (d ℓ N : ℕ) (hℓ : 1 ≤ ℓ) (hnot : ¬ (d = 0 ∧ ℓ = 2)) :
    ∃ (p : ℕ) (G : SimpleGraph (Fin p)),
      N ≤ p ∧
      Nat.card G.ConnectedComponent = 1 ∧
      Nat.card G.edgeSet + 1 = p + (d + 1) ∧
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
  let k := d + ℓ
  let n := max 4 ((N + d + k) / (2 * k) + 3)
  have hk : 1 ≤ k := by omega
  have hn : 4 ≤ n := le_max_left _ _
  have hN_raw : N + d ≤ (2 * n - 1) * k := by
    have hdiv : (N + d + k) / (2 * k) + 3 ≤ n := le_max_right _ _
    have hpos : 0 < 2 * k := by omega
    have h1 : N + d + k ≤ ((N + d + k) / (2 * k) + 1) * (2 * k) := by
      have hdm := Nat.div_add_mod (N + d + k) (2 * k)
      have hmod := Nat.mod_lt (N + d + k) hpos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have h2 : 2 * (n - 1) * k ≤ (2 * n - 1) * k := Nat.mul_le_mul_right k (by omega)
    have h3 : 2 * (n - 1) * k = (n - 1) * (2 * k) := by ring
    have h4 : ((N + d + k) / (2 * k) + 1) * (2 * k) ≤ (n - 1) * (2 * k) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  exact case_connected_general_aux d ℓ N k n hℓ hnot rfl hn hN_raw

/-- Subcase 1A: `c = 1, μ = 1, ℓ = 2` (Lau Theorem 2.2 on `k = 3`:
    `e_{3,1}` attaches to `(3,3)`, `e_{1,1}` and `e_{2,1}` attach to `(3, 2n-1)`). -/
theorem case_connected_special (N : ℕ) :
    ∃ (p : ℕ) (G : SimpleGraph (Fin p)),
      N ≤ p ∧
      Nat.card G.ConnectedComponent = 1 ∧
      Nat.card G.edgeSet + 1 = p + 1 ∧
      Nat.card {v : Fin p // Nat.card {w : Fin p // G.Adj v w} = 1} = 2 ∧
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
  let k := 3
  let n := max 4 ((N + 3) / 6 + 3)
  have hk : 1 ≤ k := by omega
  have hd : 0 ≤ k := by omega
  have hn : 4 ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := by omega
  let p := lauVertCount k n 0
  let m := lauEdgeCount k n
  have hN : N ≤ p := by
    have hdiv : (N + 3) / 6 + 3 ≤ n := le_max_right _ _
    have hdm := Nat.div_add_mod (N + 3) 6
    have hmod := Nat.mod_lt (N + 3) (by omega : 0 < 6)
    change N ≤ (2 * n - 1) * 3 - 0
    omega
  have hp33 : LauVertProp k n 0 (3, 3) := ⟨by omega, by omega, by omega, by change 3 ≤ if 3 ≤ 0 then _ else _; rw [ite_eq_right (by omega)]; omega⟩
  have hp3t : LauVertProp k n 0 (3, 2 * n - 1) := ⟨by omega, by omega, by omega, by change 2 * n - 1 ≤ if 3 ≤ 0 then _ else _; rw [ite_eq_right (by omega)]⟩
  let eu_coord : Fin m → ℕ × ℕ := fun e =>
    let ie := lauEUnidx k n e.val
    if ie.2 = 1 then
      if ie.1 = 3 then (3, 3) else (3, 2 * n - 1)
    else (ie.1, ie.2 - 1)
  let ev_coord : Fin m → ℕ × ℕ := fun e => lauEUnidx k n e.val
  have heu_prop : ∀ e : Fin m, LauVertProp k n 0 (eu_coord e) := by
    intro e
    have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
    dsimp only [eu_coord]
    split_ifs with he1 h3
    · exact hp33
    · exact hp3t
    · refine ⟨h.1, h.2.1, by omega, ?_⟩
      change (lauEUnidx k n e.val).2 - 1 ≤ if (lauEUnidx k n e.val).1 ≤ 0 then 2 * n - 2 else 2 * n - 1
      rw [ite_eq_right (by omega)]; omega
  have hev_prop : ∀ e : Fin m, LauVertProp k n 0 (ev_coord e) := by
    intro e
    have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    change (lauEUnidx k n e.val).2 ≤ if (lauEUnidx k n e.val).1 ≤ 0 then 2 * n - 2 else 2 * n - 1
    rw [ite_eq_right (by omega)]; exact h.2.2.2.1
  let eu : Fin m → Fin p := fun e => mkLauV hn2 hd (eu_coord e).1 (eu_coord e).2 (heu_prop e)
  let ev : Fin m → Fin p := fun e => mkLauV hn2 hd (ev_coord e).1 (ev_coord e).2 (hev_prop e)
  have hne : ∀ e : Fin m, eu e ≠ ev e := by
    intro e heq
    have ⟨_, h2⟩ := lauIdx_inj hn2 hd (heu_prop e) (hev_prop e) (congrArg Fin.val heq)
    have h := lauEIdx_unidx (by omega) e.isLt
    change (if (lauEUnidx k n e.val).2 = 1 then if (lauEUnidx k n e.val).1 = 3 then (3, 3) else (3, 2 * n - 1) else ((lauEUnidx k n e.val).1, (lauEUnidx k n e.val).2 - 1)).2 = (lauEUnidx k n e.val).2 at h2
    split_ifs at h2 <;> omega
  have hinj : ∀ e₁ e₂ : Fin m, s(eu e₁, ev e₁) = s(eu e₂, ev e₂) → e₁ = e₂ := by
    intro e₁ e₂ heq
    have h1 := lauEIdx_unidx (by omega) e₁.isLt; dsimp only at h1
    have h2 := lauEIdx_unidx (by omega) e₂.isLt; dsimp only at h2
    rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨huv, hvu⟩
    · have ⟨hv1, hv2⟩ := lauIdx_inj hn2 hd (hev_prop e₁) (hev_prop e₂) (congrArg Fin.val hv)
      apply Fin.ext
      calc e₁.val = lauEIdx k n (lauEUnidx k n e₁.val).1 (lauEUnidx k n e₁.val).2 := h1.2.2.2.2.symm
        _ = lauEIdx k n (lauEUnidx k n e₂.val).1 (lauEUnidx k n e₂.val).2 := congrArg₂ (lauEIdx k n) hv1 hv2
        _ = e₂.val := h2.2.2.2.2
    · have ⟨_, h1b⟩ := lauIdx_inj hn2 hd (heu_prop e₁) (hev_prop e₂) (congrArg Fin.val huv)
      have ⟨_, h2b⟩ := lauIdx_inj hn2 hd (hev_prop e₁) (heu_prop e₂) (congrArg Fin.val hvu)
      change (if (lauEUnidx k n e₁.val).2 = 1 then if (lauEUnidx k n e₁.val).1 = 3 then (3, 3) else (3, 2 * n - 1) else ((lauEUnidx k n e₁.val).1, (lauEUnidx k n e₁.val).2 - 1)).2 = (lauEUnidx k n e₂.val).2 at h1b
      change (lauEUnidx k n e₁.val).2 = (if (lauEUnidx k n e₂.val).2 = 1 then if (lauEUnidx k n e₂.val).1 = 3 then (3, 3) else (3, 2 * n - 1) else ((lauEUnidx k n e₂.val).1, (lauEUnidx k n e₂.val).2 - 1)).2 at h2b
      split_ifs at h1b h2b <;> omega
  let hv : Fin p → ℕ := fun v => let ip := lauUnidx k n 0 v.val; lauVLab k n ip.1 ip.2
  let he : Fin m → ℕ := fun e => let ie := lauEUnidx k n e.val; lauELab k n ie.1 ie.2
  let G : ExplicitGraph p m := ⟨eu, ev, hv, he, hne, hinj⟩
  let mkE : (i epos : ℕ) → 1 ≤ i → i ≤ k → 1 ≤ epos → epos ≤ 2 * n - 1 → Fin m :=
    fun i epos hi1 hi2 he1 he2 => ⟨lauEIdx k n i epos, lauEIdx_lt hi1 hi2 he1 he2⟩
  have hmkE_unidx : ∀ {i epos : ℕ} {hi1 : 1 ≤ i} {hi2 : i ≤ k} {he1 : 1 ≤ epos} {he2 : epos ≤ 2 * n - 1},
      lauEUnidx k n (mkE i epos hi1 hi2 he1 he2).val = (i, epos) :=
    fun {_ _} {hi1 _ he1 he2} => lauEUnidx_idx (by omega) hi1 he1 he2
  have heu_iff : ∀ e : Fin m, ∀ i pos : ℕ, ∀ hp : LauVertProp k n 0 (i, pos),
      (G.eu e = mkLauV hn2 hd i pos hp ↔ eu_coord e = (i, pos)) := by
    intro e i pos hp; constructor
    · intro h; have ⟨h1, h2⟩ := lauIdx_inj hn2 hd (heu_prop e) hp (congrArg Fin.val h); exact Prod.ext h1 h2
    · intro h; apply Fin.ext; dsimp only [G, eu, mkLauV]; rw [h]
  have hev_iff : ∀ e : Fin m, ∀ i pos : ℕ, ∀ hp : LauVertProp k n 0 (i, pos),
      (G.ev e = mkLauV hn2 hd i pos hp ↔ ev_coord e = (i, pos)) := by
    intro e i pos hp; constructor
    · intro h; have ⟨h1, h2⟩ := lauIdx_inj hn2 hd (hev_prop e) hp (congrArg Fin.val h); exact Prod.ext h1 h2
    · intro h; apply Fin.ext; dsimp only [G, ev, mkLauV]; rw [h]
  have hv_at : ∀ i pos : ℕ, ∀ hp : LauVertProp k n 0 (i, pos),
      G.hv (mkLauV hn2 hd i pos hp) = lauVLab k n i pos := by
    intro i pos hp
    change lauVLab k n (lauUnidx k n 0 (lauIdx k n 0 i pos)).1 (lauUnidx k n 0 (lauIdx k n 0 i pos)).2 = _
    rw [lauUnidx_idx hn2 hd hp]
  have he_at : ∀ {i epos : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * n - 1),
      G.he (mkE i epos hi1 hi2 he1 he2) = lauELab k n i epos := by
    intro i epos hi1 hi2 he1 he2
    change lauELab k n (lauEUnidx k n (mkE i epos hi1 hi2 he1 he2).val).1
      (lauEUnidx k n (mkE i epos hi1 hi2 he1 he2).val).2 = _
    rw [@hmkE_unidx i epos hi1 hi2 he1 he2]
  have hmkE_eq : ∀ (e : Fin m) {i epos : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k) (he1 : 1 ≤ epos) (he2 : epos ≤ 2 * n - 1),
      (lauEUnidx k n e.val).1 = i → (lauEUnidx k n e.val).2 = epos → e = mkE i epos hi1 hi2 he1 he2 := by
    intro e i epos hi1 hi2 he1 he2 h1 h2
    have h := lauEIdx_unidx (by omega) e.isLt
    apply Fin.ext; change e.val = lauEIdx k n i epos
    rw [← h.2.2.2.2, h1, h2]
  have hmkE_ne1 : ∀ {i₁ e₁ i₂ e₂ : ℕ} {a1 b1 c1 d1 a2 b2 c2 d2},
      i₁ ≠ i₂ → mkE i₁ e₁ a1 b1 c1 d1 ≠ mkE i₂ e₂ a2 b2 c2 d2 := by
    intro i₁ e₁ i₂ e₂ a1 b1 c1 d1 a2 b2 c2 d2 hne hc
    have h := congrArg (fun x : Fin m => (lauEUnidx k n x.val).1) hc
    rw [@hmkE_unidx i₁ e₁ a1 b1 c1 d1, @hmkE_unidx i₂ e₂ a2 b2 c2 d2] at h; exact hne h
  have hmkE_ne2 : ∀ {i₁ e₁ i₂ e₂ : ℕ} {a1 b1 c1 d1 a2 b2 c2 d2},
      e₁ ≠ e₂ → mkE i₁ e₁ a1 b1 c1 d1 ≠ mkE i₂ e₂ a2 b2 c2 d2 := by
    intro i₁ e₁ i₂ e₂ a1 b1 c1 d1 a2 b2 c2 d2 hne hc
    have h := congrArg (fun x : Fin m => (lauEUnidx k n x.val).2) hc
    rw [@hmkE_unidx i₁ e₁ a1 b1 c1 d1, @hmkE_unidx i₂ e₂ a2 b2 c2 d2] at h; exact hne h
  let v33 := mkLauV hn2 hd 3 3 hp33
  let v3t := mkLauV hn2 hd 3 (2 * n - 1) hp3t
  let e31 := mkE 3 1 (by omega) (by omega) (by omega) (by omega)
  let e33 := mkE 3 3 (by omega) (by omega) (by omega) (by omega)
  let e34 := mkE 3 4 (by omega) (by omega) (by omega) (by omega)
  let e3t := mkE 3 (2 * n - 1) (by omega) (by omega) (by omega) (le_refl _)
  let e11 := mkE 1 1 (by omega) (by omega) (by omega) (by omega)
  let e21 := mkE 2 1 (by omega) (by omega) (by omega) (by omega)
  have hmem33 : ∀ e : Fin m, (G.eu e = v33 ∨ G.ev e = v33) ↔ e ∈ ({e31, e33, e34} : Finset (Fin m)) := by
    intro e; have h := lauEIdx_unidx (by omega) e.isLt
    rw [heu_iff e 3 3 hp33, hev_iff e 3 3 hp33]
    constructor
    · rintro (hu | hve)
      · dsimp only [eu_coord] at hu
        split_ifs at hu with he1 h3
        · exact by simp [hmkE_eq e (by omega) (by omega) (by omega) (by omega) h3 he1, e31]
        · have := (Prod.mk.inj hu).2; omega
        · have ⟨h1, h2⟩ := Prod.mk.inj hu
          have h2' : (lauEUnidx k n e.val).2 = 4 := by have := h.2.2.1; omega
          simp [hmkE_eq e (by omega) (by omega) (by omega) (by omega) h1 h2', e34]
      · have h1 := congrArg Prod.fst hve; have h2 := congrArg Prod.snd hve
        simp [hmkE_eq e (by omega) (by omega) (by omega) (by omega) h1 h2, e33]
    · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · left; dsimp only [eu_coord, e31]; simp only [hmkE_unidx, ite_true]
      · right; dsimp only [ev_coord, e33]; exact @hmkE_unidx 3 3 (by omega) (by omega) (by omega) (by omega)
      · left; dsimp only [eu_coord, e34]; simp only [hmkE_unidx, show (4 : ℕ) ≠ 1 by omega, ite_false]
  have hmem3t : ∀ e : Fin m, (G.eu e = v3t ∨ G.ev e = v3t) ↔ e ∈ ({e3t, e11, e21} : Finset (Fin m)) := by
    intro e; have h := lauEIdx_unidx (by omega) e.isLt
    rw [heu_iff e 3 (2 * n - 1) hp3t, hev_iff e 3 (2 * n - 1) hp3t]
    constructor
    · rintro (hu | hve)
      · dsimp only [eu_coord] at hu
        split_ifs at hu with he1 h3
        · have := (Prod.mk.inj hu).2; omega
        · have h12 : (lauEUnidx k n e.val).1 = 1 ∨ (lauEUnidx k n e.val).1 = 2 := by omega
          rcases h12 with h1 | h1
          · simp [hmkE_eq e (by omega) (by omega) (by omega) (by omega) h1 he1, e11]
          · simp [hmkE_eq e (by omega) (by omega) (by omega) (by omega) h1 he1, e21]
        · have := (Prod.mk.inj hu).2; omega
      · have h1 := congrArg Prod.fst hve; have h2 := congrArg Prod.snd hve
        simp [hmkE_eq e (by omega) (by omega) (by omega) (le_refl _) h1 h2, e3t]
    · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · right; dsimp only [ev_coord, e3t]; exact @hmkE_unidx 3 (2 * n - 1) (by omega) (by omega) (by omega) (le_refl _)
      · left; dsimp only [eu_coord, e11]; simp only [hmkE_unidx, ite_true, show (1 : ℕ) ≠ 3 by omega, ite_false]
      · left; dsimp only [eu_coord, e21]; simp only [hmkE_unidx, ite_true, show (2 : ℕ) ≠ 3 by omega, ite_false]
  have hmem_int : ∀ i pos : ℕ, ∀ hp : LauVertProp k n 0 (i, pos),
      (i, pos) ≠ (3, 3) → ∀ hple : pos ≤ 2 * n - 2,
      let e1 := mkE i pos hp.1 hp.2.1 hp.2.2.1 (by omega)
      let e2 := mkE i (pos + 1) hp.1 hp.2.1 (by omega) (by omega)
      ∀ e : Fin m, (G.eu e = mkLauV hn2 hd i pos hp ∨ G.ev e = mkLauV hn2 hd i pos hp) ↔ e ∈ ({e1, e2} : Finset (Fin m)) := by
    intro i pos hp hne33 hple e1 e2 e
    have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
    rw [heu_iff e i pos hp, hev_iff e i pos hp]
    constructor
    · rintro (hu | hve)
      · dsimp only [eu_coord] at hu
        split_ifs at hu with he1 h3
        · exact absurd hu.symm hne33
        · have := (Prod.mk.inj hu).2; omega
        · have ⟨h1, h2⟩ := Prod.mk.inj hu
          have h2' : (lauEUnidx k n e.val).2 = pos + 1 := by have := h.2.2.1; omega
          simp [hmkE_eq e hp.1 hp.2.1 (by omega) (by omega) h1 h2', e2]
      · have h1 := congrArg Prod.fst hve; have h2 := congrArg Prod.snd hve
        simp [hmkE_eq e hp.1 hp.2.1 hp.2.2.1 (by omega) h1 h2, e1]
    · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · right; dsimp only [ev_coord, e1]; exact @hmkE_unidx i pos hp.1 hp.2.1 hp.2.2.1 (by omega)
      · left; dsimp only [eu_coord, e2]; simp only [hmkE_unidx, show pos + 1 ≠ 1 by have := hp.2.2.1; omega, ite_false, Nat.add_sub_cancel]
  have hmem_leaf : ∀ i : ℕ, ∀ hp : LauVertProp k n 0 (i, 2 * n - 1), i ≠ 3 →
      let e1 := mkE i (2 * n - 1) hp.1 hp.2.1 (by omega) (le_refl _)
      ∀ e : Fin m, (G.eu e = mkLauV hn2 hd i (2 * n - 1) hp ∨ G.ev e = mkLauV hn2 hd i (2 * n - 1) hp) ↔ e ∈ ({e1} : Finset (Fin m)) := by
    intro i hp hi3 e1 e
    have h := lauEIdx_unidx (by omega) e.isLt; dsimp only at h
    rw [heu_iff e i (2 * n - 1) hp, hev_iff e i (2 * n - 1) hp]
    constructor
    · rintro (hu | hve)
      · dsimp only [eu_coord] at hu
        split_ifs at hu with he1 h3
        · have := (Prod.mk.inj hu).2; omega
        · have h1 := (Prod.mk.inj hu).1; exact absurd h1.symm hi3
        · have := (Prod.mk.inj hu).2; omega
      · have h1 := congrArg Prod.fst hve; have h2 := congrArg Prod.snd hve
        simp [hmkE_eq e hp.1 hp.2.1 (by omega) (le_refl _) h1 h2, e1]
    · intro hm; rw [Finset.mem_singleton] at hm; subst hm
      right; dsimp only [ev_coord, e1]; exact @hmkE_unidx i (2 * n - 1) hp.1 hp.2.1 (by omega) (le_refl _)
  let W1 := lauW1 k n
  let W2 := lauW2 k n
  let W3 := W1 + 3
  have hw_v33 : G.weightOf v33 = W3 := by
    rw [weightOf_eq_of_mem_iff G v33 _ hmem33]
    have hne1 : e31 ≠ e33 := by dsimp only [e31, e33]; exact (by apply hmkE_ne2 <;> omega)
    have hne2 : e31 ≠ e34 := by dsimp only [e31, e34]; exact (by apply hmkE_ne2 <;> omega)
    have hne3 : e33 ≠ e34 := by dsimp only [e33, e34]; exact (by apply hmkE_ne2 <;> omega)
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3, hv_at]
    dsimp only [e31, e33, e34]; rw [he_at (by omega) (by omega) (by omega) (by omega), he_at (by omega) (by omega) (by omega) (by omega), he_at (by omega) (by omega) (by omega) (by omega)]
    have hbase : lauVLab k n 3 3 + (lauELab k n 3 3 + lauELab k n 3 4) = lauW1 k n :=
      lau_odd_weight_eq k n 3 2 (by omega) (by omega) (by omega) (by omega)
    have h1 : lauELab k n 3 1 = 3 := by simpa using lauELab_odd k n 3 1 (by omega)
    change lauVLab k n 3 3 + (lauELab k n 3 1 + (lauELab k n 3 3 + lauELab k n 3 4)) = lauW1 k n + 3
    omega
  have hw_v3t : G.weightOf v3t = W3 := by
    rw [weightOf_eq_of_mem_iff G v3t _ hmem3t]
    have hne1 : e3t ≠ e11 := by dsimp only [e3t, e11]; exact (by apply hmkE_ne1 <;> omega)
    have hne2 : e3t ≠ e21 := by dsimp only [e3t, e21]; exact (by apply hmkE_ne1 <;> omega)
    have hne3 : e11 ≠ e21 := by dsimp only [e11, e21]; exact (by apply hmkE_ne1 <;> omega)
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3, hv_at]
    dsimp only [e3t, e11, e21]; rw [he_at (by omega) (by omega) (by omega) (le_refl _), he_at (by omega) (by omega) (by omega) (by omega), he_at (by omega) (by omega) (by omega) (by omega)]
    have hbase : lauVLab k n 3 (2 * n - 1) + lauELab k n 3 (2 * n - 1) = lauW1 k n :=
      lau_term_weight_eq k n 3 (by omega) (by omega) (by omega)
    have h1 : lauELab k n 1 1 = 1 := by simpa using lauELab_odd k n 1 1 (by omega)
    have h2 : lauELab k n 2 1 = 2 := by simpa using lauELab_odd k n 2 1 (by omega)
    change lauVLab k n 3 (2 * n - 1) + (lauELab k n 3 (2 * n - 1) + (lauELab k n 1 1 + lauELab k n 2 1)) = lauW1 k n + 3
    omega
  have hw_other : ∀ v : Fin p, v ≠ v33 → v ≠ v3t →
      G.weightOf v = if (lauUnidx k n 0 v.val).2 = 2 * n - 1 then W1
                     else if (lauUnidx k n 0 v.val).2 % 2 = 1 then W1 else W2 := by
    intro v hne33 hne3t
    have hvp := lauIdx_unidx hn2 hd v.isLt
    let ip := lauUnidx k n 0 v.val
    have hi1 : 1 ≤ ip.1 := hvp.1.1
    have hi2 : ip.1 ≤ k := hvp.1.2.1
    have hp1 : 1 ≤ ip.2 := hvp.1.2.2.1
    have hv_eq : v = mkLauV hn2 hd ip.1 ip.2 hvp.1 := Fin.ext hvp.2.symm
    rw [hv_eq]
    by_cases ht : ip.2 = 2 * n - 1
    · have hi3 : ip.1 ≠ 3 := by
        intro hc; apply hne3t; rw [hv_eq]; apply Fin.ext; dsimp only [v3t, mkLauV]; rw [hc, ht]
      have hpt : LauVertProp k n 0 (ip.1, 2 * n - 1) :=
        ⟨hi1, hi2, by omega, by change 2 * n - 1 ≤ if ip.1 ≤ 0 then _ else _; rw [ite_eq_right (by omega)]⟩
      have hv_eq_t : mkLauV hn2 hd ip.1 ip.2 hvp.1 = mkLauV hn2 hd ip.1 (2 * n - 1) hpt :=
        Fin.ext (by dsimp only [mkLauV]; rw [ht])
      rw [hv_eq_t, weightOf_eq_of_mem_iff G _ _ (hmem_leaf ip.1 hpt hi3)]
      simp only [Finset.sum_singleton, hv_at, he_at]
      rw [show lauUnidx k n 0 (mkLauV hn2 hd ip.1 (2 * n - 1) hpt).val = (ip.1, 2 * n - 1) from lauUnidx_idx hn2 hd hpt]
      simp only [ite_true]
      exact lau_term_weight_eq k n ip.1 hi1 hi2 (by omega)
    · have hple : ip.2 ≤ 2 * n - 2 := by
        have hp2 : ip.2 ≤ if ip.1 ≤ 0 then 2 * n - 2 else 2 * n - 1 := hvp.1.2.2.2
        rw [ite_eq_right (by omega)] at hp2; omega
      have hnp : ip ≠ (3, 3) := by
        intro hc; apply hne33; rw [hv_eq]; apply Fin.ext; dsimp only [v33, mkLauV]; rw [hc]
      have hmem := hmem_int ip.1 ip.2 hvp.1 hnp hple
      have hne_e : mkE ip.1 ip.2 hi1 hi2 hp1 (by omega) ≠
          mkE ip.1 (ip.2 + 1) hi1 hi2 (by omega) (by omega) := by apply hmkE_ne2 <;> omega
      rw [weightOf_eq_of_mem_iff G _ _ hmem, Finset.sum_pair hne_e, hv_at,
          he_at hi1 hi2 hp1 (by omega), he_at hi1 hi2 (by omega) (by omega)]
      rw [show lauUnidx k n 0 (mkLauV hn2 hd ip.1 ip.2 hvp.1).val = ip from lauUnidx_idx hn2 hd hvp.1]
      simp only [ht, ite_false]
      by_cases hodd : ip.2 % 2 = 1
      · simp only [hodd, ite_true]; let r := (ip.2 + 1) / 2
        have hp1 : 1 ≤ ip.2 := hvp.1.2.2.1
        rw [show ip.2 = 2 * r - 1 by omega, show 2 * r - 1 + 1 = 2 * r by omega]
        exact lau_odd_weight_eq k n ip.1 r hvp.1.1 hvp.1.2.1 (by omega) (by omega)
      · simp only [hodd, ite_false]; let r := ip.2 / 2
        have hp1 : 1 ≤ ip.2 := hvp.1.2.2.1
        rw [show ip.2 = 2 * r by omega]
        exact lau_even_weight_eq k n ip.1 r hvp.1.1 hvp.1.2.1 (by omega) (by omega)
  have hW2_eq : W2 = W1 + 4 := by have := lauW2_eq_W1_add k n (by omega); omega
  have h12 : W1 ≠ W2 := by omega
  have h13 : W1 ≠ W3 := by omega
  have h23 : W2 ≠ W3 := by omega
  have hw_mem : ∀ x : Fin p, G.weightOf x = W1 ∨ G.weightOf x = W2 ∨ G.weightOf x = W3 := by
    intro x
    by_cases h1 : x = v33
    · right; right; rw [h1, hw_v33]
    · by_cases h2 : x = v3t
      · right; right; rw [h2, hw_v3t]
      · rw [hw_other x h1 h2]; split_ifs <;> simp
  have hw_adj : ∀ e : Fin m, G.weightOf (G.eu e) ≠ G.weightOf (G.ev e) := by
    intro e; have h := lauEIdx_unidx (by omega) e.isLt
    have hidxu : lauUnidx k n 0 (G.eu e).val = eu_coord e := lauUnidx_idx hn2 hd (heu_prop e)
    have hidxv : lauUnidx k n 0 (G.ev e).val = ev_coord e := lauUnidx_idx hn2 hd (hev_prop e)
    have hnot_both : ∀ (h1 : G.eu e = v33 ∨ G.eu e = v3t), G.ev e ≠ v33 ∧ G.ev e ≠ v3t := by
      intro hu; constructor
      · intro hv'
        have hve : ev_coord e = (3, 3) := (hev_iff e 3 3 hp33).mp hv'
        have he2 : (lauEUnidx k n e.val).2 = 3 := congrArg Prod.snd hve
        rcases hu with hu1 | hu2
        · have hue := (heu_iff e 3 3 hp33).mp hu1; dsimp only [eu_coord] at hue; simp only [show ¬((lauEUnidx k n e.val).2 = 1) by omega, ite_false] at hue; have := (Prod.mk.inj hue).2; omega
        · have hue := (heu_iff e 3 (2 * n - 1) hp3t).mp hu2; dsimp only [eu_coord] at hue; simp only [show ¬((lauEUnidx k n e.val).2 = 1) by omega, ite_false] at hue; have := (Prod.mk.inj hue).2; omega
      · intro hv'
        have hve : ev_coord e = (3, 2 * n - 1) := (hev_iff e 3 (2 * n - 1) hp3t).mp hv'
        have he2 : (lauEUnidx k n e.val).2 = 2 * n - 1 := congrArg Prod.snd hve
        rcases hu with hu1 | hu2
        · have hue := (heu_iff e 3 3 hp33).mp hu1; dsimp only [eu_coord] at hue; simp only [show ¬((lauEUnidx k n e.val).2 = 1) by omega, ite_false] at hue; have := (Prod.mk.inj hue).2; omega
        · have hue := (heu_iff e 3 (2 * n - 1) hp3t).mp hu2; dsimp only [eu_coord] at hue; simp only [show ¬((lauEUnidx k n e.val).2 = 1) by omega, ite_false] at hue; have := (Prod.mk.inj hue).2; omega
    by_cases hu33 : G.eu e = v33
    · have ⟨hv1, hv2⟩ := hnot_both (Or.inl hu33)
      rw [hu33, hw_v33, hw_other _ hv1 hv2]; split_ifs <;> omega
    · by_cases hu3t : G.eu e = v3t
      · have ⟨hv1, hv2⟩ := hnot_both (Or.inr hu3t)
        rw [hu3t, hw_v3t, hw_other _ hv1 hv2]; split_ifs <;> omega
      · by_cases hv33 : G.ev e = v33
        · rw [hv33, hw_v33, hw_other _ hu33 hu3t]; split_ifs <;> omega
        · by_cases hv3t : G.ev e = v3t
          · rw [hv3t, hw_v3t, hw_other _ hu33 hu3t]; split_ifs <;> omega
          · rw [hw_other _ hu33 hu3t, hw_other _ hv33 hv3t, hidxu, hidxv]
            have he1 : ¬((lauEUnidx k n e.val).2 = 1) := by
              intro hc
              by_cases h3 : (lauEUnidx k n e.val).1 = 3
              · exact hu33 ((heu_iff e 3 3 hp33).mpr (by dsimp only [eu_coord]; simp [hc, h3]))
              · exact hu3t ((heu_iff e 3 (2 * n - 1) hp3t).mpr (by dsimp only [eu_coord]; simp [hc, h3]))
            dsimp only [eu_coord, ev_coord]; simp only [he1, ite_false]
            by_cases ht : (lauEUnidx k n e.val).2 = 2 * n - 1
            · simp only [ht, ite_true, show ¬(2 * n - 1 - 1 = 2 * n - 1) by omega,
                show ¬((2 * n - 1 - 1) % 2 = 1) by omega, ite_false]; omega
            · simp only [ht, show ¬((lauEUnidx k n e.val).2 - 1 = 2 * n - 1) by omega, ite_false]
              by_cases hodd : (lauEUnidx k n e.val).2 % 2 = 1
              · simp only [hodd, show ¬(((lauEUnidx k n e.val).2 - 1) % 2 = 1) by omega, ite_true, ite_false]; omega
              · simp only [hodd, show ((lauEUnidx k n e.val).2 - 1) % 2 = 1 by omega, ite_true, ite_false]; omega
  have hmkP : ∀ (i a : ℕ), 1 ≤ i → i ≤ k → 1 ≤ a → a ≤ 2 * n - 1 → LauVertProp k n 0 (i, a) := by
    intro i a hi1 hi2 ha1 ha2
    exact ⟨hi1, hi2, ha1, by change a ≤ if i ≤ 0 then _ else _; rw [ite_eq_right (by omega)]; exact ha2⟩
  have hReach_path : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ k) (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ 2 * n - 1) (hab : a ≤ b),
      G.toSimpleGraph.Reachable
        (mkLauV hn2 hd i a (hmkP i a hi1 hi2 ha (by omega)))
        (mkLauV hn2 hd i b (hmkP i b hi1 hi2 (by omega) hb)) := by
    intro i hi1 hi2 a b ha hb hab
    let f : ℕ → Fin p := fun t =>
      if ht1 : 1 ≤ t then
        if ht2 : t ≤ 2 * n - 1 then mkLauV hn2 hd i t (hmkP i t hi1 hi2 ht1 ht2) else v33
      else v33
    have hfa : f a = mkLauV hn2 hd i a (hmkP i a hi1 hi2 ha (by omega)) := by
      dsimp only [f]; simp only [ha, dite_true, show a ≤ 2 * n - 1 by omega]
    have hfb : f b = mkLauV hn2 hd i b (hmkP i b hi1 hi2 (by omega) hb) := by
      dsimp only [f]; simp only [show 1 ≤ b by omega, dite_true, hb]
    rw [← hfa, ← hfb]
    refine reachable_of_chain G f a b hab (fun t h1 h2 => ?_)
    refine ⟨mkE i (t + 1) hi1 hi2 (by omega) (by omega), ?_⟩
    have heu_t : G.eu (mkE i (t + 1) hi1 hi2 (by omega) (by omega)) = f t := by
      dsimp only [f]; simp only [show 1 ≤ t by omega, dite_true, show t ≤ 2 * n - 1 by omega]
      exact (heu_iff _ i t _).mpr (by dsimp only [eu_coord]; simp only [hmkE_unidx, show t + 1 ≠ 1 by omega, ite_false, Nat.add_sub_cancel])
    have hev_t : G.ev (mkE i (t + 1) hi1 hi2 (by omega) (by omega)) = f (t + 1) := by
      dsimp only [f]; simp only [show 1 ≤ t + 1 by omega, dite_true, show t + 1 ≤ 2 * n - 1 by omega]
      exact (hev_iff _ i (t + 1) _).mpr (by dsimp only [ev_coord]; exact @hmkE_unidx i (t + 1) hi1 hi2 (by omega) (by omega))
    rw [heu_t, hev_t]
  have hReach3t : G.toSimpleGraph.Reachable v33 v3t :=
    hReach_path 3 (by omega) (by omega) 3 (2 * n - 1) (by omega) (le_refl _) (by omega)
  have hReach : ∀ x : Fin p, G.toSimpleGraph.Reachable v33 x := by
    intro x; have hx := lauIdx_unidx hn2 hd x.isLt
    let ip := lauUnidx k n 0 x.val
    have hp_le : ip.2 ≤ 2 * n - 1 := by
      have h1 : 1 ≤ ip.1 := hx.1.1
      have h2 : ip.2 ≤ if ip.1 ≤ 0 then 2 * n - 2 else 2 * n - 1 := hx.1.2.2.2
      rw [ite_eq_right (by omega)] at h2; exact h2
    have hx_eq : x = mkLauV hn2 hd ip.1 ip.2 hx.1 := Fin.ext hx.2.symm
    rw [hx_eq]
    by_cases h3 : ip.1 = 3
    · have h1 : G.toSimpleGraph.Reachable (mkLauV hn2 hd 3 1 (hmkP 3 1 (by omega) (by omega) (by omega) (by omega))) v33 := by
        refine SimpleGraph.Adj.reachable ⟨e31, ?_⟩
        rw [(heu_iff e31 3 3 hp33).mpr (by dsimp only [eu_coord, e31]; simp only [hmkE_unidx, ite_true]),
            (hev_iff e31 3 1 _).mpr (by dsimp only [ev_coord, e31]; exact @hmkE_unidx 3 1 (by omega) (by omega) (by omega) (by omega)), Sym2.eq_swap]
      have h2 := hReach_path 3 (by omega) (by omega) 1 ip.2 (by omega) hp_le hx.1.2.2.1
      have heq_p : mkLauV hn2 hd ip.1 ip.2 hx.1 = mkLauV hn2 hd 3 ip.2 (hmkP 3 ip.2 (by omega) (by omega) hx.1.2.2.1 hp_le) := by
        apply Fin.ext; dsimp only [mkLauV]; rw [h3]
      rw [heq_p]; exact h1.symm.trans h2
    · have hconn : G.toSimpleGraph.Reachable v3t (mkLauV hn2 hd ip.1 1 (hmkP ip.1 1 hx.1.1 hx.1.2.1 (by omega) (by omega))) := by
        refine SimpleGraph.Adj.reachable ⟨mkE ip.1 1 hx.1.1 hx.1.2.1 (by omega) (by omega), ?_⟩
        rw [(heu_iff _ 3 (2 * n - 1) hp3t).mpr (by dsimp only [eu_coord]; simp only [hmkE_unidx, ite_true, h3, ite_false]),
            (hev_iff _ ip.1 1 _).mpr (by dsimp only [ev_coord]; exact @hmkE_unidx ip.1 1 hx.1.1 hx.1.2.1 (by omega) (by omega))]
      exact hReach3t.trans (hconn.trans (hReach_path ip.1 hx.1.1 hx.1.2.1 1 ip.2 (by omega) hp_le hx.1.2.2.1))
  let v1t := mkLauV hn2 hd 1 (2 * n - 1) (hmkP 1 (2 * n - 1) (by omega) (by omega) (by omega) (le_refl _))
  let v2t := mkLauV hn2 hd 2 (2 * n - 1) (hmkP 2 (2 * n - 1) (by omega) (by omega) (by omega) (le_refl _))
  have hleaves_eq : Finset.univ.filter (fun v : Fin p => (G.incEdges v).card = 1) = ({v1t, v2t} : Finset (Fin p)) := by
    ext v; have hvp := lauIdx_unidx hn2 hd v.isLt
    let ip := lauUnidx k n 0 v.val
    have hv_eq : v = mkLauV hn2 hd ip.1 ip.2 hvp.1 := Fin.ext hvp.2.symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hdeg
      by_cases h1 : v = v33
      · exfalso; rw [h1, card_incEdges_eq_of_mem_iff G v33 _ hmem33] at hdeg
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨show e31 ≠ e33 from by dsimp only [e31, e33]; exact (by apply hmkE_ne2 <;> omega), show e31 ≠ e34 from by dsimp only [e31, e34]; exact (by apply hmkE_ne2 <;> omega)⟩),
            Finset.card_pair (show e33 ≠ e34 from by dsimp only [e33, e34]; exact (by apply hmkE_ne2 <;> omega))] at hdeg; omega
      · by_cases h2 : v = v3t
        · exfalso; rw [h2, card_incEdges_eq_of_mem_iff G v3t _ hmem3t] at hdeg
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨show e3t ≠ e11 from by dsimp only [e3t, e11]; exact (by apply hmkE_ne1 <;> omega), show e3t ≠ e21 from by dsimp only [e3t, e21]; exact (by apply hmkE_ne1 <;> omega)⟩),
              Finset.card_pair (show e11 ≠ e21 from by dsimp only [e11, e21]; exact (by apply hmkE_ne1 <;> omega))] at hdeg; omega
        · by_cases ht : ip.2 = 2 * n - 1
          · have hi3 : ip.1 ≠ 3 := by intro hc; apply h2; rw [hv_eq]; apply Fin.ext; dsimp only [v3t, mkLauV]; rw [hc, ht]
            have h12 : ip.1 = 1 ∨ ip.1 = 2 := by have : 1 ≤ ip.1 := hvp.1.1; have : ip.1 ≤ 3 := hvp.1.2.1; omega
            rcases h12 with hi | hi
            · left; rw [hv_eq]; apply Fin.ext; dsimp only [v1t, mkLauV]; rw [hi, ht]
            · right; rw [hv_eq]; apply Fin.ext; dsimp only [v2t, mkLauV]; rw [hi, ht]
          · exfalso
            have hple : ip.2 ≤ 2 * n - 2 := by
              have h1' : 1 ≤ ip.1 := hvp.1.1
              have h2' : ip.2 ≤ if ip.1 ≤ 0 then 2 * n - 2 else 2 * n - 1 := hvp.1.2.2.2
              rw [ite_eq_right (by omega)] at h2'; omega
            have hnp : ip ≠ (3, 3) := by intro hc; apply h1; rw [hv_eq]; apply Fin.ext; dsimp only [v33, mkLauV]; rw [hc]
            rw [hv_eq, card_incEdges_eq_of_mem_iff G _ _ (hmem_int ip.1 ip.2 hvp.1 hnp hple)] at hdeg
            rw [Finset.card_pair (by
              have hi1' : 1 ≤ ip.1 := hvp.1.1; have hi2' : ip.1 ≤ k := hvp.1.2.1; have hp1' : 1 ≤ ip.2 := hvp.1.2.2.1
              apply hmkE_ne2 <;> omega)] at hdeg; omega
    · rintro (rfl | rfl)
      · rw [card_incEdges_eq_of_mem_iff G v1t _ (hmem_leaf 1 _ (by omega)), Finset.card_singleton]
      · rw [card_incEdges_eq_of_mem_iff G v2t _ (hmem_leaf 2 _ (by omega)), Finset.card_singleton]
  have hLeaves : (Finset.univ.filter (fun v : Fin p => (G.incEdges v).card = 1)).card = 2 := by
    rw [hleaves_eq, Finset.card_pair]
    intro c; have ⟨h1, _⟩ := lauIdx_inj hn2 hd
      (hmkP 1 (2 * n - 1) (by omega) (by omega) (by omega) (le_refl _))
      (hmkP 2 (2 * n - 1) (by omega) (by omega) (by omega) (le_refl _))
      (congrArg Fin.val c); omega
  have h31 : LauVertProp k n 0 (3, 1) := hmkP 3 1 (by omega) (by omega) (by omega) (by omega)
  have h32 : LauVertProp k n 0 (3, 2) := hmkP 3 2 (by omega) (by omega) (by omega) (by omega)
  let cyc : Fin 3 → Fin p := fun t =>
    match t.val with
    | 0 => v33
    | 1 => mkLauV hn2 hd 3 1 h31
    | _ => mkLauV hn2 hd 3 2 h32
  have hCyc : ∀ i : Fin 3, G.toSimpleGraph.Adj (cyc i) (cyc ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) := by
    intro i; fin_cases i
    · refine ⟨e31, ?_⟩
      change s(G.eu e31, G.ev e31) = s(v33, mkLauV hn2 hd 3 1 h31)
      rw [(heu_iff e31 3 3 hp33).mpr (by dsimp only [eu_coord, e31]; simp only [hmkE_unidx, ite_true]),
          (hev_iff e31 3 1 h31).mpr (by dsimp only [ev_coord, e31]; exact @hmkE_unidx 3 1 (by omega) (by omega) (by omega) (by omega))]
    · refine ⟨mkE 3 2 (by omega) (by omega) (by omega) (by omega), ?_⟩
      change s(G.eu _, G.ev _) = s(mkLauV hn2 hd 3 1 h31, mkLauV hn2 hd 3 2 h32)
      rw [(heu_iff _ 3 1 h31).mpr (by dsimp only [eu_coord]; simp only [hmkE_unidx, show (2 : ℕ) ≠ 1 by omega, ite_false]),
          (hev_iff _ 3 2 h32).mpr (by dsimp only [ev_coord]; exact @hmkE_unidx 3 2 (by omega) (by omega) (by omega) (by omega))]
    · refine ⟨e33, ?_⟩
      change s(G.eu e33, G.ev e33) = s(mkLauV hn2 hd 3 2 h32, v33)
      rw [(heu_iff e33 3 2 h32).mpr (by dsimp only [eu_coord, e33]; simp only [@hmkE_unidx 3 3 (by omega) (by omega) (by omega) (by omega), show (3 : ℕ) ≠ 1 by omega, ite_false]),
          (hev_iff e33 3 3 hp33).mpr (by dsimp only [ev_coord, e33]; exact @hmkE_unidx 3 3 (by omega) (by omega) (by omega) (by omega))]
  have hx1 : ∃ x : Fin p, G.weightOf x = W1 := by
    refine ⟨v1t, ?_⟩
    have h1 : v1t ≠ v33 := by intro c; have ⟨h, _⟩ := lauIdx_inj hn2 hd (hmkP 1 (2 * n - 1) (by omega) (by omega) (by omega) (le_refl _)) hp33 (congrArg Fin.val c); omega
    have h2 : v1t ≠ v3t := by intro c; have ⟨h, _⟩ := lauIdx_inj hn2 hd (hmkP 1 (2 * n - 1) (by omega) (by omega) (by omega) (le_refl _)) hp3t (congrArg Fin.val c); omega
    rw [hw_other v1t h1 h2, show lauUnidx k n 0 v1t.val = (1, 2 * n - 1) from lauUnidx_idx hn2 hd (hmkP 1 (2 * n - 1) (by omega) (by omega) (by omega) (le_refl _))]; simp
  have hx2 : ∃ x : Fin p, G.weightOf x = W2 := by
    refine ⟨mkLauV hn2 hd 3 2 h32, ?_⟩
    have h1 : mkLauV hn2 hd 3 2 h32 ≠ v33 := by intro c; have ⟨_, h⟩ := lauIdx_inj hn2 hd h32 hp33 (congrArg Fin.val c); omega
    have h2 : mkLauV hn2 hd 3 2 h32 ≠ v3t := by intro c; have ⟨_, h⟩ := lauIdx_inj hn2 hd h32 hp3t (congrArg Fin.val c); omega
    rw [hw_other _ h1 h2, show lauUnidx k n 0 (mkLauV hn2 hd 3 2 h32).val = (3, 2) from lauUnidx_idx hn2 hd h32]
    simp [show ¬(2 = 2 * n - 1) by omega]
  have hx3 : ∃ x : Fin p, G.weightOf x = W3 := ⟨v33, hw_v33⟩
  have hlo_v : ∀ x : Fin p, 1 ≤ G.hv x := by
    intro x; have hx := lauIdx_unidx hn2 hd x.isLt
    have h1 := (lauVLab_bounds hk hn2 hd hx.1).1; exact Nat.le_trans (by omega : 1 ≤ (2 * n - 1) * k + 1) h1
  have hhi_v : ∀ x : Fin p, G.hv x ≤ p + m := by
    intro x; have hx := lauIdx_unidx hn2 hd x.isLt; exact (lauVLab_bounds hk hn2 hd hx.1).2
  have hlo_e : ∀ e : Fin m, 1 ≤ G.he e := by
    intro e; have h := lauEIdx_unidx (by omega) e.isLt; exact (lauELab_bounds hk hn2 h.1 h.2.1 h.2.2.1 h.2.2.2.1).1
  have hhi_e : ∀ e : Fin m, G.he e ≤ p + m := by
    intro e; have h := lauEIdx_unidx (by omega) e.isLt
    have h1 := (lauELab_bounds hk hn2 h.1 h.2.1 h.2.2.1 h.2.2.2.1).2
    have h2 : lauTotalCount k n 0 = (4 * n - 2) * k - 0 := lauTotalCount_eq k n 0 (by omega)
    have h3 : (2 * n - 1) * k ≤ (4 * n - 2) * k := Nat.mul_le_mul_right k (by omega)
    change lauELab k n _ _ ≤ lauTotalCount k n 0; rw [h2]; omega
  exact ⟨p, G.verify_all (r := 1) hN (case1B_rank k n 0 hd hn2)
    (fun _ => 0) (fun _ => v33) (fun _ => rfl) (fun j => Fin.ext (by omega))
    (fun x => hReach x) hLeaves cyc hCyc hlo_v hhi_v hlo_e hhi_e
    (lau_perm_labeling_inj hk hn2 hd (Equiv.refl _))
    W1 W2 W3 h12 h13 h23 hw_mem hw_adj hx1 hx2 hx3⟩

/-- Full Case 1: `c = 1`, all `μ ≥ 1`, all `ℓ ≥ 1`, all `N ≥ 0`. -/
theorem case_connected (μ ℓ N : ℕ) (hμ : 1 ≤ μ) (hℓ : 1 ≤ ℓ) :
    ∃ (p : ℕ) (G : SimpleGraph (Fin p)),
      N ≤ p ∧
      Nat.card G.ConnectedComponent = 1 ∧
      Nat.card G.edgeSet + 1 = p + μ ∧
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
  by_cases hs : μ - 1 = 0 ∧ ℓ = 2
  · have hμ1 : μ = 1 := by omega
    subst hμ1; rw [hs.2]; exact case_connected_special N
  · have := case_connected_general (μ - 1) ℓ N hℓ hs
    rwa [show μ - 1 + 1 = μ by omega] at this

end FA1D
