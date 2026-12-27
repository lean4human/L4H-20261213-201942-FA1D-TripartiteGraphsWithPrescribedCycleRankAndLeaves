import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

namespace FA1D

structure ExplicitGraph (p m : ℕ) where
  eu : Fin m → Fin p
  ev : Fin m → Fin p
  hv : Fin p → ℕ
  he : Fin m → ℕ
  hne : ∀ e, eu e ≠ ev e
  hinj : ∀ e₁ e₂, s(eu e₁, ev e₁) = s(eu e₂, ev e₂) → e₁ = e₂

def ExplicitGraph.toSimpleGraph {p m : ℕ} (G : ExplicitGraph p m) : SimpleGraph (Fin p) where
  Adj x y := ∃ e : Fin m, s(G.eu e, G.ev e) = s(x, y)
  symm := ⟨by
    rintro _ _ ⟨e, he⟩
    exact ⟨e, he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨by
    rintro x ⟨e, he⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.hne e (h1.trans h2.symm)
    · exact G.hne e (h1.trans h2.symm)⟩

noncomputable def ExplicitGraph.edgeEquiv {p m : ℕ} (G : ExplicitGraph p m) :
    Fin m ≃ G.toSimpleGraph.edgeSet :=
  Equiv.ofBijective
    (fun e => ⟨s(G.eu e, G.ev e), by
      change G.toSimpleGraph.Adj (G.eu e) (G.ev e)
      exact ⟨e, rfl⟩⟩)
    ⟨by
      intro e₁ e₂ h
      exact G.hinj e₁ e₂ (congrArg Subtype.val h),
     by
      rintro ⟨se, hse⟩
      induction se using Sym2.ind with
      | _ x y =>
        rcases hse with ⟨e, he⟩
        exact ⟨e, Subtype.ext he⟩⟩

theorem ExplicitGraph.card_edgeSet {p m : ℕ} (G : ExplicitGraph p m) :
    Nat.card G.toSimpleGraph.edgeSet = m := by
  rw [← Nat.card_congr G.edgeEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem ExplicitGraph.edge_mem_incidence {p m : ℕ} (G : ExplicitGraph p m)
    (e : Fin m) (x : Fin p) :
    (G.edgeEquiv e).val ∈ G.toSimpleGraph.incidenceSet x ↔ G.eu e = x ∨ G.ev e = x := by
  change s(G.eu e, G.ev e) ∈ G.toSimpleGraph.edgeSet ∧ x ∈ s(G.eu e, G.ev e) ↔
    G.eu e = x ∨ G.ev e = x
  rw [Sym2.mem_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · intro h
    refine ⟨⟨e, rfl⟩, ?_⟩
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

def ExplicitGraph.incEdges {p m : ℕ} (G : ExplicitGraph p m) (x : Fin p) : Finset (Fin m) :=
  Finset.univ.filter (fun e => G.eu e = x ∨ G.ev e = x)

def ExplicitGraph.weightOf {p m : ℕ} (G : ExplicitGraph p m) (x : Fin p) : ℕ :=
  G.hv x + ∑ e ∈ G.incEdges x, G.he e

theorem ExplicitGraph.card_adj_eq {p m : ℕ} (G : ExplicitGraph p m) (x : Fin p) :
    Nat.card {w : Fin p // G.toSimpleGraph.Adj x w} = (G.incEdges x).card := by
  let f : G.incEdges x → {w : Fin p // G.toSimpleGraph.Adj x w} := fun e =>
    if hx : G.eu e.val = x then
      ⟨G.ev e.val, ⟨e.val, by rw [hx]⟩⟩
    else
      ⟨G.eu e.val, ⟨e.val, by
        have hor : G.eu e.val = x ∨ G.ev e.val = x := (Finset.mem_filter.mp e.property).2
        have hv : G.ev e.val = x := hor.resolve_left hx
        rw [hv, Sym2.eq_swap]⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro e₁ e₂ hEq
      apply Subtype.ext
      apply G.hinj
      have hv := congrArg Subtype.val hEq
      dsimp only [f] at hv
      have hor₁ : G.eu e₁.val = x ∨ G.ev e₁.val = x := (Finset.mem_filter.mp e₁.property).2
      have hor₂ : G.eu e₂.val = x ∨ G.ev e₂.val = x := (Finset.mem_filter.mp e₂.property).2
      split_ifs at hv with h₁ h₂ h₂
      · dsimp only at hv; rw [h₁, h₂, hv]
      · dsimp only at hv; rw [h₁, hor₂.resolve_left h₂, hv, Sym2.eq_swap]
      · dsimp only at hv; rw [hor₁.resolve_left h₁, h₂, hv, Sym2.eq_swap]
      · dsimp only at hv; rw [hor₁.resolve_left h₁, hor₂.resolve_left h₂, hv]
    · rintro ⟨w, e, he⟩
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩⟩, ?_⟩
        apply Subtype.ext
        dsimp only [f]
        simp [h1, h2]
      · refine ⟨⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩⟩, ?_⟩
        apply Subtype.ext
        dsimp only [f]
        have hne : w ≠ x := by intro hc; exact G.hne e (h1.trans (hc.trans h2.symm))
        simp [h1, hne]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem ExplicitGraph.mkLabeling_exists {p m : ℕ} (G : ExplicitGraph p m)
    (hv_lo : ∀ x, 1 ≤ G.hv x) (hv_hi : ∀ x, G.hv x ≤ p + m)
    (he_lo : ∀ e, 1 ≤ G.he e) (he_hi : ∀ e, G.he e ≤ p + m)
    (hinj_lab : Function.Injective (Sum.elim G.hv G.he)) :
    ∃ h : (Fin p ⊕ G.toSimpleGraph.edgeSet) ≃
        Set.Icc (1 : ℕ) (p + Nat.card G.toSimpleGraph.edgeSet),
      (∀ x : Fin p, (h (Sum.inl x)).val = G.hv x) ∧
      (∀ e : Fin m, (h (Sum.inr (G.edgeEquiv e))).val = G.he e) := by
  have hm : Nat.card G.toSimpleGraph.edgeSet = m := G.card_edgeSet
  let eSum : (Fin p ⊕ G.toSimpleGraph.edgeSet) ≃ (Fin p ⊕ Fin m) :=
    Equiv.sumCongr (Equiv.refl _) G.edgeEquiv.symm
  let f : (Fin p ⊕ Fin m) → Set.Icc (1 : ℕ) (p + m) := fun s =>
    match s with
    | Sum.inl x => ⟨G.hv x, ⟨hv_lo x, hv_hi x⟩⟩
    | Sum.inr e => ⟨G.he e, ⟨he_lo e, he_hi e⟩⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply hinj_lab
    have hval := congrArg Subtype.val hab
    cases a <;> cases b <;> exact hval
  have hcard : Fintype.card (Fin p ⊕ Fin m) = Fintype.card (Set.Icc (1 : ℕ) (p + m)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hIcc : (Finset.Icc (1 : ℕ) (p + m)).card = p + m := by
      rw [Nat.card_Icc]; omega
    rw [show Fintype.card (Set.Icc (1 : ℕ) (p + m)) = (Finset.Icc (1 : ℕ) (p + m)).card by
      rw [← Set.toFinset_card]; congr 1; ext t; simp]
    exact hIcc.symm
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  let eCast : Set.Icc (1 : ℕ) (p + m) ≃ Set.Icc (1 : ℕ) (p + Nat.card G.toSimpleGraph.edgeSet) :=
    { toFun := fun x => ⟨x.val, ⟨x.property.1, by have := x.property.2; omega⟩⟩
      invFun := fun x => ⟨x.val, ⟨x.property.1, by have := x.property.2; omega⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let h := eSum.trans ((Equiv.ofBijective f hf_bij).trans eCast)
  refine ⟨h, ?_, ?_⟩
  · intro x; rfl
  · intro e
    change (eCast (Equiv.ofBijective f hf_bij (Sum.inr (G.edgeEquiv.symm (G.edgeEquiv e))))).val = G.he e
    rw [Equiv.symm_apply_apply]
    rfl

theorem ExplicitGraph.weight_match {p m : ℕ} (G : ExplicitGraph p m)
    (h : (Fin p ⊕ G.toSimpleGraph.edgeSet) ≃
      Set.Icc (1 : ℕ) (p + Nat.card G.toSimpleGraph.edgeSet))
    (hvl : ∀ x : Fin p, (h (Sum.inl x)).val = G.hv x)
    (hel : ∀ e : Fin m, (h (Sum.inr (G.edgeEquiv e))).val = G.he e)
    (x : Fin p) :
    (by
      classical
      letI : Fintype G.toSimpleGraph.edgeSet := Fintype.ofFinite _
      exact (h (Sum.inl x)).val +
        Finset.sum
          ((Finset.univ : Finset G.toSimpleGraph.edgeSet).filter
            (fun e => e.val ∈ G.toSimpleGraph.incidenceSet x))
          (fun e => (h (Sum.inr e)).val)) = G.weightOf x := by
  classical
  let _ : Fintype G.toSimpleGraph.edgeSet := Fintype.ofFinite _
  dsimp only [ExplicitGraph.weightOf]
  rw [hvl x]
  congr 1
  symm
  refine Finset.sum_bij (fun (e : Fin m) _ => G.edgeEquiv e) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [G.edge_mem_incidence]
    exact (Finset.mem_filter.mp he).2
  · intro e₁ _ e₂ _ heq
    exact G.edgeEquiv.injective heq
  · intro se hse
    refine ⟨G.edgeEquiv.symm se, ?_, Equiv.apply_symm_apply _ _⟩
    dsimp only [ExplicitGraph.incEdges]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← G.edge_mem_incidence, Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hse).2
  · intro e _
    exact (hel e).symm

theorem ExplicitGraph.card_connectedComponent_eq {p m c : ℕ} (G : ExplicitGraph p m)
    (compId : Fin p → Fin c)
    (rep : Fin c → Fin p)
    (hEdge : ∀ e : Fin m, compId (G.eu e) = compId (G.ev e))
    (hRep : ∀ j : Fin c, compId (rep j) = j)
    (hReach : ∀ x : Fin p, G.toSimpleGraph.Reachable (rep (compId x)) x) :
    Nat.card G.toSimpleGraph.ConnectedComponent = c := by
  have hAdj : ∀ x y : Fin p, G.toSimpleGraph.Adj x y → compId x = compId y := by
    rintro x y ⟨e, he⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hEdge e
    · rw [← h1, ← h2]; exact (hEdge e).symm
  have hWalk : ∀ {x y : Fin p}, G.toSimpleGraph.Walk x y → compId x = compId y := by
    intro x y w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hAdj _ _ hadj).trans ih
  let φ : G.toSimpleGraph.ConnectedComponent → Fin c :=
    SimpleGraph.ConnectedComponent.lift compId (fun _ _ h _ => hWalk h)
  let ψ : Fin c → G.toSimpleGraph.ConnectedComponent :=
    fun j => G.toSimpleGraph.connectedComponentMk (rep j)
  let eCC : G.toSimpleGraph.ConnectedComponent ≃ Fin c :=
    { toFun := φ
      invFun := ψ
      left_inv := by
        intro cc
        refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) cc
        exact SimpleGraph.ConnectedComponent.sound (hReach x)
      right_inv := by
        intro j
        exact hRep j }
  rw [Nat.card_congr eCC, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem ExplicitGraph.adj_of_edge {p m : ℕ} (G : ExplicitGraph p m) (e : Fin m) :
    G.toSimpleGraph.Adj (G.eu e) (G.ev e) :=
  ⟨e, rfl⟩

theorem ExplicitGraph.odd_cycle_not_two_colorable {p m r : ℕ} (G : ExplicitGraph p m)
    (cyc : Fin (2 * r + 1) → Fin p)
    (hadj : ∀ i : Fin (2 * r + 1),
      G.toSimpleGraph.Adj (cyc i) (cyc ⟨(i.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩)) :
    ¬ Nonempty (G.toSimpleGraph.Coloring (Fin 2)) := by
  rintro ⟨col⟩
  have hne : ∀ i : Fin (2 * r + 1),
      col (cyc i) ≠ col (cyc ⟨(i.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩) :=
    fun i => col.valid (hadj i)
  have hparity : ∀ (t : ℕ) (ht : t < 2 * r + 1),
      (col (cyc ⟨t, ht⟩)).val = ((col (cyc ⟨0, by omega⟩)).val + t) % 2 := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hb : (col (cyc ⟨0, by omega⟩)).val < 2 := (col (cyc ⟨0, by omega⟩)).isLt
      exact (Nat.mod_eq_of_lt hb).symm
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep := hne ⟨t, by omega⟩
      have hmod : (t + 1) % (2 * r + 1) = t + 1 := Nat.mod_eq_of_lt ht
      have hne_val : (col (cyc ⟨t, by omega⟩)).val ≠ (col (cyc ⟨t + 1, ht⟩)).val := by
        intro hc
        apply hstep
        have : (⟨(t + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * r + 1)) = ⟨t + 1, ht⟩ :=
          Fin.ext hmod
        rw [this]
        exact Fin.ext hc
      have hb1 := (col (cyc ⟨t, by omega⟩)).isLt
      have hb2 := (col (cyc ⟨t + 1, ht⟩)).isLt
      omega
  have hlast := hparity (2 * r) (by omega)
  have hwrap := hne ⟨2 * r, by omega⟩
  have hmod0 : (2 * r + 1) % (2 * r + 1) = 0 := Nat.mod_self _
  have hwrap_val : (col (cyc ⟨2 * r, by omega⟩)).val ≠ (col (cyc ⟨0, by omega⟩)).val := by
    intro hc
    apply hwrap
    have : (⟨(2 * r + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * r + 1)) = ⟨0, by omega⟩ :=
      Fin.ext hmod0
    rw [this]
    exact Fin.ext hc
  have hb0 := (col (cyc ⟨0, by omega⟩)).isLt
  omega

theorem ExplicitGraph.three_le_colorCount_of_odd_cycle {p m r : ℕ} (G : ExplicitGraph p m)
    (cyc : Fin (2 * r + 1) → Fin p)
    (hadj : ∀ i : Fin (2 * r + 1),
      G.toSimpleGraph.Adj (cyc i) (cyc ⟨(i.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩))
    (f : Fin p → ℕ)
    (hf : ∀ u v, G.toSimpleGraph.Adj u v → f u ≠ f v) :
    3 ≤ Nat.card (Set.range f) := by
  by_contra hlt
  have hle : Nat.card (Set.range f) ≤ 2 := by omega
  have hcard_le : Fintype.card (Set.range f) ≤ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hle
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hcard_le : Fintype.card (Set.range f) ≤ Fintype.card (Fin 2))
  let col : G.toSimpleGraph.Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk (fun v => emb ⟨f v, ⟨v, rfl⟩⟩) (by
      intro u v huv heq
      have hsub := emb.injective heq
      exact hf u v huv (congrArg Subtype.val hsub))
  exact G.odd_cycle_not_two_colorable cyc hadj ⟨col⟩

theorem ExplicitGraph.chromaticNumber_eq_three {p m r : ℕ} (G : ExplicitGraph p m)
    (cyc : Fin (2 * r + 1) → Fin p)
    (hadj : ∀ i : Fin (2 * r + 1),
      G.toSimpleGraph.Adj (cyc i) (cyc ⟨(i.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩))
    (W₁ W₂ W₃ : ℕ)
    (h12 : W₁ ≠ W₂) (h13 : W₁ ≠ W₃) (h23 : W₂ ≠ W₃)
    (hw_mem : ∀ x, G.weightOf x = W₁ ∨ G.weightOf x = W₂ ∨ G.weightOf x = W₃)
    (hw_adj : ∀ e : Fin m, G.weightOf (G.eu e) ≠ G.weightOf (G.ev e)) :
    G.toSimpleGraph.chromaticNumber = 3 := by
  let cfn : Fin p → Fin 3 := fun x =>
    if G.weightOf x = W₁ then 0
    else if G.weightOf x = W₂ then 1
    else 2
  have hcol_ne : ∀ u v, G.toSimpleGraph.Adj u v → cfn u ≠ cfn v := by
    rintro u v ⟨e, he⟩ hEq
    have hwne : G.weightOf u ≠ G.weightOf v := by
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hw_adj e
      · rw [← h1, ← h2]; exact (hw_adj e).symm
    dsimp only [cfn] at hEq
    rcases hw_mem u with hu | hu | hu <;> rcases hw_mem v with hv | hv | hv
    · exact hwne (hu.trans hv.symm)
    · simp [hu, hv, h12.symm] at hEq
    · simp [hu, hv, h13.symm, h23.symm] at hEq
    · simp [hu, hv, h12.symm] at hEq
    · exact hwne (hu.trans hv.symm)
    · simp [hu, hv, h12.symm, h13.symm, h23.symm] at hEq
    · simp [hu, hv, h13.symm, h23.symm] at hEq
    · simp [hu, hv, h12.symm, h13.symm, h23.symm] at hEq
    · exact hwne (hu.trans hv.symm)
  have hcolorable3 : G.toSimpleGraph.Colorable 3 := ⟨SimpleGraph.Coloring.mk cfn (fun h => hcol_ne _ _ h)⟩
  have hle : G.toSimpleGraph.chromaticNumber ≤ 3 := hcolorable3.chromaticNumber_le
  have hnot2 : ¬ G.toSimpleGraph.Colorable 2 := G.odd_cycle_not_two_colorable cyc hadj
  have hge : 3 ≤ G.toSimpleGraph.chromaticNumber := by
    by_contra hlt
    have hlt3 : G.toSimpleGraph.chromaticNumber < 3 := lt_of_not_ge hlt
    have hle2 : G.toSimpleGraph.chromaticNumber ≤ 2 := by
      cases hch : G.toSimpleGraph.chromaticNumber with
      | top => rw [hch] at hlt3; exact absurd hlt3 (by simp)
      | coe n =>
        rw [hch] at hlt3
        have hn : n < 3 := by exact_mod_cast hlt3
        have hn2 : n ≤ 2 := by omega
        exact_mod_cast hn2
    exact hnot2 (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle2)
  exact le_antisymm hle hge

theorem ExplicitGraph.card_range_three {p : ℕ} (f : Fin p → ℕ)
    (W₁ W₂ W₃ : ℕ)
    (h12 : W₁ ≠ W₂) (h13 : W₁ ≠ W₃) (h23 : W₂ ≠ W₃)
    (hmem : ∀ x, f x = W₁ ∨ f x = W₂ ∨ f x = W₃)
    (hx1 : ∃ x, f x = W₁) (hx2 : ∃ x, f x = W₂) (hx3 : ∃ x, f x = W₃) :
    Nat.card (Set.range f) = 3 := by
  have hrange : Set.range f = ({W₁, W₂, W₃} : Set ℕ) := by
    ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩; exact hmem x
    · rintro (rfl | rfl | rfl)
      · exact hx1
      · exact hx2
      · exact hx3
  rw [hrange]
  simp [Nat.card_eq_fintype_card, h12, h13, h23]

theorem ExplicitGraph.verify_all {p m c μ ℓ N r : ℕ} (G : ExplicitGraph p m)
    (hN : N ≤ p)
    (hrank : m + c = p + μ)
    (compId : Fin p → Fin c) (rep : Fin c → Fin p)
    (hCompEdge : ∀ e : Fin m, compId (G.eu e) = compId (G.ev e))
    (hCompRep : ∀ j : Fin c, compId (rep j) = j)
    (hCompReach : ∀ x : Fin p, G.toSimpleGraph.Reachable (rep (compId x)) x)
    (hLeaves : (Finset.univ.filter (fun x : Fin p => (G.incEdges x).card = 1)).card = ℓ)
    (cyc : Fin (2 * r + 1) → Fin p)
    (hCyc : ∀ i : Fin (2 * r + 1),
      G.toSimpleGraph.Adj (cyc i) (cyc ⟨(i.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩))
    (hv_lo : ∀ x, 1 ≤ G.hv x) (hv_hi : ∀ x, G.hv x ≤ p + m)
    (he_lo : ∀ e, 1 ≤ G.he e) (he_hi : ∀ e, G.he e ≤ p + m)
    (hinj_lab : Function.Injective (Sum.elim G.hv G.he))
    (W₁ W₂ W₃ : ℕ)
    (h12 : W₁ ≠ W₂) (h13 : W₁ ≠ W₃) (h23 : W₂ ≠ W₃)
    (hw_mem : ∀ x, G.weightOf x = W₁ ∨ G.weightOf x = W₂ ∨ G.weightOf x = W₃)
    (hw_adj : ∀ e : Fin m, G.weightOf (G.eu e) ≠ G.weightOf (G.ev e))
    (hx1 : ∃ x, G.weightOf x = W₁) (hx2 : ∃ x, G.weightOf x = W₂) (hx3 : ∃ x, G.weightOf x = W₃) :
    ∃ (G' : SimpleGraph (Fin p)),
      N ≤ p ∧
      Nat.card G'.ConnectedComponent = c ∧
      Nat.card G'.edgeSet + c = p + μ ∧
      Nat.card {v : Fin p // Nat.card {w : Fin p // G'.Adj v w} = 1} = ℓ ∧
      G'.chromaticNumber = 3 ∧
      (let Labeling := (Fin p ⊕ G'.edgeSet) ≃ Set.Icc (1 : ℕ) (p + Nat.card G'.edgeSet)
       let weight : Labeling → Fin p → ℕ := fun h v => by
         classical
         letI : Fintype G'.edgeSet := Fintype.ofFinite _
         exact (h (Sum.inl v)).val +
           Finset.sum
             ((Finset.univ : Finset G'.edgeSet).filter (fun e => e.val ∈ G'.incidenceSet v))
             (fun e => (h (Sum.inr e)).val)
       let colorCount : Labeling → ℕ := fun h => Nat.card (Set.range (weight h))
       let admissible : Labeling → Prop := fun h =>
         ∀ u v, G'.Adj u v → weight h u ≠ weight h v
       (∃ h : Labeling, admissible h ∧ colorCount h = 3) ∧
         (∀ h : Labeling, admissible h → 3 ≤ colorCount h)) := by
  refine ⟨G.toSimpleGraph, hN, ?_, ?_, ?_, ?_, ?_⟩
  · exact G.card_connectedComponent_eq compId rep hCompEdge hCompRep hCompReach
  · rw [G.card_edgeSet]; exact hrank
  · rw [show Nat.card {v : Fin p // Nat.card {w : Fin p // G.toSimpleGraph.Adj v w} = 1} =
        (Finset.univ.filter (fun x : Fin p => (G.incEdges x).card = 1)).card by
      rw [Nat.card_eq_fintype_card]
      have : Fintype.card {v : Fin p // Nat.card {w : Fin p // G.toSimpleGraph.Adj v w} = 1} =
          Fintype.card {v : Fin p // (G.incEdges v).card = 1} := by
        refine Fintype.card_congr (Equiv.subtypeEquivRight (fun x => ?_))
        rw [G.card_adj_eq x]
      rw [this, Fintype.card_subtype]]
    exact hLeaves
  · exact G.chromaticNumber_eq_three cyc hCyc W₁ W₂ W₃ h12 h13 h23 hw_mem hw_adj
  · dsimp only
    constructor
    · obtain ⟨h, hvl, hel⟩ := G.mkLabeling_exists hv_lo hv_hi he_lo he_hi hinj_lab
      have hweq : ∀ x, (by
          classical
          letI : Fintype G.toSimpleGraph.edgeSet := Fintype.ofFinite _
          exact (h (Sum.inl x)).val +
            Finset.sum
              ((Finset.univ : Finset G.toSimpleGraph.edgeSet).filter
                (fun e => e.val ∈ G.toSimpleGraph.incidenceSet x))
              (fun e => (h (Sum.inr e)).val)) = G.weightOf x :=
        fun x => G.weight_match h hvl hel x
      refine ⟨h, ?_, ?_⟩
      · rintro u v ⟨e, he⟩
        rw [hweq u, hweq v]
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hw_adj e
        · rw [← h1, ← h2]; exact (hw_adj e).symm
      · have hr : Set.range (fun x => (by
            classical
            letI : Fintype G.toSimpleGraph.edgeSet := Fintype.ofFinite _
            exact (h (Sum.inl x)).val +
              Finset.sum
                ((Finset.univ : Finset G.toSimpleGraph.edgeSet).filter
                  (fun e => e.val ∈ G.toSimpleGraph.incidenceSet x))
                (fun e => (h (Sum.inr e)).val))) = Set.range G.weightOf := by
          congr 1; funext x; exact hweq x
        rw [hr]
        exact ExplicitGraph.card_range_three G.weightOf W₁ W₂ W₃ h12 h13 h23 hw_mem hx1 hx2 hx3
    · intro h hadm
      exact G.three_le_colorCount_of_odd_cycle cyc hCyc _ hadm

end FA1D
