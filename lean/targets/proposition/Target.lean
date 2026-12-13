import Mathlib

def wishpool_target_prop : Prop := (
∀ (c μ ℓ : ℕ), 1 ≤ c → c ≤ μ → 1 ≤ ℓ →
  ∀ N : ℕ, ∃ (p : ℕ) (G : SimpleGraph (Fin p)),
    N ≤ p ∧
    Nat.card G.ConnectedComponent = c ∧
    Nat.card G.edgeSet + c = p + μ ∧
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
       (∀ h : Labeling, admissible h → 3 ≤ colorCount h))
)
