import Target
import CaseConnected
import CaseUnicyclic
import CaseGeneral

theorem wishpool_solution : wishpool_target_prop := by
  intro c μ ℓ hc hμ hℓ N
  by_cases hc1 : c = 1
  · subst hc1
    exact FA1D.case_connected μ ℓ N hμ hℓ
  · have hc2 : 2 ≤ c := by omega
    by_cases hμc : μ = c
    · subst hμc
      exact FA1D.case_unicyclic μ ℓ N hc2 hℓ
    · have hlt : c < μ := by omega
      exact FA1D.case_general c μ ℓ N hc2 hlt hℓ
