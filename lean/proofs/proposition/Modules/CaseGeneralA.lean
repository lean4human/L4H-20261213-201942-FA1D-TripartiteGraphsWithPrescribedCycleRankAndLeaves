import LauRewire
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith

namespace FA1D

/-! ### Case 2 (`c ≥ 2, μ > c, ℓ ≥ 1`): Parameters, `coprimeShift`, walks, and modular non-collision -/

/-- Product of all prime factors of `m` that do not divide `b`. -/
def coprimeShift (m b : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ∣ b), p

theorem coprimeShift_pos (m b : ℕ) : 1 ≤ coprimeShift m b := by
  unfold coprimeShift
  exact Finset.one_le_prod (fun p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))

theorem coprimeShift_le_m {m b : ℕ} (hm : 1 ≤ m) : coprimeShift m b ≤ m := by
  unfold coprimeShift
  have h1 : ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ∣ b), p ∣ ∏ p ∈ m.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have h2 : ∏ p ∈ m.primeFactors, p ∣ m := Nat.prod_primeFactors_dvd m
  exact Nat.le_of_dvd (by omega) (dvd_trans h1 h2)

/-- Key coprimality lemma: if no prime dividing `m` divides both `a` and `b`,
    then `a * (coprimeShift m b.natAbs + r * m) + b` is coprime to `m`. -/
theorem coprime_mul_coprimeShift_add {m a r : ℕ} {b : ℤ} (hm : 1 ≤ m)
    (hjoint : ∀ p ∈ m.primeFactors, ¬ ((p : ℤ) ∣ (a : ℤ) ∧ (p : ℤ) ∣ b)) :
    Nat.Coprime ((a : ℤ) * ((coprimeShift m b.natAbs + r * m : ℕ) : ℤ) + b).natAbs m := by
  rw [Nat.coprime_comm]
  by_contra hnc
  obtain ⟨p, hp, hpd1, hpd2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd1, by omega⟩
  have hpd_int : (p : ℤ) ∣ (a : ℤ) * ((coprimeShift m b.natAbs + r * m : ℕ) : ℤ) + b :=
    Int.natCast_dvd.mpr hpd2
  have hpd_m : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpd1
  have hpd_s : (p : ℤ) ∣ (a : ℤ) * (coprimeShift m b.natAbs : ℤ) + b := by
    have hr : (a : ℤ) * ((coprimeShift m b.natAbs + r * m : ℕ) : ℤ) + b =
        ((a : ℤ) * (coprimeShift m b.natAbs : ℤ) + b) + ((a * r : ℕ) : ℤ) * (m : ℤ) := by
      push_cast; ring
    rw [hr] at hpd_int
    exact (dvd_add_left (dvd_mul_of_dvd_right hpd_m _)).mp hpd_int
  by_cases hpb : p ∣ b.natAbs
  · have hpb_z : (p : ℤ) ∣ b := Int.natCast_dvd.mpr hpb
    have hp_as : (p : ℤ) ∣ (a : ℤ) * (coprimeShift m b.natAbs : ℤ) :=
      (dvd_add_left hpb_z).mp hpd_s
    have hpa_or : p ∣ a ∨ p ∣ coprimeShift m b.natAbs := by
      have : p ∣ a * coprimeShift m b.natAbs := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp_as)
      exact hp.dvd_mul.mp this
    rcases hpa_or with hpa | hps
    · exact hjoint p hpm ⟨Int.natCast_dvd_natCast.mpr hpa, hpb_z⟩
    · unfold coprimeShift at hps
      have hmem_ex : ∃ q ∈ m.primeFactors.filter (fun q => ¬ q ∣ b.natAbs), p ∣ q := by
        generalize hs : m.primeFactors.filter (fun q => ¬ q ∣ b.natAbs) = s at hps ⊢
        clear hs
        induction s using Finset.induction_on with
        | empty => simp at hps; exact absurd hps (ne_of_gt hp.one_lt)
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx] at hps
          rcases hp.dvd_mul.mp hps with h1 | h2
          · exact ⟨x, Finset.mem_insert_self _ _, h1⟩
          · obtain ⟨q, hq, hpq⟩ := ih h2; exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
      obtain ⟨q, hq, hpq⟩ := hmem_ex
      have hqm := Finset.mem_filter.mp hq
      have hqp : q = p := ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqm.1)).mp hpq).symm
      rw [hqp] at hqm
      exact hqm.2 hpb
  · have hmem_f : p ∈ m.primeFactors.filter (fun q => ¬ q ∣ b.natAbs) :=
      Finset.mem_filter.mpr ⟨hpm, hpb⟩
    have hp_sh : p ∣ coprimeShift m b.natAbs := by
      unfold coprimeShift; exact Finset.dvd_prod_of_mem _ hmem_f
    have hp_sh_z : (p : ℤ) ∣ (coprimeShift m b.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hp_sh
    have hpb_z : (p : ℤ) ∣ b := (dvd_add_right (dvd_mul_of_dvd_right hp_sh_z _)).mp hpd_s
    exact hpb (Int.natCast_dvd.mp hpb_z)

/-- Modular inverse existence for `coprime` integers: `∃ inv, inv < m ∧ (a * inv) % m = 1` when `m ≥ 2`. -/
theorem exists_mod_inv {a m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime a m) :
    ∃ inv : ℕ, inv < m ∧ (a * inv) % m = (if m = 1 then 0 else 1) := by
  by_cases hm1 : m = 1
  · subst hm1; exact ⟨0, by omega, by simp⟩
  · have hg : (a : ℤ) * Int.gcdA a m + (m : ℤ) * Int.gcdB a m = 1 := by
      have := Int.gcd_eq_gcd_ab (a : ℤ) (m : ℤ)
      rw [show Int.gcd (a : ℤ) (m : ℤ) = Nat.gcd a m from rfl, hcop.gcd_eq_one] at this
      push_cast at this; linarith
    let inv := (Int.gcdA a m % (m : ℤ)).toNat
    have hinv_lt : inv < m := by
      have h1 : 0 ≤ Int.gcdA a m % (m : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : Int.gcdA a m % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
      dsimp [inv]; omega
    have hinv_eq : (inv : ℤ) = Int.gcdA a m % (m : ℤ) := by
      have h1 : 0 ≤ Int.gcdA a m % (m : ℤ) := Int.emod_nonneg _ (by omega)
      exact Int.toNat_of_nonneg h1
    refine ⟨inv, hinv_lt, ?_⟩
    rw [ite_eq_right hm1]
    have hmod_z : ((a * inv : ℕ) : ℤ) % (m : ℤ) = 1 := by
      push_cast
      rw [hinv_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have : (a : ℤ) * Int.gcdA a m = 1 + (-(Int.gcdB a m)) * (m : ℤ) := by linarith
      rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.natCast_inj.mp (by simpa [Int.natCast_emod] using hmod_z)

/-! ### Path step bijection and walks (`k = 2*h + 1`) -/

def c2SuccPath (h p : ℕ) : ℕ := if p ≤ h then p + (h + 1) else p - h
def c2PredPath (h p : ℕ) : ℕ := if p > h + 1 then p - (h + 1) else p + h
def c2Bias (h p : ℕ) : ℕ := if p > h + 1 then 0 else 1
def c2EBias (h p : ℕ) : ℕ := if p > h + 1 then 1 else 0

theorem c2SuccPath_bounds {h p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * h + 1) :
    1 ≤ c2SuccPath h p ∧ c2SuccPath h p ≤ 2 * h + 1 := by
  unfold c2SuccPath; split_ifs <;> omega

theorem c2PredPath_bounds {h p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * h + 1) :
    1 ≤ c2PredPath h p ∧ c2PredPath h p ≤ 2 * h + 1 := by
  unfold c2PredPath; split_ifs <;> omega

theorem c2PredPath_succPath {h p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * h + 1) :
    c2PredPath h (c2SuccPath h p) = p := by
  unfold c2PredPath c2SuccPath; split_ifs <;> omega

theorem c2SuccPath_predPath {h p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * h + 1) :
    c2SuccPath h (c2PredPath h p) = p := by
  unfold c2PredPath c2SuccPath; split_ifs <;> omega

theorem c2SuccPath_step_odd {h p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * h + 1) :
    c2SuccPath h p + (2 * h + 1) * c2Bias h (c2SuccPath h p) = p + (h + 1) := by
  unfold c2SuccPath c2Bias; split_ifs <;> omega

theorem c2SuccPath_step_alt {h p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * h + 1) :
    (c2SuccPath h p : ℤ) - ((2 * h + 1 : ℕ) : ℤ) * (c2EBias h (c2SuccPath h p) : ℤ) = (p : ℤ) - (h : ℤ) := by
  unfold c2SuccPath c2EBias; split_ifs <;> omega

def c2WalkOdd (h : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, p₀ => (p₀, 0)
  | t + 1, p₀ =>
    let r := c2WalkOdd h t p₀
    let p' := c2SuccPath h r.1
    (p', r.2 + c2Bias h p')

theorem c2WalkOdd_bounds (h t p₀ : ℕ) (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 2 * h + 1) :
    1 ≤ (c2WalkOdd h t p₀).1 ∧ (c2WalkOdd h t p₀).1 ≤ 2 * h + 1 := by
  induction t with
  | zero => exact ⟨hp1, hp2⟩
  | succ t ih => exact c2SuccPath_bounds ih.1 ih.2

theorem c2WalkOdd_inv (h t p₀ : ℕ) (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 2 * h + 1) :
    (c2WalkOdd h t p₀).1 + (2 * h + 1) * (c2WalkOdd h t p₀).2 = p₀ + t * (h + 1) := by
  induction t with
  | zero => simp [c2WalkOdd]
  | succ t ih =>
    have hb := c2WalkOdd_bounds h t p₀ hp1 hp2
    have hst := c2SuccPath_step_odd hb.1 hb.2
    simp only [c2WalkOdd]
    have hmul : (2 * h + 1) * ((c2WalkOdd h t p₀).2 + c2Bias h (c2SuccPath h (c2WalkOdd h t p₀).1)) =
        (2 * h + 1) * (c2WalkOdd h t p₀).2 + (2 * h + 1) * c2Bias h (c2SuccPath h (c2WalkOdd h t p₀).1) := by ring
    have ht : (t + 1) * (h + 1) = t * (h + 1) + (h + 1) := by ring
    omega

theorem c2WalkOdd_B_le (h t p₀ : ℕ) : (c2WalkOdd h t p₀).2 ≤ t := by
  induction t with
  | zero => simp [c2WalkOdd]
  | succ t ih =>
    simp only [c2WalkOdd]
    have : c2Bias h (c2SuccPath h (c2WalkOdd h t p₀).1) ≤ 1 := by unfold c2Bias; split_ifs <;> omega
    omega

def c2WalkAlt (h : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, p₀ => (p₀, 0)
  | t + 1, p₀ =>
    let r := c2WalkAlt h t p₀
    let p' := c2SuccPath h r.1
    (p', r.2 + c2EBias h p')

theorem c2WalkAlt_bounds (h t p₀ : ℕ) (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 2 * h + 1) :
    1 ≤ (c2WalkAlt h t p₀).1 ∧ (c2WalkAlt h t p₀).1 ≤ 2 * h + 1 := by
  induction t with
  | zero => exact ⟨hp1, hp2⟩
  | succ t ih => exact c2SuccPath_bounds ih.1 ih.2

theorem c2WalkAlt_inv (h t p₀ : ℕ) (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 2 * h + 1) :
    ((c2WalkAlt h t p₀).1 : ℤ) - ((2 * h + 1 : ℕ) : ℤ) * ((c2WalkAlt h t p₀).2 : ℤ) =
      (p₀ : ℤ) - (t : ℤ) * (h : ℤ) := by
  induction t with
  | zero => simp [c2WalkAlt]
  | succ t ih =>
    have hb := c2WalkAlt_bounds h t p₀ hp1 hp2
    have hst := c2SuccPath_step_alt hb.1 hb.2
    simp only [c2WalkAlt]; push_cast at ih hst ⊢; linarith

theorem c2WalkAlt_D_le (h t p₀ : ℕ) : (c2WalkAlt h t p₀).2 ≤ t := by
  induction t with
  | zero => simp [c2WalkAlt]
  | succ t ih =>
    simp only [c2WalkAlt]
    have : c2EBias h (c2SuccPath h (c2WalkAlt h t p₀).1) ≤ 1 := by unfold c2EBias; split_ifs <;> omega
    omega

theorem c2WalkOdd_add_k (h t p₀ : ℕ) (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 2 * h + 1) :
    c2WalkOdd h (t + (2 * h + 1)) p₀ = ((c2WalkOdd h t p₀).1, (c2WalkOdd h t p₀).2 + (h + 1)) := by
  have hi1 := c2WalkOdd_inv h t p₀ hp1 hp2
  have hi2 := c2WalkOdd_inv h (t + (2 * h + 1)) p₀ hp1 hp2
  have hb1 := c2WalkOdd_bounds h t p₀ hp1 hp2
  have hb2 := c2WalkOdd_bounds h (t + (2 * h + 1)) p₀ hp1 hp2
  have hdiff : ((c2WalkOdd h (t + (2 * h + 1)) p₀).1 : ℤ) - ((c2WalkOdd h t p₀).1 : ℤ) =
      ((2 * h + 1 : ℕ) : ℤ) * ((h + 1 : ℤ) + ((c2WalkOdd h t p₀).2 : ℤ) - ((c2WalkOdd h (t + (2 * h + 1)) p₀).2 : ℤ)) := by
    push_cast at hi1 hi2 ⊢; linarith
  have h1 : (c2WalkOdd h (t + (2 * h + 1)) p₀).1 = (c2WalkOdd h t p₀).1 := by
    set q : ℤ := (h + 1 : ℤ) + ((c2WalkOdd h t p₀).2 : ℤ) - ((c2WalkOdd h (t + (2 * h + 1)) p₀).2 : ℤ)
    by_cases hq : q = 0
    · rw [hq, mul_zero] at hdiff; omega
    · rcases lt_or_gt_of_ne hq with hn | hp <;> nlinarith
  have h2 : (c2WalkOdd h (t + (2 * h + 1)) p₀).2 = (c2WalkOdd h t p₀).2 + (h + 1) := by
    rw [h1, sub_self] at hdiff
    have hz := (mul_eq_zero.mp hdiff.symm).resolve_left (by omega)
    omega
  exact Prod.ext h1 h2

theorem c2WalkOdd_add_mul_k (h t w p₀ : ℕ) (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 2 * h + 1) :
    c2WalkOdd h (t + w * (2 * h + 1)) p₀ = ((c2WalkOdd h t p₀).1, (c2WalkOdd h t p₀).2 + w * (h + 1)) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have : t + (w + 1) * (2 * h + 1) = (t + w * (2 * h + 1)) + (2 * h + 1) := by ring
    rw [this, c2WalkOdd_add_k h _ p₀ hp1 hp2, ih]
    exact Prod.ext rfl (by ring)

theorem c2WalkAlt_add_k (h t p₀ : ℕ) (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 2 * h + 1) :
    c2WalkAlt h (t + (2 * h + 1)) p₀ = ((c2WalkAlt h t p₀).1, (c2WalkAlt h t p₀).2 + h) := by
  have hi1 := c2WalkAlt_inv h t p₀ hp1 hp2
  have hi2 := c2WalkAlt_inv h (t + (2 * h + 1)) p₀ hp1 hp2
  have hb1 := c2WalkAlt_bounds h t p₀ hp1 hp2
  have hb2 := c2WalkAlt_bounds h (t + (2 * h + 1)) p₀ hp1 hp2
  have hdiff : ((c2WalkAlt h (t + (2 * h + 1)) p₀).1 : ℤ) - ((c2WalkAlt h t p₀).1 : ℤ) =
      ((2 * h + 1 : ℕ) : ℤ) * (((c2WalkAlt h (t + (2 * h + 1)) p₀).2 : ℤ) - ((c2WalkAlt h t p₀).2 : ℤ) - (h : ℤ)) := by
    push_cast at hi1 hi2 ⊢; linarith
  have h1 : (c2WalkAlt h (t + (2 * h + 1)) p₀).1 = (c2WalkAlt h t p₀).1 := by
    set q : ℤ := ((c2WalkAlt h (t + (2 * h + 1)) p₀).2 : ℤ) - ((c2WalkAlt h t p₀).2 : ℤ) - (h : ℤ)
    push_cast at hdiff
    by_cases hq : q = 0
    · rw [hq, mul_zero] at hdiff; omega
    · rcases lt_or_gt_of_ne hq with hn | hp
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
  have h2 : (c2WalkAlt h (t + (2 * h + 1)) p₀).2 = (c2WalkAlt h t p₀).2 + h := by
    rw [h1, sub_self] at hdiff
    have hz := (mul_eq_zero.mp hdiff.symm).resolve_left (by omega)
    omega
  exact Prod.ext h1 h2

theorem c2WalkAlt_add_mul_k (h t w p₀ : ℕ) (hp1 : 1 ≤ p₀) (hp2 : p₀ ≤ 2 * h + 1) :
    c2WalkAlt h (t + w * (2 * h + 1)) p₀ = ((c2WalkAlt h t p₀).1, (c2WalkAlt h t p₀).2 + w * h) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have : t + (w + 1) * (2 * h + 1) = (t + w * (2 * h + 1)) + (2 * h + 1) := by ring
    rw [this, c2WalkAlt_add_k h _ p₀ hp1 hp2, ih]
    exact Prod.ext rfl (by ring)

/-! ### Closed-form hub partition and `c2SHub` identities -/

def c2TTerm (d ℓ : ℕ) : ℕ := if (d + ℓ) % 2 = 0 then 1 else 0
def c2K (d ℓ : ℕ) : ℕ := d + ℓ + c2TTerm d ℓ
def c2H (d ℓ : ℕ) : ℕ := (c2K d ℓ - 1) / 2
def c2SAll (d ℓ : ℕ) : ℕ := c2K d ℓ * (c2K d ℓ + 1) / 2 + d * (d + 1) / 2
def c2UseAlt (d ℓ : ℕ) : Bool := decide (d % 2 = 0 ∧ c2SAll d ℓ % 2 = 1)
def c2SStar (d ℓ : ℕ) : ℕ := if d % 2 = 0 ∨ c2SAll d ℓ % 2 = 1 then d + 2 else d + 3
def c2SHub (d ℓ i : ℕ) : ℕ :=
  if d = 1 then c2SAll d ℓ
  else if i = 0 then c2SAll d ℓ - (d - 1) * c2SStar d ℓ
  else c2SStar d ℓ
def c2InitHub (d ℓ i : ℕ) : ℕ :=
  if d = 1 then 0
  else if d % 2 = 0 ∨ c2SAll d ℓ % 2 = 1 then
    if 2 ≤ i ∧ i ≤ d then d + 1 - i else 0
  else
    if 3 ≤ i ∧ i ≤ d + 1 then d + 2 - i else 0

theorem c2K_odd (d ℓ : ℕ) : c2K d ℓ = 2 * c2H d ℓ + 1 := by
  have ho : c2K d ℓ % 2 = 1 := by unfold c2K c2TTerm; split_ifs <;> omega
  unfold c2H; omega

theorem c2K_ge_3 {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) : 3 ≤ c2K d ℓ := by
  unfold c2K c2TTerm; split_ifs <;> omega

theorem c2K_ge_d_add_1 {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) : d + 1 ≤ c2K d ℓ := by
  unfold c2K c2TTerm; split_ifs <;> omega

theorem c2K_ge_d_add_2 {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hodd : d % 2 = 1) (_heven : c2SAll d ℓ % 2 = 0) :
    d + 2 ≤ c2K d ℓ := by
  unfold c2K c2TTerm; split_ifs <;> omega

theorem c2InitHub_lt {d ℓ i : ℕ} (hd : 1 ≤ d) : c2InitHub d ℓ i < d := by
  unfold c2InitHub; split_ifs <;> omega

theorem c2SAll_eq_sum (d ℓ : ℕ) :
    c2SAll d ℓ = (∑ i ∈ Finset.Icc 1 (c2K d ℓ), i) + (∑ i ∈ Finset.Icc 1 d, i) := by
  unfold c2SAll
  have h1 := two_mul_sum_Icc_nat (c2K d ℓ)
  have h2 := two_mul_sum_Icc_nat d
  omega

theorem c2SHub_sum_eq {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (hi : ℕ) (hhi : hi < d) :
    (hi + 1) + ∑ a ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = hi), a = c2SHub d ℓ hi := by
  have hk_ge : d + 1 ≤ c2K d ℓ := c2K_ge_d_add_1 hℓ
  by_cases hd1 : d = 1
  · subst hd1
    have hhi0 : hi = 0 := by omega
    subst hhi0
    have hf : (Finset.Icc 1 (c2K 1 ℓ)).filter (fun a => c2InitHub 1 ℓ a = 0) = Finset.Icc 1 (c2K 1 ℓ) := by
      ext a; simp [c2InitHub]
    rw [hf]; simp only [c2SHub, ite_true]; rw [c2SAll_eq_sum]; simp; omega
  · have hd2 : 2 ≤ d := by omega
    by_cases hcond : d % 2 = 0 ∨ c2SAll d ℓ % 2 = 1
    · by_cases h0 : hi = 0
      · subst h0
        have hf : (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = 0) =
            insert 1 (Finset.Icc (d + 1) (c2K d ℓ)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, c2InitHub, hd1, ite_false, hcond, ite_true]
          constructor
          · intro ⟨_, hh⟩; split_ifs at hh <;> omega
          · rintro (rfl | ⟨_, _⟩) <;> exact ⟨by omega, by split_ifs <;> omega⟩
        rw [hf, Finset.sum_insert (by simp; omega)]
        unfold c2SHub c2SStar; simp only [hd1, ite_false, ite_true, hcond]
        have hpart : (∑ i ∈ Finset.Icc 1 (c2K d ℓ), i) = (∑ i ∈ Finset.Icc 1 d, i) + (∑ i ∈ Finset.Icc (d + 1) (c2K d ℓ), i) := by
          have hu : Finset.Icc 1 d ∪ Finset.Icc (d + 1) (c2K d ℓ) = Finset.Icc 1 (c2K d ℓ) := by
            ext x; simp; omega
          have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) (c2K d ℓ)) := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
          rw [← hu, Finset.sum_union hdisj]
        have h2d : 2 * ∑ i ∈ Finset.Icc 1 d, i = d * (d + 1) := two_mul_sum_Icc_nat d
        have hS := c2SAll_eq_sum d ℓ
        have hmul : (d - 1) * (d + 2) + 2 = d * (d + 1) := by
          zify [show 1 ≤ d by omega]; ring
        omega
      · have hf : (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = hi) = {d + 1 - hi} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, c2InitHub, hd1, ite_false, hcond, ite_true]
          constructor
          · intro ⟨_, hh⟩; split_ifs at hh <;> omega
          · rintro rfl; exact ⟨by omega, by split_ifs <;> omega⟩
        rw [hf, Finset.sum_singleton]; unfold c2SHub c2SStar; simp [hd1, h0, hcond]; omega
    · push Not at hcond
      have hk_ge2 : d + 2 ≤ c2K d ℓ := c2K_ge_d_add_2 hℓ (by omega) (by omega)
      have hcond' : ¬ (d % 2 = 0 ∨ c2SAll d ℓ % 2 = 1) := by omega
      by_cases h0 : hi = 0
      · subst h0
        have hf : (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = 0) =
            insert 1 (insert 2 (Finset.Icc (d + 2) (c2K d ℓ))) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, c2InitHub, hd1, ite_false, hcond']
          constructor
          · intro ⟨_, hh⟩; split_ifs at hh <;> omega
          · rintro (rfl | rfl | ⟨_, _⟩) <;> exact ⟨by omega, by split_ifs <;> omega⟩
        rw [hf, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega)]
        unfold c2SHub c2SStar; simp only [hd1, ite_false, ite_true, hcond']
        have hpart : (∑ i ∈ Finset.Icc 1 (c2K d ℓ), i) = (∑ i ∈ Finset.Icc 1 (d + 1), i) + (∑ i ∈ Finset.Icc (d + 2) (c2K d ℓ), i) := by
          have hu : Finset.Icc 1 (d + 1) ∪ Finset.Icc (d + 2) (c2K d ℓ) = Finset.Icc 1 (c2K d ℓ) := by
            ext x; simp; omega
          have hdisj : Disjoint (Finset.Icc 1 (d + 1)) (Finset.Icc (d + 2) (c2K d ℓ)) := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
          rw [← hu, Finset.sum_union hdisj]
        have h2d : 2 * ∑ i ∈ Finset.Icc 1 d, i = d * (d + 1) := two_mul_sum_Icc_nat d
        have h2d1 : 2 * ∑ i ∈ Finset.Icc 1 (d + 1), i = (d + 1) * (d + 2) := two_mul_sum_Icc_nat (d + 1)
        have hS := c2SAll_eq_sum d ℓ
        have hid : 2 * ((d - 1) * (d + 3) + 4) = d * (d + 1) + (d + 1) * (d + 2) := by
          zify [show 1 ≤ d by omega]; ring
        omega
      · have hf : (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = hi) = {d + 2 - hi} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, c2InitHub, hd1, ite_false, hcond']
          constructor
          · intro ⟨_, hh⟩; split_ifs at hh <;> omega
          · rintro rfl; exact ⟨by omega, by split_ifs <;> omega⟩
        rw [hf, Finset.sum_singleton]; unfold c2SHub c2SStar; simp [hd1, h0, hcond']; omega

theorem c2SHub_0_gt_star {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) :
    c2SStar d ℓ < c2SHub d ℓ 0 := by
  have h0 := c2SHub_sum_eq (by omega : 1 ≤ d) hℓ 0 (by omega)
  have hk_ge : d + 1 ≤ c2K d ℓ := c2K_ge_d_add_1 hℓ
  by_cases hcond : d % 2 = 0 ∨ c2SAll d ℓ % 2 = 1
  · have h1 : 1 ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = 0) := by
      simp [c2InitHub, show d ≠ 1 by omega, hcond]; omega
    have h2 : d + 1 ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = 0) := by
      simp [c2InitHub, show d ≠ 1 by omega, hcond]; omega
    have hsum_ge : 1 + (d + 1) ≤ ∑ a ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = 0), a := by
      calc 1 + (d + 1) = ∑ a ∈ ({1, d + 1} : Finset ℕ), a := by rw [Finset.sum_pair (by omega)]
        _ ≤ _ := Finset.sum_le_sum_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    unfold c2SStar; simp [hcond]; omega
  · push Not at hcond
    have hk_ge2 : d + 2 ≤ c2K d ℓ := c2K_ge_d_add_2 hℓ (by omega) (by omega)
    have hcond' : ¬ (d % 2 = 0 ∨ c2SAll d ℓ % 2 = 1) := by omega
    have h1 : 1 ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = 0) := by
      simp [c2InitHub, show d ≠ 1 by omega, hcond']; omega
    have h2 : d + 2 ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = 0) := by
      simp [c2InitHub, show d ≠ 1 by omega, hcond']; omega
    have hsum_ge : 1 + (d + 2) ≤ ∑ a ∈ (Finset.Icc 1 (c2K d ℓ)).filter (fun a => c2InitHub d ℓ a = 0), a := by
      calc 1 + (d + 2) = ∑ a ∈ ({1, d + 2} : Finset ℕ), a := by rw [Finset.sum_pair (by omega)]
        _ ≤ _ := Finset.sum_le_sum_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    unfold c2SStar; simp [hcond']; omega

theorem c2SHub_ge_d_add_2 {d ℓ hi : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (hhi : hi < d) :
    d + 2 ≤ c2SHub d ℓ hi := by
  by_cases hd1 : d = 1
  · subst hd1
    have hk3 := c2K_ge_3 (by omega : 1 ≤ 1) hℓ
    unfold c2SHub c2SAll; simp only [ite_true]
    have : 12 ≤ c2K 1 ℓ * (c2K 1 ℓ + 1) := by nlinarith
    omega
  · by_cases h0 : hi = 0
    · subst h0
      have hgt := c2SHub_0_gt_star (show 2 ≤ d by omega) hℓ
      have : d + 2 ≤ c2SStar d ℓ := by unfold c2SStar; split_ifs <;> omega
      omega
    · unfold c2SHub c2SStar; simp only [hd1, h0, ite_false]; split_ifs <;> omega

theorem c2SHub_0_add_star {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) :
    c2SHub d ℓ 0 + (d - 1) * c2SStar d ℓ = c2SAll d ℓ := by
  have hle : (d - 1) * c2SStar d ℓ ≤ c2SAll d ℓ := by
    have hS := c2SAll_eq_sum d ℓ
    have h1 := two_mul_sum_Icc_nat (c2K d ℓ)
    have h2 := two_mul_sum_Icc_nat d
    by_cases hcond : d % 2 = 0 ∨ c2SAll d ℓ % 2 = 1
    · have hid : (d - 1) * (d + 2) ≤ d * (d + 1) := by zify [show 1 ≤ d by omega]; nlinarith
      have hk_ge : d ≤ c2K d ℓ := by unfold c2K c2TTerm; split_ifs <;> omega
      have hkk : d * (d + 1) ≤ c2K d ℓ * (c2K d ℓ + 1) := Nat.mul_le_mul hk_ge (by omega)
      unfold c2SStar; simp only [hcond, ite_true]; nlinarith
    · push Not at hcond
      have hk_ge : d + 2 ≤ c2K d ℓ := c2K_ge_d_add_2 hℓ (by omega) (by omega)
      have hid : 2 * ((d - 1) * (d + 3)) ≤ (d + 2) * (d + 3) + d * (d + 1) := by
        zify [show 1 ≤ d by omega]; nlinarith
      have hkk : (d + 2) * (d + 3) ≤ c2K d ℓ * (c2K d ℓ + 1) := Nat.mul_le_mul hk_ge (by omega)
      unfold c2SStar; simp only [show ¬ (d % 2 = 0 ∨ c2SAll d ℓ % 2 = 1) by omega, ite_false]; nlinarith
  unfold c2SHub; simp only [show d ≠ 1 by omega, ite_false, ite_true]; omega

theorem c2SHub_parity_same {d ℓ hi : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) (hhi : hi < d) (hnotalt : c2UseAlt d ℓ = false) :
    c2SHub d ℓ hi % 2 = c2SHub d ℓ 0 % 2 := by
  by_cases h0 : hi = 0
  · subst h0; rfl
  · unfold c2SHub; simp only [show d ≠ 1 by omega, h0, ite_false, ite_true]
    by_cases hde : d % 2 = 0
    · have hsa : c2SAll d ℓ % 2 = 0 := by
        unfold c2UseAlt at hnotalt; simp [hde] at hnotalt; omega
      have hss : c2SStar d ℓ % 2 = 0 := by unfold c2SStar; simp [hde]
      have hadd := c2SHub_0_add_star (d := d) (ℓ := ℓ) hd hℓ
      have : ((d - 1) * c2SStar d ℓ) % 2 = 0 := by
        rw [Nat.mul_mod, hss]; simp
      omega
    · have hdo : d % 2 = 1 := by omega
      have hdm : (d - 1) % 2 = 0 := by omega
      have hadd := c2SHub_0_add_star (d := d) (ℓ := ℓ) hd hℓ
      have hmul : ((d - 1) * c2SStar d ℓ) % 2 = 0 := by rw [Nat.mul_mod, hdm]; simp
      by_cases hsa : c2SAll d ℓ % 2 = 1
      · have hss : c2SStar d ℓ % 2 = 1 := by unfold c2SStar; simp [hsa]; omega
        omega
      · have hsa0 : c2SAll d ℓ % 2 = 0 := by omega
        have hss : c2SStar d ℓ % 2 = 0 := by unfold c2SStar; simp [hde, hsa0]; omega
        omega

/-! ### Top-level parameter helpers and `C2Params` bundle -/

def c2R0 (tTerm : ℕ) : ℕ := if tTerm = 1 then 0 else 2
def c2P (useAlt : Bool) (k h u : ℕ) : ℕ := if useAlt = false then k * u + h + 1 else 2 * k * u - h
def c2StepCut (useAlt : Bool) (k u : ℕ) : ℕ := if useAlt = false then 2 * k * u + k + 1 else 4 * k * u - k + 1

theorem c2StepCut_eq_two_mul_P {useAlt : Bool} {k h u : ℕ} (hk : k = 2 * h + 1) (hu : 1 ≤ u) :
    c2StepCut useAlt k u = 2 * c2P useAlt k h u := by
  have hlt : h < 2 * k * u := by nlinarith
  have hlt2 : k ≤ 4 * k * u := by nlinarith
  unfold c2StepCut c2P
  cases useAlt <;> dsimp
  · subst hk; ring
  · zify [show k ≤ 4 * k * u by nlinarith, show h ≤ 2 * k * u by nlinarith]; subst hk; push_cast; ring

def c2LBaseOdd (k : ℕ) (S : ℕ) : ℕ :=
  let v := S % k
  if v < 2 then v + k else v

def c2LBaseAlt (k : ℕ) (endOdd : Bool) (S : ℕ) : ℕ :=
  let v := (S - if endOdd then 1 else 0) % k
  if v = 0 then k else v

theorem c2LBaseOdd_bounds {k S : ℕ} (hk : 3 ≤ k) :
    2 ≤ c2LBaseOdd k S ∧ c2LBaseOdd k S ≤ k + 1 := by
  unfold c2LBaseOdd; dsimp only; have := Nat.mod_lt S (by omega : 0 < k); split_ifs <;> omega

theorem c2LBaseAlt_bounds {k S : ℕ} {eo : Bool} (hk : 3 ≤ k) :
    1 ≤ c2LBaseAlt k eo S ∧ c2LBaseAlt k eo S ≤ k := by
  unfold c2LBaseAlt; dsimp only
  have := Nat.mod_lt (S - if eo then 1 else 0) (by omega : 0 < k)
  cases eo <;> simp at this ⊢ <;> split_ifs <;> omega

/-- Exact modular identity for `c2LBaseOdd`. -/
theorem c2_seg_odd_exact {k h S : ℕ} (hh : 1 ≤ h) (hk : k = 2 * h + 1) (_hS : 2 ≤ S) :
    let L := c2LBaseOdd k S
    let pEnd := (c2WalkOdd h (L - 1) k).1
    let B := (c2WalkOdd h (L - 1) k).2
    let cSeg : ℤ := ((S : ℤ) - 2 * (pEnd : ℤ) - 1) / (k : ℤ)
    (2 * (pEnd : ℤ) + 1 + cSeg * (k : ℤ) = (S : ℤ)) ∧
    ((k : ℤ) * (2 * (B : ℤ) - cSeg) - 2 * (L : ℤ) * ((h : ℤ) + 1) = (k : ℤ) - (S : ℤ)) ∧
    ((cSeg % 2 = 0) ↔ (S % 2 = 1)) := by
  dsimp only
  have hk3 : 3 ≤ k := by omega
  have hLb := c2LBaseOdd_bounds (S := S) hk3
  have hinv := c2WalkOdd_inv h (c2LBaseOdd k S - 1) k (show 1 ≤ k by omega) (le_of_eq hk)
  have hmod_L : (c2LBaseOdd k S : ℤ) % (k : ℤ) = (S : ℤ) % (k : ℤ) := by
    unfold c2LBaseOdd; dsimp only; split_ifs <;> simp [Int.natCast_emod]
  have h2inv : 2 * ((c2WalkOdd h (c2LBaseOdd k S - 1) k).1 : ℤ) + 2 * (k : ℤ) * ((c2WalkOdd h (c2LBaseOdd k S - 1) k).2 : ℤ) =
      2 * (k : ℤ) + ((c2LBaseOdd k S : ℤ) - 1) * ((k : ℤ) + 1) := by
    have hsub : ((c2LBaseOdd k S - 1 : ℕ) : ℤ) = (c2LBaseOdd k S : ℤ) - 1 := by omega
    have hinv_z : ((c2WalkOdd h (c2LBaseOdd k S - 1) k).1 : ℤ) + (k : ℤ) * ((c2WalkOdd h (c2LBaseOdd k S - 1) k).2 : ℤ) =
        (k : ℤ) + ((c2LBaseOdd k S : ℤ) - 1) * ((h : ℤ) + 1) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hinv
      rw [← hk] at this; push_cast at this; rw [hsub] at this; exact this
    have : 2 * ((h : ℤ) + 1) = (k : ℤ) + 1 := by omega
    nlinarith
  have hdvd : (k : ℤ) ∣ ((S : ℤ) - 2 * ((c2WalkOdd h (c2LBaseOdd k S - 1) k).1 : ℤ) - 1) := by
    have hdiff : (S : ℤ) - 2 * ((c2WalkOdd h (c2LBaseOdd k S - 1) k).1 : ℤ) - 1 =
        ((S : ℤ) - (c2LBaseOdd k S : ℤ)) + (k : ℤ) * (2 * ((c2WalkOdd h (c2LBaseOdd k S - 1) k).2 : ℤ) - (c2LBaseOdd k S : ℤ) - 1) := by
      linarith
    rw [hdiff]
    have h1 : (k : ℤ) ∣ (S : ℤ) - (c2LBaseOdd k S : ℤ) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_L.symm)
    exact dvd_add h1 (dvd_mul_right _ _)
  have hc_eq : ((S : ℤ) - 2 * ((c2WalkOdd h (c2LBaseOdd k S - 1) k).1 : ℤ) - 1) / (k : ℤ) * (k : ℤ) =
      (S : ℤ) - 2 * ((c2WalkOdd h (c2LBaseOdd k S - 1) k).1 : ℤ) - 1 :=
    Int.ediv_mul_cancel hdvd
  refine ⟨by linarith, by nlinarith [show 2 * ((h : ℤ) + 1) = (k : ℤ) + 1 by omega], ?_⟩
  have hpar_k : (k : ℤ) % 2 = 1 := by omega
  have hpar := congrArg (fun x : ℤ => x % 2) hc_eq
  rw [Int.mul_emod, hpar_k, mul_one, Int.emod_emod] at hpar
  constructor <;> intro hp <;> omega

/-- Exact modular identity for `c2LBaseAlt`. -/
theorem c2_seg_alt_exact {k h S : ℕ} {eo : Bool} (hh : 1 ≤ h) (hk : k = 2 * h + 1) (hS : 2 ≤ S) :
    let L := c2LBaseAlt k eo S
    let pEnd := (c2WalkAlt h L k).1
    let D := (c2WalkAlt h L k).2
    let ebit : ℤ := if eo then 1 else 0
    let cSeg : ℤ := ((S : ℤ) - 2 * (pEnd : ℤ) - ebit) / (k : ℤ)
    (2 * (pEnd : ℤ) + ebit + cSeg * (k : ℤ) = (S : ℤ)) ∧
    ((k : ℤ) * (cSeg + 2 * (D : ℤ)) = (S : ℤ) - ebit - 2 * (k : ℤ) + 2 * (L : ℤ) * (h : ℤ)) := by
  dsimp only
  have hk3 : 3 ≤ k := by omega
  have hinv := c2WalkAlt_inv h (c2LBaseAlt k eo S) k (show 1 ≤ k by omega) (le_of_eq hk)
  have hmod_L : (c2LBaseAlt k eo S : ℤ) % (k : ℤ) = ((S : ℤ) - (if eo then 1 else 0)) % (k : ℤ) := by
    unfold c2LBaseAlt; dsimp only
    cases eo
    · simp only [Bool.false_eq_true, ite_false, Nat.sub_zero, sub_zero]; split_ifs with h0
      · rw [show (S : ℤ) % (k : ℤ) = ((S % k : ℕ) : ℤ) from (Int.natCast_emod S k).symm, h0]; simp
      · rw [← Int.natCast_emod, Nat.mod_mod, Int.natCast_emod]
    · simp only [ite_true]; split_ifs with h0
      · rw [show ((S : ℤ) - 1) = ((S - 1 : ℕ) : ℤ) by omega, show ((S - 1 : ℕ) : ℤ) % (k : ℤ) = (((S - 1) % k : ℕ) : ℤ) from (Int.natCast_emod (S - 1) k).symm, h0]; simp
      · rw [show ((S : ℤ) - 1) = ((S - 1 : ℕ) : ℤ) by omega, ← Int.natCast_emod, Nat.mod_mod, Int.natCast_emod]
  have h2inv : 2 * ((c2WalkAlt h (c2LBaseAlt k eo S) k).1 : ℤ) - 2 * (k : ℤ) * ((c2WalkAlt h (c2LBaseAlt k eo S) k).2 : ℤ) =
      2 * (k : ℤ) - 2 * (c2LBaseAlt k eo S : ℤ) * (h : ℤ) := by
    rw [hk] at hinv ⊢; push_cast at hinv ⊢; linarith
  have hdvd : (k : ℤ) ∣ ((S : ℤ) - 2 * ((c2WalkAlt h (c2LBaseAlt k eo S) k).1 : ℤ) - (if eo then 1 else 0)) := by
    have hdiff : (S : ℤ) - 2 * ((c2WalkAlt h (c2LBaseAlt k eo S) k).1 : ℤ) - (if eo then 1 else 0) =
        ((S : ℤ) - (if eo then 1 else 0) - (c2LBaseAlt k eo S : ℤ)) +
        (k : ℤ) * ((c2LBaseAlt k eo S : ℤ) - 2 * ((c2WalkAlt h (c2LBaseAlt k eo S) k).2 : ℤ) - 2) := by
      have hk_h : 2 * (h : ℤ) = (k : ℤ) - 1 := by omega
      nlinarith
    rw [hdiff]
    have h1 : (k : ℤ) ∣ (S : ℤ) - (if eo then 1 else 0) - (c2LBaseAlt k eo S : ℤ) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_L.symm)
    exact dvd_add h1 (dvd_mul_right _ _)
  have hc_eq : ((S : ℤ) - 2 * ((c2WalkAlt h (c2LBaseAlt k eo S) k).1 : ℤ) - (if eo then 1 else 0)) / (k : ℤ) * (k : ℤ) =
      (S : ℤ) - 2 * ((c2WalkAlt h (c2LBaseAlt k eo S) k).1 : ℤ) - (if eo then 1 else 0) :=
    Int.ediv_mul_cancel hdvd
  exact ⟨by linarith, by linarith⟩

/-- Validated Case 2 parameters bundle passed to `CaseGeneralB` and `CaseGeneral`. -/
structure C2Params (c μ ℓ N : ℕ) where
  d : ℕ
  q : ℕ
  tTerm : ℕ
  k : ℕ
  h : ℕ
  useAlt : Bool
  u : ℕ
  n : ℕ
  delta : ℕ
  wStar : ℕ
  dw : ℕ
  LBase : ℕ → ℕ
  wOf : ℕ → ℕ
  cSeg : ℕ → ℤ
  hd_eq : d = μ - c
  hq_eq : q = c - 1
  hd_pos : 1 ≤ d
  hq_pos : 1 ≤ q
  ht_eq : tTerm = c2TTerm d ℓ
  hk_eq : k = c2K d ℓ
  hh_eq : h = c2H d ℓ
  huse_eq : useAlt = c2UseAlt d ℓ
  hu_ge : 6 ≤ u
  hdelta_ge : 2 ≤ delta
  hdw_ge : 2 ≤ dw
  hwStar_eq : wStar = 2 * q + d + dw + 10
  hwOf_eq : ∀ i < d, wOf i = if i + 1 < d then wStar else wStar - q - dw
  hL_lo : ∀ i < d, (if useAlt = false then 2 else 1) ≤ LBase i
  hL_hi : ∀ i < d, LBase i ≤ (if useAlt = false then k + 1 else k)
  hseg_id : ∀ i < d,
    let j := (i + 1) % d
    if useAlt = false then
      let pE := (c2WalkOdd h (LBase i - 1) k).1
      let B := (c2WalkOdd h (LBase i - 1) k).2
      (2 * (pE : ℤ) + 1 + cSeg i * (k : ℤ) = (c2SHub d ℓ j : ℤ)) ∧
      ((k : ℤ) * (2 * (B : ℤ) - cSeg i) - 2 * (LBase i : ℤ) * ((h : ℤ) + 1) = (k : ℤ) - (c2SHub d ℓ j : ℤ))
    else
      let pE := (c2WalkAlt h (LBase i) k).1
      let D := (c2WalkAlt h (LBase i) k).2
      let ebit : ℤ := if j = 0 then 1 else 0
      (2 * (pE : ℤ) + ebit + cSeg i * (k : ℤ) = (c2SHub d ℓ j : ℤ)) ∧
      ((k : ℤ) * (cSeg i + 2 * (D : ℤ)) = (c2SHub d ℓ j : ℤ) - ebit - 2 * (k : ℤ) + 2 * (LBase i : ℤ) * (h : ℤ))
  hn_parity : if useAlt = false then ((n : ℤ) + cSeg 0) % 2 = 0 else n % 2 = 1
  hn_seg : ∀ i < d,
    let j := (i + 1) % d
    let rHi := c2R0 tTerm + i * delta
    let rHj := c2R0 tTerm + j * delta
    let Li := LBase i + wOf i * k
    let qBonus : ℤ := if j = 0 then ((q * c2StepCut useAlt k u : ℕ) : ℤ) else 0
    if useAlt = false then
      (2 * (rHi : ℤ) + 2 * (Li : ℤ) * (u : ℤ) + 2 * ((c2WalkOdd h (Li - 1) k).2 : ℤ) - cSeg i + qBonus =
        (n : ℤ) + 2 * (rHj : ℤ))
    else
      (2 * (rHi : ℤ) + (4 * (Li : ℤ) + (if j = 0 then 2 else 0)) * (u : ℤ) -
        2 * ((c2WalkAlt h Li k).2 : ℤ) - cSeg i - 1 + qBonus =
        (n : ℤ) + 2 * (rHj : ℤ))
  hnoncoll : ∀ i j : ℕ, i < j → j < d →
    let P := c2P useAlt k h u
    let diff : ℤ := ((j - i) * delta : ℕ)
    if useAlt = false then
      diff % (P : ℤ) ≠ 0
    else
      diff % (P : ℤ) ≠ 0 ∧
      diff % (P : ℤ) ≠ (u : ℤ) % (P : ℤ) ∧
      diff % (P : ℤ) ≠ ((u : ℤ) - 1) % (P : ℤ) ∧
      diff % (P : ℤ) ≠ (-(u : ℤ)) % (P : ℤ) ∧
      diff % (P : ℤ) ≠ (1 - (u : ℤ)) % (P : ℤ)
  hn_sep : c2R0 tTerm + (d - 1) * delta + (wStar + 2) * c2P useAlt k h u + q * c2StepCut useAlt k u + 2 < n
  hN_le : N ≤ lauVertCount k n d

end FA1D
