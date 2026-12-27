import CaseGeneralA
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith

namespace FA1D

/-! ### Case 2 (`c >= 2, mu > c, ell >= 1`): Star/Zigzag unified helpers and Branch A -/

def c2StarUseAlt (d ℓ : ℕ) : Bool := decide (d % 2 = 1 ∨ c2SAll d ℓ % 2 = 1)

def c2ZigZ (d r : ℕ) : ℕ := if r % 2 = 0 then 3 + r else d - r

def c2ZigInv (d i : ℕ) : ℕ :=
  if i ≤ d / 2 + (if d % 4 = 0 then 1 else 0) then i - 3 else d - i

def c2StarInitHub (d ℓ i : ℕ) : ℕ :=
  if c2StarUseAlt d ℓ = true ∨ d ≤ 2 then 0
  else if i = d + 1 then 2
  else if i % 2 = 1 ∧ 3 ≤ i ∧ i ≤ d - 1 ∧ c2ZigInv d i + 1 < d / 2 - 1 then
    c2ZigZ d (c2ZigInv d i + 1) - 1
  else 0

def c2StarSHubEven (d j : ℕ) : ℕ :=
  if j % 2 = 1 then j + 1
  else if j = 2 then d + 4
  else if c2ZigInv d (j + 1) % 2 = 1 then d + 2 else d + 4

def c2StarSHub (d ℓ j : ℕ) : ℕ :=
  if c2StarUseAlt d ℓ = true then
    if j = 0 then 1 + c2K d ℓ * (c2K d ℓ + 1) / 2 else j + 1
  else
    if j = 0 then c2SAll d ℓ - ∑ m ∈ Finset.Ico 1 d, c2StarSHubEven d m
    else c2StarSHubEven d j

def c2StarOddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      c2StarOddPart ((n + 1) / 2)
    else n + 1
termination_by x => x

theorem c2StarOddPart_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ c2StarOddPart d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => omega
    | succ n =>
      unfold c2StarOddPart
      split_ifs with he
      · exact ih ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by omega)) (by omega)
      · omega

theorem c2StarOddPart_odd {d : ℕ} (hd : 1 ≤ d) : c2StarOddPart d % 2 = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => omega
    | succ n =>
      unfold c2StarOddPart
      split_ifs with he
      · exact ih ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by omega)) (by omega)
      · omega

theorem c2StarOddPart_dvd (d : ℕ) : c2StarOddPart d ∣ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simp [c2StarOddPart]
    | succ n =>
      unfold c2StarOddPart
      split_ifs with he
      · have h1 := ih ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by omega))
        exact dvd_trans h1 ⟨2, by omega⟩
      · exact dvd_refl _

theorem c2StarOddPart_eq_pow_mul (d : ℕ) : ∃ e : ℕ, d = 2 ^ e * c2StarOddPart d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => exact ⟨0, by simp [c2StarOddPart]⟩
    | succ n =>
      unfold c2StarOddPart
      split_ifs with he
      · obtain ⟨e, heq⟩ := ih ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by omega))
        exact ⟨e + 1, by
          rw [pow_succ]
          calc n + 1 = 2 * ((n + 1) / 2) := by omega
            _ = 2 * (2 ^ e * c2StarOddPart ((n + 1) / 2)) := by conv_lhs => rw [heq]
            _ = 2 ^ e * 2 * c2StarOddPart ((n + 1) / 2) := by ring⟩
      · exact ⟨0, by simp⟩

theorem c2StarOddPart_le_half {d : ℕ} (hd : 2 ≤ d) (he : d % 2 = 0) :
    c2StarOddPart d ≤ d / 2 := by
  cases d with
  | zero => omega
  | succ n =>
    unfold c2StarOddPart
    rw [ite_eq_left he]
    exact Nat.le_of_dvd (by omega) (c2StarOddPart_dvd ((n + 1) / 2))

def c2StarProdEx3 (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.erase 3, p

theorem c2StarProdEx3_pos (d : ℕ) : 1 ≤ c2StarProdEx3 d := by
  unfold c2StarProdEx3
  exact Finset.one_le_prod (fun p hp =>
    Nat.Prime.one_le (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)))

theorem c2StarProdEx3_three_mul_le {d : ℕ} (hd : 3 ≤ d) (h3 : 3 ∣ d) :
    3 * c2StarProdEx3 d ≤ d := by
  have hmem : 3 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, by omega⟩
  have hprod : 3 * c2StarProdEx3 d = ∏ p ∈ d.primeFactors, p := by
    unfold c2StarProdEx3
    exact Finset.mul_prod_erase d.primeFactors (fun p => p) hmem
  rw [hprod]
  exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd d)

theorem not_three_dvd_c2StarProdEx3 (d : ℕ) : ¬ 3 ∣ c2StarProdEx3 d := by
  unfold c2StarProdEx3
  intro h3
  have hex : ∃ q ∈ d.primeFactors.erase 3, 3 ∣ q := by
    generalize hs : d.primeFactors.erase 3 = s at h3 ⊢
    clear hs
    induction s using Finset.induction_on with
    | empty => simp at h3
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx] at h3
      rcases (show Nat.Prime 3 by decide).dvd_mul.mp h3 with h1 | h2
      · exact ⟨x, Finset.mem_insert_self _ _, h1⟩
      · obtain ⟨q, hq, h3q⟩ := ih h2
        exact ⟨q, Finset.mem_insert_of_mem hq, h3q⟩
  obtain ⟨q, hq, h3q⟩ := hex
  have hqp : q = 3 :=
    ((Nat.prime_dvd_prime_iff_eq (by decide)
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))).mp h3q).symm
  exact (Finset.mem_erase.mp hq).1 hqp

def c2StarEb (isW3 : Bool) (S : ℕ) : ℕ := if isW3 then 1 - S % 2 else S % 2
def c2StarUe (isW3 : Bool) : ℕ := if isW3 then 1 else 0
def c2StarTargetS (isW3 : Bool) (S : ℕ) : ℕ := S + c2StarEb isW3 S - c2StarUe isW3

def c2StarLbAlt (k : ℕ) (isW3 : Bool) (S : ℕ) : ℕ :=
  let t := c2StarTargetS isW3 S
  let v := t % k
  if v = 0 then k else v

def c2StarAVal (k : ℕ) (isW3 : Bool) (S : ℕ) : ℤ :=
  2 * (c2StarLbAlt k isW3 S : ℤ) - (c2StarEb isW3 S : ℤ) + (c2StarUe isW3 : ℤ)

theorem c2StarSHub_alt_sum {d ℓ : ℕ} (hd : 1 ≤ d) (halt : c2StarUseAlt d ℓ = true) :
    ∑ j ∈ Finset.range d, c2StarSHub d ℓ j = c2SAll d ℓ := by
  rw [show Finset.range d = insert 0 (Finset.Ico 1 d) by ext x; simp; omega, Finset.sum_insert (by simp)]
  have hrest : ∑ x ∈ Finset.Ico 1 d, c2StarSHub d ℓ x = ∑ x ∈ Finset.Ico 1 d, (x + 1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [c2StarSHub, halt, ite_true, show x ≠ 0 by simp at hx; omega, ite_false]
  rw [hrest]
  have h1 : ∑ x ∈ Finset.Ico 1 d, (x + 1) = ∑ i ∈ Finset.Icc 2 d, i := by
    refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx; simp at hx ⊢; omega
    · intro a _ b _ h; omega
    · intro y hy; simp at hy; exact ⟨y - 1, by simp; omega, by omega⟩
    · intro _ _; rfl
  have hcc : 1 + ∑ i ∈ Finset.Icc 2 d, i = ∑ i ∈ Finset.Icc 1 d, i := by
    rw [show Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) by ext x; simp; omega, Finset.sum_insert (by simp)]
  have hS := c2SAll_eq_sum d ℓ
  have h2k := two_mul_sum_Icc_nat (c2K d ℓ)
  simp only [c2StarSHub, halt, ite_true]; omega

theorem c2StarA0_sum_parity {d ℓ : ℕ} (hd : 1 ≤ d) (halt : c2StarUseAlt d ℓ = true) :
    (∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)) % 2 =
    (c2SAll d ℓ : ℤ) % 2 := by
  have hterm : ∀ j, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j) % 2 =
      (c2StarSHub d ℓ j : ℤ) % 2 := by
    intro j; unfold c2StarAVal c2StarEb c2StarUe
    by_cases h0 : j = 0 <;> simp [h0]; omega
  have hsum_mod : ∀ s : Finset ℕ,
      (∑ j ∈ s, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)) % 2 =
      (∑ j ∈ s, (c2StarSHub d ℓ j : ℤ)) % 2 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; have := hterm x; omega
  rw [hsum_mod]
  have htot := c2StarSHub_alt_sum hd halt
  congr 1; exact_mod_cast htot

theorem c2StarA_flip_diff {d k j : ℕ} (hk : d + 1 ≤ k) (hj2 : 2 ≤ j) (hjd : j < d) (hje : j % 2 = 0) :
    c2StarAVal k true (j + 1) = c2StarAVal k false (j + 1) - 2 := by
  have h1 : c2StarTargetS true (j + 1) = j := by unfold c2StarTargetS c2StarEb c2StarUe; simp; omega
  have h2 : c2StarTargetS false (j + 1) = j + 2 := by unfold c2StarTargetS c2StarEb c2StarUe; simp; omega
  have hl1 : c2StarLbAlt k true (j + 1) = j := by
    unfold c2StarLbAlt; dsimp only; rw [h1, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
  have hl2 : c2StarLbAlt k false (j + 1) = j + 2 := by
    unfold c2StarLbAlt; dsimp only; rw [h2]
    by_cases hlt : j + 2 < k
    · rw [Nat.mod_eq_of_lt hlt, ite_eq_right (by omega)]
    · have heq : j + 2 = k := by omega
      rw [heq, Nat.mod_self, ite_eq_left rfl]
  unfold c2StarAVal; rw [hl1, hl2]; unfold c2StarEb c2StarUe; simp; omega

theorem c2StarA_sum_flips {d ℓ b : ℕ} (_hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (halt : c2StarUseAlt d ℓ = true)
    (hb : 2 * b < d) :
    (∑ j ∈ Finset.range d,
      c2StarAVal (c2K d ℓ) (decide (j = 0 ∨ (2 ≤ j ∧ j ≤ 2 * b ∧ j % 2 = 0))) (c2StarSHub d ℓ j)) =
    (∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)) - 2 * (b : ℤ) := by
  have hk_ge : d + 1 ≤ c2K d ℓ := c2K_ge_d_add_1 hℓ
  let F := (Finset.Icc 1 b).image (fun t => 2 * t)
  have hF_sub : F ⊆ Finset.range d := by
    intro x hx; simp only [F, Finset.mem_image, Finset.mem_Icc] at hx
    rcases hx with ⟨t, ⟨_, _⟩, rfl⟩; simp; omega
  have hF_card : F.card = b := by
    rw [Finset.card_image_of_injective _ (fun a c h => by omega), Nat.card_Icc]; omega
  have hdiff : ∀ j ∈ Finset.range d,
      c2StarAVal (c2K d ℓ) (decide (j = 0 ∨ (2 ≤ j ∧ j ≤ 2 * b ∧ j % 2 = 0))) (c2StarSHub d ℓ j) -
      c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j) =
      if j ∈ F then (-2 : ℤ) else 0 := by
    intro j hj
    have hjd : j < d := Finset.mem_range.mp hj
    by_cases hmem : j ∈ F
    · rw [ite_eq_left hmem]
      simp only [F, Finset.mem_image, Finset.mem_Icc] at hmem
      rcases hmem with ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have h0 : 2 * t ≠ 0 := by omega
      have hcond : 2 ≤ 2 * t ∧ 2 * t ≤ 2 * b ∧ (2 * t) % 2 = 0 := by omega
      have hdec : decide (2 * t = 0 ∨ (2 ≤ 2 * t ∧ 2 * t ≤ 2 * b ∧ (2 * t) % 2 = 0)) = true :=
        decide_eq_true (Or.inr hcond)
      have hdec0 : decide (2 * t = 0) = false := decide_eq_false h0
      rw [hdec, hdec0]
      simp only [c2StarSHub, halt, ite_true, h0, ite_false]
      have hf := c2StarA_flip_diff hk_ge hcond.1 hjd hcond.2.2
      omega
    · rw [ite_eq_right hmem]
      have hnot : ¬ (2 ≤ j ∧ j ≤ 2 * b ∧ j % 2 = 0) := by
        intro ⟨h1, h2, h3⟩; apply hmem
        simp only [F, Finset.mem_image, Finset.mem_Icc]
        exact ⟨j / 2, ⟨by omega, by omega⟩, by omega⟩
      simp [hnot]
  have hsum := Finset.sum_congr rfl hdiff
  have hflt : (Finset.range d).filter (fun x => x ∈ F) = F := by
    ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hF_sub h, h⟩⟩
  rw [Finset.sum_sub_distrib, Finset.sum_ite, hflt, Finset.sum_const, Finset.sum_const, hF_card] at hsum
  simp only [nsmul_eq_mul, smul_zero, add_zero] at hsum
  linarith

def c2StarBFlips (d ℓ : ℕ) : ℕ :=
  if c2StarUseAlt d ℓ = false then 0
  else if d % 2 = 0 then
    let do_ := c2StarOddPart d
    let A0 := (∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)).toNat
    ((A0 - 1) * ((do_ + 1) / 2)) % do_
  else if 3 ∣ d ∧ c2StarSHub d ℓ 0 % 2 = 1 then c2StarProdEx3 d
  else 0

def c2StarIsW3 (d ℓ j : ℕ) : Bool :=
  if c2StarUseAlt d ℓ = false then true
  else decide (j = 0 ∨ (2 ≤ j ∧ j ≤ 2 * c2StarBFlips d ℓ ∧ j % 2 = 0))

theorem c2StarBFlips_bound {d ℓ : ℕ} (hd : 1 ≤ d) (halt : c2StarUseAlt d ℓ = true) :
    2 * c2StarBFlips d ℓ < d := by
  unfold c2StarBFlips
  simp only [halt, Bool.true_eq_false, ite_false]
  split_ifs with he h3
  · have hpos := c2StarOddPart_pos hd
    have hle := c2StarOddPart_le_half (by omega) he
    have hlt := Nat.mod_lt (((∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)).toNat - 1) *
      ((c2StarOddPart d + 1) / 2)) hpos
    omega
  · have h3d : 3 ≤ d := Nat.le_of_dvd (by omega) h3.1
    have hle := c2StarProdEx3_three_mul_le h3d h3.1
    have hpos := c2StarProdEx3_pos d
    omega
  · omega

theorem c2StarA0_pos {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    1 ≤ ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j) := by
  have hk3 : 3 ≤ c2K d ℓ := c2K_ge_3 hd hℓ
  have hge : ∀ j ∈ Finset.range d, 1 ≤ c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j) := by
    intro j _; unfold c2StarAVal c2StarLbAlt c2StarEb c2StarUe; dsimp only
    by_cases h0 : j = 0 <;> simp [h0] <;> split_ifs <;> omega
  have h0m : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
  have hsum_ge := Finset.add_sum_erase (Finset.range d)
    (fun j => c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)) h0m
  have her : 0 ≤ ∑ j ∈ (Finset.range d).erase 0,
      c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j) :=
    Finset.sum_nonneg (s := (Finset.range d).erase 0) (fun j hj => by linarith [hge j (Finset.mem_of_mem_erase hj)])
  linarith [hge 0 h0m]

theorem c2StarA_pos_and_joint_coprime {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (halt : c2StarUseAlt d ℓ = true) :
    let A := ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (c2StarIsW3 d ℓ j) (c2StarSHub d ℓ j)
    1 ≤ A ∧ ∀ p ∈ d.primeFactors, ¬ ((p : ℤ) ∣ (2 * c2K d ℓ : ℕ) ∧ (p : ℤ) ∣ A) := by
  have hk3 : 3 ≤ c2K d ℓ := c2K_ge_3 hd hℓ
  have hb_lt := c2StarBFlips_bound hd halt
  have hpos_each : ∀ j ∈ Finset.range d, 1 ≤ c2StarAVal (c2K d ℓ) (c2StarIsW3 d ℓ j) (c2StarSHub d ℓ j) := by
    intro j _; unfold c2StarAVal c2StarLbAlt c2StarEb c2StarUe; dsimp only
    cases c2StarIsW3 d ℓ j <;> simp <;> split_ifs <;> omega
  have hApos : 1 ≤ ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (c2StarIsW3 d ℓ j) (c2StarSHub d ℓ j) := by
    have h0m : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
    have hs := Finset.add_sum_erase (Finset.range d)
      (fun j => c2StarAVal (c2K d ℓ) (c2StarIsW3 d ℓ j) (c2StarSHub d ℓ j)) h0m
    have he : 0 ≤ ∑ j ∈ (Finset.range d).erase 0,
        c2StarAVal (c2K d ℓ) (c2StarIsW3 d ℓ j) (c2StarSHub d ℓ j) :=
      Finset.sum_nonneg (fun j hj => by linarith [hpos_each j (Finset.mem_of_mem_erase hj)])
    linarith [hpos_each 0 h0m]
  have hAeq : (∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (c2StarIsW3 d ℓ j) (c2StarSHub d ℓ j)) =
      (∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)) -
      2 * (c2StarBFlips d ℓ : ℤ) := by
    have h := c2StarA_sum_flips hd hℓ halt hb_lt
    have heq_sum : ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (c2StarIsW3 d ℓ j) (c2StarSHub d ℓ j) =
        ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0 ∨ (2 ≤ j ∧ j ≤ 2 * c2StarBFlips d ℓ ∧ j % 2 = 0))) (c2StarSHub d ℓ j) :=
      Finset.sum_congr rfl fun j _ => by unfold c2StarIsW3; simp [halt]
    rw [heq_sum, h]
  refine ⟨hApos, ?_⟩
  intro p hpm ⟨hpk, hpA⟩
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpm
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hpm
  by_cases hde : d % 2 = 0
  · have hsa : c2SAll d ℓ % 2 = 1 := by
      unfold c2StarUseAlt at halt; simp [hde] at halt; exact halt
    have hA0_par := c2StarA0_sum_parity hd halt
    have hA_odd : (∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (c2StarIsW3 d ℓ j) (c2StarSHub d ℓ j)) % 2 = 1 := by
      rw [hAeq]; omega
    by_cases hp2 : p = 2
    · subst hp2; omega
    · have hdo_pos : 1 ≤ c2StarOddPart d := c2StarOddPart_pos hd
      have hdo_odd : c2StarOddPart d % 2 = 1 := c2StarOddPart_odd hd
      have hp_do : p ∣ c2StarOddPart d := by
        obtain ⟨e, heq⟩ := c2StarOddPart_eq_pow_mul d
        rw [heq] at hpd
        rcases hp.dvd_mul.mp hpd with h2 | ho
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h2)) hp2
        · exact ho
      set A0z := ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)
      have hA0_ge1 : 1 ≤ A0z := c2StarA0_pos hd hℓ
      have hb_eq : c2StarBFlips d ℓ = ((A0z.toNat - 1) * ((c2StarOddPart d + 1) / 2)) % c2StarOddPart d := by
        unfold c2StarBFlips; simp [halt, hde, A0z]
      have hmod_do : (2 * (c2StarBFlips d ℓ : ℤ)) % (c2StarOddPart d : ℤ) = (A0z - 1) % (c2StarOddPart d : ℤ) := by
        rw [hb_eq, Int.mul_emod, Int.natCast_emod, Int.emod_emod, ← Int.mul_emod]
        set inv2 := (c2StarOddPart d + 1) / 2
        have h2inv : 2 * (inv2 : ℤ) = (c2StarOddPart d : ℤ) + 1 := by omega
        have hsub : ((A0z.toNat - 1 : ℕ) : ℤ) = A0z - 1 := by omega
        rw [Nat.cast_mul, hsub]
        have heq_id : 2 * ((A0z - 1) * (inv2 : ℤ)) = (A0z - 1) + (A0z - 1) * (c2StarOddPart d : ℤ) := by
          calc 2 * ((A0z - 1) * (inv2 : ℤ)) = (A0z - 1) * (2 * (inv2 : ℤ)) := by ring
            _ = (A0z - 1) * ((c2StarOddPart d : ℤ) + 1) := by rw [h2inv]
            _ = (A0z - 1) + (A0z - 1) * (c2StarOddPart d : ℤ) := by ring
        rw [heq_id, Int.add_mul_emod_self_right]
      have hA_dvd_do : (c2StarOddPart d : ℤ) ∣ (A0z - 2 * (c2StarBFlips d ℓ : ℤ) - 1) := by
        rw [show A0z - 2 * (c2StarBFlips d ℓ : ℤ) - 1 = (A0z - 1) - 2 * (c2StarBFlips d ℓ : ℤ) by ring]
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_do, sub_self, Int.zero_emod])
      have hp_dvd_1 : (p : ℤ) ∣ 1 := by
        have hp_d1 := dvd_trans (Int.natCast_dvd_natCast.mpr hp_do) hA_dvd_do
        rw [hAeq] at hpA
        exact (dvd_add_right hp_d1).mp (by convert hpA using 1; ring)
      exact absurd (Int.natCast_dvd_natCast.mp hp_dvd_1) hp.not_dvd_one
  · have hdo : d % 2 = 1 := by omega
    have hpk_k : (p : ℤ) ∣ (c2K d ℓ : ℤ) := by
      have hp2k : p ∣ 2 * c2K d ℓ := Int.natCast_dvd_natCast.mp hpk
      refine Int.natCast_dvd_natCast.mpr ((hp.dvd_mul.mp hp2k).resolve_left ?_)
      intro h2
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2
      subst hp2
      have := Nat.mod_eq_zero_of_dvd hpd; omega
    have hS_sum := c2StarSHub_alt_sum hd halt
    have hA0_mod : (2 * ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)) % (p : ℤ) =
        (-1 - 2 * ((c2StarSHub d ℓ 0 % 2 : ℕ) : ℤ)) % (p : ℤ) := by
      have hstep : ∀ j ∈ Finset.range d,
          (c2K d ℓ : ℤ) ∣ (c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j) -
            (2 * (c2StarSHub d ℓ j : ℤ) + (c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) : ℤ) -
             (c2StarUe (decide (j = 0)) : ℤ))) := by
        intro j _
        unfold c2StarAVal c2StarLbAlt c2StarTargetS; dsimp only
        set S := c2StarSHub d ℓ j
        set eb := c2StarEb (decide (j = 0)) S
        set ue := c2StarUe (decide (j = 0))
        have hlm : ((if (S + eb - ue) % c2K d ℓ = 0 then c2K d ℓ else (S + eb - ue) % c2K d ℓ : ℕ) : ℤ) % (c2K d ℓ : ℤ) =
            ((S + eb - ue : ℕ) : ℤ) % (c2K d ℓ : ℤ) := by
          split_ifs with h0
          · rw [Int.emod_self, ← Int.natCast_emod, h0, Nat.cast_zero]
          · rw [← Int.natCast_emod, Nat.mod_mod, Int.natCast_emod]
        have heq_t : ((S + eb - ue : ℕ) : ℤ) = (S : ℤ) + (eb : ℤ) - (ue : ℤ) := by
          have : ue ≤ S := by
            by_cases h0 : j = 0
            · subst h0; dsimp only [ue, S]; simp only [decide_true, c2StarUe, c2StarSHub, halt, ite_true]; omega
            · dsimp only [ue]; simp only [decide_eq_false h0, c2StarUe, Bool.false_eq_true, ite_false]; omega
          omega
        rw [heq_t] at hlm
        have hdvd_L : (c2K d ℓ : ℤ) ∣
            (((if (S + eb - ue) % c2K d ℓ = 0 then c2K d ℓ else (S + eb - ue) % c2K d ℓ : ℕ) : ℤ) -
             ((S : ℤ) + (eb : ℤ) - (ue : ℤ))) :=
          Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hlm)
        have hlin : (2 * ((if (S + eb - ue) % c2K d ℓ = 0 then c2K d ℓ else (S + eb - ue) % c2K d ℓ : ℕ) : ℤ) - (eb : ℤ) + (ue : ℤ)) -
            (2 * (S : ℤ) + (eb : ℤ) - (ue : ℤ)) =
            2 * (((if (S + eb - ue) % c2K d ℓ = 0 then c2K d ℓ else (S + eb - ue) % c2K d ℓ : ℕ) : ℤ) -
                 ((S : ℤ) + (eb : ℤ) - (ue : ℤ))) := by ring
        rw [hlin]; exact dvd_mul_of_dvd_right hdvd_L 2
      have hsum_dvd : (p : ℤ) ∣
          ((∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)) -
           ∑ j ∈ Finset.range d, (2 * (c2StarSHub d ℓ j : ℤ) + (c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) : ℤ) -
             (c2StarUe (decide (j = 0)) : ℤ))) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun j hj => dvd_trans hpk_k (hstep j hj)
      have heb_sum : 2 * (∑ j ∈ Finset.Ico 1 d, (c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) : ℤ)) = (d : ℤ) - 1 := by
        have hrest : ∑ j ∈ Finset.Ico 1 d, c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) = (d - 1) / 2 := by
          have h1 : ∀ j ∈ Finset.Ico 1 d, c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) = (j + 1) % 2 := by
            intro j hj; simp [c2StarEb, c2StarSHub, halt, show j ≠ 0 by simp at hj; omega]
          rw [Finset.sum_congr rfl h1]
          have h2 : ∑ j ∈ Finset.Ico 1 d, (j + 1) % 2 = ((Finset.Ico 1 d).filter (fun j => (j + 1) % 2 = 1)).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_congr rfl fun j _ => by
              rcases Nat.mod_two_eq_zero_or_one (j + 1) with hm | hm <;> simp [hm]
          rw [h2]
          have himg : (Finset.Ico 1 d).filter (fun j => (j + 1) % 2 = 1) =
              (Finset.Icc 1 ((d - 1) / 2)).image (fun t => 2 * t) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
            constructor
            · intro ⟨⟨_, _⟩, _⟩; exact ⟨x / 2, ⟨by omega, by omega⟩, by omega⟩
            · rintro ⟨t, ⟨_, _⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
          rw [himg, Finset.card_image_of_injective _ (fun a b h => by omega), Nat.card_Icc]; omega
        have : (∑ j ∈ Finset.Ico 1 d, (c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) : ℤ)) = (((d - 1) / 2 : ℕ) : ℤ) := by
          exact_mod_cast hrest
        omega
      have hrhs_eq : 2 * ∑ j ∈ Finset.range d,
          (2 * (c2StarSHub d ℓ j : ℤ) + (c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) : ℤ) -
           (c2StarUe (decide (j = 0)) : ℤ)) =
          4 * (c2SAll d ℓ : ℤ) + (d : ℤ) - 1 - 2 * ((c2StarSHub d ℓ 0 % 2 : ℕ) : ℤ) := by
        have hsplit : ∑ j ∈ Finset.range d,
            (2 * (c2StarSHub d ℓ j : ℤ) + (c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) : ℤ) -
             (c2StarUe (decide (j = 0)) : ℤ)) =
            2 * (∑ j ∈ Finset.range d, (c2StarSHub d ℓ j : ℤ)) +
            ((c2StarEb true (c2StarSHub d ℓ 0) : ℤ) - (c2StarUe true : ℤ) +
             ∑ j ∈ Finset.Ico 1 d, (c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) : ℤ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : ∑ j ∈ Finset.range d, (c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) : ℤ) =
              (c2StarEb true (c2StarSHub d ℓ 0) : ℤ) +
              ∑ j ∈ Finset.Ico 1 d, (c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) : ℤ) := by
            rw [show Finset.range d = insert 0 (Finset.Ico 1 d) by ext x; simp; omega, Finset.sum_insert (by simp)]
            simp
          have h2 : ∑ j ∈ Finset.range d, (c2StarUe (decide (j = 0)) : ℤ) = (c2StarUe true : ℤ) := by
            rw [show Finset.range d = insert 0 (Finset.Ico 1 d) by ext x; simp; omega, Finset.sum_insert (by simp)]
            have hz : ∑ j ∈ Finset.Ico 1 d, (c2StarUe (decide (j = 0)) : ℤ) = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [c2StarUe, show j ≠ 0 by simp at hj; omega]
            rw [hz]; simp
          linarith
        rw [hsplit, show ∑ j ∈ Finset.range d, (c2StarSHub d ℓ j : ℤ) = (c2SAll d ℓ : ℤ) by exact_mod_cast hS_sum]
        have h0_eb : (c2StarEb true (c2StarSHub d ℓ 0) : ℤ) - (c2StarUe true : ℤ) =
            -((c2StarSHub d ℓ 0 % 2 : ℕ) : ℤ) := by unfold c2StarEb c2StarUe; simp; omega
        linarith
      have h4S : (p : ℤ) ∣ 4 * (c2SAll d ℓ : ℤ) := by
        have h2sz : 2 * (c2SAll d ℓ : ℤ) = (c2K d ℓ : ℤ) * ((c2K d ℓ : ℤ) + 1) + (d : ℤ) * ((d : ℤ) + 1) := by
          have h1 := two_mul_sum_Icc_nat (c2K d ℓ)
          have h2 := two_mul_sum_Icc_nat d
          have h3 := c2SAll_eq_sum d ℓ
          have hnat : 2 * c2SAll d ℓ = c2K d ℓ * (c2K d ℓ + 1) + d * (d + 1) := by omega
          exact_mod_cast hnat
        have hdvd2 : (p : ℤ) ∣ 2 * (c2SAll d ℓ : ℤ) := by
          rw [h2sz]
          exact dvd_add (dvd_mul_of_dvd_left hpk_k _) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpd) _)
        exact (show 4 * (c2SAll d ℓ : ℤ) = 2 * (2 * (c2SAll d ℓ : ℤ)) by ring) ▸ dvd_mul_of_dvd_right hdvd2 2
      have htot_dvd : (p : ℤ) ∣
          ((2 * ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)) -
           (-1 - 2 * ((c2StarSHub d ℓ 0 % 2 : ℕ) : ℤ))) := by
        have hlin : (2 * ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)) -
            (-1 - 2 * ((c2StarSHub d ℓ 0 % 2 : ℕ) : ℤ)) =
            2 * ((∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j)) -
                 ∑ j ∈ Finset.range d, (2 * (c2StarSHub d ℓ j : ℤ) + (c2StarEb (decide (j = 0)) (c2StarSHub d ℓ j) : ℤ) -
                   (c2StarUe (decide (j = 0)) : ℤ))) +
            (4 * (c2SAll d ℓ : ℤ) + (d : ℤ)) := by linarith
        rw [hlin]
        exact dvd_add (dvd_mul_of_dvd_right hsum_dvd 2) (dvd_add h4S (Int.natCast_dvd_natCast.mpr hpd))
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd htot_dvd)
    by_cases h3c : 3 ∣ d ∧ c2StarSHub d ℓ 0 % 2 = 1
    · have hb_eq : c2StarBFlips d ℓ = c2StarProdEx3 d := by unfold c2StarBFlips; simp [halt, hdo, h3c]
      have h2A := dvd_mul_of_dvd_right hpA 2
      rw [hAeq, hb_eq] at h2A
      have hmod : (2 * ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j) -
          4 * (c2StarProdEx3 d : ℤ)) % (p : ℤ) = 0 := by
        have := Int.emod_eq_zero_of_dvd h2A
        rwa [show 2 * (∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j) -
          2 * (c2StarProdEx3 d : ℤ)) =
          2 * ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j) -
          4 * (c2StarProdEx3 d : ℤ) by ring] at this
      rw [Int.sub_emod, hA0_mod, h3c.2] at hmod
      have hfin : (p : ℤ) ∣ (-3 - 4 * (c2StarProdEx3 d : ℤ)) := by
        apply Int.dvd_of_emod_eq_zero
        have : ((-1 - 2 * ((1 : ℕ) : ℤ)) % (p : ℤ) - (4 * (c2StarProdEx3 d : ℤ)) % (p : ℤ)) % (p : ℤ) =
            (-3 - 4 * (c2StarProdEx3 d : ℤ)) % (p : ℤ) := by rw [← Int.sub_emod]; norm_num
        linarith
      by_cases hp3 : p = 3
      · subst hp3
        have : (3 : ℤ) ∣ 4 * (c2StarProdEx3 d : ℤ) := by
          have hd_sum : (3 : ℤ) ∣ (-(-3 - 4 * (c2StarProdEx3 d : ℤ)) + (-3)) :=
            dvd_add (Int.dvd_neg.mpr hfin) (by norm_num : (3 : ℤ) ∣ -3)
          rwa [show -(-3 - 4 * (c2StarProdEx3 d : ℤ)) + (-3) = 4 * (c2StarProdEx3 d : ℤ) by ring] at hd_sum
        have h3b : 3 ∣ 4 * c2StarProdEx3 d := Int.natCast_dvd_natCast.mp (by exact_mod_cast this)
        exact not_three_dvd_c2StarProdEx3 d (((show Nat.Prime 3 by decide).dvd_mul.mp h3b).resolve_left (by decide))
      · have hpb : (p : ℤ) ∣ 4 * (c2StarProdEx3 d : ℤ) :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hp3, hpm⟩))) 4
        have hp3d : (p : ℤ) ∣ 3 := by
          have hsum_d : (p : ℤ) ∣ ((-3 - 4 * (c2StarProdEx3 d : ℤ)) + 4 * (c2StarProdEx3 d : ℤ)) :=
            dvd_add hfin hpb
          have heq_n3 : (-3 - 4 * (c2StarProdEx3 d : ℤ)) + 4 * (c2StarProdEx3 d : ℤ) = -3 := by ring
          rw [heq_n3] at hsum_d
          exact Int.dvd_neg.mp hsum_d
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.natCast_dvd_natCast.mp hp3d))
    · have hb_eq : c2StarBFlips d ℓ = 0 := by unfold c2StarBFlips; simp [halt, hdo, h3c]
      rw [hAeq, hb_eq] at hpA
      have h2A : (p : ℤ) ∣ 2 * ∑ j ∈ Finset.range d, c2StarAVal (c2K d ℓ) (decide (j = 0)) (c2StarSHub d ℓ j) :=
        dvd_mul_of_dvd_right (by simpa using hpA) 2
      have hmod0 : (-1 - 2 * ((c2StarSHub d ℓ 0 % 2 : ℕ) : ℤ)) % (p : ℤ) = 0 := by
        rw [← hA0_mod]; exact Int.emod_eq_zero_of_dvd h2A
      have hdvd_c : (p : ℤ) ∣ 1 + 2 * ((c2StarSHub d ℓ 0 % 2 : ℕ) : ℤ) :=
        Int.dvd_neg.mp (Int.dvd_of_emod_eq_zero (by convert hmod0 using 1; ring))
      by_cases hs1 : c2StarSHub d ℓ 0 % 2 = 1
      · rw [hs1] at hdvd_c
        have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
          (Int.natCast_dvd_natCast.mp (by norm_num at hdvd_c; exact hdvd_c))
        exact h3c ⟨hp3 ▸ hpd, hs1⟩
      · have hs0 : c2StarSHub d ℓ 0 % 2 = 0 := by omega
        rw [hs0] at hdvd_c
        exact absurd (Int.natCast_dvd_natCast.mp (by norm_num at hdvd_c; exact hdvd_c)) hp.not_dvd_one

/-! ### Unified `C2StarParams` bundle -/

structure C2StarParams (c μ ℓ N : ℕ) where
  d : ℕ
  q : ℕ
  tTerm : ℕ
  k : ℕ
  h : ℕ
  useAlt : Bool
  u : ℕ
  n : ℕ
  wStar : ℕ
  dw : ℕ
  isW3 : ℕ → Bool
  LBase : ℕ → ℕ
  wOf : ℕ → ℕ
  cSeg : ℕ → ℤ
  rH : ℕ → ℕ
  hd_eq : d = μ - c
  hq_eq : q = c - 1
  hd_pos : 1 ≤ d
  hq_pos : 1 ≤ q
  ht_eq : tTerm = c2TTerm d ℓ
  hk_eq : k = c2K d ℓ
  hh_eq : h = c2H d ℓ
  huse_eq : useAlt = c2StarUseAlt d ℓ
  hu_ge : 6 ≤ u
  hdw_ge : 2 ≤ dw
  hwStar_eq : wStar = 2 * q + 2 * dw + 3 * d + 20
  hwOf_eq : ∀ i < d, wOf i =
    if d = 1 then wStar + dw - q
    else if i = 0 then wStar + dw
    else if i + 1 = d then wStar - q
    else wStar
  hisW3_0 : isW3 0 = true
  hisW3_all_odd : useAlt = false → ∀ j < d, isW3 j = true
  hL_lo : ∀ i < d, (if useAlt = false then 2 else 1) ≤ LBase i
  hL_hi : ∀ i < d, LBase i ≤ (if useAlt = false then k + 1 else k)
  hseg_id : ∀ i < d,
    let j := (i + 1) % d
    let S := c2StarSHub d ℓ j
    if useAlt = false then
      let pE := (c2WalkOdd h (LBase i - 1) k).1
      let B := (c2WalkOdd h (LBase i - 1) k).2
      (2 * (pE : ℤ) + 1 + cSeg i * (k : ℤ) = (S : ℤ)) ∧
      ((k : ℤ) * (2 * (B : ℤ) - cSeg i) - 2 * (LBase i : ℤ) * ((h : ℤ) + 1) = (k : ℤ) - (S : ℤ)) ∧
      (cSeg i % 2 = 1)
    else
      let eb := c2StarEb (isW3 j) S
      let ue := c2StarUe (isW3 j)
      let pE := (c2WalkAlt h (LBase i) k).1
      let D := (c2WalkAlt h (LBase i) k).2
      (2 * (pE : ℤ) - (eb : ℤ) + (ue : ℤ) + cSeg i * (k : ℤ) = (S : ℤ)) ∧
      ((k : ℤ) * (cSeg i + 2 * (D : ℤ)) = (S : ℤ) + (eb : ℤ) - (ue : ℤ) - 2 * (k : ℤ) + 2 * (LBase i : ℤ) * (h : ℤ)) ∧
      (cSeg i % 2 = 0)
  hn_odd : n % 2 = 1
  hrH_0 : rH 0 = c2R0 tTerm
  hrH_ge2 : ∀ i, 1 ≤ i → i < d → 2 ≤ rH i
  hn_seg : ∀ i < d,
    let j := (i + 1) % d
    let S := c2StarSHub d ℓ j
    let Li := LBase i + wOf i * k
    let qBonus : ℤ := if j = 0 then ((q * c2StepCut useAlt k u : ℕ) : ℤ) else 0
    if useAlt = false then
      (2 * (rH i : ℤ) + 2 * (Li : ℤ) * (u : ℤ) + 2 * ((c2WalkOdd h (Li - 1) k).2 : ℤ) - cSeg i + qBonus =
        (n : ℤ) + 2 * (rH j : ℤ))
    else
      let eb := c2StarEb (isW3 j) S
      let ue := c2StarUe (isW3 j)
      (2 * (rH i : ℤ) + (4 * (Li : ℤ) - 2 * (eb : ℤ) + 2 * (ue : ℤ)) * (u : ℤ) -
        2 * ((c2WalkAlt h Li k).2 : ℤ) - cSeg i - 1 + qBonus =
        (n : ℤ) + 2 * (rH j : ℤ))
  hnoncoll : ∀ i j : ℕ, i < j → j < d →
    let P := c2P useAlt k h u
    let diff : ℤ := (rH j : ℤ) - (rH i : ℤ)
    if useAlt = false then
      diff % (P : ℤ) ≠ 0
    else
      diff % (P : ℤ) ≠ 0 ∧
      diff % (P : ℤ) ≠ (u : ℤ) % (P : ℤ) ∧
      diff % (P : ℤ) ≠ ((u : ℤ) - 1) % (P : ℤ) ∧
      diff % (P : ℤ) ≠ (-(u : ℤ)) % (P : ℤ) ∧
      diff % (P : ℤ) ≠ (1 - (u : ℤ)) % (P : ℤ)
  hn_sep : ∀ i < d, rH i + (wStar + dw + 2) * c2P useAlt k h u + q * c2StepCut useAlt k u + 2 < n
  hN_le : N ≤ lauVertCount k n d

/-! ### Branch A existence theorem (`d % 2 = 1 ∨ S_all % 2 = 1`) -/

theorem c2Star_seg_alt_props {k h S : ℕ} {isW3 : Bool}
    (hh : 1 ≤ h) (hk : k = 2 * h + 1) (hS2 : 2 ≤ S) :
    let eb := c2StarEb isW3 S
    let ue := c2StarUe isW3
    let L := c2StarLbAlt k isW3 S
    let pE := (c2WalkAlt h L k).1
    let D := (c2WalkAlt h L k).2
    let cs : ℤ := ((c2StarTargetS isW3 S : ℤ) - 2 * (pE : ℤ)) / (k : ℤ)
    (1 ≤ L ∧ L ≤ k) ∧
    (2 * (pE : ℤ) - (eb : ℤ) + (ue : ℤ) + cs * (k : ℤ) = (S : ℤ)) ∧
    ((k : ℤ) * (cs + 2 * (D : ℤ)) = (S : ℤ) + (eb : ℤ) - (ue : ℤ) - 2 * (k : ℤ) + 2 * (L : ℤ) * (h : ℤ)) ∧
    (cs % 2 = 0) := by
  dsimp only
  have hk3 : 3 ≤ k := by omega
  have ht2 : 2 ≤ c2StarTargetS isW3 S ∨ c2StarTargetS isW3 S = 0 := by
    unfold c2StarTargetS c2StarEb c2StarUe; cases isW3 <;> simp <;> omega
  have ht_pos : 2 ≤ c2StarTargetS isW3 S := by
    unfold c2StarTargetS c2StarEb c2StarUe; cases isW3 <;> simp <;> omega
  have hL_eq : c2StarLbAlt k isW3 S = c2LBaseAlt k false (c2StarTargetS isW3 S) := rfl
  have hLb : 1 ≤ c2StarLbAlt k isW3 S ∧ c2StarLbAlt k isW3 S ≤ k := by
    rw [hL_eq]; exact c2LBaseAlt_bounds hk3
  have hex := c2_seg_alt_exact (eo := false) hh hk ht_pos
  simp only [Bool.false_eq_true, ite_false, sub_zero, add_zero] at hex
  have ht_z : (c2StarTargetS isW3 S : ℤ) = (S : ℤ) + (c2StarEb isW3 S : ℤ) - (c2StarUe isW3 : ℤ) := by
    unfold c2StarTargetS c2StarEb c2StarUe; cases isW3 <;> simp; omega
  have ht_even : c2StarTargetS isW3 S % 2 = 0 := by
    unfold c2StarTargetS c2StarEb c2StarUe; cases isW3 <;> (simp; omega)
  have hcs_even : ((c2StarTargetS isW3 S : ℤ) - 2 * ((c2WalkAlt h (c2StarLbAlt k isW3 S) k).1 : ℤ)) / (k : ℤ) % 2 = 0 := by
    have hpar := congrArg (fun x : ℤ => x % 2) hex.1
    rw [show (c2StarLbAlt k isW3 S) = c2LBaseAlt k false (c2StarTargetS isW3 S) from rfl]
    have hk_p : (k : ℤ) % 2 = 1 := by omega
    have htz_e : (c2StarTargetS isW3 S : ℤ) % 2 = 0 := by exact_mod_cast ht_even
    rw [Int.add_emod, Int.mul_emod, Int.mul_emod _ (k : ℤ), hk_p, htz_e] at hpar
    omega
  dsimp only [c2StarLbAlt, c2LBaseAlt] at hex ⊢
  simp only [Bool.false_eq_true, ite_false, Nat.sub_zero] at hex
  exact ⟨hLb, by linarith [hex.1, ht_z], by linarith [hex.2, ht_z], hcs_even⟩


end FA1D
