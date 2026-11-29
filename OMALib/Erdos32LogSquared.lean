import Mathlib

/-
OMALib.Erdos32LogSquared — General reusable lemmas harvested from proofs/Erdos32.erdos_32.variants.log_squared.R1.H1.R1.H2.lean (family Erdos32). Sample decls: greedy_step, halving, solution, unc, unc_insert, unc_union.

Extracted from the merged file
proofs/Erdos32.erdos_32.variants.log_squared.R1.H1.R1.H2.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @ishaanzee, proofs/Erdos32.erdos_32.variants.log_squared.R1.H1.R1.H2.lean on https://github.com/lefttosolve2/open-math-agents/pull/4359
-/#

-- Step Erdos32.erdos_32.variants.log_squared.R1.H1.R1.H2: hypothesis H2 of reduction Erdos32.erdos_32.variants.log_squared.R1.H1.R1
-- Credit: @ishaanzee
-- Proof: greedy cover. By averaging some point hits a 1/(CL) fraction of the unhit targets, so
-- CL greedy picks halve them; 8L+1 rounds of halving cover all 2^(8L) targets with at most
-- (8L+1) C L <= 9 C L^2 points.

open Finset

namespace E32Aux

variable (U : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]

/-- The targets of `S` not hit by any point of `B`. -/
def unc (S B : Finset ℕ) : Finset ℕ := S.filter (fun n => ∀ a ∈ B, ¬ R n a)

/-- Averaging: some point of `U` hits at least a `1/K` fraction of `S`. -/
lemma greedy_step (K : ℕ) (hU : U.Nonempty) (S : Finset ℕ)
    (hcov : ∀ n ∈ S, U.card ≤ K * (U.filter (R n)).card) :
    ∃ a ∈ U, S.card ≤ K * (S.filter (fun n => R n a)).card := by
  by_contra h
  push_neg at h
  have hsum : ∑ a ∈ U, (S.filter (fun n => R n a)).card = ∑ n ∈ S, (U.filter (R n)).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := S)
      (r := fun a n => R n a)
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using this
  have h1 : K * ∑ a ∈ U, (S.filter (fun n => R n a)).card < U.card * S.card := by
    rw [Finset.mul_sum]
    calc ∑ a ∈ U, K * (S.filter (fun n => R n a)).card < ∑ _a ∈ U, S.card :=
          Finset.sum_lt_sum_of_nonempty hU (fun a ha => h a ha)
      _ = U.card * S.card := by rw [sum_const, smul_eq_mul]
  have h2 : U.card * S.card ≤ K * ∑ n ∈ S, (U.filter (R n)).card := by
    rw [Finset.mul_sum]
    calc U.card * S.card = ∑ _n ∈ S, U.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ S, K * (U.filter (R n)).card := Finset.sum_le_sum hcov
  rw [hsum] at h1
  omega

lemma unc_insert (S B : Finset ℕ) (a : ℕ) :
    unc R S (insert a B) = (unc R S B).filter (fun n => ¬ R n a) := by
  ext n
  simp only [unc, mem_filter, mem_insert, forall_eq_or_imp]
  tauto

/-- `K` greedy picks leave at most half of `S` unhit. -/
lemma halving (K : ℕ) (hK : 1 ≤ K) (hU : U.Nonempty) (S : Finset ℕ)
    (hcov : ∀ n ∈ S, U.card ≤ K * (U.filter (R n)).card) :
    ∃ B ⊆ U, B.card ≤ K ∧ 2 * (unc R S B).card ≤ S.card := by
  have key : ∀ i, ∃ B ⊆ U, B.card ≤ i ∧ (2 * (unc R S B).card ≤ S.card ∨
      i * S.card ≤ 2 * K * (S.card - (unc R S B).card)) := by
    intro i
    induction i with
    | zero => exact ⟨∅, empty_subset _, by simp, Or.inr (by simp)⟩
    | succ i ih =>
      obtain ⟨B, hBU, hBc, hB⟩ := ih
      rcases hB with hB | hB
      · exact ⟨B, hBU, by omega, Or.inl hB⟩
      · by_cases hhalf : 2 * (unc R S B).card ≤ S.card
        · exact ⟨B, hBU, by omega, Or.inl hhalf⟩
        · obtain ⟨a, haU, ha⟩ := greedy_step U R K hU (unc R S B)
            (fun n hn => hcov n (mem_filter.1 hn).1)
          refine ⟨insert a B, insert_subset haU hBU, (card_insert_le _ _).trans (by omega), Or.inr ?_⟩
          rw [unc_insert]
          have hsplit := card_filter_add_card_filter_not (s := unc R S B) (fun n => R n a)
          have hle : (unc R S B).card ≤ S.card := card_le_card (filter_subset _ _)
          have e : S.card - ((unc R S B).filter (fun n => ¬ R n a)).card =
              (S.card - (unc R S B).card) + ((unc R S B).filter (fun n => R n a)).card := by omega
          rw [e, mul_add, show (i + 1) * S.card = i * S.card + S.card by ring]
          push_neg at hhalf
          nlinarith [hB, ha, hhalf]
  obtain ⟨B, hBU, hBc, hB⟩ := key K
  refine ⟨B, hBU, hBc, ?_⟩
  rcases hB with hB | hB
  · exact hB
  · have hle : (unc R S B).card ≤ S.card := card_le_card (filter_subset _ _)
    have : K * S.card ≤ K * (2 * (S.card - (unc R S B).card)) := by nlinarith
    have := Nat.le_of_mul_le_mul_left this (by omega)
    omega

lemma unc_union (S B B' : Finset ℕ) : unc R S (B ∪ B') = unc R (unc R S B) B' := by
  ext n
  simp only [unc, mem_filter, mem_union]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨⟨hn, fun a ha => h a (Or.inl ha)⟩, fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨⟨hn, h1⟩, h2⟩
    exact ⟨hn, fun a ha => ha.elim (h1 a) (h2 a)⟩

end E32Aux
