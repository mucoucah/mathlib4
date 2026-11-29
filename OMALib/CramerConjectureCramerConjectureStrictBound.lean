import Mathlib

/-
OMALib.CramerConjectureCramerConjectureStrictBound — General reusable lemmas harvested from proofs/CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H1.lean (family CramerConjecture). Sample decls: L, key, log_gt, nth_eq, solution, table.

Extracted from the merged file
proofs/CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H1.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @dogaozden, proofs/CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H1.lean on https://github.com/lefttosolve2/open-math-agents/pull/71747
-/#

-- Step CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H1: hypothesis H1 of reduction CramerConjecture.cramer_conjecture.variants.strict_bound.R1
-- Credit: @dogaozden

/-- The first 51 primes. -/
def OMA.CraSB.L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
lemma OMA.CraSB.table : ∀ i < 51,
    Nat.Prime (OMA.CraSB.L.getD i 0) ∧ Nat.count Nat.Prime (OMA.CraSB.L.getD i 0) = i := by
  decide +kernel

lemma OMA.CraSB.nth_eq (i : ℕ) (hi : i < 51) :
    Nat.nth Nat.Prime i = OMA.CraSB.L.getD i 0 := by
  obtain ⟨h1, h2⟩ := OMA.CraSB.table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- If `e^k < p^4` then `k / 4 < log p`. -/
lemma OMA.CraSB.log_gt (p k : ℕ) (hp : 0 < p) (hk : 0 < k)
    (he : (2.7182818286 : ℝ) ^ k < (p : ℝ) ^ 4) : (k : ℝ) / 4 < Real.log p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.lt_log_iff_exp_lt hp0]
  have h4 : Real.exp ((k : ℝ) / 4) ^ 4 < (p : ℝ) ^ 4 := by
    calc Real.exp ((k : ℝ) / 4) ^ 4 = Real.exp 1 ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ < (2.7182818286 : ℝ) ^ k :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)
      _ < (p : ℝ) ^ 4 := he
  exact lt_of_pow_lt_pow_left₀ 4 hp0.le h4

/-- One index: the gap `q - p` is below `(k/4)^2 < (log p)^2`. -/
lemma OMA.CraSB.key {n : ℕ} (p q k : ℕ) (hpq : p < q ∧ 0 < p ∧ 0 < k) (hk : (q - p) * 16 ≤ k ^ 2)
    (he : (2.7182818286 : ℝ) ^ k < (p : ℝ) ^ 4)
    (hn : Nat.nth Nat.Prime n = p) (hn1 : Nat.nth Nat.Prime (n + 1) = q) :
    CramerConjecture.cramerRatio n < 1 := by
  obtain ⟨hpq, hp, hk0⟩ := hpq
  have hlog := OMA.CraSB.log_gt p k hp hk0 he
  have hk4 : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
  have hsq : ((k : ℝ) / 4) ^ 2 < Real.log p ^ 2 := pow_lt_pow_left₀ hlog hk4 (by norm_num)
  have hgap : ((q - p : ℕ) : ℝ) ≤ ((k : ℝ) / 4) ^ 2 := by
    have : (((q - p) * 16 : ℕ) : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this ⊢
    nlinarith
  have hpos : 0 < Real.log p ^ 2 := lt_of_le_of_lt (by positivity) hsq
  unfold CramerConjecture.cramerRatio primeGap
  rw [hn, hn1, div_lt_one hpos]
  exact lt_of_le_of_lt hgap hsq
