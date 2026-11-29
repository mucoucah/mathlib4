import Mathlib

/-
OMALib.Erdos967TwoThreeFive2 — General reusable lemmas harvested from proofs/Erdos967.erdos_967.variants.two_three_five.R1.H2.lean (family Erdos967). Sample decls: solution, val, vq, vs.

Extracted from the merged file
proofs/Erdos967.erdos_967.variants.two_three_five.R1.H2.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @JamesSlash, proofs/Erdos967.erdos_967.variants.two_three_five.R1.H2.lean on https://github.com/lefttosolve2/open-math-agents/pull/48690
-/#

/-!
# Step H2 of Erdos967.erdos_967.variants.two_three_five.R1

`log 2, log 3, log 5` are linearly independent over `ℚ` (unique factorisation). Let
`g₀ log 2 + g₁ log 3 + g₂ log 5 = 0` with `gᵢ ∈ ℚ`. Multiplying by the product `D` of the
denominators gives integers `nᵢ = gᵢ D` with `n₀ log 2 + n₁ log 3 + n₂ log 5 = 0`, hence
`2^n₀ 3^n₁ 5^n₂ = 1` in `ℚ`. Taking the `2`-, `3`- and `5`-adic valuations gives
`n₀ = n₁ = n₂ = 0`, so every `gᵢ = 0`.
-/

namespace OMA.P16Erdos967

theorem vq (p n : ℕ) [Fact p.Prime] (h : ¬ p ∣ n) : padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h, Nat.cast_zero]

theorem vs (p : ℕ) [hp : Fact p.Prime] : padicValRat p (p : ℚ) = 1 :=
  padicValRat.self hp.out.one_lt

theorem val (p : ℕ) [Fact p.Prime] (a b c : ℤ) :
    padicValRat p (((2 : ℕ) : ℚ) ^ a * ((3 : ℕ) : ℚ) ^ b * ((5 : ℕ) : ℚ) ^ c) =
      a * padicValRat p ((2 : ℕ) : ℚ) + b * padicValRat p ((3 : ℕ) : ℚ) +
        c * padicValRat p ((5 : ℕ) : ℚ) := by
  have h2 : ((2 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h3 : ((3 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h5 : ((5 : ℕ) : ℚ) ≠ 0 := by norm_num
  rw [padicValRat.mul (mul_ne_zero (zpow_ne_zero a h2) (zpow_ne_zero b h3)) (zpow_ne_zero c h5),
    padicValRat.mul (zpow_ne_zero a h2) (zpow_ne_zero b h3),
    padicValRat.zpow, padicValRat.zpow, padicValRat.zpow]

end OMA.P16Erdos967
