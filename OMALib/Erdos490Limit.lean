import Mathlib.NumberTheory.Chebyshev

/-
OMALib.Erdos490Limit — General reusable lemmas harvested from proofs/Erdos490.erdos_490.variants.limit.R1.H3.lean (family Erdos490). Sample decls: card_mul_log_le, harmonic_le_one_add_log, solution, sum_log_Icc, sum_log_div_le.

Extracted from the merged file
proofs/Erdos490.erdos_490.variants.limit.R1.H3.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @minimumnz, proofs/Erdos490.erdos_490.variants.limit.R1.H3.lean on https://github.com/lefttosolve2/open-math-agents/pull/16463
-/#

open Finset Filter ArithmeticFunction

namespace Erdos490H3

private lemma sum_log_Icc (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring

private lemma sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ (n : ℝ) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    sum_log_Icc]
  have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k => (n : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) hmem
    exact hle.trans hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hlog := Real.log_le_log (by positivity) hterm
  rw [Real.log_div (by positivity) hfac_pos.ne', Real.log_pow, Real.log_exp] at hlog
  exact hlog

private lemma harmonic_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
    linarith

private lemma card_mul_log_le {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 n) (h1 : 1 ∈ S)
    (hdiv : ∀ m ∈ S, ∀ d : ℕ, d ∣ m → d ≠ 0 → d ∈ S) :
    (S.card : ℝ) * Real.log (n : ℝ) ≤
      (Real.log 4 + 5) * (n : ℝ) * ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
  have hdiff : (S.card : ℝ) * Real.log (n : ℝ) - ∑ m ∈ S, Real.log (m : ℝ) ≤ (n : ℝ) := by
    have heq : (S.card : ℝ) * Real.log (n : ℝ) - ∑ m ∈ S, Real.log (m : ℝ) =
        ∑ m ∈ S, (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    calc ∑ m ∈ S, (Real.log (n : ℝ) - Real.log (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 n, (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro m hm _
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
          have : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmn)
          linarith
      _ ≤ (n : ℝ) := sum_log_div_le n (by omega)
  have hsum_log : ∑ m ∈ S, Real.log (m : ℝ) ≤
      (Real.log 4 + 4) * (n : ℝ) * ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
    have hvm : ∑ m ∈ S, Real.log (m : ℝ) = ∑ m ∈ S, ∑ k ∈ m.divisors, Λ k := by
      apply Finset.sum_congr rfl
      intro m _
      exact (ArithmeticFunction.vonMangoldt_sum).symm
    rw [hvm, Finset.sum_sigma']
    let φ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1 / x.2, x.2⟩
    have hφ_sub : (S.sigma (fun m => m.divisors)).image φ ⊆
        S.sigma (fun d => Finset.Ioc 0 (n / d)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
      rcases hx with ⟨hmS, ⟨hkd, hm0⟩⟩
      have hk0 : x.2 ≠ 0 := fun h => hm0 (by simpa [h] using hkd)
      have hq_dvd : x.1 / x.2 ∣ x.1 := Nat.div_dvd_of_dvd hkd
      have hq0 : x.1 / x.2 ≠ 0 := by
        intro hq
        have := Nat.div_mul_cancel hkd
        rw [hq, zero_mul] at this
        exact hm0 this.symm
      have hqS : x.1 / x.2 ∈ S := hdiv x.1 hmS (x.1 / x.2) hq_dvd hq0
      have hm_le : x.1 ≤ n := (Finset.mem_Icc.mp (hsub hmS)).2
      have hk_le : x.2 ≤ n / (x.1 / x.2) := by
        rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq0)]
        rw [mul_comm, Nat.div_mul_cancel hkd]
        exact hm_le
      exact Finset.mem_sigma.mpr ⟨hqS, Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hk0, hk_le⟩⟩
    have hφ_inj : Set.InjOn φ (S.sigma (fun m => m.divisors) : Set (Σ _ : ℕ, ℕ)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hx hy
      have h2 : x.2 = y.2 := congrArg Sigma.snd hxy
      have h1 : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.fst hxy
      have h1' : x.1 = y.1 := by
        rw [← Nat.div_mul_cancel hx.2.1, ← Nat.div_mul_cancel hy.2.1, h1, h2]
      exact Sigma.ext h1' (heq_of_eq h2)
    have hle_sig : ∑ x ∈ S.sigma (fun m => m.divisors), Λ x.2 ≤
        ∑ y ∈ S.sigma (fun d => Finset.Ioc 0 (n / d)), Λ y.2 := by
      calc ∑ x ∈ S.sigma (fun m => m.divisors), Λ x.2
          = ∑ y ∈ (S.sigma (fun m => m.divisors)).image φ, Λ y.2 :=
            (Finset.sum_image (f := fun y : (Σ _ : ℕ, ℕ) => Λ y.2) hφ_inj).symm
        _ ≤ ∑ y ∈ S.sigma (fun d => Finset.Ioc 0 (n / d)), Λ y.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hφ_sub
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    refine hle_sig.trans ?_
    rw [Finset.sum_sigma]
    calc ∑ d ∈ S, ∑ k ∈ Finset.Ioc 0 (n / d), Λ k
        ≤ ∑ d ∈ S, (Real.log 4 + 4) * ((n : ℝ) / (d : ℝ)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd_pos : 0 < d := (Finset.mem_Icc.mp (hsub hd)).1
          have hfloor : ⌊(n : ℝ) / (d : ℝ)⌋₊ = n / d := by
            rw [Nat.floor_eq_iff (by positivity)]
            have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
            constructor
            · rw [le_div_iff₀ hd_posR]
              exact_mod_cast Nat.div_mul_le_self n d
            · rw [div_lt_iff₀ hd_posR]
              have h1 : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
              have h2 : n % d < d := Nat.mod_lt n hd_pos
              have h3 : n < (n / d + 1) * d := by nlinarith
              exact_mod_cast h3
          have hpsi : ∑ k ∈ Finset.Ioc 0 (n / d), Λ k = Chebyshev.psi ((n : ℝ) / (d : ℝ)) := by
            rw [Chebyshev.psi, hfloor]
          rw [hpsi]
          exact Chebyshev.psi_le_const_mul_self (by positivity)
      _ = (Real.log 4 + 4) * (n : ℝ) * ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
  have hone_le : (1 : ℝ) ≤ ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
    have := Finset.single_le_sum (f := fun d : ℕ => (1 : ℝ) / (d : ℝ))
      (fun d _ => by positivity) h1
    simpa using this
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

end Erdos490H3
