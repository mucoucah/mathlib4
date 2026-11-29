import Mathlib

/-
OMALib.Erdos366Weaker2 — General reusable lemmas harvested from proofs/Erdos366.erdos_366.variants.weaker.R2.H1.R1.H2.lean (family Erdos366). Sample decls: HasCubes, leftCubes, solution, splitPowers.

Extracted from the merged file
proofs/Erdos366.erdos_366.variants.weaker.R2.H1.R1.H2.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @Genbox, proofs/Erdos366.erdos_366.variants.weaker.R2.H1.R1.H2.lean on https://github.com/lefttosolve2/open-math-agents/pull/42530
-/#

namespace CubicFactorization

def HasCubes (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ^ 3 ∣ n

theorem splitPowers (n : ℕ) (hn : 0 < n) (hnf : HasCubes n) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Squarefree b ∧ Squarefree c ∧
      Nat.Coprime b c ∧ n = a^3 * b^4 * c^5 := by
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨1, 1, 1, by decide, by decide, by decide, by simp, by simp, by simp, by simp⟩
  | prime_pow_mul v p k hp hpv hk ih =>
    have hv : 0 < v := by
      by_contra! h
      have hd : p ∣ v := by simp [Nat.eq_zero_of_le_zero h]
      exact hpv hd
    have hp3 : p^3 ∣ p^k := by
      have hd : p ∣ p^k * v := dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _
      have hcop : (p^3).Coprime v := (hp.coprime_iff_not_dvd.mpr hpv).pow_left 3
      exact hcop.dvd_of_dvd_mul_right (hnf p hp hd)
    have hk3 : 3 ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hp3
    have hfv : HasCubes v := by
      intro q hq hqv
      have hneq : q ≠ p := by
        intro h
        exact hpv (h ▸ hqv)
      have hcop : (q^3).Coprime (p^k) :=
        ((Nat.coprime_primes hq hp).mpr hneq).pow 3 k
      exact hcop.dvd_of_dvd_mul_left (hnf q hq (dvd_mul_of_dvd_right hqv _))
    obtain ⟨a, b, c, ha, hb, hc, hbfree, hcfree, hbc, hvabc⟩ := ih hv hfv
    have hbv : b ∣ v := by
      rw [hvabc]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _
    have hcv : c ∣ v := by
      rw [hvabc]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
    have hpb := hp.coprime_iff_not_dvd.mpr (fun h => hpv (h.trans hbv))
    have hpc := hp.coprime_iff_not_dvd.mpr (fun h => hpv (h.trans hcv))
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hr with h | h | h
    · refine ⟨p^(k/3)*a, b, c, Nat.mul_pos (pow_pos hp.pos _) ha, hb, hc,
        hbfree, hcfree, hbc, ?_⟩
      have he : k = k/3*3 := by omega
      calc
        p^k * v = p^(k/3*3) * (a^3*b^4*c^5) := by rw [← he, ← hvabc]
        _ = (p^(k/3)*a)^3*b^4*c^5 := by
          rw [show p^(k/3*3) = (p^(k/3))^3 from pow_mul _ _ _]
          ring
    · let j := k/3-1
      have he : k = j*3+4 := by dsimp [j]; omega
      refine ⟨p^j*a, p*b, c, Nat.mul_pos (pow_pos hp.pos _) ha, Nat.mul_pos hp.pos hb, hc,
        (Nat.squarefree_mul hpb).mpr ⟨hp.squarefree, hbfree⟩, hcfree, hpc.mul_left hbc, ?_⟩
      calc
        p^k * v = p^(j*3+4) * (a^3*b^4*c^5) := by rw [← he, ← hvabc]
        _ = (p^j*a)^3*(p*b)^4*c^5 := by
          rw [pow_add, show p^(j*3) = (p^j)^3 from pow_mul _ _ _]
          ring
    · let j := k/3-1
      have he : k = j*3+5 := by dsimp [j]; omega
      refine ⟨p^j*a, b, p*c, Nat.mul_pos (pow_pos hp.pos _) ha, hb, Nat.mul_pos hp.pos hc,
        hbfree, (Nat.squarefree_mul hpc).mpr ⟨hp.squarefree, hcfree⟩, hpb.symm.mul_right hbc, ?_⟩
      calc
        p^k * v = p^(j*3+5) * (a^3*b^4*c^5) := by rw [← he, ← hvabc]
        _ = (p^j*a)^3*b^4*(p*c)^5 := by
          rw [pow_add, show p^(j*3) = (p^j)^3 from pow_mul _ _ _]
          ring

theorem leftCubes (K u x y : ℕ) (hc : Nat.Coprime x y) (he : x*y = K*u^3)
    (hu : ∀ p : ℕ, p.Prime → p ∣ K → p ∣ u) : HasCubes x := by
  intro p hp hpx
  have hpy : ¬ p ∣ y := by
    intro h
    have hd := Nat.dvd_gcd hpx h
    rw [hc.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hpU : p ∣ u := by
    have hxy : p ∣ x*y := dvd_mul_of_dvd_left hpx _
    rw [he] at hxy
    exact (hp.dvd_mul.mp hxy).elim (hu p hp) hp.dvd_of_dvd_pow
  have hpow : p^3 ∣ x*y := by
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpU 3) _
  exact ((hp.coprime_iff_not_dvd.mpr hpy).pow_left 3).dvd_of_dvd_mul_right hpow

end CubicFactorization
