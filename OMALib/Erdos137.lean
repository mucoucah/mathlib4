import Mathlib

/-
OMALib.Erdos137 — General reusable lemmas harvested from proofs/Erdos137.erdos_137.R1.H1.R1.H2.lean (family Erdos137). Sample decls: dvd_sub', not_both, pf_iff, pf_mul, pf_mul_of, pf_of, solution, two_of.

Extracted from the merged file
proofs/Erdos137.erdos_137.R1.H1.R1.H2.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @sebastianbachmaier, proofs/Erdos137.erdos_137.R1.H1.R1.H2.lean on https://github.com/lefttosolve2/open-math-agents/pull/9093
-/#

-- Step Erdos137.erdos_137.R1.H1.R1.H2: hypothesis H2 of reduction Erdos137.erdos_137.R1.H1.R1
-- Credit: @sebastianbachmaier
-- H2 := ∀ a : ℕ, 0 < a →     ((a*(a+1)*(a+2)).Powerful ↔     (a.Powerful ∧ (a+1).Powerful ∧ (a+2).Powerful) ∨     (4 ∣ a ∧ a.Powerful ∧ (a+1).Powerful ∧ ((a+2)/2).Powerful) ∨     (4 ∣ a+2 ∧ (a/2).Powerful ∧ (a+1).Powerful ∧ (a+2).Powerful))

namespace OMAErdos137H2

theorem pf_iff (n : ℕ) (hn : n ≠ 0) :
    n.Powerful ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n := by
  constructor
  · intro h p hp hpn
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)
  · intro h p hp
    obtain ⟨hp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
    exact h p hp hpn

theorem pf_of (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (hP : (x * y).Powerful)
    (h : ∀ p : ℕ, p.Prime → p ∣ x → ¬ p ∣ y ∨ p ^ 2 ∣ x) : x.Powerful := by
  rw [pf_iff _ hx]
  rw [pf_iff _ (Nat.mul_ne_zero hx hy)] at hP
  intro p hp hpx
  rcases h p hp hpx with h1 | h1
  · have h2 := hP p hp (Dvd.dvd.mul_right hpx y)
    have hc : Nat.Coprime (p ^ 2) y :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr h1)
    exact hc.dvd_of_dvd_mul_right h2
  · exact h1

theorem pf_mul (x y : ℕ) (hx : x.Powerful) (hy : y.Powerful) : (x * y).Powerful := by
  rcases Nat.eq_zero_or_pos x with h0 | hx0
  · subst h0; simpa using Nat.Full.zero_right 2
  rcases Nat.eq_zero_or_pos y with h0 | hy0
  · subst h0; simpa using Nat.Full.zero_right 2
  rw [pf_iff _ (by positivity)]
  rw [pf_iff _ (by omega)] at hx
  rw [pf_iff _ (by omega)] at hy
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
  · exact Dvd.dvd.mul_right (hx p hp h) y
  · exact Dvd.dvd.mul_left (hy p hp h) x

theorem pf_mul_of (x y : ℕ) (hx : x.Powerful) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ x) : (x * y).Powerful := by
  rw [pf_iff _ (Nat.mul_ne_zero hx0 hy0)]
  rw [pf_iff _ hx0] at hx
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h1 | h1
  · exact Dvd.dvd.mul_right (hx p hp h1) y
  · exact Dvd.dvd.mul_right (hx p hp (h p hp h1)) y

theorem two_of (p : ℕ) (hp : p.Prime) (h : p ∣ 2) : p = 2 :=
  (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h

theorem dvd_sub' {p m n : ℕ} (h1 : p ∣ m) (h2 : p ∣ n) (hmn : m ≤ n) : p ∣ n - m :=
  Nat.dvd_sub h2 h1

theorem not_both (p a k : ℕ) (hp : p.Prime) (hk : k ∣ 2) (hk2 : p ≠ 2 ∨ k = 1)
    (h1 : p ∣ a) (h2 : p ∣ a + k) : False := by
  have : p ∣ k := by
    have := Nat.dvd_sub h2 h1
    simpa using this
  rcases hk2 with h | h
  · have hk' : k = 1 ∨ k = 2 := by
      have := Nat.le_of_dvd (by norm_num) hk
      interval_cases k <;> simp_all
    rcases hk' with rfl | rfl
    · exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    · exact h (two_of p hp this)
  · subst h; exact hp.one_lt.ne' (Nat.dvd_one.mp this)

end OMAErdos137H2
