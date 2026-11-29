import Mathlib

/-
OMALib.Kourovka2051Kourovka2051 — General reusable lemmas harvested from proofs/Kourovka.20.51.kourovka_20_51.R1.H2.lean (family Kourovka). Sample decls: Aff, affGroup, ainv, ainv_mul, amul, amul_assoc, aone_mul, count_pairs.

Extracted from the merged file
proofs/Kourovka.20.51.kourovka_20_51.R1.H2.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @ivillar, proofs/Kourovka.20.51.kourovka_20_51.R1.H2.lean on https://github.com/lefttosolve2/open-math-agents/pull/6620
-/#

-- Step Kourovka.20.51.kourovka_20_51.R1.H2: hypothesis H2 of reduction Kourovka.20.51.kourovka_20_51.R1
-- Credit: @ivillar
-- H2: for odd primes p ∣ q - 1 there is a nonabelian group of odd order with p + (q-1)/p classes.
-- Proof: take g of order p in (ZMod q)ˣ and the affine group ZMod q ⋊ ZMod p with
-- (b, i) * (d, j) = (b + g^i d, i + j), of order pq. Two elements commute iff
-- b (1 - g^j) = d (1 - g^i); counting solutions gives q^2 + (p^2 - 1) q commuting pairs,
-- and the number of classes is that count divided by pq (card_comm_eq_card_conjClasses_mul_card).

namespace OMAKourovkaH2

/-- Elements of the affine group: a translation part and an exponent. -/
structure Aff (q p : ℕ) where
  b : ZMod q
  i : ZMod p

variable {q p : ℕ}

theorem Aff.ext' {x y : Aff q p} (h1 : x.b = y.b) (h2 : x.i = y.i) : x = y := by
  cases x
  cases y
  simp only [Aff.mk.injEq]
  exact ⟨h1, h2⟩

def Aff.equiv : Aff q p ≃ ZMod q × ZMod p where
  toFun x := (x.b, x.i)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance Aff.fintype (q p : ℕ) [NeZero q] [NeZero p] : Fintype (Aff q p) :=
  Fintype.ofEquiv _ Aff.equiv.symm

section

variable (w : ZMod p → ZMod q)

def amul (x y : Aff q p) : Aff q p := ⟨x.b + w x.i * y.b, x.i + y.i⟩

def ainv (x : Aff q p) : Aff q p := ⟨-(w (-x.i) * x.b), -x.i⟩

theorem amul_assoc (hadd : ∀ i j, w (i + j) = w i * w j) (x y z : Aff q p) :
    amul w (amul w x y) z = amul w x (amul w y z) :=
  Aff.ext' (by simp only [amul]; rw [hadd]; ring) (by simp only [amul]; ring)

theorem aone_mul (h0 : w 0 = 1) (x : Aff q p) : amul w ⟨0, 0⟩ x = x :=
  Aff.ext' (by simp only [amul, h0]; ring) (by simp only [amul]; ring)

theorem ainv_mul (x : Aff q p) : amul w (ainv w x) x = ⟨0, 0⟩ :=
  Aff.ext' (by simp only [amul, ainv]; ring) (by simp only [amul, ainv]; ring)

/-- The affine group structure. -/
def affGroup (h0 : w 0 = 1) (hadd : ∀ i j, w (i + j) = w i * w j) : Group (Aff q p) :=
  letI : Mul (Aff q p) := ⟨amul w⟩
  letI : One (Aff q p) := ⟨⟨0, 0⟩⟩
  letI : Inv (Aff q p) := ⟨ainv w⟩
  Group.ofLeftAxioms (amul_assoc w hadd) (aone_mul w h0) (ainv_mul w)

end

theorem count_pairs (hq : q.Prime) [NeZero q] [NeZero p] (w : ZMod p → ZMod q) (h0 : w 0 = 1)
    (hw : ∀ i, w i = 1 → i = 0) :
    (Finset.univ.filter (fun t : (ZMod q × ZMod p) × (ZMod q × ZMod p) =>
      t.1.1 + w t.1.2 * t.2.1 = t.2.1 + w t.2.2 * t.1.1)).card + q = q * q + p * (p * q) := by
  haveI := Fact.mk hq
  rw [Finset.card_filter]
  let σ : (ZMod q × ZMod p) × (ZMod q × ZMod p) ≃ (ZMod p × ZMod p) × (ZMod q × ZMod q) :=
    { toFun := fun t => ((t.1.2, t.2.2), (t.1.1, t.2.1))
      invFun := fun u => ((u.2.1, u.1.1), (u.2.2, u.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv σ
    (fun t => if t.1.1 + w t.1.2 * t.2.1 = t.2.1 + w t.2.2 * t.1.1 then 1 else 0)
    (fun u => if u.2.1 + w u.1.1 * u.2.2 = u.2.2 + w u.1.2 * u.2.1 then 1 else 0)
    (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  have hS : ∀ i j : ZMod p,
      (∑ b : ZMod q, ∑ d : ZMod q, if b + w i * d = d + w j * b then 1 else 0) =
        if i = 0 ∧ j = 0 then q * q else q := by
    intro i j
    by_cases hi : i = 0
    · subst hi
      rw [h0]
      by_cases hj : j = 0
      · subst hj
        rw [h0]
        have key : ∀ b d : ZMod q, (b + 1 * d = d + 1 * b) := fun b d => by ring
        simp only [key, if_true, and_self, Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul, mul_one]
      · have hwj : w j ≠ 1 := fun h => hj (hw j h)
        have key : ∀ b d : ZMod q, (b + 1 * d = d + w j * b ↔ b = 0) := by
          intro b d
          constructor
          · intro h
            have h' : b * (1 - w j) = 0 := by linear_combination h
            rcases mul_eq_zero.mp h' with h'' | h''
            · exact h''
            · exact absurd (sub_eq_zero.mp h'').symm hwj
          · intro h
            subst h
            ring
        simp only [key, hj, and_false, if_false, Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
        simp
    · have hwi : 1 - w i ≠ 0 := fun h => hi (hw i (sub_eq_zero.mp h).symm)
      have key : ∀ b d : ZMod q,
          (b + w i * d = d + w j * b ↔ d = (b - w j * b) / (1 - w i)) := by
        intro b d
        rw [eq_div_iff hwi]
        constructor <;> intro h <;> linear_combination -h
      simp only [key, hi, false_and, if_false]
      simp
  simp only [hS]
  have e1 : ∀ i j : ZMod p, (if i = 0 ∧ j = 0 then q * q else q) + (if i = 0 ∧ j = 0 then q else 0) =
      q + (if i = 0 ∧ j = 0 then q * q else 0) := by
    intro i j
    split_ifs <;> ring
  have hX : ∀ X : ℕ, (∑ i : ZMod p, ∑ j : ZMod p, if i = 0 ∧ j = 0 then X else 0) = X := by
    intro X
    rw [Fintype.sum_eq_single 0 (fun i hi => by simp [hi])]
    rw [Fintype.sum_eq_single 0 (fun j hj => by simp [hj])]
    simp
  have h1 : (∑ i : ZMod p, ∑ j : ZMod p,
      ((if i = 0 ∧ j = 0 then q * q else q) + (if i = 0 ∧ j = 0 then q else 0))) =
      ∑ i : ZMod p, ∑ j : ZMod p, (q + (if i = 0 ∧ j = 0 then q * q else 0)) := by
    simp only [e1]
  simp only [Finset.sum_add_distrib, hX, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul] at h1
  linarith

end OMAKourovkaH2
