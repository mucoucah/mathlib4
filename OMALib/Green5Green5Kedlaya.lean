import Mathlib

/-
OMALib.Green5Green5Kedlaya — General reusable lemmas harvested from proofs/Green5.green_5.variants.kedlaya.R1.H2.lean (family Green5). Sample decls: card_fiber_smul, card_fun_zero, kedlaya_index_two, solution.

Extracted from the merged file
proofs/Green5.green_5.variants.kedlaya.R1.H2.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @luciusacarr, proofs/Green5.green_5.variants.kedlaya.R1.H2.lean on https://github.com/lefttosolve2/open-math-agents/pull/10606
-/#

/-!
Kedlaya's product-free coset construction: for any proper subgroup `H < Q` of index `m`,
there is a product-free subset `T ⊆ Q` of size at least `(7 / 384) * |Q| / sqrt m`.
-/

section

open Finset

private lemma card_fiber_smul {Q : Type} [Group Q] [Fintype Q] (H : Subgroup Q)
    [Fintype H] (u v : Q ⧸ H) [DecidablePred fun x : Q => x • u = v] :
    (Finset.univ.filter fun x : Q => x • u = v).card = Fintype.card H := by
  classical
  obtain ⟨a, rfl⟩ := Quotient.exists_rep u
  obtain ⟨b, rfl⟩ := Quotient.exists_rep v
  have hiff : ∀ x : Q, x • (a : Q ⧸ H) = (b : Q ⧸ H) ↔ ∃ h : H, x = b * (h : Q) * a⁻¹ := by
    intro x
    change ((x * a : Q) : Q ⧸ H) = (b : Q ⧸ H) ↔ _
    rw [QuotientGroup.eq]
    constructor
    · intro hx
      refine ⟨⟨((x * a)⁻¹ * b)⁻¹, H.inv_mem hx⟩, ?_⟩
      group
    · rintro ⟨h, rfl⟩
      have heq : (b * (h : Q) * a⁻¹ * a)⁻¹ * b = (h : Q)⁻¹ := by group
      rw [heq]
      exact H.inv_mem h.2
  let f : H → {x : Q // x • (a : Q ⧸ H) = (b : Q ⧸ H)} :=
    fun h => ⟨b * (h : Q) * a⁻¹, (hiff _).2 ⟨h, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro h1 h2 heq
      have heq' : b * (h1 : Q) * a⁻¹ = b * (h2 : Q) * a⁻¹ := congrArg Subtype.val heq
      apply Subtype.ext
      calc
        (h1 : Q) = b⁻¹ * (b * (h1 : Q) * a⁻¹) * a := by group
        _ = b⁻¹ * (b * (h2 : Q) * a⁻¹) * a := by rw [heq']
        _ = (h2 : Q) := by group
    · rintro ⟨x, hx⟩
      obtain ⟨h, rfl⟩ := (hiff x).1 hx
      exact ⟨h, rfl⟩
  calc
    (Finset.univ.filter fun x : Q => x • (a : Q ⧸ H) = (b : Q ⧸ H)).card
        = Fintype.card {x : Q // x • (a : Q ⧸ H) = (b : Q ⧸ H)} := (Fintype.card_subtype _).symm
    _ = Fintype.card H := (Fintype.card_of_bijective hf_bij).symm

private lemma card_fun_zero {X : Type*} [Fintype X] [DecidableEq X] (q : ℕ) [NeZero q]
    (U : Finset X) :
    (Finset.univ.filter fun f : X → Fin q => ∀ u ∈ U, f u = 0).card =
      q ^ (Fintype.card X - U.card) := by
  classical
  let A := {f : X → Fin q // ∀ u ∈ U, f u = 0}
  let B := {x : X // x ∉ U} → Fin q
  let φ : A → B := fun f x => f.1 x.1
  let ψ : B → A := fun g => ⟨fun x => if hx : x ∈ U then 0 else g ⟨x, hx⟩, fun u hu => by simp [hu]⟩
  have heq : Equiv A B :=
    { toFun := φ
      invFun := ψ
      left_inv := fun f => by
        apply Subtype.ext
        funext x
        dsimp [φ, ψ]
        by_cases hx : x ∈ U
        · simp [hx, f.2 x hx]
        · simp [hx]
      right_inv := fun g => by
        funext x
        dsimp [φ, ψ]
        simp [x.2] }
  have hcardB : Fintype.card {x : X // x ∉ U} = Fintype.card X - U.card := by
    rw [Fintype.card_subtype]
    have hsplit := Finset.card_sdiff_add_card_inter (Finset.univ : Finset X) U
    simp only [Finset.univ_inter] at hsplit
    have hfilter : Finset.univ.filter (fun x : X => x ∉ U) = Finset.univ \ U := by
      ext x; simp
    rw [hfilter]
    rw [Finset.card_univ] at hsplit
    omega
  calc
    (Finset.univ.filter fun f : X → Fin q => ∀ u ∈ U, f u = 0).card
        = Fintype.card A := (Fintype.card_subtype _).symm
    _ = Fintype.card B := Fintype.card_congr heq
    _ = q ^ Fintype.card {x : X // x ∉ U} := by
        rw [Fintype.card_fun, Fintype.card_fin]
    _ = q ^ (Fintype.card X - U.card) := by rw [hcardB]

private lemma kedlaya_index_two (Q : Type) [Group Q] [Fintype Q] (H : Subgroup Q)
    (hm2 : H.index = 2) :
    ∃ T : Finset Q, IsProductFree (T : Set Q) ∧
      ((7 : ℝ) / 384) * Fintype.card Q / (H.index : ℝ) ^ ((1 : ℝ) / 2) ≤ (T.card : ℝ) := by
  classical
  have hN : H.Normal := Subgroup.normal_of_index_eq_two hm2
  let T : Finset Q := Finset.univ.filter fun x => x ∉ H
  refine ⟨T, isProductFree_iff.2 ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hxy
    have hx1 : (x : Q ⧸ H) ≠ 1 := by rwa [ne_eq, QuotientGroup.eq_one_iff]
    have hy1 : (y : Q ⧸ H) ≠ 1 := by rwa [ne_eq, QuotientGroup.eq_one_iff]
    have hcardX : Fintype.card (Q ⧸ H) = 2 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card H, hm2]
    have hx_eq_y : (x : Q ⧸ H) = (y : Q ⧸ H) := by
      by_contra hne
      have h3 : ({1, (x : Q ⧸ H), (y : Q ⧸ H)} : Finset (Q ⧸ H)).card = 3 := by
        simp [hx1.symm, hy1.symm, hne]
      have hle := Finset.card_le_univ ({1, (x : Q ⧸ H), (y : Q ⧸ H)} : Finset (Q ⧸ H))
      rw [hcardX] at hle
      omega
    have hy_inv : (y : Q ⧸ H)⁻¹ = (y : Q ⧸ H) := by
      have hy1' : (y : Q ⧸ H)⁻¹ ≠ 1 := by simp [hy1]
      by_contra hne
      have h3 : ({1, (y : Q ⧸ H), (y : Q ⧸ H)⁻¹} : Finset (Q ⧸ H)).card = 3 := by
        simp [hy1.symm, hy1'.symm, Ne.symm hne]
      have hle := Finset.card_le_univ ({1, (y : Q ⧸ H), (y : Q ⧸ H)⁻¹} : Finset (Q ⧸ H))
      rw [hcardX] at hle
      omega
    have hmul : ((x * y : Q) : Q ⧸ H) = 1 := by
      change (x : Q ⧸ H) * (y : Q ⧸ H) = 1
      rw [hx_eq_y]
      conv_lhs => arg 1; rw [← hy_inv]
      rw [inv_mul_cancel]
    rw [QuotientGroup.eq_one_iff] at hmul
    exact hxy hmul
  · have hH_mul := Subgroup.index_mul_card H
    rw [hm2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hH_mul
    have hH_card : (Finset.univ.filter fun x : Q => x ∈ H).card = Fintype.card H := by
      rw [← Fintype.card_subtype]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q)) (p := fun x : Q => x ∈ H)
    rw [Finset.card_univ, hH_card] at hpart
    have hT_eq : T.card = Fintype.card H := by
      dsimp [T]
      omega
    have hT2 : 2 * T.card = Fintype.card Q := by omega
    have hT2R : (2 : ℝ) * (T.card : ℝ) = (Fintype.card Q : ℝ) := by exact_mod_cast hT2
    have hsq2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [hm2]
    calc
      ((7 : ℝ) / 384) * Fintype.card Q / ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
          ≤ ((7 : ℝ) / 384) * Fintype.card Q / 1 := by
              apply div_le_div_of_nonneg_left (by positivity) zero_lt_one
              exact_mod_cast hsq2
      _ = ((7 : ℝ) / 192) * (T.card : ℝ) := by rw [← hT2R]; ring
      _ ≤ (T.card : ℝ) := by
          have h0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
          nlinarith

end
