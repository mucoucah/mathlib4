import Mathlib

/-
OMALib.Erdos835Johnson2 — General reusable lemmas harvested from proofs/Erdos835.erdos_835.variants.johnson.R2.H3.lean (family Erdos835). Sample decls: card_erase_family, double_count, eq_insert_of_card_succ, incl_excl, solution.

Extracted from the merged file
proofs/Erdos835.erdos_835.variants.johnson.R2.H3.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @Salofe, proofs/Erdos835.erdos_835.variants.johnson.R2.H3.lean on https://github.com/lefttosolve2/open-math-agents/pull/5478
-/#

/-!
# Step H3 of the reduction Erdos835.erdos_835.variants.johnson.R2

Let `p ≥ 5` be prime, `t = p - 3`, and let `c` separate `(p - 2)`-sets meeting in `p - 3` points.
Suppose `A`, `B` are disjoint `(p - 2)`-sets with `c A = c B`, and let `𝓑` be the colour class of
`A`. The `p` sets `insert y T` (`y ∉ T`) containing a `(p - 3)`-set `T` pairwise meet in `T`, so
they get all `p` colours once: each `(p - 3)`-set lies in exactly one member of `𝓑`, and in
exactly `p` sets of size `p - 2`.

Double counting the pairs `J ⊆ T ⊆ C` with `#T = p - 3` then gives, for every proper subset
`J` of `A`, `M_J = p * N_J`, where `N_J` and `M_J` count the members of `𝓑`, respectively all
`(p - 2)`-sets, containing `J`. Inclusion–exclusion over the subsets of `A` counts the members
disjoint from `A`: there are `p - 1` such `(p - 2)`-sets, hence, since `#A = p - 2` is odd,
`p * #{C ∈ 𝓑 | Disjoint A C} = (p - 1) - (p - 1) = 0`. This contradicts `B ∈ 𝓑`.
-/

open Finset

namespace OMA.Helpers

theorem eq_insert_of_card_succ {α : Type*} [DecidableEq α] (A T : Finset α) (hT : T ⊆ A)
    (h : #A = #T + 1) : ∃ a, a ∉ T ∧ A = insert a T := by
  have hc : #(A \ T) = 1 := by rw [card_sdiff_of_subset hT]; omega
  obtain ⟨a, ha⟩ := card_eq_one.mp hc
  have haA : a ∈ A \ T := by rw [ha]; exact mem_singleton_self a
  refine ⟨a, (mem_sdiff.mp haA).2, ?_⟩
  rw [insert_eq, ← ha, sdiff_union_of_subset hT]

/-- The `(#C - 1)`-subsets of `C` containing `J` are the sets `C.erase x` with `x ∈ C \ J`. -/
theorem card_erase_family {α : Type*} [DecidableEq α] (C J : Finset α) (hJ : J ⊆ C)
    (hpos : 0 < #C) :
    #((powersetCard (#C - 1) C).filter (fun T => J ⊆ T)) = #C - #J := by
  have hC : (powersetCard (#C - 1) C).filter (fun T => J ⊆ T) =
      (C \ J).image (fun x => C.erase x) := by
    ext T
    simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨hTC, hTc⟩, hJT⟩
      obtain ⟨x, hxT, hCeq⟩ := eq_insert_of_card_succ C T hTC (by omega)
      refine ⟨x, ⟨?_, fun hxJ => hxT (hJT hxJ)⟩, ?_⟩
      · rw [hCeq]; exact mem_insert_self x T
      · rw [hCeq, erase_insert hxT]
    · rintro ⟨x, ⟨hxC, hxJ⟩, rfl⟩
      refine ⟨⟨erase_subset x C, by rw [card_erase_of_mem hxC]⟩, ?_⟩
      intro y hy
      exact mem_erase.mpr ⟨fun h => hxJ (h ▸ hy), hJ hy⟩
  rw [hC, card_image_of_injOn, card_sdiff_of_subset hJ]
  intro x hx y hy hxy
  by_contra hne
  have hmem : x ∈ C.erase y := mem_erase.mpr ⟨hne, (mem_sdiff.mp hx).1⟩
  have hxy' : C.erase x = C.erase y := hxy
  rw [← hxy'] at hmem
  simp at hmem

/-- Double counting of pairs `(T, C)` with `J ⊆ T ⊆ C`, `#T = k - 1`, `C ∈ F`. -/
theorem double_count {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (k r : ℕ)
    (hk : 0 < k) (hF : ∀ C ∈ F, #C = k) (J : Finset α)
    (hr : ∀ T : Finset α, #T = k - 1 → J ⊆ T → #(F.filter (fun C => T ⊆ C)) = r) :
    (k - #J) * #(F.filter (fun C => J ⊆ C)) =
      r * #((powersetCard (k - 1) (univ : Finset α)).filter (fun T => J ⊆ T)) := by
  set s := F.filter (fun C => J ⊆ C) with hs
  set u := (powersetCard (k - 1) (univ : Finset α)).filter (fun T => J ⊆ T) with hu
  have key := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := s) (t := u) (r := fun C T => T ⊆ C)
  have h1 : ∀ C ∈ s, #(u.bipartiteAbove (fun C T => T ⊆ C) C) = k - #J := by
    intro C hC
    obtain ⟨hCF, hJC⟩ := mem_filter.mp hC
    have hCk := hF C hCF
    have heq : u.bipartiteAbove (fun C T => T ⊆ C) C =
        (powersetCard (#C - 1) C).filter (fun T => J ⊆ T) := by
      ext T
      simp only [mem_bipartiteAbove, hu, mem_filter, mem_powersetCard, subset_univ, true_and,
        hCk]
      tauto
    rw [heq, card_erase_family C J hJC (by rw [hCk]; exact hk), hCk]
  have h2 : ∀ T ∈ u, #(s.bipartiteBelow (fun C T => T ⊆ C) T) = r := by
    intro T hT
    obtain ⟨hTp, hJT⟩ := mem_filter.mp hT
    have hTc := (mem_powersetCard.mp hTp).2
    have heq : s.bipartiteBelow (fun C T => T ⊆ C) T = F.filter (fun C => T ⊆ C) := by
      ext C
      simp only [mem_bipartiteBelow, hs, mem_filter]
      constructor
      · rintro ⟨⟨hCF, _⟩, hTC⟩
        exact ⟨hCF, hTC⟩
      · rintro ⟨hCF, hTC⟩
        exact ⟨⟨hCF, hJT.trans hTC⟩, hTC⟩
    rw [heq, hr T hTc hJT]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at key
  rw [mul_comm, key, mul_comm]

/-- Inclusion–exclusion for the members of `F` disjoint from `A`. -/
theorem incl_excl {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (A : Finset α) :
    (#(F.filter (fun C => Disjoint A C)) : ℤ) =
      ∑ J ∈ A.powerset, (-1 : ℤ) ^ #J * #(F.filter (fun C => J ⊆ C)) := by
  have h1 : ∀ C : Finset α, (∑ J ∈ A.powerset, if J ⊆ C then (-1 : ℤ) ^ #J else 0) =
      if Disjoint A C then 1 else 0 := by
    intro C
    rw [← sum_filter]
    have hpow : A.powerset.filter (fun J => J ⊆ C) = (A ∩ C).powerset := by
      ext J
      rw [mem_filter, mem_powerset, mem_powerset, subset_inter_iff]
    rw [hpow, sum_powerset_neg_one_pow_card]
    by_cases hd : Disjoint A C
    · rw [if_pos (disjoint_iff_inter_eq_empty.mp hd), if_pos hd]
    · rw [if_neg (fun h => hd (disjoint_iff_inter_eq_empty.mpr h)), if_neg hd]
  calc (#(F.filter (fun C => Disjoint A C)) : ℤ)
        = ∑ C ∈ F, (if Disjoint A C then (1 : ℤ) else 0) := by
          rw [sum_boole]
    _ = ∑ C ∈ F, ∑ J ∈ A.powerset, if J ⊆ C then (-1 : ℤ) ^ #J else 0 := by
          apply sum_congr rfl
          intro C _
          rw [h1]
    _ = ∑ J ∈ A.powerset, ∑ C ∈ F, if J ⊆ C then (-1 : ℤ) ^ #J else 0 := sum_comm
    _ = _ := by
          apply sum_congr rfl
          intro J _
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

end OMA.Helpers
