import Mathlib

/-
OMALib.Green100Green100OperatorNorm — General reusable lemmas harvested from proofs/Green100.green_100.variants.operator_norm.R1.H3.R1.H1.lean (family Green100). Sample decls: BddSeq, SeqQuot, add, add_val, buildSeq, buildSeq_ge, buildSeq_strictMono, eventually_lt_of_seqNorm_lt.

Extracted from the merged file
proofs/Green100.green_100.variants.operator_norm.R1.H3.R1.H1.lean on upstream main (wt10 snapshot, HEAD 6b5aef9796 / later wt10-base).
Glue theorems (OMA.solution / main : OMA.R_*) are omitted; reusable lemmas kept.

CREDIT:
- @volskew90, proofs/Green100.green_100.variants.operator_norm.R1.H3.R1.H1.lean on https://github.com/lefttosolve2/open-math-agents/pull/70350
-/#

/-!
证明目标：被有限维酉矩阵模型在算子范数下控制的群表示，可通过一个直接有限（directly finite）的 C*-代数进行因子分解。
核心构造：
1. 构造有限维算子代数序列的有界序列空间 `BddSeq n` 及其模去零序列的商代数 `SeqQuot n`。
2. 在 `SeqQuot n` 上赋予上极限范数 `limsup ‖f j‖`，证明其构成完备的 C*-代数，且满足直接有限性 `a * b = 1 → b * a = 1`。
3. 利用矩阵模型诱导群同态 `σ : G →* unitary (SeqQuot n)`，取其生成的闭 *-子代数 `A`，并在稠密 *-子代数上利用支配不等式构造 1-Lipschitz 的 *-代数同态，再连续延拓至 `A`。
-/

namespace Green100H1Proof
noncomputable section

open Filter Finset Green100
open scoped Topology

/-- 第 `j` 个有限维复欧氏空间上的有界线性算子代数 -/
private abbrev Op (n : ℕ → ℕ) (j : ℕ) : Type :=
  EuclideanSpace ℂ (Fin (n j)) →L[ℂ] EuclideanSpace ℂ (Fin (n j))

/-- 有界算子序列 -/
private structure BddSeq (n : ℕ → ℕ) where
  val : ∀ j : ℕ, Op n j
  bdd : ∃ C : ℝ, ∀ j : ℕ, ‖val j‖ ≤ C

namespace BddSeq

variable {n : ℕ → ℕ}

private lemma ext {f g : BddSeq n} (h : ∀ j, f.val j = g.val j) : f = g := by
  cases f; cases g; simp only [mk.injEq]; funext j; exact h j

private def zero : BddSeq n :=
  ⟨fun _ => 0, ⟨0, fun _ => by simp⟩⟩

private def one : BddSeq n :=
  ⟨fun _ => 1, ⟨1, fun _ => ContinuousLinearMap.norm_id_le⟩⟩

private def add (f g : BddSeq n) : BddSeq n :=
  ⟨fun j => f.val j + g.val j, by
    obtain ⟨Cf, hCf⟩ := f.bdd
    obtain ⟨Cg, hCg⟩ := g.bdd
    exact ⟨Cf + Cg, fun j => (norm_add_le _ _).trans (add_le_add (hCf j) (hCg j))⟩⟩

private def neg (f : BddSeq n) : BddSeq n :=
  ⟨fun j => -f.val j, by
    obtain ⟨Cf, hCf⟩ := f.bdd
    exact ⟨Cf, fun j => by simpa using hCf j⟩⟩

private def sub (f g : BddSeq n) : BddSeq n :=
  ⟨fun j => f.val j - g.val j, by
    obtain ⟨Cf, hCf⟩ := f.bdd
    obtain ⟨Cg, hCg⟩ := g.bdd
    exact ⟨Cf + Cg, fun j => (norm_sub_le _ _).trans (add_le_add (hCf j) (hCg j))⟩⟩

private def mul (f g : BddSeq n) : BddSeq n :=
  ⟨fun j => f.val j * g.val j, by
    obtain ⟨Cf, hCf⟩ := f.bdd
    obtain ⟨Cg, hCg⟩ := g.bdd
    refine ⟨max Cf 0 * max Cg 0, fun j => ?_⟩
    calc ‖f.val j * g.val j‖ ≤ ‖f.val j‖ * ‖g.val j‖ := norm_mul_le _ _
      _ ≤ max Cf 0 * max Cg 0 := by
        gcongr
        · exact (hCf j).trans (le_max_left _ _)
        · exact (hCg j).trans (le_max_left _ _)⟩

private def smul (c : ℂ) (f : BddSeq n) : BddSeq n :=
  ⟨fun j => c • f.val j, by
    obtain ⟨Cf, hCf⟩ := f.bdd
    exact ⟨‖c‖ * max Cf 0, fun j => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hCf j).trans (le_max_left _ _)) (norm_nonneg c)⟩⟩

private def starOp (f : BddSeq n) : BddSeq n :=
  ⟨fun j => star (f.val j), by
    obtain ⟨Cf, hCf⟩ := f.bdd
    exact ⟨Cf, fun j => by
      change ‖ContinuousLinearMap.adjoint (f.val j)‖ ≤ Cf
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact hCf j⟩⟩

private instance : Zero (BddSeq n) := ⟨zero⟩
private instance : One (BddSeq n) := ⟨one⟩
private instance : Add (BddSeq n) := ⟨add⟩
private instance : Neg (BddSeq n) := ⟨neg⟩
private instance : Sub (BddSeq n) := ⟨sub⟩
private instance : Mul (BddSeq n) := ⟨mul⟩
private instance : SMul ℂ (BddSeq n) := ⟨smul⟩
private instance : Star (BddSeq n) := ⟨starOp⟩

@[simp] private lemma zero_val (j : ℕ) : (0 : BddSeq n).val j = 0 := rfl
@[simp] private lemma one_val (j : ℕ) : (1 : BddSeq n).val j = 1 := rfl
@[simp] private lemma add_val (f g : BddSeq n) (j : ℕ) : (f + g).val j = f.val j + g.val j := rfl
@[simp] private lemma neg_val (f : BddSeq n) (j : ℕ) : (-f).val j = -f.val j := rfl
@[simp] private lemma sub_val (f g : BddSeq n) (j : ℕ) : (f - g).val j = f.val j - g.val j := rfl
@[simp] private lemma mul_val (f g : BddSeq n) (j : ℕ) : (f * g).val j = f.val j * g.val j := rfl
@[simp] private lemma smul_val (c : ℂ) (f : BddSeq n) (j : ℕ) : (c • f).val j = c • f.val j := rfl
@[simp] private lemma star_val (f : BddSeq n) (j : ℕ) : (star f).val j = star (f.val j) := rfl

/-- 差序列范数趋于零的等价关系 -/
private def rel (f g : BddSeq n) : Prop :=
  Tendsto (fun j => ‖f.val j - g.val j‖) atTop (𝓝 0)

private lemma rel_refl (f : BddSeq n) : rel f f := by
  simp [rel]

private lemma rel_symm {f g : BddSeq n} (h : rel f g) : rel g f := by
  unfold rel at h ⊢
  convert h using 1
  ext j
  exact norm_sub_rev (g.val j) (f.val j)

private lemma rel_trans {f g k : BddSeq n} (h1 : rel f g) (h2 : rel g k) : rel f k := by
  unfold rel at h1 h2 ⊢
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) (by simpa using h1.add h2)
  simpa [sub_add_sub_cancel] using norm_add_le (f.val j - g.val j) (g.val j - k.val j)

private def seqSetoid (n : ℕ → ℕ) : Setoid (BddSeq n) where
  r := rel
  iseqv := ⟨rel_refl, rel_symm, rel_trans⟩

/-- 上极限半范数 -/
private noncomputable def seqNorm (f : BddSeq n) : ℝ :=
  limsup (fun j => ‖f.val j‖) atTop

private lemma isBoundedUnder_norm (f : BddSeq n) :
    IsBoundedUnder (· ≤ ·) atTop (fun j => ‖f.val j‖) := by
  obtain ⟨C, hC⟩ := f.bdd
  exact ⟨C, eventually_map.mpr (Eventually.of_forall hC)⟩

private lemma isCoboundedUnder_norm (f : BddSeq n) :
    IsCoboundedUnder (· ≤ ·) atTop (fun j => ‖f.val j‖) :=
  isCoboundedUnder_le_of_le atTop (fun _ => norm_nonneg _)

private lemma seqNorm_nonneg (f : BddSeq n) : 0 ≤ seqNorm f := by
  exact le_limsup_of_le (isBoundedUnder_norm f) (fun b hb => by
    obtain ⟨j, hj⟩ := hb.exists
    exact (norm_nonneg _).trans hj)

private lemma seqNorm_le_of_eventually {f : BddSeq n} {C : ℝ}
    (h : ∀ᶠ j in atTop, ‖f.val j‖ ≤ C) : seqNorm f ≤ C :=
  limsup_le_of_le (isCoboundedUnder_norm f) h

private lemma eventually_lt_of_seqNorm_lt {f : BddSeq n} {C : ℝ}
    (h : seqNorm f < C) : ∀ᶠ j in atTop, ‖f.val j‖ < C :=
  eventually_lt_of_limsup_lt h (isBoundedUnder_norm f)

private lemma seqNorm_eq_zero_iff (f : BddSeq n) :
    seqNorm f = 0 ↔ Tendsto (fun j => ‖f.val j‖) atTop (𝓝 0) := by
  constructor
  · intro h0
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ j in atTop, ‖f.val j‖ < ε :=
      eventually_lt_of_seqNorm_lt (by linarith)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hN j hj
  · intro ht
    exact ht.limsup_eq

private lemma seqNorm_zero : seqNorm (0 : BddSeq n) = 0 :=
  (seqNorm_eq_zero_iff 0).mpr (by simp)

private lemma seqNorm_neg (f : BddSeq n) : seqNorm (-f) = seqNorm f := by
  simp [seqNorm]

private lemma seqNorm_star (f : BddSeq n) : seqNorm (star f) = seqNorm f := by
  unfold seqNorm
  congr 1
  ext j
  change ‖ContinuousLinearMap.adjoint (f.val j)‖ = ‖f.val j‖
  exact ContinuousLinearMap.adjoint.norm_map (f.val j)

private lemma seqNorm_add_le (f g : BddSeq n) : seqNorm (f + g) ≤ seqNorm f + seqNorm g := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hf := eventually_lt_of_seqNorm_lt (lt_add_of_pos_right (seqNorm f) (half_pos hε))
  have hg := eventually_lt_of_seqNorm_lt (lt_add_of_pos_right (seqNorm g) (half_pos hε))
  refine seqNorm_le_of_eventually ?_
  filter_upwards [hf, hg] with j hfj hgj
  calc ‖f.val j + g.val j‖ ≤ ‖f.val j‖ + ‖g.val j‖ := norm_add_le _ _
    _ ≤ (seqNorm f + ε / 2) + (seqNorm g + ε / 2) := add_le_add hfj.le hgj.le
    _ = seqNorm f + seqNorm g + ε := by ring

private lemma seqNorm_mul_le (f g : BddSeq n) : seqNorm (f * g) ≤ seqNorm f * seqNorm g := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hf0 : 0 ≤ seqNorm f := seqNorm_nonneg f
  have hg0 : 0 ≤ seqNorm g := seqNorm_nonneg g
  have hM : 0 < seqNorm f + seqNorm g + 1 := by linarith
  set δ := min 1 (ε / (seqNorm f + seqNorm g + 1)) with hδ_def
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hM)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le : δ ≤ ε / (seqNorm f + seqNorm g + 1) := min_le_right _ _
  have hf := eventually_lt_of_seqNorm_lt (lt_add_of_pos_right (seqNorm f) hδ_pos)
  have hg := eventually_lt_of_seqNorm_lt (lt_add_of_pos_right (seqNorm g) hδ_pos)
  refine seqNorm_le_of_eventually ?_
  filter_upwards [hf, hg] with j hfj hgj
  change ‖f.val j * g.val j‖ ≤ seqNorm f * seqNorm g + ε
  have h1 : ‖f.val j * g.val j‖ ≤ (seqNorm f + δ) * (seqNorm g + δ) := by
    calc ‖f.val j * g.val j‖ ≤ ‖f.val j‖ * ‖g.val j‖ := norm_mul_le _ _
      _ ≤ (seqNorm f + δ) * (seqNorm g + δ) :=
        mul_le_mul hfj.le hgj.le (norm_nonneg _) (by linarith)
  have h2 : δ * δ ≤ δ := by nlinarith
  have h3 : δ * (seqNorm f + seqNorm g + 1) ≤ ε := (le_div_iff₀ hM).mp hδ_le
  nlinarith

private lemma seqNorm_smul_le (c : ℂ) (f : BddSeq n) : seqNorm (c • f) ≤ ‖c‖ * seqNorm f := by
  apply le_of_forall_pos_le_add
  intro ε hε
  by_cases hc : ‖c‖ = 0
  · have hc0 : c = 0 := norm_eq_zero.mp hc
    subst hc0
    have h0 : seqNorm ((0 : ℂ) • f) = 0 := by
      refine (seqNorm_eq_zero_iff _).mpr ?_
      have hfn : (fun j => ‖((0 : ℂ) • f).val j‖) = fun _ => (0 : ℝ) := by
        ext j
        change ‖(0 : ℂ) • f.val j‖ = 0
        rw [zero_smul ℂ (f.val j), norm_zero]
      rw [hfn]
      exact tendsto_const_nhds
    rw [hc, zero_mul, zero_add, h0]
    exact hε.le
  · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    have hf := eventually_lt_of_seqNorm_lt (lt_add_of_pos_right (seqNorm f) (div_pos hε hc_pos))
    refine seqNorm_le_of_eventually ?_
    filter_upwards [hf] with j hfj
    calc ‖c • f.val j‖ = ‖c‖ * ‖f.val j‖ := norm_smul c (f.val j)
      _ ≤ ‖c‖ * (seqNorm f + ε / ‖c‖) := mul_le_mul_of_nonneg_left hfj.le hc_pos.le
      _ = ‖c‖ * seqNorm f + ε := by field_simp

private lemma seqNorm_congr {f g : BddSeq n} (h : rel f g) : seqNorm f = seqNorm g := by
  have hfg : seqNorm (f - g) = 0 := (seqNorm_eq_zero_iff (f - g)).mpr h
  have hgf : seqNorm (g - f) = 0 := (seqNorm_eq_zero_iff (g - f)).mpr (rel_symm h)
  have h1 : seqNorm f ≤ seqNorm g := by
    have heq : f = g + (f - g) := BddSeq.ext fun j => by simp
    calc seqNorm f = seqNorm (g + (f - g)) := by rw [← heq]
      _ ≤ seqNorm g + seqNorm (f - g) := seqNorm_add_le g (f - g)
      _ = seqNorm g := by rw [hfg, add_zero]
  have h2 : seqNorm g ≤ seqNorm f := by
    have heq : g = f + (g - f) := BddSeq.ext fun j => by simp
    calc seqNorm g = seqNorm (f + (g - f)) := by rw [← heq]
      _ ≤ seqNorm f + seqNorm (g - f) := seqNorm_add_le f (g - f)
      _ = seqNorm f := by rw [hgf, add_zero]
  exact le_antisymm h1 h2

private lemma seqNorm_mul_self_le_star_mul (f : BddSeq n) :
    seqNorm f * seqNorm f ≤ seqNorm (star f * f) := by
  by_cases h0 : seqNorm f = 0
  · rw [h0, zero_mul]; exact seqNorm_nonneg _
  · have hpos : 0 < seqNorm f := lt_of_le_of_ne (seqNorm_nonneg f) (Ne.symm h0)
    have hstep : ∀ t : ℝ, 0 ≤ t → t < seqNorm f → t * t ≤ seqNorm (star f * f) := by
      intro t ht hlt
      have hfreq : ∃ᶠ j in atTop, t < ‖f.val j‖ :=
        frequently_lt_of_lt_limsup (isCoboundedUnder_norm f) hlt
      have hfreq2 : ∃ᶠ j in atTop, t * t ≤ ‖(star f * f).val j‖ := by
        refine hfreq.mono fun j hj => ?_
        have hcs : ‖f.val j‖ * ‖f.val j‖ ≤ ‖star (f.val j) * f.val j‖ :=
          CStarRing.norm_mul_self_le (f.val j)
        exact (mul_le_mul hj.le hj.le ht (norm_nonneg _)).trans hcs
      exact le_limsup_of_frequently_le hfreq2 (isBoundedUnder_norm (star f * f))
    apply le_of_forall_pos_le_add
    intro ε hε
    set δ := min (seqNorm f / 2) (ε / (2 * seqNorm f + 1)) with hδ_def
    have hδ_pos : 0 < δ := lt_min (half_pos hpos) (div_pos hε (by linarith))
    have hδ_le1 : δ ≤ seqNorm f / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ ε / (2 * seqNorm f + 1) := min_le_right _ _
    have ht0 : 0 ≤ seqNorm f - δ := by linarith
    have htlt : seqNorm f - δ < seqNorm f := by linarith
    have hle := hstep (seqNorm f - δ) ht0 htlt
    have hmul : δ * (2 * seqNorm f + 1) ≤ ε := (le_div_iff₀ (by linarith)).mp hδ_le2
    nlinarith

private lemma rel_add {f₁ f₂ g₁ g₂ : BddSeq n} (hf : rel f₁ f₂) (hg : rel g₁ g₂) :
    rel (f₁ + g₁) (f₂ + g₂) := by
  unfold rel at hf hg ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using hf.add hg)
  have heq : (f₁ + g₁).val j - (f₂ + g₂).val j = (f₁.val j - f₂.val j) + (g₁.val j - g₂.val j) := by
    simp [sub_eq_add_neg]; abel
  rw [heq]
  exact norm_add_le _ _

private lemma rel_neg {f₁ f₂ : BddSeq n} (hf : rel f₁ f₂) : rel (-f₁) (-f₂) := by
  unfold rel at hf ⊢
  convert hf using 1
  ext j
  change ‖-f₁.val j - -f₂.val j‖ = ‖f₁.val j - f₂.val j‖
  rw [sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev]

private lemma rel_mul {f₁ f₂ g₁ g₂ : BddSeq n} (hf : rel f₁ f₂) (hg : rel g₁ g₂) :
    rel (f₁ * g₁) (f₂ * g₂) := by
  obtain ⟨Cf, hCf⟩ := f₁.bdd
  obtain ⟨Cg, hCg⟩ := g₂.bdd
  have hCf' : ∀ j, ‖f₁.val j‖ ≤ max Cf 0 := fun j => (hCf j).trans (le_max_left _ _)
  have hCg' : ∀ j, ‖g₂.val j‖ ≤ max Cg 0 := fun j => (hCg j).trans (le_max_left _ _)
  have hlim : Tendsto (fun j => max Cf 0 * ‖g₁.val j - g₂.val j‖ + ‖f₁.val j - f₂.val j‖ * max Cg 0)
      atTop (𝓝 0) := by
    have h1 := hg.const_mul (max Cf 0)
    have h2 := hf.mul_const (max Cg 0)
    simpa using h1.add h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
  have heq : f₁.val j * g₁.val j - f₂.val j * g₂.val j =
      f₁.val j * (g₁.val j - g₂.val j) + (f₁.val j - f₂.val j) * g₂.val j := by
    simp [mul_sub, sub_mul]
  rw [mul_val, mul_val, heq]
  calc ‖f₁.val j * (g₁.val j - g₂.val j) + (f₁.val j - f₂.val j) * g₂.val j‖
      ≤ ‖f₁.val j * (g₁.val j - g₂.val j)‖ + ‖(f₁.val j - f₂.val j) * g₂.val j‖ := norm_add_le _ _
    _ ≤ ‖f₁.val j‖ * ‖g₁.val j - g₂.val j‖ + ‖f₁.val j - f₂.val j‖ * ‖g₂.val j‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ max Cf 0 * ‖g₁.val j - g₂.val j‖ + ‖f₁.val j - f₂.val j‖ * max Cg 0 :=
        add_le_add (mul_le_mul_of_nonneg_right (hCf' j) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hCg' j) (norm_nonneg _))

private lemma rel_smul (c : ℂ) {f₁ f₂ : BddSeq n} (hf : rel f₁ f₂) :
    rel (c • f₁) (c • f₂) := by
  unfold rel at hf ⊢
  have hlim : Tendsto (fun j => ‖c‖ * ‖f₁.val j - f₂.val j‖) atTop (𝓝 0) := by
    simpa using hf.const_mul ‖c‖
  convert hlim using 1
  ext j
  change ‖c • f₁.val j - c • f₂.val j‖ = ‖c‖ * ‖f₁.val j - f₂.val j‖
  rw [← smul_sub c (f₁.val j) (f₂.val j), norm_smul]

private lemma rel_star {f₁ f₂ : BddSeq n} (hf : rel f₁ f₂) : rel (star f₁) (star f₂) := by
  unfold rel at hf ⊢
  convert hf using 1
  ext j
  change ‖ContinuousLinearMap.adjoint (f₁.val j) - ContinuousLinearMap.adjoint (f₂.val j)‖ =
    ‖f₁.val j - f₂.val j‖
  rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]

end BddSeq

/-- 有界算子序列模去零序列得到的商代数 -/
private structure SeqQuot (n : ℕ → ℕ) where
  ofQuot :: toQuot : Quotient (BddSeq.seqSetoid n)

namespace SeqQuot

variable {n : ℕ → ℕ}

private lemma ext {a b : SeqQuot n} (h : a.toQuot = b.toQuot) : a = b := by
  cases a; cases b; cases h; rfl

private def mk (f : BddSeq n) : SeqQuot n :=
  ofQuot (Quotient.mk (BddSeq.seqSetoid n) f)

private lemma ind {motive : SeqQuot n → Prop} (h : ∀ f, motive (mk f)) (a : SeqQuot n) : motive a := by
  cases a with
  | ofQuot q =>
    induction q using Quotient.ind with
    | _ f => exact h f

private lemma sound {f g : BddSeq n} (h : BddSeq.rel f g) : mk f = mk g :=
  congrArg ofQuot (Quotient.sound h)

private lemma exact {f g : BddSeq n} (h : mk f = mk g) : BddSeq.rel f g :=
  Quotient.exact (congrArg SeqQuot.toQuot h)

private lemma exists_rep (a : SeqQuot n) : ∃ f : BddSeq n, mk f = a := by
  cases a with
  | ofQuot q =>
    obtain ⟨f, rfl⟩ := Quotient.exists_rep q
    exact ⟨f, rfl⟩

private def qZero : SeqQuot n := mk 0
private def qOne : SeqQuot n := mk 1
private def qAdd (a b : SeqQuot n) : SeqQuot n :=
  ⟨Quotient.lift₂ (fun f g => Quotient.mk (BddSeq.seqSetoid n) (f + g))
    (fun _ _ _ _ hf hg => Quotient.sound (BddSeq.rel_add hf hg)) a.toQuot b.toQuot⟩
private def qNeg (a : SeqQuot n) : SeqQuot n :=
  ⟨Quotient.lift (fun f => Quotient.mk (BddSeq.seqSetoid n) (-f))
    (fun _ _ hf => Quotient.sound (BddSeq.rel_neg hf)) a.toQuot⟩
private def qMul (a b : SeqQuot n) : SeqQuot n :=
  ⟨Quotient.lift₂ (fun f g => Quotient.mk (BddSeq.seqSetoid n) (f * g))
    (fun _ _ _ _ hf hg => Quotient.sound (BddSeq.rel_mul hf hg)) a.toQuot b.toQuot⟩
private def qSmul (c : ℂ) (a : SeqQuot n) : SeqQuot n :=
  ⟨Quotient.lift (fun f => Quotient.mk (BddSeq.seqSetoid n) (c • f))
    (fun _ _ hf => Quotient.sound (BddSeq.rel_smul c hf)) a.toQuot⟩
private def qStar (a : SeqQuot n) : SeqQuot n :=
  ⟨Quotient.lift (fun f => Quotient.mk (BddSeq.seqSetoid n) (star f))
    (fun _ _ hf => Quotient.sound (BddSeq.rel_star hf)) a.toQuot⟩
private def qNorm (a : SeqQuot n) : ℝ :=
  Quotient.lift BddSeq.seqNorm (fun _ _ h => BddSeq.seqNorm_congr h) a.toQuot

private lemma qSub_mk (f g : BddSeq n) : qAdd (mk f) (qNeg (mk g)) = mk (f - g) := by
  change mk (f + -g) = mk (f - g)
  exact congrArg mk (BddSeq.ext fun j => by simp [sub_eq_add_neg])

private lemma qNegAdd_mk (f g : BddSeq n) : qAdd (qNeg (mk f)) (mk g) = mk (g - f) := by
  change mk (-f + g) = mk (g - f)
  exact congrArg mk (BddSeq.ext fun j => by simp [sub_eq_add_neg, add_comm])

private instance : NormedRing (SeqQuot n) where
  add := qAdd
  add_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact congrArg mk (BddSeq.ext fun j => by simp [add_assoc])
  zero := qZero
  zero_add a := by
    induction a using ind
    exact congrArg mk (BddSeq.ext fun j => by simp)
  add_zero a := by
    induction a using ind
    exact congrArg mk (BddSeq.ext fun j => by simp)
  nsmul := @nsmulRec (SeqQuot n) ⟨qZero⟩ ⟨qAdd⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm a b := by
    induction a using ind; induction b using ind
    exact congrArg mk (BddSeq.ext fun j => by simp [add_comm])
  neg := qNeg
  zsmul := @zsmulRec (SeqQuot n) ⟨qZero⟩ ⟨qAdd⟩ ⟨qNeg⟩ (@nsmulRec (SeqQuot n) ⟨qZero⟩ ⟨qAdd⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by
    induction a using ind
    exact congrArg mk (BddSeq.ext fun j => by simp)
  mul := qMul
  mul_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact congrArg mk (BddSeq.ext fun j => by simp [mul_assoc])
  one := qOne
  one_mul a := by
    induction a using ind
    exact congrArg mk (BddSeq.ext fun j => by simp)
  mul_one a := by
    induction a using ind
    exact congrArg mk (BddSeq.ext fun j => by simp)
  left_distrib a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact congrArg mk (BddSeq.ext fun j => by simp [mul_add])
  right_distrib a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact congrArg mk (BddSeq.ext fun j => by simp [add_mul])
  zero_mul a := by
    induction a using ind
    exact congrArg mk (BddSeq.ext fun j => by simp)
  mul_zero a := by
    induction a using ind
    exact congrArg mk (BddSeq.ext fun j => by simp)
  norm := qNorm
  dist a b := qNorm (qAdd (qNeg a) b)
  dist_self a := by
    induction a using ind with
    | _ f =>
      rw [qNegAdd_mk]
      change BddSeq.seqNorm (f - f) = 0
      have h : f - f = 0 := BddSeq.ext fun j => by simp
      rw [h]
      exact BddSeq.seqNorm_zero
  dist_comm a b := by
    induction a using ind with
    | _ f =>
      induction b using ind with
      | _ g =>
        rw [qNegAdd_mk, qNegAdd_mk]
        change BddSeq.seqNorm (g - f) = BddSeq.seqNorm (f - g)
        have h : g - f = -(f - g) := BddSeq.ext fun j => by simp
        rw [h, BddSeq.seqNorm_neg]
  dist_triangle a b c := by
    induction a using ind with
    | _ f =>
      induction b using ind with
      | _ g =>
        induction c using ind with
        | _ k =>
          rw [qNegAdd_mk, qNegAdd_mk, qNegAdd_mk]
          change BddSeq.seqNorm (k - f) ≤ BddSeq.seqNorm (g - f) + BddSeq.seqNorm (k - g)
          have h : k - f = (g - f) + (k - g) := BddSeq.ext fun j => by simp [sub_eq_add_neg]; abel
          rw [h]
          exact BddSeq.seqNorm_add_le _ _
  eq_of_dist_eq_zero {a b} h := by
    induction a using ind with
    | _ f =>
      induction b using ind with
      | _ g =>
        change qNorm (qAdd (qNeg (mk f)) (mk g)) = 0 at h
        rw [qNegAdd_mk] at h
        exact sound (BddSeq.rel_symm ((BddSeq.seqNorm_eq_zero_iff (g - f)).mp h))
  dist_eq _ _ := rfl
  norm_mul_le a b := by
    induction a using ind with
    | _ f =>
      induction b using ind with
      | _ g =>
        exact BddSeq.seqNorm_mul_le f g

@[simp] private lemma mk_zero : mk (0 : BddSeq n) = 0 := rfl
@[simp] private lemma mk_one : mk (1 : BddSeq n) = 1 := rfl
@[simp] private lemma mk_add (f g : BddSeq n) : mk f + mk g = mk (f + g) := rfl
@[simp] private lemma mk_neg (f : BddSeq n) : -mk f = mk (-f) := rfl
@[simp] private lemma mk_mul (f g : BddSeq n) : mk f * mk g = mk (f * g) := rfl
@[simp] private lemma norm_mk (f : BddSeq n) : ‖mk f‖ = BddSeq.seqNorm f := rfl

@[simp] private lemma mk_sub (f g : BddSeq n) : mk f - mk g = mk (f - g) := by
  change qAdd (mk f) (qNeg (mk g)) = mk (f - g)
  exact qSub_mk f g

private instance : StarRing (SeqQuot n) where
  star := qStar
  star_involutive a := by
    induction a using ind with
    | _ f =>
      exact congrArg mk (BddSeq.ext fun j => by
        change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (f.val j)) = f.val j
        exact ContinuousLinearMap.adjoint_adjoint (f.val j))
  star_mul a b := by
    induction a using ind with
    | _ f =>
      induction b using ind with
      | _ g =>
        exact congrArg mk (BddSeq.ext fun j => by
          change ContinuousLinearMap.adjoint (f.val j * g.val j) =
            ContinuousLinearMap.adjoint (g.val j) * ContinuousLinearMap.adjoint (f.val j)
          exact ContinuousLinearMap.adjoint_comp (f.val j) (g.val j))
  star_add a b := by
    induction a using ind with
    | _ f =>
      induction b using ind with
      | _ g =>
        exact congrArg mk (BddSeq.ext fun j => by
          change ContinuousLinearMap.adjoint (f.val j + g.val j) =
            ContinuousLinearMap.adjoint (f.val j) + ContinuousLinearMap.adjoint (g.val j)
          exact map_add ContinuousLinearMap.adjoint (f.val j) (g.val j))

@[simp] private lemma mk_star (f : BddSeq n) : star (mk f) = mk (star f) := rfl

private instance : Module ℂ (SeqQuot n) where
  smul := qSmul
  one_smul a := by
    induction a using ind with
    | _ f => exact congrArg mk (BddSeq.ext fun j => by exact one_smul ℂ (f.val j))
  mul_smul c d a := by
    induction a using ind with
    | _ f => exact congrArg mk (BddSeq.ext fun j => by exact mul_smul c d (f.val j))
  smul_zero c := congrArg mk (BddSeq.ext fun j => by
    change c • (0 : Op n j) = 0
    ext v
    simp)
  smul_add c a b := by
    induction a using ind with
    | _ f =>
      induction b using ind with
      | _ g => exact congrArg mk (BddSeq.ext fun j => by exact smul_add c (f.val j) (g.val j))
  add_smul c d a := by
    induction a using ind with
    | _ f => exact congrArg mk (BddSeq.ext fun j => by exact add_smul c d (f.val j))
  zero_smul a := by
    induction a using ind with
    | _ f =>
      exact congrArg mk (BddSeq.ext fun j => by
        change (0 : ℂ) • f.val j = 0
        exact zero_smul ℂ (f.val j))

@[simp] private lemma mk_smul (c : ℂ) (f : BddSeq n) : c • mk f = mk (c • f) := rfl

private instance : Algebra ℂ (SeqQuot n) :=
  Algebra.ofModule
    (fun c a b => by
      induction a using ind; induction b using ind
      exact congrArg mk (BddSeq.ext fun j => by simp [smul_mul_assoc]))
    (fun c a b => by
      induction a using ind; induction b using ind
      exact congrArg mk (BddSeq.ext fun j => by simp [mul_smul_comm]))

private instance : StarModule ℂ (SeqQuot n) where
  star_smul c a := by
    induction a using ind
    exact congrArg mk (BddSeq.ext fun j => by simp)

private instance : NormedAlgebra ℂ (SeqQuot n) where
  norm_smul_le c a := by
    induction a using ind with
    | _ f =>
      exact BddSeq.seqNorm_smul_le c f

private instance : CStarRing (SeqQuot n) where
  norm_mul_self_le a := by
    induction a using ind with
    | _ f =>
      exact BddSeq.seqNorm_mul_self_le_star_mul f

/-- 由任意下界序列构造严格递增的指标序列 -/
private def buildSeq (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0
  | k + 1 => max (buildSeq M k + 1) (M (k + 1))

private lemma buildSeq_strictMono (M : ℕ → ℕ) : StrictMono (buildSeq M) :=
  strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self (buildSeq M k)) (le_max_left _ _)

private lemma buildSeq_ge (M : ℕ → ℕ) : ∀ k, M k ≤ buildSeq M k
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

/-- 商代数的完备性：通过几何级数子列与对角线拼接构造极限代表元 -/
private instance : CompleteSpace (SeqQuot n) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- 抽取相邻差小于 (1/2)^k 的子列
  have hsub : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, dist (u m) (u l) < (1 / 2 : ℝ) ^ k :=
    fun k => Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ k) (by positivity)
  choose M hM using hsub
  let φ : ℕ → ℕ := buildSeq M
  have hφ_strict : StrictMono φ := buildSeq_strictMono M
  have hφ_ge : ∀ k, M k ≤ φ k := buildSeq_ge M
  have hstep : ∀ k, ‖u (φ (k + 1)) - u (φ k)‖ < (1 / 2 : ℝ) ^ k := by
    intro k
    have h1 : M k ≤ φ (k + 1) := (hφ_ge k).trans (hφ_strict.monotone (Nat.le_succ k))
    have h2 : M k ≤ φ k := hφ_ge k
    simpa [dist_eq_norm] using hM k (φ (k + 1)) h1 (φ k) h2
  -- 为子列每一项选取 BddSeq 代表元
  have hrep : ∀ k, ∃ f : BddSeq n, mk f = u (φ k) := fun k => exists_rep (u (φ k))
  choose f hf using hrep
  have hf_diff : ∀ k, ∀ᶠ j in atTop, ‖(f (k + 1)).val j - (f k).val j‖ < (1 / 2 : ℝ) ^ k := by
    intro k
    have hlt : BddSeq.seqNorm (f (k + 1) - f k) < (1 / 2 : ℝ) ^ k := by
      have heq : mk (f (k + 1) - f k) = u (φ (k + 1)) - u (φ k) := by
        rw [← mk_sub, hf, hf]
      rw [← norm_mk, heq]
      exact hstep k
    simpa [BddSeq.sub_val] using BddSeq.eventually_lt_of_seqNorm_lt hlt
  choose K hK using fun k => eventually_atTop.mp (hf_diff k)
  -- 构造严格递增的分段阈值 N k
  let N : ℕ → ℕ := buildSeq K
  have hN_strict : StrictMono N := buildSeq_strictMono K
  have hN_ge : ∀ k, K k ≤ N k := buildSeq_ge K
  -- 对每个 j ≥ N 0，找到唯一的段标 idx j 使得 N (idx j) ≤ j < N (idx j + 1)
  have hidx_ex : ∀ j, N 0 ≤ j → ∃ k, N k ≤ j ∧ j < N (k + 1) := by
    intro j hj
    have hbound : ∃ k, j < N k := ⟨j + 1, lt_of_lt_of_le (Nat.lt_succ_self j) (hN_strict.id_le (j + 1))⟩
    classical
    set m := Nat.find hbound with hm_def
    have hm_gt : j < N m := Nat.find_spec hbound
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0] at hm_gt
      omega
    refine ⟨m - 1, ?_, by rwa [Nat.sub_add_cancel hm_pos]⟩
    have hle : ¬ j < N (m - 1) := by
      rw [hm_def]
      exact Nat.find_min hbound (Nat.sub_lt hm_pos Nat.one_pos)
    omega
  -- 关键几何估计：当 j ≥ N k 且 m ≤ k 时，‖f k j - f m j‖ ≤ 2 * (1/2)^m
  have htelescope : ∀ m k j, m ≤ k → N k ≤ j →
      ‖(f k).val j - (f m).val j‖ ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m k j hmk hj
    have hsum : ‖(f k).val j - (f m).val j‖ ≤
        ∑ r ∈ Finset.Ico m k, ‖(f (r + 1)).val j - (f r).val j‖ := by
      clear hj
      induction k, hmk using Nat.le_induction with
      | base => simp
      | succ k hmk ih =>
        rw [Finset.sum_Ico_succ_top hmk]
        have htri : ‖(f (k + 1)).val j - (f m).val j‖ ≤
            ‖(f k).val j - (f m).val j‖ + ‖(f (k + 1)).val j - (f k).val j‖ := by
          have : (f (k + 1)).val j - (f m).val j =
              ((f k).val j - (f m).val j) + ((f (k + 1)).val j - (f k).val j) := by abel
          rw [this]
          exact norm_add_le _ _
        exact htri.trans (add_le_add ih le_rfl)
    have hterm : ∑ r ∈ Finset.Ico m k, ‖(f (r + 1)).val j - (f r).val j‖ ≤
        ∑ r ∈ Finset.Ico m k, (1 / 2 : ℝ) ^ r := by
      refine Finset.sum_le_sum fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      have hNr : N r ≤ j := (hN_strict.monotone hr.2.le).trans hj
      exact (hK r j ((hN_ge r).trans hNr)).le
    have hgeom : ∑ r ∈ Finset.Ico m k, (1 / 2 : ℝ) ^ r =
        2 * (1 / 2 : ℝ) ^ m - 2 * (1 / 2 : ℝ) ^ k := by
      clear hsum hterm hj
      induction k, hmk using Nat.le_induction with
      | base => simp
      | succ k hmk ih =>
        rw [Finset.sum_Ico_succ_top hmk, ih]
        ring
    have hge0 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
    linarith [hsum, hterm, hgeom, hge0]
  -- 构造对角线拼接序列 g
  classical
  let gVal : ∀ j : ℕ, Op n j := fun j =>
    if h : N 0 ≤ j then (f (Classical.choose (hidx_ex j h))).val j else 0
  have hg_diff : ∀ m j, N m ≤ j → ‖gVal j - (f m).val j‖ ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m j hmj
    have h0j : N 0 ≤ j := (hN_strict.monotone (Nat.zero_le m)).trans hmj
    simp only [gVal, dif_pos h0j]
    set k := Classical.choose (hidx_ex j h0j)
    have hk_spec : N k ≤ j ∧ j < N (k + 1) := Classical.choose_spec (hidx_ex j h0j)
    have hmk : m ≤ k := by
      have hlt : N m < N (k + 1) := lt_of_le_of_lt hmj hk_spec.2
      exact Nat.lt_succ_iff.mp (hN_strict.lt_iff_lt.mp hlt)
    exact htelescope m k j hmk hk_spec.1
  have hg_bdd : ∃ C : ℝ, ∀ j : ℕ, ‖gVal j‖ ≤ C := by
    obtain ⟨C0, hC0⟩ := (f 0).bdd
    refine ⟨max C0 0 + 2, fun j => ?_⟩
    by_cases h0j : N 0 ≤ j
    · have hd := hg_diff 0 j h0j
      simp only [pow_zero, mul_one] at hd
      have htri : ‖gVal j‖ ≤ ‖gVal j - (f 0).val j‖ + ‖(f 0).val j‖ := by
        simpa [sub_add_cancel] using norm_add_le (gVal j - (f 0).val j) ((f 0).val j)
      linarith [hC0 j, le_max_left C0 0]
    · simp only [gVal, dif_neg h0j, norm_zero]
      linarith [le_max_right C0 0]
  let g : BddSeq n := ⟨gVal, hg_bdd⟩
  refine ⟨mk g, ?_⟩
  have hsub_tendsto : Tendsto (u ∘ φ) atTop (𝓝 (mk g)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.const_mul 2
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨M0, fun m hm => ?_⟩
    have hdist : dist (u (φ m)) (mk g) ≤ 2 * (1 / 2 : ℝ) ^ m := by
      rw [dist_comm, dist_eq_norm, ← hf m, mk_sub, norm_mk]
      exact BddSeq.seqNorm_le_of_eventually
        (eventually_atTop.mpr ⟨N m, fun j hj => hg_diff m j hj⟩)
    have hlt := hM0 m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt hdist hlt
  exact tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop hsub_tendsto

private instance : CStarAlgebra (SeqQuot n) := CStarAlgebra.mk

/-- 商代数满足直接有限性：a * b = 1 推出 b * a = 1 -/
private lemma mul_eq_one_comm (a b : SeqQuot n) (hab : a * b = 1) : b * a = 1 := by
  induction a using ind with
  | _ f =>
    induction b using ind with
    | _ g =>
      have hrel : BddSeq.rel (f * g) 1 := exact hab
      obtain ⟨Cf, hCf⟩ := f.bdd
      obtain ⟨Cg, hCg⟩ := g.bdd
      let Mf := max Cf 0
      let Mg := max Cg 0
      have hCf' : ∀ j, ‖f.val j‖ ≤ Mf := fun j => (hCf j).trans (le_max_left _ _)
      have hCg' : ∀ j, ‖g.val j‖ ≤ Mg := fun j => (hCg j).trans (le_max_left _ _)
      have hev_half : ∀ᶠ j in atTop, ‖f.val j * g.val j - 1‖ < (1 / 2 : ℝ) := by
        have hlt := (Metric.tendsto_atTop.mp hrel) (1 / 2) (by norm_num)
        obtain ⟨N, hN⟩ := hlt
        refine eventually_atTop.mpr ⟨N, fun j hj => ?_⟩
        have := hN j hj
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        exact this
      have hbound : ∀ᶠ j in atTop,
          ‖g.val j * f.val j - 1‖ ≤ 2 * Mg * Mf * ‖f.val j * g.val j - 1‖ := by
        filter_upwards [hev_half] with j hj
        set r : Op n j := 1 - f.val j * g.val j
        have hr_norm : ‖r‖ = ‖f.val j * g.val j - 1‖ := norm_sub_rev 1 (f.val j * g.val j)
        have hr_lt1 : ‖r‖ < 1 := by linarith
        let u : (Op n j)ˣ := Units.oneSub r hr_lt1
        have hu_val : (u : Op n j) = f.val j * g.val j := by
          simp [u, Units.oneSub, r]
        have hright : f.val j * (g.val j * (↑u⁻¹ : Op n j)) = 1 := by
          rw [← mul_assoc, ← hu_val, Units.mul_inv]
        -- 利用有限维矩阵环上行列式可逆推出左逆即右逆
        have hleft : (g.val j * (↑u⁻¹ : Op n j)) * f.val j = 1 := by
          let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (n j))
          have hright_m : e.symm (f.val j) * e.symm (g.val j * (↑u⁻¹ : Op n j)) = 1 := by
            rw [← map_mul, hright, map_one]
          have hdet : (e.symm (f.val j)).det * (e.symm (g.val j * (↑u⁻¹ : Op n j))).det = 1 := by
            rw [← Matrix.det_mul, hright_m, Matrix.det_one]
          obtain ⟨w, hw⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr
            (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet))
          have hB : e.symm (g.val j * (↑u⁻¹ : Op n j)) = (↑w⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
            rw [← hw] at hright_m
            calc e.symm (g.val j * (↑u⁻¹ : Op n j))
                = (↑w⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
                    ((w : Matrix (Fin (n j)) (Fin (n j)) ℂ) * e.symm (g.val j * (↑u⁻¹ : Op n j))) := by
                  rw [← mul_assoc, Units.inv_mul, one_mul]
              _ = (↑w⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by rw [hright_m, mul_one]
          have hleft_m : e.symm (g.val j * (↑u⁻¹ : Op n j)) * e.symm (f.val j) = 1 := by
            rw [hB, ← hw, Units.inv_mul]
          have hleft_op : e (e.symm (g.val j * (↑u⁻¹ : Op n j)) * e.symm (f.val j)) = e 1 :=
            congrArg e hleft_m
          simpa [map_mul, map_one] using hleft_op
        -- 计算 g j * f j - 1 = - g j * r * u⁻¹ * f j
        have h1_u : (1 - r) * (↑u⁻¹ : Op n j) = 1 := by
          have h1 : (u : Op n j) * (↑u⁻¹ : Op n j) = 1 := Units.mul_inv u
          have hu_eq : (u : Op n j) = 1 - r := by simp [hu_val, r]
          rwa [hu_eq] at h1
        have h3_u : (↑u⁻¹ : Op n j) - r * (↑u⁻¹ : Op n j) = 1 := by
          simpa [sub_mul, one_mul] using h1_u
        have huinv_sub : (1 : Op n j) - (↑u⁻¹ : Op n j) = -r * (↑u⁻¹ : Op n j) := by
          calc (1 : Op n j) - (↑u⁻¹ : Op n j)
              = ((↑u⁻¹ : Op n j) - r * (↑u⁻¹ : Op n j)) - (↑u⁻¹ : Op n j) := by rw [h3_u]
            _ = -(r * (↑u⁻¹ : Op n j)) := sub_sub_cancel_left _ _
            _ = -r * (↑u⁻¹ : Op n j) := (neg_mul r _).symm
        have hdiff_eq : g.val j * f.val j - 1 = g.val j * (-r * (↑u⁻¹ : Op n j)) * f.val j := by
          calc g.val j * f.val j - 1
              = g.val j * 1 * f.val j - (g.val j * (↑u⁻¹ : Op n j)) * f.val j := by
                rw [mul_one, hleft]
            _ = g.val j * (1 - (↑u⁻¹ : Op n j)) * f.val j := by
                simp [mul_sub, sub_mul, mul_assoc]
            _ = g.val j * (-r * (↑u⁻¹ : Op n j)) * f.val j := by rw [huinv_sub]
        have huinv_norm : ‖(↑u⁻¹ : Op n j)‖ ≤ 2 := by
          have h3 : (↑u⁻¹ : Op n j) = 1 + r * (↑u⁻¹ : Op n j) := eq_add_of_sub_eq h3_u
          have htri : ‖(↑u⁻¹ : Op n j)‖ ≤ ‖(1 : Op n j)‖ + ‖r * (↑u⁻¹ : Op n j)‖ := by
            conv_lhs => rw [h3]
            exact norm_add_le _ _
          have h1le : ‖(1 : Op n j)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          have hrmul : ‖r * (↑u⁻¹ : Op n j)‖ ≤ (1 / 2) * ‖(↑u⁻¹ : Op n j)‖ := by
            calc ‖r * (↑u⁻¹ : Op n j)‖ ≤ ‖r‖ * ‖(↑u⁻¹ : Op n j)‖ := norm_mul_le _ _
              _ ≤ (1 / 2) * ‖(↑u⁻¹ : Op n j)‖ := by
                exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          linarith
        rw [hdiff_eq]
        calc ‖g.val j * (-r * (↑u⁻¹ : Op n j)) * f.val j‖
            ≤ ‖g.val j * (-r * (↑u⁻¹ : Op n j))‖ * ‖f.val j‖ := norm_mul_le _ _
          _ ≤ (‖g.val j‖ * ‖-r * (↑u⁻¹ : Op n j)‖) * ‖f.val j‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (‖g.val j‖ * (‖-r‖ * ‖(↑u⁻¹ : Op n j)‖)) * ‖f.val j‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ (Mg * (‖r‖ * 2)) * Mf := by
              rw [norm_neg]
              have hMg0 : 0 ≤ Mg := le_max_right _ _
              have hMf0 : 0 ≤ Mf := le_max_right _ _
              gcongr
              · exact hCg' j
              · exact hCf' j
          _ = 2 * Mg * Mf * ‖f.val j * g.val j - 1‖ := by rw [hr_norm]; ring
      apply SeqQuot.sound
      change Tendsto (fun j => ‖g.val j * f.val j - 1‖) atTop (𝓝 0)
      have hlim : Tendsto (fun j => 2 * Mg * Mf * ‖f.val j * g.val j - 1‖) atTop (𝓝 0) := by
        simpa using hrel.const_mul (2 * Mg * Mf)
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

end SeqQuot

end
end Green100H1Proof
