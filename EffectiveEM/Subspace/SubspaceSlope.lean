import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import EffectiveEM.Subspace.WeightBasis

open Module

namespace EffectiveEM.Subspace

/-- The diagonal operator with eigenvalues `-a i`. -/
def diagonal {α : Type*} (a : α → ℕ) : (α → ℚ) →ₗ[ℚ] (α → ℚ) where
  toFun v i := -(a i : ℚ) * v i
  map_add' v w := funext fun i => mul_add _ _ _
  map_smul' c v := funext fun i => by simp [mul_left_comm]

section Slope

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {ι : Type*}

/-- The common kernel of the rows whose weight is at least `i`. -/
def filtrationKernel (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (i : ℕ) : Submodule ℚ V :=
  ⨅ j : {j // i ≤ b j}, LinearMap.ker (f j)

/-- Sum of codimensions of the positive levels of the restricted filtration. -/
noncomputable def filtrationCost (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (B : ℕ)
    (W : Submodule ℚ V) : ℕ :=
  ∑ i ∈ Finset.range B, (finrank ℚ W - finrank ℚ (W ⊓ filtrationKernel f b (i + 1) :
    Submodule ℚ V))

private theorem codim_inf_submodular (K W₁ W₂ : Submodule ℚ V) :
    (finrank ℚ (W₁ ⊔ W₂ : Submodule ℚ V) - finrank ℚ ((W₁ ⊔ W₂) ⊓ K : Submodule ℚ V)) +
      (finrank ℚ (W₁ ⊓ W₂ : Submodule ℚ V) - finrank ℚ ((W₁ ⊓ W₂) ⊓ K : Submodule ℚ V)) ≤
    (finrank ℚ W₁ - finrank ℚ (W₁ ⊓ K : Submodule ℚ V)) +
      (finrank ℚ W₂ - finrank ℚ (W₂ ⊓ K : Submodule ℚ V)) := by
  have hle : (W₁ ⊓ K) ⊔ (W₂ ⊓ K) ≤ (W₁ ⊔ W₂) ⊓ K :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have hinf : (W₁ ⊓ K) ⊓ (W₂ ⊓ K) = (W₁ ⊓ W₂) ⊓ K := by
    simp [inf_comm, inf_left_comm]
  have h₁ := Submodule.finrank_mono hle
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (W₁ ⊓ K) (W₂ ⊓ K)
  rw [hinf] at h₂
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have h₄ := Submodule.finrank_mono (inf_le_left : W₁ ⊓ K ≤ W₁)
  have h₅ := Submodule.finrank_mono (inf_le_left : W₂ ⊓ K ≤ W₂)
  have h₆ := Submodule.finrank_mono (inf_le_left : (W₁ ⊔ W₂) ⊓ K ≤ W₁ ⊔ W₂)
  have h₇ := Submodule.finrank_mono (inf_le_left : (W₁ ⊓ W₂) ⊓ K ≤ W₁ ⊓ W₂)
  omega

theorem filtrationCost_submodular (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (B : ℕ)
    (W₁ W₂ : Submodule ℚ V) :
    filtrationCost f b B (W₁ ⊔ W₂) + filtrationCost f b B (W₁ ⊓ W₂) ≤
    filtrationCost f b B W₁ + filtrationCost f b B W₂ := by
  simp only [filtrationCost, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => codim_inf_submodular (filtrationKernel f b (i + 1)) W₁ W₂

omit [FiniteDimensional ℚ V] in
theorem filtrationCost_le (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (B : ℕ)
    (W : Submodule ℚ V) : filtrationCost f b B W ≤ B * finrank ℚ W := by
  calc
    _ ≤ ∑ _i ∈ Finset.range B, finrank ℚ W := Finset.sum_le_sum fun _ _ => Nat.sub_le ..
    _ = _ := by simp

omit [FiniteDimensional ℚ V] in
@[simp] theorem filtrationCost_bot (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (B : ℕ) :
    filtrationCost f b B ⊥ = 0 := by
  simp [filtrationCost]

omit [FiniteDimensional ℚ V] in
/-- Invariance under a linear endomorphism. -/
def Stable (A : V →ₗ[ℚ] V) (W : Submodule ℚ V) : Prop := W ≤ W.comap A

omit [FiniteDimensional ℚ V] in
theorem Stable.sup {A : V →ₗ[ℚ] V} {W₁ W₂ : Submodule ℚ V}
    (h₁ : Stable A W₁) (h₂ : Stable A W₂) : Stable A (W₁ ⊔ W₂) :=
  sup_le (h₁.trans (Submodule.comap_mono le_sup_left))
    (h₂.trans (Submodule.comap_mono le_sup_right))

omit [FiniteDimensional ℚ V] in
theorem Stable.inf {A : V →ₗ[ℚ] V} {W₁ W₂ : Submodule ℚ V}
    (h₁ : Stable A W₁) (h₂ : Stable A W₂) : Stable A (W₁ ⊓ W₂) :=
  fun _ hx => ⟨h₁ hx.1, h₂ hx.2⟩

/-- The weighted filtration cost per dimension on a nonzero subspace. -/
noncomputable def slope (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (B : ℕ)
    (W : Submodule ℚ V) : ℚ := filtrationCost f b B W / (finrank ℚ W : ℚ)

private theorem subspace_finrank_pos {W : Submodule ℚ V} (hW : W ≠ ⊥) :
    0 < finrank ℚ W :=
  Nat.pos_of_ne_zero (fun h => hW ((Submodule.finrank_eq_zero).mp h))

/-- The nonzero invariant minimizers are closed under sums. -/
theorem slope_sup_eq_of_minimal (A : V →ₗ[ℚ] V) (f : ι → V →ₗ[ℚ] ℚ)
    (b : ι → ℕ) (B : ℕ) {μ : ℚ} {W₁ W₂ : Submodule ℚ V}
    (hW₁ : Stable A W₁) (hW₂ : Stable A W₂) (hn₁ : W₁ ≠ ⊥)
    (hmin : ∀ W : Submodule ℚ V, Stable A W → W ≠ ⊥ → μ ≤ slope f b B W)
    (hμ₁ : slope f b B W₁ = μ) (hμ₂ : slope f b B W₂ = μ) :
    slope f b B (W₁ ⊔ W₂) = μ := by
  have hn : W₁ ⊔ W₂ ≠ ⊥ := by
    intro he
    exact hn₁ (eq_bot_iff.mpr (he ▸ le_sup_left))
  apply le_antisymm _ (hmin _ (hW₁.sup hW₂) hn)
  have rank_pos {W : Submodule ℚ V} (h : W ≠ ⊥) : 0 < (finrank ℚ W : ℚ) := by
    exact_mod_cast subspace_finrank_pos h
  have cost_min (W : Submodule ℚ V) (hW : Stable A W) :
      μ * (finrank ℚ W : ℚ) ≤ filtrationCost f b B W := by
    by_cases h : W = ⊥
    · subst W
      simp
    · exact (le_div_iff₀ (rank_pos h)).mp (hmin W hW h)
  have cost_eq (W : Submodule ℚ V) (h : slope f b B W = μ) :
      (filtrationCost f b B W : ℚ) = μ * (finrank ℚ W : ℚ) := by
    by_cases hn : W = ⊥
    · simp [hn]
    · exact (div_eq_iff (rank_pos hn).ne').mp h
  have hc : (filtrationCost f b B (W₁ ⊔ W₂) : ℚ) + filtrationCost f b B (W₁ ⊓ W₂) ≤
      filtrationCost f b B W₁ + filtrationCost f b B W₂ := by
    exact_mod_cast filtrationCost_submodular f b B W₁ W₂
  have hd : (finrank ℚ (W₁ ⊔ W₂ : Submodule ℚ V) : ℚ) +
      finrank ℚ (W₁ ⊓ W₂ : Submodule ℚ V) = finrank ℚ W₁ + finrank ℚ W₂ := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hmul := congrArg (μ * ·) hd
  simp only [mul_add] at hmul
  apply (div_le_iff₀ (rank_pos hn)).mpr
  linarith only [hc, hmul, cost_min _ (hW₁.inf hW₂), cost_eq _ hμ₁, cost_eq _ hμ₂]

/-- Lemma 2.2. There is a unique largest nonzero invariant subspace of least slope. -/
theorem existsUnique_maximal_minimal_slope (A : V →ₗ[ℚ] V) (f : ι → V →ₗ[ℚ] ℚ)
    (b : ι → ℕ) (B : ℕ) (hne : (⊤ : Submodule ℚ V) ≠ ⊥) :
    ∃! U : Submodule ℚ V, Stable A U ∧ U ≠ ⊥ ∧
      (∀ W : Submodule ℚ V, Stable A W → W ≠ ⊥ → slope f b B U ≤ slope f b B W) ∧
      (∀ W : Submodule ℚ V, Stable A W → W ≠ ⊥ → slope f b B W = slope f b B U → W ≤ U) := by
  let S := {W : Submodule ℚ V | Stable A W ∧ W ≠ ⊥}
  have htop : ⊤ ∈ S := ⟨by simp [Stable], hne⟩
  have hS : (slope f b B '' S).Finite := by
    refine (((Set.finite_le_nat (B * finrank ℚ V)).prod
      (Set.finite_le_nat (finrank ℚ V))).image
      (fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))).subset ?_
    rintro _ ⟨W, _, rfl⟩
    exact ⟨(filtrationCost f b B W, finrank ℚ W),
      ⟨(filtrationCost_le f b B W).trans (Nat.mul_le_mul_left B W.finrank_le), W.finrank_le⟩,
      rfl⟩
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hμ⟩ :=
    Set.exists_min_image _ id hS ⟨_, ⟨⊤, htop, rfl⟩⟩
  have hmin (W : Submodule ℚ V) (hW : Stable A W) (hn : W ≠ ⊥) :
      slope f b B U₀ ≤ slope f b B W := hμ _ ⟨W, ⟨hW, hn⟩, rfl⟩
  let T := {W : Submodule ℚ V | W ∈ S ∧ slope f b B W = slope f b B U₀}
  have hT : ((fun W : Submodule ℚ V => finrank ℚ W) '' T).Finite := by
    apply (Set.finite_le_nat (finrank ℚ V)).subset
    rintro _ ⟨W, _, rfl⟩
    exact W.finrank_le
  obtain ⟨_, ⟨U, ⟨⟨hU, hnU⟩, hμU⟩, rfl⟩, hmax⟩ :=
    Set.exists_max_image _ id hT ⟨_, ⟨U₀, ⟨hU₀, rfl⟩, rfl⟩⟩
  have hgreatest (W : Submodule ℚ V) (hW : Stable A W) (hn : W ≠ ⊥)
      (heq : slope f b B W = slope f b B U) : W ≤ U := by
    have hsum : U ⊔ W ∈ T :=
      ⟨⟨hU.sup hW, fun h => hnU (eq_bot_iff.mpr (h ▸ le_sup_left))⟩,
        slope_sup_eq_of_minimal A f b B hU hW hnU hmin hμU (heq.trans hμU)⟩
    have hEq := Submodule.eq_of_le_of_finrank_le (le_sup_left : U ≤ U ⊔ W)
      (hmax _ ⟨U ⊔ W, hsum, rfl⟩)
    exact hEq ▸ le_sup_right
  refine ⟨U, ⟨hU, hnU, fun W hW hn => hμU.trans_le (hmin W hW hn), hgreatest⟩, ?_⟩
  intro W ⟨hW, hn, hminW, hgreatestW⟩
  have heq := le_antisymm (hminW U hU hnU) (hμU.trans_le (hmin W hW hn))
  exact le_antisymm (hgreatest W hW hn heq) (hgreatestW U hU hnU heq.symm)

private def thresholdSpan (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (W : Submodule ℚ V)
    (k : ℕ) : Submodule ℚ (Dual ℚ W) :=
  Submodule.span ℚ (Set.range fun i : {i // k ≤ b i} => W.dualRestrict (f i))

private theorem finrank_thresholdSpan (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (W : Submodule ℚ V)
    (k : ℕ) : finrank ℚ (thresholdSpan f b W k) =
      finrank ℚ W - finrank ℚ (W ⊓ filtrationKernel f b k : Submodule ℚ V) := by
  let L := W ⊓ filtrationKernel f b k
  have hle : L ≤ W := inf_le_left
  have hc : (thresholdSpan f b W k).dualCoannihilator = L.comap W.subtype := by
    ext ⟨v, hv⟩
    rw [Submodule.mem_dualCoannihilator, Submodule.mem_comap]
    change (∀ ψ ∈ thresholdSpan f b W k, ψ ⟨v, hv⟩ = 0) ↔ v ∈ L
    constructor
    · intro h
      refine ⟨hv, ?_⟩
      change v ∈ filtrationKernel f b k
      rw [filtrationKernel, Submodule.mem_iInf]
      intro j
      exact h _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro ⟨_, h⟩
      change v ∈ filtrationKernel f b k at h
      rw [filtrationKernel, Submodule.mem_iInf] at h
      intro ψ hψ
      have hker : thresholdSpan f b W k ≤ LinearMap.ker (Module.Dual.eval ℚ W ⟨v, hv⟩) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact h j
      exact hker hψ
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq (thresholdSpan f b W k)
  rw [hc, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hd
  dsimp only [L] at hd
  omega

private theorem sum_weight_layers {κ : Type*} [Fintype κ] (w : κ → ℕ) (B : ℕ)
    (hw : ∀ i, w i ≤ B) :
    (∑ k ∈ Finset.range B, Fintype.card {i // k + 1 ≤ w i}) = ∑ i, w i := by
  classical
  calc
    _ = ∑ k ∈ Finset.range B, ∑ i, if k + 1 ≤ w i then (1 : ℕ) else 0 := by
      exact Finset.sum_congr rfl fun k _ => by simp [Fintype.card_subtype]
    _ = _ := ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hr : (Finset.range B).filter (fun k => k + 1 ≤ w i) = Finset.range (w i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have := hw i
    omega
  simp only [Finset.sum_boole, hr, Finset.card_range, Nat.cast_id]

/-- The weight of any basis selected from the restricted rows is bounded by the filtration cost. -/
theorem basis_weight_le_filtrationCost (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (B : ℕ)
    (hb : ∀ i, b i ≤ B) (W : Submodule ℚ V) {κ : Type*} [Fintype κ]
    (s : κ → ι) (basis : Basis κ ℚ (Dual ℚ W))
    (heq : ∀ i, basis i = W.dualRestrict (f (s i))) :
    ∑ i, b (s i) ≤ filtrationCost f b B W := by
  classical
  change (∑ i, (b ∘ s) i) ≤ _
  rw [← sum_weight_layers (b ∘ s) B (fun i => hb (s i))]
  apply Finset.sum_le_sum
  intro k _
  let β := {i : κ // k + 1 ≤ b (s i)}
  let restricted : β → Dual ℚ W := fun i => basis i
  have hli : LinearIndependent ℚ restricted := basis.linearIndependent.comp _ Subtype.val_injective
  change Fintype.card β ≤ _
  rw [← finrank_span_eq_card hli, ← finrank_thresholdSpan]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨⟨s i, i.property⟩, (heq i).symm⟩

/-- A maximum-weight restricted basis realizes the codimension sum and expands each row using
only basis rows of at least its weight. -/
theorem exists_basis_weight_eq_filtrationCost [Fintype ι]
    (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (B : ℕ) (hb : ∀ i, b i ≤ B)
    (hspan : Submodule.span ℚ (Set.range f) = ⊤) (W : Submodule ℚ V) :
    ∃ (s : Fin (finrank ℚ (Dual ℚ W)) ↪ ι) (basis : Basis (Fin (finrank ℚ (Dual ℚ W))) ℚ (Dual ℚ W)),
      (∀ i, basis i = W.dualRestrict (f (s i))) ∧
      (∑ i, b (s i)) = filtrationCost f b B W ∧
      ∀ i j, basis.repr (W.dualRestrict (f i)) j ≠ 0 → b i ≤ b (s j) := by
  classical
  let g := W.dualRestrict ∘ f
  have hsp : Submodule.span ℚ (Set.range g) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_top,
      LinearMap.range_eq_top.mpr Subspace.dualRestrict_surjective]
  obtain ⟨s, basis, heq, hweight⟩ := WeightBasis.exists_weight_max_basis
    g (fun i => (b i : ℝ)) hsp
  have hw i j (h : basis.repr (g i) j ≠ 0) : b i ≤ b (s j) := by
    exact_mod_cast hweight i j h
  refine ⟨s, basis, heq, le_antisymm (basis_weight_le_filtrationCost f b B hb W s basis heq) ?_, hw⟩
  change _ ≤ ∑ i, (b ∘ s) i
  rw [← sum_weight_layers (b ∘ s) B (fun i => hb (s i))]
  apply Finset.sum_le_sum
  intro k _
  let β := {i : Fin (finrank ℚ (Dual ℚ W)) // k + 1 ≤ b (s i)}
  let restricted : β → Dual ℚ W := fun i => basis i
  have hli : LinearIndependent ℚ restricted := basis.linearIndependent.comp _ Subtype.val_injective
  change _ ≤ Fintype.card β
  rw [← finrank_span_eq_card hli, ← finrank_thresholdSpan]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change g i ∈ Submodule.span ℚ (Set.range restricted)
  rw [← basis.sum_repr (g i)]
  apply Submodule.sum_mem
  intro j _
  by_cases hn : basis.repr (g i) j = 0
  · simp [hn]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨j, i.property.trans (hw i j hn)⟩, rfl⟩)

omit [FiniteDimensional ℚ V] in
/-- On the subspace, the selected weighted rows impose all origin conditions. -/
theorem weighted_vanishing_of_basis {κ : Type*} [Fintype κ] (W : Submodule ℚ V)
    (f : ι → V →ₗ[ℚ] ℚ) (b : ι → ℕ) (select : κ → ι) (basis : Basis κ ℚ (Dual ℚ W))
    (hweight : ∀ i j, basis.repr (W.dualRestrict (f i)) j ≠ 0 → b i ≤ b (select j))
    (v : ℕ → W) (S : ℕ) (hvan : ∀ j k, k < S * b (select j) → basis j (v k) = 0) :
    ∀ i k, k < S * b i → f i (v k : V) = 0 := by
  intro i k hk
  change (W.dualRestrict (f i)) (v k) = 0
  have he := congrArg (fun g : Dual ℚ W => g (v k)) (basis.sum_repr (W.dualRestrict (f i)))
  rw [← he, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : basis.repr (W.dualRestrict (f i)) j = 0
  · simp [h]
  · rw [LinearMap.smul_apply, hvan j k (hk.trans_le (Nat.mul_le_mul_left S (hweight i j h))),
      smul_zero]

end Slope

/-- Two ordered rational slopes with denominators at most `m` differ by at least `1/m²`. -/
theorem slope_separation {a b c d m : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hbm : b ≤ m) (hdm : d ≤ m) (hlt : (a : ℚ) / b < (c : ℚ) / d) :
    (1 : ℚ) / (m : ℚ)^2 ≤ (c : ℚ) / d - (a : ℚ) / b := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hm' : (0 : ℚ) < m := by exact_mod_cast hb.trans_le hbm
  have hcross : (a : ℚ) * d < (c : ℚ) * b := (div_lt_div_iff₀ hb' hd').mp hlt
  have hcross' : a * d + 1 ≤ c * b := by
    exact Nat.succ_le_of_lt (by exact_mod_cast hcross)
  have hgap : (1 : ℚ) ≤ (c : ℚ) * b - (a : ℚ) * d := by
    have h : (a : ℚ) * d + 1 ≤ (c : ℚ) * b := by exact_mod_cast hcross'
    linarith only [h]
  calc
    (1 : ℚ) / (m : ℚ)^2 ≤ 1 / ((d : ℚ) * b) := by
      apply (div_le_div_iff₀ (pow_pos hm' _) (mul_pos hd' hb')).mpr
      simp only [one_mul]
      rw [pow_two]
      exact mul_le_mul (by exact_mod_cast hdm) (by exact_mod_cast hbm) hb'.le hm'.le
    _ ≤ ((c : ℚ) * b - (a : ℚ) * d) / ((d : ℚ) * b) :=
      div_le_div_of_nonneg_right hgap (mul_pos hd' hb').le
    _ = (c : ℚ) / d - (a : ℚ) / b := by
      rw [div_sub_div _ _ hd'.ne' hb'.ne', mul_comm (d : ℚ) a]

end EffectiveEM.Subspace
