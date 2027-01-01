import EffectiveEM.Descent.BoundedReduction
import EffectiveEM.Descent.FixedMatrixDescent

/-! # Uniform integer bounds for the fixed-matrix descent -/

open scoped BigOperators Matrix Polynomial

namespace EffectiveEM.Descent

open EffectiveEM.Subspace Matrix Polynomial

/-- The coefficient embedding of the finite-dimensional space used in every step. -/
noncomputable def descentCoordinates {μ : Type*} {L : ℕ} :
    DescentSpace μ L →ₗ[ℚ] (DescentMonomial μ L → ℚ) :=
  LinearMap.pi fun r => (MvPolynomial.lcoeff ℚ r.val).comp (DescentSpace μ L).subtype

theorem descentCoordinates_injective {μ : Type*} {L : ℕ} :
    Function.Injective (descentCoordinates (μ := μ) (L := L)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  apply Subtype.ext
  apply MvPolynomial.ext
  intro r
  rw [Submodule.coe_zero, AddMonoidAlgebra.coeff_zero]
  by_contra hn
  have hmem : r.sum (fun _ e => e) ≤ L :=
    (MvPolynomial.mem_restrictSupport_iff ℚ).mp p.property
      (MvPolynomial.mem_support_iff.mpr hn)
  exact hn (congrFun hp ⟨r, hmem⟩)

private theorem integral_monomial {μ : Type*} {L H : ℕ} (hH : 1 ≤ H)
    (p : DescentSpace μ L)
    (hp : p.val = 0 ∨ ∃ r, p.val = MvPolynomial.monomial r 1) :
    IntegralHeight descentCoordinates H p := by
  classical
  intro r
  change ∃ a : ℤ, |a| ≤ (H : ℤ) ∧ p.val.coeff r.val = (a : ℚ)
  rcases hp with hz | ⟨t, ht⟩
  · exact ⟨0, by simp, by simp [hz]⟩
  rw [ht, MvPolynomial.coeff_monomial]
  split
  · exact ⟨1, by simpa using hH, by simp⟩
  · exact ⟨0, by simp, by simp⟩

private theorem extend_bounded_span {ρ E ι β : Type*} [Fintype ι] [Fintype β]
    [AddCommGroup E] [Module ℚ E] (coord : E →ₗ[ℚ] (ρ → ℚ))
    {I : Submodule ℚ E} {H S : ℕ} (hI : BoundedSpan coord H I) (hHS : H ≤ S)
    (basis : β → E) (hb : ∀ t, IntegralHeight coord 1 (basis t))
    (w : ι × β → ℤ) (hw : ∑ it, |(w it : ℝ)| ≤ (S : ℝ)) :
    BoundedSpan coord S (I ⊔ Submodule.span ℚ
      (Set.range fun i => ∑ t, (w (i, t) : ℚ) • basis t)) := by
  classical
  obtain ⟨s, hs, hh⟩ := hI
  rw [hs, ← Submodule.span_union]
  refine ⟨_, rfl, ?_⟩
  rintro x (hx | ⟨i, rfl⟩) r
  · obtain ⟨a, ha, he⟩ := hh x hx r
    exact ⟨a, ha.trans (by exact_mod_cast hHS), he⟩
  choose b hb₁ hbe using fun t => hb t r
  refine ⟨∑ t, w (i, t) * b t, ?_, ?_⟩
  · have hi : ∑ t, |w (i, t)| ≤ (S : ℤ) := by
      have ht : ∑ t, |(w (i, t) : ℝ)| ≤ (S : ℝ) := by
        rw [Fintype.sum_prod_type] at hw
        exact (Finset.single_le_sum (f := fun j => ∑ t, |(w (j, t) : ℝ)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hw
      exact_mod_cast ht
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans (Finset.sum_le_sum ?_) hi
    intro t _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by simpa using hb₁ t)
  · simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, hbe, smul_eq_mul,
      Int.cast_sum, Int.cast_mul]

set_option maxHeartbeats 600000 in
private theorem bounded_step_of_rows {ρ E ι β σ : Type*} [AddCommGroup E] [Module ℚ E]
    [Fintype ι] [Fintype β] [Fintype σ] {D H S L : ℕ} {J : ℤ}
    (R : Matrix σ (ι × β) ℤ[X])
    (coord : E →ₗ[ℚ] (ρ → ℚ)) (I : Submodule ℚ E) (hI : BoundedSpan coord H I)
    (basis : β → E) (hind : LinearIndependent ℚ (fun t => I.mkQ (basis t)))
    (hb : ∀ t, IntegralHeight coord 1 (basis t)) (j : ℕ) (hj : j ≤ L)
    (hHS : H ≤ S) (hS : 1 ≤ S) (hJS : |(J : ℝ)| ≤ (S : ℝ))
    (w : ι × β → ℤ) (hw : w ≠ 0) (hwS : ∑ it, |(w it : ℝ)| ≤ (S : ℝ))
    (hbox : ∀ (q : ℝ) (x : ι × β → ℤ), (S : ℝ) ≤ q →
      (∀ i, q ^ (2 * D) * |((R.map evalAtE) *ᵥ fun t => (x t : ℝ)) i| ≤ q) →
      (∀ i, q ^ (2 * D) * |(x i : ℝ)| ≤ q ^ (4 * D + 1)) → ∑ i, w i * x i = 0) :
    ∃ I' : Submodule ℚ E, I < I' ∧ BoundedSpan coord S I' ∧
      ∀ (T q : ℝ) (x : ι → ℤ) (μ : β → ℤ) (ev : E →ₗ[ℚ] ℝ) (g : ℝ),
      2 ≤ T → (S : ℝ) * T ^ L < q → g ≠ 0 → I ≤ ev.ker →
      (∀ t, |(μ t : ℝ)| ≤ T ^ j) → (∀ t, (μ t : ℝ) = g * ev (basis t)) →
      (∀ i, |(x i : ℝ)| ≤ q ^ (2 * D)) →
      (∀ i, q ^ (2 * D) * |((R.map evalAtE) *ᵥ fun t => (x t.1 * μ t.2 : ℤ)) i|
        ≤ |(J : ℝ)| * T ^ j) →
      (∀ v : ι → ℤ, (∀ i, |(v i : ℝ)| ≤ (S : ℝ) * T ^ L) →
        (∑ i, v i * x i) = 0 → v = 0) → I' ≤ ev.ker := by
  classical
  let F (i : ι) := ∑ t, (w (i, t) : ℚ) • basis t
  refine ⟨I ⊔ Submodule.span ℚ (Set.range F), add_normal_relations_strict I basis hind w hw,
    extend_bounded_span coord hI hHS basis hb w hwS, ?_⟩
  intro T q x μ ev g hT hq hg hIz hμ hμz hx hy hsep
  have hT₁ : 1 ≤ T := by linarith
  have hS₁ : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hQA : (S : ℝ) ≤ S * T ^ L := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT₁)
  have hjL : T ^ j ≤ T ^ L := pow_le_pow_right₀ hT₁ hj
  have hjA := hjL.trans (le_mul_of_one_le_left (by positivity) hS₁)
  have hJA := mul_le_mul hJS hjL (by positivity) (by positivity)
  have hWa := mul_le_mul hwS hjL (by positivity) (by positivity)
  have hq₀ : 0 ≤ q := le_trans (by positivity) hq.le
  have hU : 0 ≤ T ^ j := by positivity
  let y (it : ι × β) := x it.1 * μ it.2
  have hybox (it : ι × β) : q ^ (2 * D) * |(y it : ℝ)| ≤ q ^ (4 * D + 1) := by
    simp only [y, Int.cast_mul, abs_mul]
    calc
      q ^ (2 * D) * (|(x it.1 : ℝ)| * |(μ it.2 : ℝ)|) ≤
          q ^ (2 * D) * (q ^ (2 * D) * T ^ j) := by gcongr; exacts [hx _, hμ _]
      _ ≤ q ^ (2 * D) * (q ^ (2 * D) * q) := by gcongr; exact hjA.trans hq.le
      _ = q ^ (4 * D + 1) := by rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
  have hwy := hbox q y (hQA.trans hq.le) (fun i => (hy i).trans (hJA.trans hq.le)) hybox
  obtain ⟨hv, hvbound⟩ := contract_fixed_normal w x μ hU hμ hwy
  let v (i : ι) := ∑ t, w (i, t) * μ t
  have hvz : v = 0 := hsep v (fun i => (hvbound i).trans hWa) hv
  refine sup_le hIz (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  apply LinearMap.mem_ker.mpr
  have hvzi : (v i : ℝ) = 0 := by simp [hvz]
  apply (mul_eq_zero.mp ?_).resolve_left hg
  calc
    g * ev (F i) = ∑ t, (w (i, t) : ℝ) * (g * ev (basis t)) := by
      simp only [F, map_sum, map_smul, Rat.smul_def, Rat.cast_intCast, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = (v i : ℝ) := by simp only [v, Int.cast_sum, Int.cast_mul, hμz]
    _ = 0 := hvzi

/-- One enlarged relation space, including the reduction denominator and normal height. -/
def descentStepBound (D ℓ N H : ℕ) : ℕ :=
  H + reductionBound N H + (N + 1) * rowNormalBound D N ℓ (reductionBound N H) + 1

/-- Iterating the step majorant leaves all degree-dependent costs independent of the input height. -/
def descentChainBound (D ℓ N : ℕ) : ℕ → ℕ → ℕ
  | 0, H => H
  | k + 1, H => descentChainBound D ℓ N k (descentStepBound D ℓ N H)

theorem le_descentChainBound (D ℓ N k H : ℕ) : H ≤ descentChainBound D ℓ N k H := by
  induction k generalizing H with
  | zero => exact le_rfl
  | succ k ih =>
    rw [descentChainBound]
    exact le_trans (by unfold descentStepBound; omega) (ih _)

/-- Uniform majorant for every step of the descent in `n` columns. -/
def descentBound (n D ℓ : ℕ) : ℕ :=
  let m := n * n * (ℓ + 1) + 1
  let L := 18 * m
  let dim := (m + L).choose L
  descentChainBound D ℓ (n * dim) dim 1

theorem one_le_descentBound (n D ℓ : ℕ) : 1 ≤ descentBound n D ℓ :=
  le_descentChainBound _ _ _ _ _

set_option maxHeartbeats 1800000 in
private theorem bounded_pattern_step {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {D ℓ L dim H : ℕ} (hD : 16 ≤ D) (hrows : 3 * Fintype.card ι < 4 * Fintype.card σ)
    (free : σ ↪ ι) (r : Fin (ℓ + 1))
    (hL : 4 ^ L * (Fintype.card (TemplateVariable σ ι ℓ) + L).choose L < 5 ^ L)
    (hdim : (Fintype.card (TemplateVariable σ ι ℓ) + L).choose L ≤ dim)
    (hH : 1 ≤ H) (I : Submodule ℚ (DescentSpace (TemplateVariable σ ι ℓ) L))
    (hI : descentMonomial (⟨0, by simp⟩ : DescentMonomial (TemplateVariable σ ι ℓ) L) ∉ I)
    (hgen : BoundedSpan descentCoordinates H I)
    (T q : ℝ) (x : ι → ℤ) (V : Matrix σ ι ℤ[X]) (c : ℤ)
    (hT : 2 ≤ T) (hc₀ : c ≠ 0) (hcT : |(c : ℝ)| ≤ T)
    (hdegree : ∀ i a, (V i a).natDegree ≤ ℓ)
    (hheight : ∀ i a d, |((V i a).coeff d : ℝ)| ≤ T)
    (hzero : ∀ i k (d : Fin (ℓ + 1)), d < r → (V i (free k)).coeff d = 0)
    (hlead : ∀ i k, (V i (free k)).coeff r = if i = k then c else 0)
    (hx : ∀ a, |(x a : ℝ)| ≤ q ^ (2 * D))
    (hV : ∀ i, q ^ (2 * D) * |((V.map evalAtE) *ᵥ fun a => (x a : ℝ)) i| ≤ T)
    (hIp : I ≤ (descentEvaluation (fixedTemplatePoint V c)).ker) :
    let S := descentStepBound D ℓ (Fintype.card ι * dim) H
    (S : ℝ) * T ^ L < q →
    (∀ v : ι → ℤ, (∀ i, |(v i : ℝ)| ≤ (S : ℝ) * T ^ L) → (∑ i, v i * x i) = 0 → v = 0) →
    ∃ I' : Submodule ℚ (DescentSpace (TemplateVariable σ ι ℓ) L),
      I < I' ∧ BoundedSpan descentCoordinates S I' ∧
      I' ≤ (descentEvaluation (fixedTemplatePoint V c)).ker := by
  intro S hq hsep
  classical
  let ν := TemplateVariable σ ι ℓ
  let E := DescentSpace ν L
  obtain ⟨B, hB₀, hBn, hB⟩ := exists_descent_monomial_bases I hI
  let (d : ℕ) : Fintype (B d) := Fintype.ofFinite _
  let h (d : ℕ) := Fintype.card (B d)
  have h₀ : h 0 = 1 := by
    rw [show h 0 = Nat.card (B 0) by simp [h], hB₀]
    simp
  have hhL : h L ≤ (Fintype.card ν + L).choose L := by
    rw [← bounded_monomial_card_eq (μ := ν)]
    exact Fintype.card_le_of_injective (fun i : B L => i.val) Subtype.val_injective
  obtain ⟨j, hj, hslow, _⟩ := exists_slow_dimension_step L h h₀
    ((Nat.mul_le_mul_left (4 ^ L) hhL).trans_lt hL)
  let α := B j
  let β := B (j + 1)
  let : DecidableEq α := Classical.decEq α
  let : DecidableEq (σ × α) := @instDecidableEqProd σ α ‹DecidableEq σ› ‹DecidableEq α›
  let nest : α ↪ β := ⟨fun t => ⟨t.val, hBn (Nat.le_succ j) t.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun t : β => t.val) he)⟩
  let basis (t : β) : E := descentMonomial t.val
  have hind : LinearIndependent ℚ (fun t => I.mkQ (basis t)) := (hB _).2.1
  have hpos : 0 < h j := by
    have hmono := Fintype.card_le_of_injective
      (fun u : B 0 => (⟨u.val, hBn (Nat.zero_le j) u.property⟩ : B j))
      (fun _ _ he => Subtype.ext (congrArg (fun t : B j => t.val) he))
    change h 0 ≤ h j at hmono
    omega
  have hdensity : 3 * Fintype.card (ι × β) < 5 * Fintype.card (σ × α) := by
    simpa only [Fintype.card_prod] using fixed_descent_row_density hpos hrows hslow
  let A (i : σ) (a : ι) (d : Fin (ℓ + 1)) := fixedTemplateCoefficient free r i a d
  let v (iad : (σ × α) × ι × Fin (ℓ + 1)) : E :=
    ⟨(descentMonomial iad.1.2.val).val * A iad.1.1 iad.2.1 iad.2.2,
      MvPolynomial.restrictSupport_mono ℚ (fun _ h => Nat.le_trans h (Nat.succ_le_of_lt hj))
        (descent_monomial_mul_mem iad.1.2.val ((hB j).1 iad.1.2.property) _
          (fixed_template_degree_le free r _ _ _))⟩
  have hvspan (iad : (σ × α) × ι × Fin (ℓ + 1)) :
      I.mkQ (v iad) ∈ Submodule.span ℚ (Set.range fun t => I.mkQ (basis t)) := by
    have hm := mem_descent_monomial_span (Nat.succ_le_of_lt hj) (v iad)
      (descent_monomial_mul_mem iad.1.2.val ((hB j).1 iad.1.2.property) _
        (fixed_template_degree_le free r _ _ _))
    have hmap := Submodule.mem_map_of_mem (f := I.mkQ) hm
    rw [Submodule.map_span, Set.image_image] at hmap
    have hh := Submodule.span_le.mpr (hB (j + 1)).2.2 hmap
    have hs : (I.mkQ ∘ descentMonomial) '' B (j + 1) = Set.range (fun t => I.mkQ (basis t)) := by
      ext y
      exact ⟨fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩, fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩⟩
    rwa [hs] at hh

  let N := Fintype.card ι * dim
  have hcard : Fintype.card (DescentMonomial ν L) ≤ dim := by
    rw [bounded_monomial_card_eq]
    exact hdim
  have hn : 1 ≤ Fintype.card ι :=
    le_trans (by omega : 1 ≤ Fintype.card σ) (Fintype.card_le_of_embedding free)
  have hN : Fintype.card (DescentMonomial ν L) ≤ N :=
    hcard.trans (Nat.le_mul_of_pos_left _ hn)
  have hN' : Fintype.card (ι × β) ≤ N := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ ((Fintype.card_le_of_injective
      (fun i : β => i.val) Subtype.val_injective).trans hcard)
  have hb (t : β) : (basis t).val = MvPolynomial.monomial t.val.val 1 := rfl
  have hv (i : (σ × α) × ι × Fin (ℓ + 1)) : IntegralHeight descentCoordinates H (v i) := by
    apply integral_monomial hH
    change (descentMonomial i.1.2.val).val * A i.1.1 i.2.1 i.2.2 = 0 ∨ _
    unfold v A fixedTemplateCoefficient
    split
    · split
      · exact Or.inr ⟨_, by simp only [mul_one]; rfl⟩
      · left; simp
    · right
      simp only [descentMonomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      exact ⟨_, rfl⟩
  obtain ⟨J, C, hJ, hJb, hCb, hC⟩ := bounded_integral_reduction descentCoordinates
    descentCoordinates_injective hN hH I hgen basis hind
    (fun t => integral_monomial hH _ (.inr ⟨_, hb t⟩)) v hv hvspan
  let R : Matrix (σ × α) (ι × β) ℤ[X] := Matrix.of fun i at' => boundedPolynomial fun d =>
    C (i, at'.1, d) at'.2
  have hvzero (i : σ × α) (k : σ) (d : Fin (ℓ + 1)) (hd : d < r) : v (i, free k, d) = 0 := by
    apply Subtype.ext
    simp [v, A, fixed_template_designated_before free r i.1 k d hd]
  have hvlead (i : σ × α) (k : σ) :
      v (i, free k, r) = if i.1 = k then basis (nest i.2) else 0 := by
    by_cases hik : i.1 = k
    · rw [ite_eq_left hik]
      apply Subtype.ext
      simp [v, A, basis, fixed_template_designated_lead, hik]
      rfl
    · rw [ite_eq_right hik]
      apply Subtype.ext
      simp [v, A, fixed_template_designated_lead, hik]
  obtain ⟨K, hR, hK⟩ := reduced_designated_block I basis hind v J C hC free nest r hvzero hvlead

  let U := reductionBound N H
  have hdegR (i a) : (R i a).natDegree ≤ ℓ := boundedPolynomial_natDegree_le _
  have hheightR (i a k) : |((R i a).coeff k : ℝ)| ≤ (U : ℝ) := by
    by_cases hk : k ≤ ℓ
    · let k' : Fin (ℓ + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      change |((boundedPolynomial (fun d => C (i, a.1, d) a.2)).coeff k' : ℝ)| ≤ (U : ℝ)
      rw [coeff_boundedPolynomial]
      exact_mod_cast hCb (i, a.1, k') a.2
    · rw [coeff_eq_zero_of_natDegree_lt ((hdegR _ _).trans_lt (lt_of_not_ge hk))]
      simp
  obtain ⟨w, hw, hwb, hbox⟩ := fixed_normal_for_rows_bounded hD hdensity R
    (free.prodMap nest) r hJ K hK hR hN' hdegR hheightR
  let W := rowNormalBound D N ℓ U
  have hS : S = H + U + (N + 1) * W + 1 := rfl
  have hwS : ∑ it, |(w it : ℝ)| ≤ (S : ℝ) := calc
    _ ≤ ∑ _it : ι × β, (W : ℝ) := Finset.sum_le_sum fun _ _ => hwb _
    _ = (Fintype.card (ι × β) : ℝ) * W := by simp
    _ ≤ _ := by
      have hle : Fintype.card (ι × β) * W ≤ S :=
        (Nat.mul_le_mul_right W (show Fintype.card (ι × β) ≤ N + 1 by omega)).trans (by omega)
      exact_mod_cast hle
  have hJS : |(J : ℝ)| ≤ (S : ℝ) := by
    have : U ≤ S := by omega
    exact_mod_cast hJb.trans (Int.ofNat_le.mpr this)
  have hWS : (W : ℝ) ≤ S := by
    exact_mod_cast (show W ≤ S by rw [hS, Nat.succ_mul]; omega)
  obtain ⟨I', hI', hgen', hstep⟩ := bounded_step_of_rows R descentCoordinates I hgen basis hind
    (fun t => integral_monomial le_rfl _ (.inr ⟨_, hb t⟩)) (j + 1) hj
    (by omega : H ≤ S) (by omega) hJS w hw hwS
    (fun q y h => hbox q y (hWS.trans h))
  refine ⟨I', hI', hgen', ?_⟩
  let z : ν → ℝ := fixedTemplatePoint V c
  let ev : E →ₗ[ℚ] ℝ := descentEvaluation z
  let u (iad : ν) : ℤ := (V iad.1 iad.2.1).coeff iad.2.2
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast hc₀
  have hu (iad : ν) : (u iad : ℝ) = (c : ℝ) * z iad := by
    change (u iad : ℝ) = (c : ℝ) * ((u iad : ℝ) / (c : ℝ))
    field_simp
  have hclear (t : DescentMonomial ν L) (k : ℕ) (hdeg : t.val.sum (fun _ e => e) ≤ k) :
      (clearedMonomial c u t.val k : ℝ) = (c : ℝ) ^ k * ev (descentMonomial t) ∧
        |(clearedMonomial c u t.val k : ℝ)| ≤ T ^ k := by
    have hdeg' : ∑ i, t.val i ≤ k := by
      rw [Finsupp.sum_fintype t.val (fun _ e => e) (fun _ => rfl)] at hdeg
      exact hdeg
    rw [show ev (descentMonomial t) = ∏ i, z i ^ t.val i from descent_evaluation_monomial z t]
    exact ⟨cast_clearedMonomial hdeg' hu, abs_clearedMonomial_le hdeg'
      (by linarith only [hT]) hcT (fun i => hheight i.1 i.2.1 i.2.2)⟩
  let μ (t : β) : ℤ := clearedMonomial c u t.val (j + 1)
  have hμ (t : β) := hclear t.val (j + 1) ((hB _).1 t.property)
  apply hstep T q x μ ev ((c : ℝ) ^ (j + 1)) hT hq (pow_ne_zero _ hc) hIp
    (fun t => (hμ t).2) (fun t => (hμ t).1) hx _ hsep
  intro i
  have hval (a : ι) (d : Fin (ℓ + 1)) :
      ev (v (i, a, d)) = ev (descentMonomial i.2.val) * (V i.1 a).coeff d / (c : ℝ) := by
    change MvPolynomial.aeval z ((descentMonomial i.2.val).val * A i.1 a d) = _
    rw [map_mul, show MvPolynomial.aeval z (A i.1 a d) = fixedTemplatePoint V c (i.1, a, d)
      from fixed_template_specialize free r V hc₀ hzero hlead i.1 a d]
    simp only [fixedTemplatePoint, ← mul_div_assoc]
    rfl
  have hrow (a : ι) :
      ∑ d : Fin (ℓ + 1), ev (v (i, a, d)) * Real.exp 1 ^ (d : ℕ) =
        ev (descentMonomial i.2.val) / (c : ℝ) * evalAtE (V i.1 a) := by
    change _ = _ * aeval (Real.exp 1) (V i.1 a)
    rw [Hermite.aeval_eq_fin (V i.1 a) (hdegree _ _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [hval]
    ring
  have hrow' : ((R.map evalAtE) *ᵥ fun t => ((x t.1 * μ t.2 : ℤ) : ℝ)) i =
      (J : ℝ) * (c : ℝ) ^ j * ev (descentMonomial i.2.val) *
        ((V.map evalAtE) *ᵥ fun a => (x a : ℝ)) i.1 := by
    rw [specialize_reduced_rows I basis v J C hC ev hIp x μ _ (fun t => (hμ t).1)]
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hrow, Matrix.map_apply, pow_succ]
    field_simp
  have hclear' : |(c : ℝ) ^ j * ev (descentMonomial i.2.val)| ≤ T ^ j := by
    obtain ⟨heq, hbd⟩ := hclear i.2.val j ((hB _).1 i.2.property)
    rwa [heq] at hbd
  rw [hrow']
  calc
    _ = |(J : ℝ)| * |(c : ℝ) ^ j * ev (descentMonomial i.2.val)| *
        (q ^ (2 * D) * |((V.map evalAtE) *ᵥ fun a => (x a : ℝ)) i.1|) := by
      simp only [abs_mul]
      ring
    _ ≤ |(J : ℝ)| * T ^ j * T := by
      have hTpos : 0 < T := by linarith only [hT]
      have hqpos : 0 < q := lt_of_le_of_lt (by positivity) hq
      exact mul_le_mul (mul_le_mul_of_nonneg_left hclear' (abs_nonneg _)) (hV _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_succ, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- The fixed-matrix contradiction at a scale separating the degree-only costs
from the power of the varying input height. -/
theorem bounded_matrix_descent_contradiction {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {D ℓ : ℕ} (hD : 16 ≤ D) (hrows : 3 * Fintype.card ι < 4 * Fintype.card σ) :
    ∀ (T q : ℝ) (x : ι → ℤ) (V : Matrix σ ι ℤ[X]) (free : σ ↪ ι) (Δ : ℤ[X]),
      Δ ≠ 0 → V.submatrix id free = Δ • 1 →
      (∀ i a, (V i a).natDegree ≤ ℓ) → (∀ i a d, |((V i a).coeff d : ℝ)| ≤ T) →
      2 ≤ T → (descentBound (Fintype.card ι) D ℓ : ℝ) *
        T ^ (18 * (Fintype.card ι * Fintype.card ι * (ℓ + 1) + 1)) < q →
      (∀ a, |(x a : ℝ)| ≤ q ^ (2 * D)) →
      (∀ i, q ^ (2 * D) * |((V.map evalAtE) *ᵥ fun a => (x a : ℝ)) i| ≤ T) →
      (∀ v : ι → ℤ, (∀ i, |(v i : ℝ)| ≤ (descentBound (Fintype.card ι) D ℓ : ℝ) *
        T ^ (18 * (Fintype.card ι * Fintype.card ι * (ℓ + 1) + 1))) →
        (∑ i, v i * x i) = 0 → v = 0) → False := by
  classical
  intro T q x V free Δ hΔ hfree hdeg hheight hT hq hx hV hsep
  have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, c, hcΔ, hc, hbefore, hcT, _⟩ := fixed_pattern_normalize free V Δ hΔ hfree hdeg hheight
  have hfree' (i k : σ) : V i (free k) = if i = k then Δ else 0 := by
    have hh := congr_fun₂ hfree i k
    by_cases hik : i = k <;> simpa [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, hik] using hh
  have hzero (i k : σ) (d : Fin (ℓ + 1)) (hd : d < r) : (V i (free k)).coeff d = 0 := by
    rw [hfree']; by_cases hik : i = k <;> simp [hik, hbefore _ hd]
  have hlead (i k : σ) : (V i (free k)).coeff r = if i = k then c else 0 := by
    rw [hfree']; by_cases hik : i = k <;> simp [hik, hcΔ]
  let ν := TemplateVariable σ ι ℓ
  let n := Fintype.card ι
  let m := n * n * (ℓ + 1) + 1
  let L := 18 * m
  let dim := (m + L).choose L
  let E := DescentSpace ν L
  let ev : E →ₗ[ℚ] ℝ := descentEvaluation (fixedTemplatePoint V c)
  have hν : Fintype.card ν ≤ m := by
    simp only [ν, TemplateVariable, Fintype.card_prod, Fintype.card_fin]
    dsimp only [m, n]
    rw [mul_assoc]
    exact (Nat.mul_le_mul_right _ (Fintype.card_le_of_embedding free)).trans (Nat.le_succ _)
  have hdim : (Fintype.card ν + L).choose L ≤ dim :=
    Nat.choose_le_choose _ (Nat.add_le_add_right hν _)
  have hL : 4 ^ L * (Fintype.card ν + L).choose L < 5 ^ L :=
    (Nat.mul_le_mul_left _ hdim).trans_lt (descent_cutoff (m := m) (Nat.succ_pos _))
  have hnonzero : ev (descentMonomial (⟨0, by simp⟩ : DescentMonomial ν L)) ≠ 0 := by
    change MvPolynomial.aeval (fixedTemplatePoint V c)
      (descentMonomial (⟨0, by simp⟩ : DescentMonomial ν L)).val ≠ 0
    simp [descent_monomial_zero]
  have descend (k H : ℕ) (hH : 1 ≤ H) (I : Submodule ℚ E)
      (hgen : BoundedSpan descentCoordinates H I) (he : I ≤ ev.ker)
      (hd : Module.finrank ℚ E - Module.finrank ℚ I ≤ k)
      (hbound : descentChainBound D ℓ (n * dim) k H ≤ descentBound n D ℓ) : False := by
    have hI : descentMonomial (⟨0, by simp⟩ : DescentMonomial ν L) ∉ I := by
      exact fun hi => hnonzero (LinearMap.mem_ker.mp (he hi))
    induction k generalizing H I with
    | zero =>
      have hlt : I < ⊤ := lt_top_iff_ne_top.mpr (fun heq => hI (by simp [heq]))
      have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
      rw [finrank_top] at hlt'
      omega
    | succ k ih =>
      let S := descentStepBound D ℓ (n * dim) H
      rw [descentChainBound] at hbound
      have hS : S ≤ descentBound n D ℓ := (le_descentChainBound _ _ _ k S).trans hbound
      have hscale : (S : ℝ) * T ^ L ≤ (descentBound n D ℓ : ℝ) * T ^ L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
      obtain ⟨I', hlt, hgen', he'⟩ := bounded_pattern_step hD hrows free r hL hdim hH I hI hgen
        T q x V c hT hc hcT hdeg hheight hzero hlead hx hV he (hscale.trans_lt hq)
        (fun v hv => hsep v (fun i => (hv i).trans hscale))
      have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
      refine ih S (by unfold S descentStepBound; omega) I' hgen' he' (by omega) hbound ?_
      exact fun hi => hnonzero (LinearMap.mem_ker.mp (he' hi))
  exact descend dim 1 le_rfl ⊥ ⟨∅, Submodule.span_empty.symm, by simp⟩ bot_le
    ((Nat.sub_le _ _).trans ((descent_space_finrank_le L).trans hdim)) le_rfl

end EffectiveEM.Descent
