import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Graded monomial bases for fixed-matrix descent -/

open scoped BigOperators

namespace EffectiveEM.Descent

open Filter

/-- Polynomial growth of the monomial index bound is eventually slower than
five quarters to the degree. -/
private theorem exists_descent_degree_box (m : ℕ) : ∃ L : ℕ, 1 ≤ L ∧ 4 ^ L * (L + 1) ^ m < 5 ^ L := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt m (show (1 : ℝ) < 5 / 4 by norm_num)
  have ht' := ht.eventually_lt_const (show (0 : ℝ) < 4 / 5 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht'
  let L := max N 1
  have hL : 1 ≤ L := le_max_right _ _
  have hn := hN (L + 1) ((le_max_left N 1).trans (Nat.le_succ L))
  change ((L + 1 : ℕ) : ℝ) ^ m / (5 / 4 : ℝ) ^ (L + 1) < 4 / 5 at hn
  have hp : 0 < (5 / 4 : ℝ) ^ (L + 1) := by positivity
  have hk := (div_lt_iff₀ hp).mp hn
  rw [pow_succ, ← mul_assoc] at hk
  have hr : (4 / 5 : ℝ) * (5 / 4) = 1 := by norm_num
  have hlt : ((L + 1 : ℕ) : ℝ) ^ m < (5 / 4 : ℝ) ^ L := by
    calc
      _ < (4 / 5 : ℝ) * (5 / 4) ^ L * (5 / 4) := hk
      _ = (5 / 4 : ℝ) ^ L := by rw [mul_right_comm, hr, one_mul]
  rw [div_pow] at hlt
  have hlt' := (lt_div_iff₀ (by positivity : 0 < (4 : ℝ) ^ L)).mp hlt
  refine ⟨L, hL, ?_⟩
  rw [mul_comm] at hlt'
  exact_mod_cast hlt'

/-- A graded generating family has nested independent spanning selections,
retaining a prescribed independent spanning selection at degree zero. -/
theorem exists_nested_independent_selections {α F : Type*} [AddCommGroup F] [Module ℚ F]
    (f : α → F) (degree : ℕ → Set α) (hdegree : Monotone degree) (S : Set α)
    (hS : S ⊆ degree 0) (hbase : LinearIndepOn ℚ f S)
    (hspan : f '' degree 0 ⊆ Submodule.span ℚ (f '' S)) :
    ∃ B : ℕ → Set α, B 0 = S ∧ Monotone B ∧ ∀ j,
      B j ⊆ degree j ∧ LinearIndepOn ℚ f (B j) ∧ f '' degree j ⊆ Submodule.span ℚ (f '' B j) := by
  classical
  let Family (j : ℕ) := {b : Set α // b ⊆ degree j ∧ LinearIndepOn ℚ f b ∧
    f '' degree j ⊆ Submodule.span ℚ (f '' b)}
  have hex (j : ℕ) (b : Family j) : ∃ b' : Family (j + 1), b.val ⊆ b'.val := by
    obtain ⟨s, hs, hb, hsp, hind⟩ := exists_linearIndepOn_extension b.property.2.1
      (b.property.1.trans (hdegree (Nat.le_succ j)))
    exact ⟨⟨s, hs, hind, hsp⟩, hb⟩
  let select : (j : ℕ) → Family j := fun j =>
    Nat.rec (motive := Family) ⟨S, hS, hbase, hspan⟩ (fun j b => (hex j b).choose) j
  refine ⟨fun j => (select j).val, rfl, monotone_nat_of_le_succ ?_, fun j => (select j).property⟩
  intro j
  exact (hex j (select j)).choose_spec

/-- An exponent vector of total degree at most `L` fits in the box with
coordinate exponents from zero through `L`. -/
def boundedMonomialEmbedding {μ : Type*} [Fintype μ] (L : ℕ) :
    {β : μ →₀ ℕ // β.sum (fun _ e => e) ≤ L} ↪ (μ → Fin (L + 1)) := by
  classical
  let toBox (β : {β : μ →₀ ℕ // β.sum (fun _ e => e) ≤ L}) (i : μ) : Fin (L + 1) :=
    ⟨β.val i, Nat.lt_succ_of_le (le_trans (by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      exact Finset.single_le_sum (f := β.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) β.property)⟩
  have hi : Function.Injective toBox := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  exact ⟨toBox, hi⟩

abbrev DescentMonomial (μ : Type*) (L : ℕ) := {β : μ →₀ ℕ // β.sum (fun _ e => e) ≤ L}

noncomputable instance {μ : Type*} [Fintype μ] (L : ℕ) : Fintype (DescentMonomial μ L) := by
  classical
  exact Fintype.ofInjective (boundedMonomialEmbedding L) (boundedMonomialEmbedding L).injective

theorem bounded_monomial_card_le {μ : Type*} [Fintype μ] (L : ℕ) :
    Fintype.card (DescentMonomial μ L) ≤ (L + 1) ^ Fintype.card μ := by
  classical
  simpa using Fintype.card_le_of_injective (boundedMonomialEmbedding (μ := μ) L)
    (boundedMonomialEmbedding L).injective

/-- Adding the unused degree as a slack coordinate gives the stars-and-bars count. -/
theorem bounded_monomial_card_eq {μ : Type*} [Fintype μ] (L : ℕ) :
    Fintype.card (DescentMonomial μ L) = (Fintype.card μ + L).choose L := by
  classical
  have hsum (f : Option μ →₀ ℕ) : f.sum (fun _ e => e) = f none + f.some.sum (fun _ e => e) :=
    f.sum_option_index _ (fun _ => rfl) (fun _ _ _ => rfl)
  let e : DescentMonomial μ L ≃ {f : Option μ →₀ ℕ // f.sum (fun _ e => e) = L} :=
    { toFun := fun f => ⟨f.val.optionElim (L - f.val.sum (fun _ e => e)), by
        rw [hsum, Finsupp.optionElim_apply_none, Finsupp.some_optionElim, Nat.sub_add_cancel f.property]⟩
      invFun := fun f => ⟨f.val.some, by
        have hf := f.property
        rw [hsum] at hf
        omega⟩
      left_inv := fun f => Subtype.ext (Finsupp.some_optionElim _ _)
      right_inv := fun f => Subtype.ext (by
        have hf := f.property
        rw [hsum] at hf
        change f.val.some.optionElim (L - f.val.some.sum (fun _ e => e)) = f.val
        rw [show L - f.val.some.sum (fun _ e => e) = f.val none by omega, Finsupp.optionElim_some]) }
  rw [Fintype.card_congr (e.trans (Sym.equivNatSum (Option μ) L).symm), Sym.card_sym_eq_choose,
    Fintype.card_option, show Fintype.card μ + 1 + L - 1 = Fintype.card μ + L by omega]

/-- Exponential growth eventually dominates the dimension of the monomial space. -/
theorem exists_descent_degree (m : ℕ) : ∃ L : ℕ, 1 ≤ L ∧ 4 ^ L * (m + L).choose L < 5 ^ L := by
  obtain ⟨L, hL, h⟩ := exists_descent_degree_box m
  have hcard := bounded_monomial_card_le (μ := Fin m) L
  rw [bounded_monomial_card_eq, Fintype.card_fin] at hcard
  exact ⟨L, hL, (Nat.mul_le_mul_left (4 ^ L) hcard).trans_lt h⟩

noncomputable abbrev DescentSpace (μ : Type*) (L : ℕ) := MvPolynomial.restrictTotalDegree μ ℚ L

/-- The monomial of the given exponent vector, as a member of the bounded
degree ambient space. -/
noncomputable def descentMonomial {μ : Type*} {L : ℕ} (β : DescentMonomial μ L) :
    DescentSpace μ L :=
  ⟨MvPolynomial.monomial β.val 1,
    (MvPolynomial.monomial_mem_restrictSupport (R := ℚ)).mpr (Or.inl β.property)⟩

theorem descent_monomial_zero {μ : Type*} {L : ℕ} :
    (descentMonomial (⟨0, by simp⟩ : DescentMonomial μ L)).val = 1 := by
  simp [descentMonomial]

/-- Multiplication by a coefficient of degree at most one is formed before
passing to the quotient. Its degree stays in the successor grading. -/
theorem descent_monomial_mul_mem {μ : Type*} {L j : ℕ} (β : DescentMonomial μ L)
    (hβ : β.val.sum (fun _ e => e) ≤ j) (A : MvPolynomial μ ℚ) (hA : A.totalDegree ≤ 1) :
    (descentMonomial β).val * A ∈ MvPolynomial.restrictTotalDegree μ ℚ (j + 1) := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add ((MvPolynomial.totalDegree_monomial_le β.val (1 : ℚ)).trans hβ) hA)

/-- Monomials in the `j`th grade span the degree-`j` polynomials inside the
same ambient space used at every descent step. -/
theorem mem_descent_monomial_span {μ : Type*} {L j : ℕ} (hj : j ≤ L)
    (p : DescentSpace μ L) (hp : p.val ∈ MvPolynomial.restrictTotalDegree μ ℚ j) :
    p ∈ Submodule.span ℚ (descentMonomial ''
      {β : DescentMonomial μ L | β.val.sum (fun _ e => e) ≤ j}) := by
  let s : Set (DescentMonomial μ L) := {β | β.val.sum (fun _ e => e) ≤ j}
  let S := Submodule.span ℚ (descentMonomial '' s)
  have hmap : S.map (DescentSpace μ L).subtype = MvPolynomial.restrictTotalDegree μ ℚ j := by
    rw [show S = Submodule.span ℚ (descentMonomial '' s) from rfl, Submodule.map_span,
      Set.image_image, MvPolynomial.restrictTotalDegree, MvPolynomial.restrictSupport_eq_span]
    congr 1
    ext q
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨β.val, hβ, rfl⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨⟨β, hβ.trans hj⟩, hβ, rfl⟩
  rw [← hmap] at hp
  obtain ⟨q, hq, hqp⟩ := Submodule.mem_map.mp hp
  simpa [Subtype.ext hqp] using hq

/-- The bounded-degree space has dimension at most the number of its monomials. -/
theorem descent_space_finrank_le {μ : Type*} [Fintype μ] (L : ℕ) :
    Module.finrank ℚ (DescentSpace μ L) ≤ (Fintype.card μ + L).choose L := by
  let mon : DescentMonomial μ L → DescentSpace μ L := descentMonomial
  have hspan : Submodule.span ℚ (Set.range mon) = ⊤ := by
    apply top_unique
    intro p _
    have hp := mem_descent_monomial_span (j := L) le_rfl p p.property
    exact Submodule.span_mono (Set.image_subset_range _ _) hp
  rw [← finrank_top, ← hspan, ← bounded_monomial_card_eq (μ := μ)]
  exact finrank_range_le_card mon

/-- Selecting monomial bases in the graded images of the quotient by a
nonterminal relation space starts with exactly the constant monomial. -/
theorem exists_descent_monomial_bases {μ : Type*} {L : ℕ}
    (I : Submodule ℚ (DescentSpace μ L))
    (hI : descentMonomial (⟨0, by simp⟩ : DescentMonomial μ L) ∉ I) :
    ∃ B : ℕ → Set (DescentMonomial μ L), B 0 = {⟨0, by simp⟩} ∧ Monotone B ∧ ∀ j,
    B j ⊆ {β : DescentMonomial μ L | β.val.sum (fun _ e => e) ≤ j} ∧
    LinearIndepOn ℚ (I.mkQ ∘ descentMonomial) (B j) ∧
    (I.mkQ ∘ descentMonomial) '' {β : DescentMonomial μ L | β.val.sum (fun _ e => e) ≤ j} ⊆
      Submodule.span ℚ ((I.mkQ ∘ descentMonomial) '' B j) := by
  let zeroMonomial : DescentMonomial μ L := ⟨0, by simp⟩
  let degree (j : ℕ) : Set (DescentMonomial μ L) := {β | β.val.sum (fun _ e => e) ≤ j}
  have hdegree₀ : degree 0 = {zeroMonomial} := by
    ext β
    constructor
    · intro hβ
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      ext i
      by_contra hi
      have hle := Finset.single_le_sum (f := β.val) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
      change β.val.sum (fun _ e => e) ≤ 0 at hβ
      exact hi (Nat.eq_zero_of_le_zero (hle.trans hβ))
    · rintro rfl
      simp [degree, zeroMonomial]
  have hnonzero : I.mkQ (descentMonomial zeroMonomial) ≠ 0 :=
    fun h => hI ((Submodule.Quotient.mk_eq_zero I).mp h)
  apply exists_nested_independent_selections (I.mkQ ∘ descentMonomial) degree
    (fun _ _ hj _ hβ => hβ.trans hj) {zeroMonomial}
  · rw [hdegree₀]
  · simpa only [linearIndepOn_singleton_iff, Function.comp_apply] using hnonzero
  · rw [hdegree₀]
    exact Submodule.subset_span

/-- The term of index `18m` in the expansion of `(18 + 1)^(19m)` bounds
the number of monomials sharply enough to force a slow dimension step. -/
theorem descent_cutoff {m : ℕ} (hm : 1 ≤ m) :
    4 ^ (18 * m) * (m + 18 * m).choose (18 * m) < 5 ^ (18 * m) := by
  have h : 18 ^ (18 * m) * (m + 18 * m).choose (18 * m) ≤ 19 ^ (19 * m) := by
    conv_rhs => rw [show 19 * m = m + 18 * m by omega, show 19 = 18 + 1 by rfl, add_pow]
    simpa only [one_pow, mul_one, Nat.cast_id] using
      (Finset.single_le_sum
        (f := fun i => (18 : ℕ) ^ i * 1 ^ (m + 18 * m - i) * (m + 18 * m).choose i)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : 18 * m < m + 18 * m + 1)))
  apply Nat.lt_of_mul_lt_mul_right (a := 18 ^ (18 * m))
  rw [mul_assoc, mul_comm _ (18 ^ _)]
  refine (Nat.mul_le_mul_left _ h).trans_lt ?_
  rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

end EffectiveEM.Descent
