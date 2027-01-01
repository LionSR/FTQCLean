/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ForcedTrace
import FTQCLean.FT.Hamiltonian.FaultPaths.TwoSidedAmplitudes

/-!
# The memory with forced locations, for a two-sided expansion of the state

`traceDistance_forced_le` expands the vector of the noisy state in fault paths. Here the decoded
state itself is expanded, `ρ = ∑_Φ X Φ`. Each term is a combination of pairs `u v*` of a ket and a
bra, both noisy circuits with their faults in `Φ` and the forced locations, followed by the
correction of the machine (`twoSpan`). This is the form needed for a bath whose influence couples
the ket and the bra (`docs/research/baths/noncommuting_bath_proof.md`, Lemmas 4–9).

* `twoSpan_good`: **a term whose faults do not make the machine fail is a multiple of `ψψ*`**, by
  `good_span` on the ket and on the bra separately.
* `traceDistance_twoSided_le`: **the trace distance for a two-sided expansion with forced
  locations inside declared boxes** is at most `∑_{∅ ≠ U ⊆ top boxes} 2^#U ∏_{b ∈ U} w_K(b)`. The
  box hierarchy is that of `traceDistance_forced_le`, unchanged.
-/

open Finset Matrix SignedNoise SignedNoise.Declared LocalFamilies BathFamilies BathAmplitudes
  PeriodAmplitudes Peeling UnionFind

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ} [NeZero L] {E : Type} [Fintype E] [DecidableEq E]

/-- The state of pairs of kets and bras: `∑_k u_k v_k*`. -/
def pairState {K N : Type} [Fintype K] (u v : K → N → ℂ) : Matrix N N ℂ :=
  ∑ k, vecMulVec (u k) (star (v k))

/-- The vectors of the data qubits of a noisy circuit `K` after the correction, for every record
and every state of the environment. -/
noncomputable def recVec {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) (ψ : (Toric.Edge L → F2) → ℂ)
    (e : E → ℂ) (K : (Fin (T + 1) → Anc L → F2) →
      Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ) :
    (Fin (T + 1) → Anc L → F2) × E → (Toric.Edge L → F2) → ℂ :=
  fun k x => ((onSystem E (Pauli.toMatrix (correction M ℓ T (List.ofFn k.1))) * K k.1) *ᵥ
    withBath ψ e) (x, k.2)

/-- The noisy circuits with their faults in `Φ`, for every record. -/
def FaultFamily (E : Type) [Fintype E] [DecidableEq E] (Φ : Finset (Fin T × Slot L))
    (K : (Fin (T + 1) → Anc L → F2) →
      Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ) : Prop :=
  ∀ rs, K rs ∈ faultSpan E (fun v : Fin T × Slot L → Coef =>
    noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs)) Φ

/-- **The two-sided terms with faults in `Φ`**: combinations of pairs of a ket and a bra, both
noisy circuits with their faults in `Φ`, after the correction. -/
noncomputable def twoSpan {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (ψ : (Toric.Edge L → F2) → ℂ) (e : E → ℂ) (Φ : Finset (Fin T × Slot L)) :
    Submodule ℂ (Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ) :=
  Submodule.span ℂ {X | ∃ K K', FaultFamily E Φ K ∧ FaultFamily E Φ K' ∧
    X = pairState (recVec M ℓ ψ e K) (recVec M ℓ ψ e K')}

/-- **A two-sided term whose faults do not make the machine fail is a multiple of `ψψ*`.** -/
theorem twoSpan_good {h2 : 2 ≤ L} {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ}
    {Φ : Finset (Fin T × Slot L)} (hΦ : ¬ PhysicalFails h2 M ℓ Φ)
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace) (e : E → ℂ)
    {X : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ} (hX : X ∈ twoSpan M ℓ ψ e Φ) :
    ∃ c : ℂ, X = c • vecMulVec ψ (star ψ) := by
  classical
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨K, K', hK, hK', rfl⟩ := hX
    have hv : ∀ (K : (Fin (T + 1) → Anc L → F2) →
        Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ), FaultFamily E Φ K →
        ∀ k, ∃ c : ℂ, recVec M ℓ ψ e K k = c • ψ :=
      fun K hK k => good_span hΦ hψ e k.1 k.2 (hK k.1)
    choose c hc using hv K hK
    choose c' hc' using hv K' hK'
    refine ⟨∑ k, c k * star (c' k), ?_⟩
    unfold pairState
    rw [sum_smul]
    refine sum_congr rfl fun k _ => ?_
    rw [hc, hc', star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm]
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | add X Y _ _ h h' =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := h'
    exact ⟨c + c', by rw [hc, hc', add_smul]⟩
  | smul a X _ h =>
    obtain ⟨c, hc⟩ := h
    exact ⟨a * c, by rw [hc, smul_smul]⟩

attribute [local instance] Classical.propDecidable

/-- **The memory with forced locations inside declared boxes, for a two-sided expansion.** The
decoded state is `∑_Φ X Φ`, with `X Φ = 0` unless `Φ` avoids the forced locations `F`, and every
`X Φ` a two-sided term with its faults in `Φ` and `F`. If the sums over the fault paths that
contain `S` have trace norm at most `p ^ #S` for every `S` of unforced locations, and every forced
location lies in a declared box of level at most `K`, the trace distance to `ψ` is at most
`∑_{∅ ≠ U ⊆ top boxes} 2^#U ∏_{b ∈ U} w_K(b)`, the weights of `traceDistance_forced_le`. -/
theorem traceDistance_twoSided_le (h2 : 2 ≤ L) {K m : ℕ} (hm : m + 1 = 20 * K)
    (hL : 5000 * 128 ^ m ≤ L) (hK : boxRatio ^ K ≤ L) {p : ℝ} (hp : 0 ≤ p)
    {F : Fin T → Finset (Slot L)} (D : ℕ → ℕ × ℕ × ℕ → Prop)
    (hF : ∀ l ∈ forcedLocs F, ∃ j ≤ K, D j (locBox j l))
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) (e : E → ℂ)
    (X : Finset (Fin T × Slot L) → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ)
    (hzero : ∀ Φ, ¬ Φ ⊆ univ \ forcedLocs F → X Φ = 0)
    (hmem : ∀ Φ, X Φ ∈ twoSpan (planeSweeper m) (2000 * 128 ^ m + 30) ψ e (Φ ∪ forcedLocs F))
    (hX : ∀ S : Finset (Fin T × Slot L), S ⊆ univ \ forcedLocs F →
      rectangularTraceNorm (∑ Φ with S ⊆ Φ, X Φ) ≤ p ^ #S)
    (htr : (∑ Φ, X Φ).trace = 1) :
    traceDistance (vecMulVec ψ (star ψ)) (∑ Φ, X Φ) ≤
      ∑ U ∈ (topBoxes L T).powerset with U.Nonempty,
        2 ^ #U * ∏ b ∈ U, weight kidsOf (boxAdj (L := L)) D p (boxRatio ^ 3) K b := by
  set M := planeSweeper m
  set ℓ := 2000 * 128 ^ m + 30
  set A := univ \ forcedLocs F with hA
  set cell : Fin T × Slot L → ℕ × ℕ × ℕ := fun l => boxOf (placeOf l)
  -- the boxes
  have hbox0 : ∀ l, locBox (T := T) (L := L) 0 l = cell l := fun l => rfl
  have hup : ∀ k b c l, c ∈ kidsOf b → locBox (T := T) (L := L) k l = c →
      locBox (k + 1) l = b := fun k b c l hc hl => locBox_succ hc hl
  -- forced faults do not change the bad boxes
  have hunion : ∀ (Φ G : Finset (Fin T × Slot L)), G ⊆ forcedLocs F → ∀ b,
      Bad cell kidsOf (boxAdj (L := L)) D K b (Φ ∪ G) ↔
        Bad cell kidsOf (boxAdj (L := L)) D K b Φ := fun Φ G hG b =>
    bad_union_iff hbox0 hup K b fun l hl _ => hF l (hG hl)
  -- the expansion of the failure
  set w := weight kidsOf (boxAdj (L := L)) D p (boxRatio ^ 3) K
  have hexp0 := expands_monotone (P := fun b Φ => Bad cell kidsOf (boxAdj (L := L)) D K b Φ)
    (R := fun b => region cell kidsOf K b) (w := w) hp (topBoxes L T)
    (fun b _ => expands_bad hp card_place_le (fun k b c _ c' _ hne =>
      Set.disjoint_left.2 fun l hl hl' => hne ((region_subset hbox0 hup k c hl).symm.trans
        (region_subset hbox0 hup k c' hl'))) K b)
    (fun b _ => weight_nonneg hp _ K b)
    (fun b _ b' _ hne => Set.disjoint_left.2 fun l hl hl' =>
      hne ((region_subset hbox0 hup K b hl).symm.trans (region_subset hbox0 hup K b' hl')))
    (fun U => U.Nonempty) (fun U V h hU => hU.mono h)
  set f : Finset (Fin T × Slot L) → ℝ := fun Φ =>
    ind (∃ b ∈ topBoxes L T, Bad cell kidsOf (boxAdj (L := L)) D K b Φ)
  have hf : ∀ Φ, f Φ = ind (((topBoxes L T).filter
      fun b => Bad cell kidsOf (boxAdj (L := L)) D K b Φ).Nonempty) := fun Φ =>
    ind_congr ⟨fun ⟨b, hb, h⟩ => ⟨b, mem_filter.2 ⟨hb, h⟩⟩,
      fun ⟨b, hb⟩ => ⟨b, (mem_filter.1 hb).1, (mem_filter.1 hb).2⟩⟩
  have hexp1 := (hexp0.congr hf).restrict (A := (A : Set (Fin T × Slot L))) hp fun Φ => by
    simp only [f]
    refine ind_congr (exists_congr fun b => and_congr_right fun _ => ?_)
    have e1 : Φ = Φ.filter (· ∈ (A : Set (Fin T × Slot L))) ∪
        Φ.filter (· ∉ (A : Set (Fin T × Slot L))) := (filter_union_filter_not_eq _ Φ).symm
    conv_lhs => rw [e1]
    refine hunion _ _ (fun l hl => ?_) b
    have h1 := (mem_filter.1 hl).2
    simp only [hA, coe_sdiff, coe_univ, Set.mem_sdiff, Set.mem_univ, true_and, not_not,
      mem_coe] at h1
    exact h1
  have hgood : ∀ Φ, f Φ ≠ 1 → ∃ c : ℂ, X Φ = c • vecMulVec ψ (star ψ) := by
    intro Φ hΦ
    by_cases hΦA : Φ ⊆ A
    · have hno : ∀ b ∈ topBoxes L T, ¬ Bad cell kidsOf (boxAdj (L := L)) D K b
          (Φ ∪ forcedLocs F) := fun b hb h => by
        rw [hunion _ _ subset_rfl b] at h
        exact hΦ (ind_true ⟨b, hb, h⟩)
      exact twoSpan_good (restores_of_no_declaredBad h2 hm hL hK D hno) hψ e (hmem Φ)
    · exact ⟨0, by rw [hzero Φ hΦA, zero_smul]⟩
  exact traceDistance_le_of_twoSided hψ1
    (fun S hS => hX S fun l hl => by simpa using hS l hl)
    (hexp1.mono Set.inter_subset_right le_rfl) hgood htr

end LocalDecoder.Sweep.Circuit
