/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CodeDeformation
import FTQCLean.FT.LatticeSurgery
import FTQCLean.FT.LatticeSurgeryMultiStrip

/-!
# A certified multi-patch Pauli product measurement for every number of patches and distance

Litinski (arXiv:1808.02892, §2, Fig. 5 and App. A) measures `Z̄₀ ⋯ Z̄_R` of `R + 1` surface-code
patches in one step: an ancilla region along the `Z̄` boundaries is prepared in `|+⟩`, the checks
of the merged patch are measured (the product of the new checks is the measured operator), and
the ancilla is read in the `X` basis to split the patches off again.
`FTQCLean.FT.LatticeSurgeryMultiProtocol` certifies this with the round checker of
`FTQCLean.FT.CodeDeformation`, by a kernel computation, at two concrete sizes. This file proves
the certificate (`CodeDeformation.ProtocolOK`) for every number of patches and every distance.

## Certificates from spans

`CodeDeformation.stepOK_spanCert`: a step is certified as soon as every new generator (and the
difference of the new and old logical representative) lies in the span of the old generators
and, for the measured type, of the measured operators, and commutes with the measured operators
otherwise; the combinations are then chosen (`CodeDeformation.spanCert`). Stages and rounds may be
given on any finite qubit type `κ` (`CodeDeformation.KStage`, `KRound`) and are transported to the
register `Fin (Fintype.card κ)` (`CodeDeformation.tv`, which preserves overlaps and spans);
`CodeDeformation.KProtocolOK.protocolOK` turns span certificates into `ProtocolOK`.

## The ancilla merge, abstractly

On data qubits `ι` and ancilla qubits `Fin k`: patch checks `X(gx p)`, `Z(gz q)`, merged `X`
checks `X(gx p ⊕ ax p)`, seam checks `Z(sz q ⊕ sa q)`, a tracked `X(xl)` with its merged
representative `X(xl ⊕ xa)`, a tracked `Z(zl)`. `LatticeSurgery.kProtocolOK_mRounds`: the two
rounds (merged `Z` checks, then every ancilla qubit in `X`) are certified as soon as the patch
checks commute, the merged `X` checks and `X(xl ⊕ xa)` commute with all merged `Z` checks, every
ancilla qubit occurs in an even number of seam checks, and the seam checks multiply to `Z(zP)`.
`LatticeSurgery.mRounds_measurement`: then `Z(zP)` is measured.

## The planar layout

`R + 1` patches `surfaceCode m` are stacked; the right columns of the patches carry their `Z̄`
(`surfaceZLogRight`), `(R + 1)(m + 1)` boundary qubits in all, numbered `g = (m + 1) p + r`
(`LatticeSurgery.bIdx`). Along them runs a strip of `R (m + 1) + m` qubits (`stripLen`), strip
qubit `a` between boundary qubits `a` and `a + 1`. The seam check at boundary qubit `g` is `Z` on
it and on the strip qubits `g - 1` and `g` (`stackSZ`, `stackSA`, via `stripAnc`); the `X` check
`(i, m)` of the right column of patch `p` is extended by the strip qubit between its two boundary
qubits (`stackAX`). The tracked pair is `X̄_j X̄_{j'}` for any two patches `j < j'` (the top rows,
joined during the merge by the strip qubits from patch `j` to patch `j'`) and `Z̄_{k₀}` for any
`k₀`.

## Main results

* `LatticeSurgery.stripProtocol_ok`: **`ProtocolOK` for every `R` and `m`.**
* `LatticeSurgery.stripProtocol_measurement`: every state of the initial stage goes, branch by
  branch, to a state of the final stage on which `Z̄₀ ⋯ Z̄_R` acts by its sign (the measured
  value), with `X̄_j X̄_{j'}` and `Z̄_{k₀}` carried through up to the frame;
  `LatticeSurgery.stripProtocol_nonvacuous`: some branch survives on every nonzero input.

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892, §2
(Fig. 5, "Pauli product measurements") and App. A; C. Horsman et al., arXiv:1111.4022, §3.

## Scope

**Scope restriction (one tracked logical pair, `Z̄` boundaries):** the deformation framework tracks
one `X`-type and one `Z`-type logical representative (`X̄_j X̄_{j'}`, `Z̄_{k₀}`); the patches are
stacked with the strip along their `Z̄` boundaries, so the measured product is `Z̄₀ ⋯ Z̄_R` of all
patches (a sub-product is the same layout on fewer patches; mixed `X`/`Z` products and the twist
of the `Y` measurement are not treated); faults are not modelled. See
`docs/paper-gaps/horsman_merge_logical_level.tex`.
-/

open Matrix FTQCLean.Cert

namespace CodeDeformation

variable {n : ℕ}

/-- Every vector in the span of a list is the sum selected by the binary digits of some `c`. -/
theorem exists_selVec_eq_of_mem_span : ∀ (L : List (Fin n → F2)) {v : Fin n → F2},
    v ∈ Submodule.span F2 {u | u ∈ L} → ∃ c, selVec L c = v
  | [], v, hv => by
      have hv' : v = 0 := by simpa using hv
      exact ⟨0, by simp [selVec, hv']⟩
  | u :: L, v, hv => by
      have hs : {w | w ∈ u :: L} = insert u {w | w ∈ L} := by ext; simp
      rw [hs, Submodule.mem_span_insert] at hv
      obtain ⟨a, z, hz, rfl⟩ := hv
      obtain ⟨c, hc⟩ := exists_selVec_eq_of_mem_span L hz
      rcases F2.eq_zero_or_eq_one a with rfl | rfl
      · refine ⟨2 * c, ?_⟩
        have h1 : 2 * c % 2 = 0 := by omega
        have h2 : 2 * c / 2 = c := by omega
        simp [selVec, h1, h2, hc]
      · refine ⟨2 * c + 1, ?_⟩
        have h1 : (2 * c + 1) % 2 = 1 := by omega
        have h2 : (2 * c + 1) / 2 = c := by omega
        simp [selVec, h1, h2, hc]

/-- The span form of `CodeDeformation.Expresses`: `y + x` lies in the span of the old generators
of type `τ` and, when `τ` is the measured type, of the measured operators; when `τ` is not the
measured type, `y` commutes with every measured operator. -/
def SpanExpresses (r : Round n) (s : Stage n) (τ : Bool) (x y : Fin n → F2) : Prop :=
  y + x ∈ Submodule.span F2 {u | u ∈ s.gens τ ++ (if τ = r.typ then r.meas else [])} ∧
    (τ ≠ r.typ → ∀ m ∈ r.meas, y ⬝ᵥ m = 0)

/-- A span certificate gives the combinations of `CodeDeformation.Expresses`. -/
theorem SpanExpresses.exists_expresses {r : Round n} {s : Stage n} {τ : Bool} {x y : Fin n → F2}
    (h : SpanExpresses r s τ x y) : ∃ p : ℕ × ℕ, Expresses r s τ x y p.1 p.2 := by
  obtain ⟨c, hc⟩ := exists_selVec_eq_of_mem_span _ h.1
  refine ⟨(c, c / 2 ^ (s.gens τ).length), ?_, h.2⟩
  have hif : ∀ d, selVec (if τ = r.typ then r.meas else []) d =
      if τ = r.typ then selVec r.meas d else 0 := fun d => by split_ifs <;> simp [selVec]
  rw [selVec_append, hif] at hc
  change y = x + selVec (s.gens τ) c + _
  rw [add_assoc, hc, add_comm y x, ← add_assoc, F2.vec_add_self, zero_add]

open Classical in
/-- The step certificate chosen from span certificates (any combinations that work). -/
noncomputable def spanCert (r : Round n) (s s' : Stage n) : StepCert where
  gen τ i := if h : ∃ p : ℕ × ℕ, Expresses r s τ 0 ((s'.gens τ).getD i 0) p.1 p.2 then h.choose
    else (0, 0)
  log τ := if h : ∃ p : ℕ × ℕ, Expresses r s τ (s.logical τ) (s'.logical τ) p.1 p.2 then
    h.choose else (0, 0)

/-- **Certified step from spans.** If every new generator, and the new logical representative
relative to the old one, satisfies `SpanExpresses`, the chosen certificate certifies the step. -/
theorem stepOK_spanCert {r : Round n} {s s' : Stage n}
    (h : ∀ τ, (∀ y ∈ s'.gens τ, SpanExpresses r s τ 0 y) ∧
      SpanExpresses r s τ (s.logical τ) (s'.logical τ)) :
    StepOK r s s' (spanCert r s s') := by
  intro τ
  refine ⟨fun i hi => ?_, ?_⟩
  · have hd : (s'.gens τ).getD i 0 = (s'.gens τ)[i] := List.getD_eq_getElem _ _ hi
    have he : ∃ p : ℕ × ℕ, Expresses r s τ 0 ((s'.gens τ).getD i 0) p.1 p.2 := by
      rw [hd]; exact ((h τ).1 _ (List.getElem_mem hi)).exists_expresses
    rw [← hd]
    simp only [spanCert]
    split
    · next h' => exact h'.choose_spec
    · exact absurd he ‹_›
  · have he := (h τ).2.exists_expresses
    simp only [spanCert]
    split
    · next h' => exact h'.choose_spec
    · exact absurd he ‹_›


/-! ### Protocols on a structured qubit type -/

section Structured

variable {κ : Type*} [Fintype κ]

/-- A vector on a finite qubit type `κ`, transported to the enumerated register
`Fin (Fintype.card κ)`. -/
noncomputable def tv (v : κ → F2) : Fin (Fintype.card κ) → F2 :=
  v ∘ (Fintype.equivFin κ).symm

/-- The transport preserves the symplectic pairing of `X`- and `Z`-type supports. -/
theorem tv_dotProduct (u v : κ → F2) : tv u ⬝ᵥ tv v = u ⬝ᵥ v := by
  simp only [dotProduct, tv, Function.comp]
  exact Equiv.sum_comp (Fintype.equivFin κ).symm fun x => u x * v x

/-- The transport is additive. -/
theorem tv_add (u v : κ → F2) : tv (u + v) = tv u + tv v := rfl

/-- The transport of zero. -/
theorem tv_zero : tv (0 : κ → F2) = 0 := rfl

/-- The transport carries spans to spans. -/
theorem tv_mem_span {L : List (κ → F2)} {v : κ → F2}
    (h : v ∈ Submodule.span F2 {u | u ∈ L}) :
    tv v ∈ Submodule.span F2 {u | u ∈ L.map tv} := by
  let f : (κ → F2) →ₗ[F2] Fin (Fintype.card κ) → F2 :=
    LinearMap.funLeft F2 F2 (Fintype.equivFin κ).symm
  have hs : {u | u ∈ L.map tv} = f '' {u | u ∈ L} := by
    ext w
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
    rfl
  rw [hs, Submodule.span_image]
  exact Submodule.mem_map_of_mem h

/-- A stage of a deformation on a structured qubit type `κ`. -/
structure KStage (κ : Type*) where
  gens : Bool → List (κ → F2)
  logical : Bool → κ → F2

/-- A round of measurements on a structured qubit type `κ`. -/
structure KRound (κ : Type*) where
  typ : Bool
  meas : List (κ → F2)

/-- The stage on the enumerated register. -/
noncomputable def KStage.toStage (s : KStage κ) : Stage (Fintype.card κ) :=
  ⟨fun τ => (s.gens τ).map tv, fun τ => tv (s.logical τ)⟩

/-- The round on the enumerated register. -/
noncomputable def KRound.toRound (r : KRound κ) : Round (Fintype.card κ) :=
  ⟨r.typ, r.meas.map tv⟩

/-- `SpanExpresses` on the structured qubit type. -/
def KSpan (r : KRound κ) (s : KStage κ) (τ : Bool) (x y : κ → F2) : Prop :=
  y + x ∈ Submodule.span F2 {u | u ∈ s.gens τ ++ (if τ = r.typ then r.meas else [])} ∧
    (τ ≠ r.typ → ∀ m ∈ r.meas, y ⬝ᵥ m = 0)

/-- A step certified by spans on the structured qubit type. -/
def KStepOK (r : KRound κ) (s s' : KStage κ) : Prop :=
  ∀ τ, (∀ y ∈ s'.gens τ, KSpan r s τ 0 y) ∧ KSpan r s τ (s.logical τ) (s'.logical τ)

/-- A span certificate on `κ` gives one on the enumerated register. -/
theorem KSpan.spanExpresses {r : KRound κ} {s : KStage κ} {τ : Bool} {x y : κ → F2}
    (h : KSpan r s τ x y) : SpanExpresses r.toRound s.toStage τ (tv x) (tv y) := by
  refine ⟨?_, fun hτ m hm => ?_⟩
  · have h1 := tv_mem_span h.1
    rw [List.map_append, apply_ite (List.map tv), List.map_nil] at h1
    exact h1
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    rw [tv_dotProduct]
    exact h.2 hτ m' hm'

/-- A step certified by spans on `κ` is a certified step on the enumerated register. -/
theorem KStepOK.stepOK {r : KRound κ} {s s' : KStage κ} (h : KStepOK r s s') :
    StepOK r.toRound s.toStage s'.toStage (spanCert r.toRound s.toStage s'.toStage) := by
  refine stepOK_spanCert fun τ => ⟨fun y hy => ?_, (h τ).2.spanExpresses⟩
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  have := ((h τ).1 y' hy').spanExpresses
  rwa [tv_zero] at this

/-- The protocol on the enumerated register described by stages and rounds on `κ`, with the
certificates chosen from spans. -/
noncomputable def kProtocol : KStage κ → List (KRound κ × KStage κ) → Protocol (Fintype.card κ)
  | _, [] => []
  | s, (r, s') :: rest =>
      (r.toRound, s'.toStage, spanCert r.toRound s.toStage s'.toStage) :: kProtocol s' rest

/-- Every step of a protocol on `κ` is certified by spans. -/
def KProtocolOK : KStage κ → List (KRound κ × KStage κ) → Prop
  | _, [] => True
  | s, (r, s') :: rest => KStepOK r s s' ∧ KProtocolOK s' rest

/-- The last stage of a protocol on `κ`. -/
def kFinal : KStage κ → List (KRound κ × KStage κ) → KStage κ
  | s, [] => s
  | _, (_, s') :: rest => kFinal s' rest

/-- **Span certificates certify the protocol** (`CodeDeformation.ProtocolOK`). -/
theorem KProtocolOK.protocolOK : ∀ {s : KStage κ} {P : List (KRound κ × KStage κ)},
    KProtocolOK s P → ProtocolOK s.toStage (kProtocol s P)
  | _, [], _ => trivial
  | _, (_, _) :: _, h => ⟨h.1.stepOK, h.2.protocolOK⟩

/-- The final stage of the transported protocol. -/
theorem finalStage_kProtocol : ∀ (s : KStage κ) (P : List (KRound κ × KStage κ)),
    finalStage s.toStage (kProtocol s P) = (kFinal s P).toStage
  | _, [] => rfl
  | _, (_, s') :: rest => finalStage_kProtocol s' rest

end Structured

end CodeDeformation

namespace LatticeSurgery

open CodeDeformation

/-- The list of the values of a family over a finite index type. -/
noncomputable def famList {P V : Type*} [Fintype P] (f : P → V) : List V :=
  Finset.univ.toList.map f

/-- Membership in `famList`. -/
theorem mem_famList {P V : Type*} [Fintype P] {f : P → V} {v : V} :
    v ∈ famList f ↔ ∃ p, f p = v := by
  simp [famList]

/-- The length of `famList`. -/
theorem length_famList {P V : Type*} [Fintype P] (f : P → V) :
    (famList f).length = Fintype.card P := by
  simp [famList]

section AncillaMerge

variable {ι : Type*} [Fintype ι] {k : ℕ}
  {PX PZ PS : Type*} [Fintype PX] [Fintype PZ] [Fintype PS]
  (gx : PX → ι → F2) (ax : PX → Fin k → F2) (gz : PZ → ι → F2)
  (sz : PS → ι → F2) (sa : PS → Fin k → F2) (xl : ι → F2) (xa : Fin k → F2) (zl zP : ι → F2)

/-- The `X` operators of the single ancilla qubits. -/
noncomputable def ancSingles : List (ι ⊕ Fin k → F2) :=
  famList fun a : Fin k => Sum.elim 0 (Pi.single a 1)

/-- The `X` generators of the patches and of the ancilla qubits. -/
noncomputable def splitX : List (ι ⊕ Fin k → F2) :=
  famList (fun p => Sum.elim (gx p) 0) ++ ancSingles (ι := ι)

/-- The `Z` generators of the patches. -/
noncomputable def patchZ : List (ι ⊕ Fin k → F2) := famList fun p => Sum.elim (gz p) 0

/-- The `Z` checks of the merged code: the patch checks and the seam checks. -/
noncomputable def mergedZ : List (ι ⊕ Fin k → F2) :=
  patchZ gz ++ famList fun p => Sum.elim (sz p) (sa p)

/-- The initial stage of an ancilla merge: the checks of the patches, `X` on every ancilla qubit
(prepared in `|+⟩`), and the tracked logical representatives `X(xl)`, `Z(zl)`. -/
noncomputable def mStage0 : KStage (ι ⊕ Fin k) where
  gens t := if t then splitX gx else patchZ gz
  logical t := if t then Sum.elim xl 0 else Sum.elim zl 0

/-- The stage after the merge: the merged `X` checks `X(gx ⊕ ax)`, the patch `Z` checks and the
seam checks `Z(sz ⊕ sa)`; `X(xl)` is represented by `X(xl ⊕ xa)`. -/
noncomputable def mStage1 : KStage (ι ⊕ Fin k) where
  gens t := if t then famList fun p => Sum.elim (gx p) (ax p) else mergedZ gz sz sa
  logical t := if t then Sum.elim xl xa else Sum.elim zl 0

/-- The stage after the split: the checks of the patches, `X` on every ancilla qubit, and the
measured product `Z(zP)` as the last `Z` generator. -/
noncomputable def mStage2 : KStage (ι ⊕ Fin k) where
  gens t := if t then splitX gx else patchZ gz ++ [Sum.elim zP 0]
  logical t := if t then Sum.elim xl 0 else Sum.elim zl 0

/-- The two rounds of an ancilla merge: measure the merged `Z` checks, then every ancilla qubit
in the `X` basis. -/
noncomputable def mRounds : List (KRound (ι ⊕ Fin k) × KStage (ι ⊕ Fin k)) :=
  [(⟨false, mergedZ gz sz sa⟩, mStage1 gx ax gz sz sa xl xa zl),
    (⟨true, ancSingles⟩, mStage2 gx gz xl zl zP)]

omit [Fintype ι] in
/-- Addition of vectors on `ι ⊕ Fin k` is componentwise. -/
theorem sumElim_add_sumElim (a c : ι → F2) (b d : Fin k → F2) :
    Sum.elim a b + Sum.elim c d = Sum.elim (a + c) (b + d) := by
  funext q; cases q <;> rfl

omit [Fintype ι] in
/-- Every vector on the ancilla lies in the span of the single-qubit ancilla operators. -/
theorem sumElim_zero_mem_span {L : List (ι ⊕ Fin k → F2)} (hL : ∀ v ∈ ancSingles, v ∈ L)
    (w : Fin k → F2) : Sum.elim (0 : ι → F2) w ∈ Submodule.span F2 {u | u ∈ L} := by
  have hw : (Sum.elim (0 : ι → F2) w : ι ⊕ Fin k → F2) =
      ∑ a, w a • (Sum.elim (0 : ι → F2) (Pi.single a 1) : ι ⊕ Fin k → F2) := by
    funext q
    rcases q with q | q
    · simp [Finset.sum_apply]
    · simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact hL _ (mem_famList.2 ⟨a, rfl⟩)

/-- A vector on the data and a vector on the ancilla have even overlap. -/
theorem sumElim_dot_zero (u : ι → F2) (w : Fin k → F2) :
    Sum.elim u 0 ⬝ᵥ Sum.elim (0 : ι → F2) w = 0 := by
  rw [sumElim_dotProduct_sumElim]; simp

/-- **The ancilla merge is certified** from the commutation relations alone: the patch checks
commute (`hxz`), the merged `X` checks commute with the seam checks (`hxs`), the tracked `X`
representative commutes with the patch and seam checks (`hlz`, `hls`), every ancilla qubit
occurs in an even number of seam checks (`hsa`), and the seam checks multiply to `zP` on the
data (`hsz`). -/
theorem kProtocolOK_mRounds (hxz : ∀ p q, gx p ⬝ᵥ gz q = 0)
    (hxs : ∀ p q, gx p ⬝ᵥ sz q + ax p ⬝ᵥ sa q = 0) (hlz : ∀ q, xl ⬝ᵥ gz q = 0)
    (hls : ∀ q, xl ⬝ᵥ sz q + xa ⬝ᵥ sa q = 0) (hsa : ∑ q, sa q = 0) (hsz : ∑ q, sz q = zP) :
    KProtocolOK (mStage0 gx gz xl zl) (mRounds gx ax gz sz sa xl xa zl zP) := by
  have hsplit : ∀ v ∈ (ancSingles : List (ι ⊕ Fin k → F2)), v ∈ splitX gx :=
    fun v hv => List.mem_append_right _ hv
  refine ⟨fun τ => ?_, fun τ => ?_, trivial⟩
  · cases τ
    · -- `Z` type, measured in the merge
      refine ⟨fun y hy => ⟨?_, fun h => absurd rfl h⟩, ⟨?_, fun h => absurd rfl h⟩⟩
      · rw [add_zero]
        exact Submodule.subset_span (List.mem_append_right _ (by simpa [mStage1] using hy))
      · simp only [mStage0, mStage1, Bool.false_eq_true, ↓reduceIte, F2.vec_add_self]
        exact Submodule.zero_mem _
    · -- `X` type, commuting with the merged checks
      refine ⟨fun y hy => ⟨?_, fun _ m hm => ?_⟩, ⟨?_, fun _ m hm => ?_⟩⟩
      · simp only [mStage1, ↓reduceIte] at hy
        obtain ⟨p, rfl⟩ := mem_famList.1 hy
        rw [add_zero, show (Sum.elim (gx p) (ax p) : ι ⊕ Fin k → F2) =
          Sum.elim (gx p) 0 + Sum.elim (0 : ι → F2) (ax p) by rw [sumElim_add_sumElim]; simp]
        refine Submodule.add_mem _ (Submodule.subset_span ?_) (sumElim_zero_mem_span ?_ _)
        · simp only [mStage0, ↓reduceIte, Bool.true_eq_false, List.append_nil]
          exact List.mem_append_left _ (mem_famList.2 ⟨p, rfl⟩)
        · intro v hv
          simpa [mStage0] using hsplit v hv
      · simp only [mStage1, ↓reduceIte] at hy
        obtain ⟨p, rfl⟩ := mem_famList.1 hy
        rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨q, rfl⟩ := mem_famList.1 hm
        · rw [sumElim_dotProduct_sumElim, hxz]; simp
        · rw [sumElim_dotProduct_sumElim, hxs]
      · simp only [mStage0, mStage1, ↓reduceIte, sumElim_add_sumElim, F2.vec_add_self,
          add_zero]
        refine sumElim_zero_mem_span (fun v hv => ?_) _
        simpa using hsplit v hv
      · simp only [mStage1, ↓reduceIte]
        rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨q, rfl⟩ := mem_famList.1 hm
        · rw [sumElim_dotProduct_sumElim, hlz]; simp
        · rw [sumElim_dotProduct_sumElim, hls]
  · cases τ
    · -- `Z` type, commuting with the ancilla readout
      refine ⟨fun y hy => ⟨?_, fun _ m hm => ?_⟩, ⟨?_, fun _ m hm => ?_⟩⟩
      · simp only [mStage2, Bool.false_eq_true, ↓reduceIte] at hy
        rw [add_zero]
        rcases List.mem_append.1 hy with hy | hy
        · refine Submodule.subset_span ?_
          change y ∈ mergedZ gz sz sa ++ []
          exact List.mem_append_left _ (List.mem_append_left _ hy)
        · rw [List.mem_singleton.1 hy]
          have he : (Sum.elim zP 0 : ι ⊕ Fin k → F2) = ∑ q, Sum.elim (sz q) (sa q) := by
            funext x
            rcases x with x | x
            · simp [Finset.sum_apply, ← hsz]
            · simpa [Finset.sum_apply] using (congrFun hsa x).symm
          rw [he]
          refine Submodule.sum_mem _ fun q _ => Submodule.subset_span ?_
          simp only [mStage1, Bool.false_eq_true, ↓reduceIte, List.append_nil, Set.mem_ofPred_eq]
          exact List.mem_append_right _ (mem_famList.2 ⟨q, rfl⟩)
      · simp only [mStage2, Bool.false_eq_true, ↓reduceIte] at hy
        obtain ⟨a, rfl⟩ := mem_famList.1 hm
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨q, rfl⟩ := mem_famList.1 hy
          exact sumElim_dot_zero _ _
        · rw [List.mem_singleton.1 hy]
          exact sumElim_dot_zero _ _
      · simp only [mStage1, mStage2, Bool.false_eq_true, ↓reduceIte, F2.vec_add_self]
        exact Submodule.zero_mem _
      · obtain ⟨a, rfl⟩ := mem_famList.1 hm
        exact sumElim_dot_zero _ _
    · -- `X` type, measured in the split
      refine ⟨fun y hy => ⟨?_, fun h => absurd rfl h⟩, ⟨?_, fun h => absurd rfl h⟩⟩
      · simp only [mStage2, ↓reduceIte] at hy
        rw [add_zero]
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨p, rfl⟩ := mem_famList.1 hy
          rw [show (Sum.elim (gx p) 0 : ι ⊕ Fin k → F2) =
            Sum.elim (gx p) (ax p) + Sum.elim (0 : ι → F2) (ax p) by
              rw [sumElim_add_sumElim, F2.vec_add_self]; simp]
          refine Submodule.add_mem _ (Submodule.subset_span ?_) (sumElim_zero_mem_span ?_ _)
          · simp only [mStage1, ↓reduceIte, Set.mem_ofPred_eq]
            exact List.mem_append_left _ (mem_famList.2 ⟨p, rfl⟩)
          · intro v hv
            simpa using List.mem_append_right _ hv
        · exact Submodule.subset_span (by simpa using List.mem_append_right _ hy)
      · simp only [mStage1, mStage2, ↓reduceIte, sumElim_add_sumElim, F2.vec_add_self,
          zero_add]
        refine sumElim_zero_mem_span (fun v hv => ?_) _
        simpa using List.mem_append_right _ hv

/-- **The ancilla merge measures `Z(zP)`.** For every frame of the initial stage and every record
of outcomes there are final signs `σ'` and frame bits `ε` such that every state of the initial
stage goes to a state of the final stage, on which `Z(zP)` acts by the sign `σ' false |PZ|` (the
measured value), and the tracked logical operators act after the protocol as before it, up to
the frame. -/
theorem mRounds_measurement (hxz : ∀ p q, gx p ⬝ᵥ gz q = 0)
    (hxs : ∀ p q, gx p ⬝ᵥ sz q + ax p ⬝ᵥ sa q = 0) (hlz : ∀ q, xl ⬝ᵥ gz q = 0)
    (hls : ∀ q, xl ⬝ᵥ sz q + xa ⬝ᵥ sa q = 0) (hsa : ∑ q, sa q = 0) (hsz : ∑ q, sz q = zP)
    (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ : (Fin (Fintype.card (ι ⊕ Fin k)) → F2) → ℂ,
      InStage (mStage0 gx gz xl zl).toStage σ ψ →
        InStage (mStage2 gx gz xl zl zP).toStage σ'
            (protoBranch (kProtocol (mStage0 gx gz xl zl) (mRounds gx ax gz sz sa xl xa zl zP)) o
              *ᵥ ψ) ∧
        op false (tv (Sum.elim zP 0)) *ᵥ (protoBranch (kProtocol (mStage0 gx gz xl zl)
            (mRounds gx ax gz sz sa xl xa zl zP)) o *ᵥ ψ) =
          sgn (σ' false (Fintype.card PZ)) • (protoBranch (kProtocol (mStage0 gx gz xl zl)
            (mRounds gx ax gz sz sa xl xa zl zP)) o *ᵥ ψ) ∧
        ∀ τ, op τ (tv ((mStage0 gx gz xl zl).logical τ)) *ᵥ (protoBranch (kProtocol
            (mStage0 gx gz xl zl) (mRounds gx ax gz sz sa xl xa zl zP)) o *ᵥ ψ) =
          sgn (ε τ) • (protoBranch (kProtocol (mStage0 gx gz xl zl)
            (mRounds gx ax gz sz sa xl xa zl zP)) o *ᵥ
              (op τ (tv ((mStage0 gx gz xl zl).logical τ)) *ᵥ ψ)) := by
  obtain ⟨σ', ε, h⟩ := protocol_sound _ _
    (kProtocolOK_mRounds gx ax gz sz sa xl xa zl zP hxz hxs hlz hls hsa hsz).protocolOK σ o
  have hk : kFinal (mStage0 gx gz xl zl) (mRounds gx ax gz sz sa xl xa zl zP) =
      mStage2 gx gz xl zl zP := rfl
  rw [finalStage_kProtocol, hk] at h
  refine ⟨σ', ε, fun ψ hψ => ⟨(h ψ hψ).1, ?_, (h ψ hψ).2⟩⟩
  have hlen : Fintype.card PZ < ((mStage2 (k := k) gx gz xl zl zP).toStage.gens false).length := by
    simp [KStage.toStage, mStage2, patchZ, length_famList]
  have hg := (h ψ hψ).1 false (Fintype.card PZ) hlen
  have hidx : ((mStage2 (k := k) gx gz xl zl zP).toStage.gens false)[Fintype.card PZ] =
      tv (Sum.elim zP 0) := by
    simp only [KStage.toStage, mStage2, Bool.false_eq_true, ↓reduceIte, List.getElem_map]
    rw [List.getElem_append_right (by simp [patchZ, length_famList])]
    simp [patchZ, length_famList]
  rw [hidx] at hg
  exact hg

end AncillaMerge


/-! ### Arithmetic of the strip -/

/-- Uniqueness of the block decomposition `M a + i` with `i < M`. -/
theorem eq_of_mul_add_eq {M a b i r : ℕ} (hi : i < M) (hr : r < M)
    (h : M * a + i = M * b + r) : a = b := by
  have hM : 0 < M := by omega
  have h1 := congrArg (· / M) h
  simp only [Nat.mul_add_div hM, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hr, add_zero] at h1
  exact h1

/-- Picking the entry `t` out of a sum over `Fin n`. -/
theorem sum_fin_ite_val_eq (n t : ℕ) (f : ℕ → F2) :
    ∑ a : Fin n, (if (a : ℕ) = t then f a else 0) = if t < n then f t else 0 := by
  by_cases ht : t < n
  · rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp [ht]
    · intro b _ hb
      have : (b : ℕ) ≠ t := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero fun b _ => by
      have : (b : ℕ) ≠ t := fun h => ht (h ▸ b.isLt)
      simp [this]]
    simp [ht]

/-- The overlap of a vector on the strip with the strip part of the `g`-th seam check: its
entries at the strip qubits `g - 1` and `g`. -/
theorem dotProduct_stripAnc (n : ℕ) (f : ℕ → F2) (g : Fin (n + 1)) :
    (fun a : Fin n => f a) ⬝ᵥ stripAnc n g =
      (if 0 < (g : ℕ) ∧ (g : ℕ) - 1 < n then f ((g : ℕ) - 1) else 0) +
        if (g : ℕ) < n then f g else 0 := by
  simp only [dotProduct, stripAnc, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  rw [sum_fin_ite_val_eq n g f]
  congr 1
  by_cases h : 0 < (g : ℕ)
  · have h1 : ∀ a : Fin n, (if (a : ℕ) + 1 = g then f a else 0) =
        if (a : ℕ) = (g : ℕ) - 1 then f a else 0 := fun a => by
      by_cases ha : (a : ℕ) + 1 = g
      · rw [ite_eq_left ha, ite_eq_left (show (a : ℕ) = (g : ℕ) - 1 by omega)]
      · simp [ha, show (a : ℕ) ≠ (g : ℕ) - 1 by omega]
    rw [Finset.sum_congr rfl fun a _ => h1 a, sum_fin_ite_val_eq]
    simp [h]
  · rw [Finset.sum_eq_zero fun a _ => by
      have : (a : ℕ) + 1 ≠ g := by omega
      simp [this]]
    simp [h]

/-- The parity count along the strip: the indicator of `[A, B)` read at the two strip qubits
next to the boundary qubit `g` gives `[g = A] + [g = B]`. -/
theorem strip_interval_parity (n A B g : ℕ) (hAB : A < B) (hB : B ≤ n) (hg : g ≤ n) :
    ((if 0 < g ∧ g - 1 < n then (if A ≤ g - 1 ∧ g - 1 < B then 1 else 0) else 0) +
        if g < n then (if A ≤ g ∧ g < B then 1 else 0) else (0 : F2)) =
      (if g = A then 1 else 0) + if g = B then 1 else 0 := by
  split_ifs <;> first | rfl | omega


/-! ### The planar layout: a stack of patches and a strip -/

section Stack

variable {R m : ℕ}

/-- The data qubits of `R + 1` patches `surfaceCode m`. -/
abbrev StackQubit (R m : ℕ) : Type := Fin (R + 1) × SurfaceQubit m

/-- A vector on patch `p`, zero on the other patches. -/
def onPatch (p : Fin (R + 1)) (v : SurfaceQubit m → F2) : StackQubit R m → F2 :=
  fun x => if x.1 = p then v x.2 else 0

/-- Vectors on different patches have zero overlap. -/
theorem onPatch_dotProduct (p p' : Fin (R + 1)) (v w : SurfaceQubit m → F2) :
    onPatch p v ⬝ᵥ onPatch p' w = if p = p' then v ⬝ᵥ w else 0 := by
  simp only [dotProduct, onPatch, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p]
  · by_cases h : p = p'
    · subst h; simp
    · simp [h]
  · intro b _ hb; simp [hb]
  · simp

/-- `onPatch` commutes with sums. -/
theorem onPatch_sum {ι : Type*} (s : Finset ι) (p : Fin (R + 1)) (f : ι → SurfaceQubit m → F2) :
    onPatch p (∑ i ∈ s, f i) = ∑ i ∈ s, onPatch p (f i) := by
  funext x
  simp only [onPatch, Finset.sum_apply]
  split_ifs <;> simp

variable (R m) in
/-- The number of strip qubits: one between any two consecutive boundary qubits of the right
columns of the stacked patches. -/
def stripLen : ℕ := R * (m + 1) + m

variable (R m) in
/-- The boundary qubit `(p, r)` (row `r` of the right column of patch `p`) as the `g`-th boundary
qubit along the strip, `g = (m + 1) p + r`. -/
def bIdx : Fin (R + 1) × Fin (m + 1) ≃ Fin (stripLen R m + 1) :=
  finProdFinEquiv.trans (finCongr (by simp only [stripLen]; ring))

/-- The position of a boundary qubit along the strip. -/
theorem bIdx_val (x : Fin (R + 1) × Fin (m + 1)) :
    (bIdx R m x : ℕ) = x.2 + (m + 1) * x.1 := by
  simp [bIdx]

/-- The offset of patch `p` along the strip. -/
theorem mul_le_stripLen (p : Fin (R + 1)) : (m + 1) * (p : ℕ) ≤ R * (m + 1) := by
  rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)

/-- The strip qubit between rows `i` and `i + 1` of the right column of patch `p`. -/
def ancIdx (p : Fin (R + 1)) (i : Fin m) : Fin (stripLen R m) :=
  ⟨(m + 1) * p + i, by have := mul_le_stripLen (m := m) p; simp only [stripLen]; omega⟩

variable (R m) in
/-- The `X` checks of the patches. -/
def stackGX (x : Fin (R + 1) × (Fin m × Fin (m + 1))) : StackQubit R m → F2 :=
  onPatch x.1 fun q => hgpHX (openRepCheck m) (openRepCheck m) x.2 q

variable (R m) in
/-- The strip part of the merged `X` checks: the check `(i, m)` on the right column of patch `p`
is extended by the strip qubit between its two boundary qubits. -/
def stackAX (x : Fin (R + 1) × (Fin m × Fin (m + 1))) : Fin (stripLen R m) → F2 :=
  if x.2.2 = Fin.last m then Pi.single (ancIdx x.1 x.2.1) 1 else 0

variable (R m) in
/-- The `Z` checks of the patches. -/
def stackGZ (x : Fin (R + 1) × (Fin (m + 1) × Fin m)) : StackQubit R m → F2 :=
  onPatch x.1 fun q => hgpHZ (openRepCheck m) (openRepCheck m) x.2 q

variable (R m) in
/-- The patch part of the seam check at the boundary qubit `(p, r)`. -/
def stackSZ (x : Fin (R + 1) × Fin (m + 1)) : StackQubit R m → F2 :=
  onPatch x.1 (Pi.single (Sum.inl (x.2, Fin.last m)) 1)

variable (R m) in
/-- The strip part of the seam check at the boundary qubit `(p, r)`. -/
def stackSA (x : Fin (R + 1) × Fin (m + 1)) : Fin (stripLen R m) → F2 :=
  stripAnc (stripLen R m) (bIdx R m x)

variable (R m) in
/-- The measured product `Z̄₀ ⋯ Z̄_R`. -/
def stackZProd : StackQubit R m → F2 := ∑ p, onPatch p (surfaceZLogRight m)

variable (m) in
/-- The tracked `X̄_j X̄_{j'}`: the top rows of patches `j` and `j'`. -/
def stackXL (j j' : Fin (R + 1)) : StackQubit R m → F2 :=
  onPatch j (surfaceXLog m) + onPatch j' (surfaceXLog m)

variable (m) in
/-- The strip part of the representative of `X̄_j X̄_{j'}` during the merge: the strip qubits
from the boundary of patch `j` to that of patch `j'`. -/
def stackXA (j j' : Fin (R + 1)) : Fin (stripLen R m) → F2 :=
  fun a => if (m + 1) * (j : ℕ) ≤ a ∧ (a : ℕ) < (m + 1) * j' then 1 else 0

/-- The checks of `surfaceCode m` commute. -/
theorem hgpHX_dotProduct_hgpHZ (x : Fin m × Fin (m + 1)) (y : Fin (m + 1) × Fin m) :
    (fun q => hgpHX (openRepCheck m) (openRepCheck m) x q) ⬝ᵥ
      (fun q => hgpHZ (openRepCheck m) (openRepCheck m) y q) = 0 := by
  have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose (openRepCheck m) (openRepCheck m)) x) y
  simpa [Matrix.mul_apply, dotProduct] using h

/-- `X̄` of `surfaceCode m` commutes with the `Z` checks. -/
theorem surfaceXLog_dotProduct_hgpHZ (y : Fin (m + 1) × Fin m) :
    surfaceXLog m ⬝ᵥ (fun q => hgpHZ (openRepCheck m) (openRepCheck m) y q) = 0 := by
  have h := surfaceXLog_mem_dual_C_Z m
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck] at h
  have := congrFun h y
  rw [Matrix.mulVec, Pi.zero_apply] at this
  rw [dotProduct_comm]
  exact this

/-- The checks of the stacked patches commute. -/
theorem stack_hxz (x : Fin (R + 1) × (Fin m × Fin (m + 1)))
    (y : Fin (R + 1) × (Fin (m + 1) × Fin m)) : stackGX R m x ⬝ᵥ stackGZ R m y = 0 := by
  rw [stackGX, stackGZ, onPatch_dotProduct, hgpHX_dotProduct_hgpHZ, ite_self]

/-- `X̄_j X̄_{j'}` commutes with the `Z` checks of the patches. -/
theorem stack_hlz (j j' : Fin (R + 1)) (y : Fin (R + 1) × (Fin (m + 1) × Fin m)) :
    stackXL m j j' ⬝ᵥ stackGZ R m y = 0 := by
  rw [stackXL, stackGZ, add_dotProduct, onPatch_dotProduct, onPatch_dotProduct,
    surfaceXLog_dotProduct_hgpHZ, ite_self, ite_self, add_zero]

/-- The merged `X` checks commute with the seam checks. -/
theorem stack_hxs (x : Fin (R + 1) × (Fin m × Fin (m + 1))) (y : Fin (R + 1) × Fin (m + 1)) :
    stackGX R m x ⬝ᵥ stackSZ R m y + stackAX R m x ⬝ᵥ stackSA R m y = 0 := by
  obtain ⟨p, i, c⟩ := x
  obtain ⟨p', r⟩ := y
  simp only [stackGX, stackSZ, stackAX, stackSA, onPatch_dotProduct, dotProduct_single,
    mul_one, hgpHX_apply_inl]
  by_cases hc : c = Fin.last m
  · subst hc
    simp only [↓reduceIte, single_dotProduct, one_mul, stripAnc, bIdx_val, ancIdx,
      openRepCheck, Matrix.of_apply]
    by_cases hp : p = p'
    · subst hp
      simp only [↓reduceIte]
      split_ifs <;> first | rfl | omega
    · have h1 : ¬ (m + 1) * (p : ℕ) + i + 1 = r + (m + 1) * p' := fun h =>
        hp (Fin.ext (eq_of_mul_add_eq (i := (i : ℕ) + 1) (r := r) (by omega) r.isLt
          (by omega)))
      have h2 : ¬ (m + 1) * (p : ℕ) + i = r + (m + 1) * p' := fun h =>
        hp (Fin.ext (eq_of_mul_add_eq (i := (i : ℕ)) (r := r) (by omega) r.isLt
          (by omega)))
      simp [hp, h1, h2]
  · simp [hc]

/-- The merged representative of `X̄_j X̄_{j'}` (with its path along the strip) commutes with
the seam checks. -/
theorem stack_hls (j j' : Fin (R + 1)) (hj : j < j') (y : Fin (R + 1) × Fin (m + 1)) :
    stackXL m j j' ⬝ᵥ stackSZ R m y + stackXA m j j' ⬝ᵥ stackSA R m y = 0 := by
  obtain ⟨p', r⟩ := y
  have hA : (r : ℕ) + (m + 1) * p' = (m + 1) * j ↔ j = p' ∧ (r : ℕ) = 0 := by
    constructor
    · intro h
      have e := eq_of_mul_add_eq (M := m + 1) (a := p') (b := j) (i := r) (r := 0) r.isLt
        (by omega) (by omega)
      refine ⟨Fin.ext e.symm, ?_⟩
      rw [e] at h; omega
    · rintro ⟨rfl, h⟩; omega
  have hB : (r : ℕ) + (m + 1) * p' = (m + 1) * j' ↔ j' = p' ∧ (r : ℕ) = 0 := by
    constructor
    · intro h
      have e := eq_of_mul_add_eq (M := m + 1) (a := p') (b := j') (i := r) (r := 0) r.isLt
        (by omega) (by omega)
      refine ⟨Fin.ext e.symm, ?_⟩
      rw [e] at h; omega
    · rintro ⟨rfl, h⟩; omega
  have hAB : (m + 1) * (j : ℕ) < (m + 1) * j' := Nat.mul_lt_mul_of_pos_left hj (by omega)
  have hBn : (m + 1) * (j' : ℕ) ≤ stripLen R m := by
    have := mul_le_stripLen (m := m) j'; simp only [stripLen]; omega
  have hpar := strip_interval_parity (stripLen R m) _ _ _ hAB hBn
    (Nat.lt_succ_iff.1 (bIdx R m (p', r)).isLt)
  have key := dotProduct_stripAnc (stripLen R m)
    (fun t : ℕ => if (m + 1) * (j : ℕ) ≤ t ∧ t < (m + 1) * j' then (1 : F2) else 0)
    (bIdx R m (p', r))
  rw [show stackXA m j j' ⬝ᵥ stackSA R m (p', r) = _ from key, hpar, bIdx_val]
  clear key hpar
  simp only [hA, hB, stackXL, stackSZ, add_dotProduct, onPatch_dotProduct, dotProduct_single,
    mul_one, surfaceXLog, Sum.elim_inl, Fin.ext_iff, Fin.val_zero]
  have hne : (j : ℕ) ≠ j' := Fin.val_ne_of_ne hj.ne
  by_cases h1 : (j : ℕ) = p' <;> by_cases h2 : (j' : ℕ) = p' <;> by_cases h3 : (r : ℕ) = 0 <;>
    simp only [h1, h2, h3, true_and, and_true, ite_true, ite_false] <;> first | omega | decide

/-- Every strip qubit occurs in exactly two seam checks. -/
theorem stack_hsa : ∑ x, stackSA R m x = 0 :=
  (Equiv.sum_comp (bIdx R m) (stripAnc (stripLen R m))).trans (sum_stripAnc_eq_zero _)

/-- The seam checks multiply to `Z̄₀ ⋯ Z̄_R` on the patches. -/
theorem stack_hsz : ∑ x, stackSZ R m x = stackZProd R m := by
  rw [stackZProd, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [stackSZ]
  rw [← onPatch_sum]
  congr 1
  funext q
  rcases q with ⟨r', c'⟩ | q
  · by_cases hc : c' = Fin.last m
    · subst hc
      simp [surfaceZLogRight, Finset.sum_apply, Pi.single_apply]
    · simp [surfaceZLogRight, Finset.sum_apply, hc]
  · simp [surfaceZLogRight, Finset.sum_apply]

end Stack


/-! ### The certified protocol for every number of patches and every distance -/

section StripProtocol

variable (R m : ℕ)

/-- The qubits of the layout: the data qubits of the `R + 1` patches and the strip. -/
abbrev StripQubit : Type := StackQubit R m ⊕ Fin (stripLen R m)

variable {R m}

/-- The initial stage: the checks of the `R + 1` patches, `X` on every strip qubit, the tracked
`X̄_j X̄_{j'}` and `Z̄_{k₀}`. -/
noncomputable def stripStage0 (j j' k₀ : Fin (R + 1)) : KStage (StripQubit R m) :=
  mStage0 (stackGX R m) (stackGZ R m) (stackXL m j j') (onPatch k₀ (surfaceZLogRight m))

/-- The two rounds: the merged `Z` checks, then `X` on every strip qubit. -/
noncomputable def stripRounds (j j' k₀ : Fin (R + 1)) :
    List (KRound (StripQubit R m) × KStage (StripQubit R m)) :=
  mRounds (stackGX R m) (stackAX R m) (stackGZ R m) (stackSZ R m) (stackSA R m) (stackXL m j j')
    (stackXA m j j') (onPatch k₀ (surfaceZLogRight m)) (stackZProd R m)

/-- The protocol on the enumerated qubits, with the certificates found from the spans. -/
noncomputable def stripProtocol (j j' k₀ : Fin (R + 1)) :
    Protocol (Fintype.card (StripQubit R m)) :=
  kProtocol (stripStage0 j j' k₀) (stripRounds j j' k₀)

/-- The strip protocol is certified by spans. -/
theorem kProtocolOK_strip {j j' : Fin (R + 1)} (hj : j < j') (k₀ : Fin (R + 1)) :
    KProtocolOK (stripStage0 (m := m) j j' k₀) (stripRounds j j' k₀) :=
  kProtocolOK_mRounds _ _ _ _ _ _ _ _ _ stack_hxz stack_hxs (stack_hlz j j') (stack_hls j j' hj)
    stack_hsa stack_hsz

/-- **The multi-patch strip protocol is certified for every number of patches and every
distance.** -/
theorem stripProtocol_ok {j j' : Fin (R + 1)} (hj : j < j') (k₀ : Fin (R + 1)) :
    ProtocolOK (stripStage0 (m := m) j j' k₀).toStage (stripProtocol j j' k₀) :=
  (kProtocolOK_strip hj k₀).protocolOK

/-- The branch of the strip protocol for the outcome words `o i` of its two rounds. -/
noncomputable def stripBranch (j j' k₀ : Fin (R + 1)) (o : ℕ → ℕ → F2) :
    Matrix (Fin (Fintype.card (StripQubit R m)) → F2) (Fin (Fintype.card (StripQubit R m)) → F2)
      ℂ :=
  protoBranch (stripProtocol j j' k₀) o

/-- The final stage: the checks of the patches, `X` on every strip qubit, and the measured
`Z̄₀ ⋯ Z̄_R` as the last `Z` generator. -/
noncomputable def stripStage2 (j j' k₀ : Fin (R + 1)) : KStage (StripQubit R m) :=
  mStage2 (stackGX R m) (stackGZ R m) (stackXL m j j') (onPatch k₀ (surfaceZLogRight m))
    (stackZProd R m)

/-- **The certified multi-patch Pauli product measurement for every number of patches and every
distance** (Litinski, arXiv:1808.02892, §2, Fig. 5 and App. A). For `R + 1` patches
`surfaceCode m`, any two of them `j < j'` and any `k₀`: for every frame `σ` of the initial stage
and every record of outcomes `o` there are final signs `σ'` and frame bits `ε`, computed from the
classical data alone, such that every state of the initial stage goes to a state of the final
stage, on which `Z̄₀ ⋯ Z̄_R` acts by the sign `σ' false |PZ|` (the measured value), while
`X̄_j X̄_{j'}` and `Z̄_{k₀}`, which commute with the measured product, act after the protocol as
before it, up to the frame. -/
theorem stripProtocol_measurement {j j' : Fin (R + 1)} (hj : j < j') (k₀ : Fin (R + 1))
    (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2),
      ∀ ψ : (Fin (Fintype.card (StripQubit R m)) → F2) → ℂ,
        InStage (stripStage0 j j' k₀).toStage σ ψ →
          InStage (stripStage2 j j' k₀).toStage σ' (stripBranch j j' k₀ o *ᵥ ψ) ∧
          op false (tv (Sum.elim (stackZProd R m) 0)) *ᵥ (stripBranch j j' k₀ o *ᵥ ψ) =
            sgn (σ' false (Fintype.card (Fin (R + 1) × (Fin (m + 1) × Fin m)))) •
              (stripBranch j j' k₀ o *ᵥ ψ) ∧
          op true (tv (Sum.elim (stackXL m j j') 0)) *ᵥ (stripBranch j j' k₀ o *ᵥ ψ) =
            sgn (ε true) • (stripBranch j j' k₀ o *ᵥ
              (op true (tv (Sum.elim (stackXL m j j') 0)) *ᵥ ψ)) ∧
          op false (tv (Sum.elim (onPatch k₀ (surfaceZLogRight m)) 0)) *ᵥ
              (stripBranch j j' k₀ o *ᵥ ψ) =
            sgn (ε false) • (stripBranch j j' k₀ o *ᵥ
              (op false (tv (Sum.elim (onPatch k₀ (surfaceZLogRight m)) 0)) *ᵥ ψ)) := by
  obtain ⟨σ', ε, h⟩ := mRounds_measurement _ _ _ _ _ _ _ _ _ stack_hxz stack_hxs
    (stack_hlz j j') (stack_hls j j' hj) stack_hsa stack_hsz σ o
  exact ⟨σ', ε, fun ψ hψ => ⟨(h ψ hψ).1, (h ψ hψ).2.1, (h ψ hψ).2.2 true,
    (h ψ hψ).2.2 false⟩⟩

/-- Some branch of the strip protocol survives on every nonzero input. -/
theorem stripProtocol_nonvacuous (j j' k₀ : Fin (R + 1))
    {ψ : (Fin (Fintype.card (StripQubit R m)) → F2) → ℂ} (hψ : ψ ≠ 0) :
    ∃ o : ℕ → ℕ → F2, stripBranch j j' k₀ o *ᵥ ψ ≠ 0 :=
  exists_protoBranch_ne_zero _ hψ

end StripProtocol

end LatticeSurgery
