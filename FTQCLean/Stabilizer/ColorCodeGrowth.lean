/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Codes.Quantum.DistillationHilbert

/-!
# Growing a color code by Bell pairs

Gidney, Shutty and Jones, *Magic state cultivation*, arXiv:2409.17595v1, §"Cultivation stage"
(`main.tex` lines 454–457 and Fig. `color-code-growth`): "To grow a color code, we prepare the
data qubits covered by the new larger color code, but not the old smaller color code, into Bell
pairs. The Bell pairs are chosen so that they determine the stabilizers whose colors match the
boundary that is being moved. The missing red stabilizers are initialized by the next
measurement cycle."

The generic part: an old register `α` placed in a larger register `β` by an injection `e`, and
an involution `p` of `β` whose fixed points are exactly the old qubits, pairing the new ones.
`grownState e p ψ` is `ψ` on the old qubits tensored with the Bell state `|00⟩ + |11⟩` on each
pair `{b, p b}` (unnormalized). A Pauli `X(v)` or `Z(v)` with `v` constant on every pair acts on
the grown state as `X(v ∘ e)` or `Z(v ∘ e)` acts on `ψ` (`ofX_mulVec_grownState`,
`ofZ_mulVec_grownState`), and the grown state determines `ψ` (`grownState_injective`).

The instance: the `[[7, 1, 3]]` code `tri7` grown into the `[[19, 1, 5]]` `6.6.6` code `tri19`
(`ColorCode2D.e7to19`, `ColorCode2D.pair19`, found by exhaustive search over placements and
pairings). The grown state of every code state of `tri7` is fixed by the `X`- and `Z`-type
operators of the six faces of `tri19` of colors `0` and `1`
(`ColorCode2D.tri19_face_mulVec_grownState`), and the logical operators `X^{⊗19}`, `Z^{⊗19}` of
`tri19` act on it as `X^{⊗7}`, `Z^{⊗7}` act on the code state. The three faces of color `2` are
the "missing" stabilizers of the source (its colors are a relabelling of ours); their
measurement and the Pauli frame of its outcomes are not formalized.

## Main statements

* `ColorCodeGrowth.ofX_mulVec_grownState`, `ColorCodeGrowth.ofZ_mulVec_grownState`.
* `ColorCodeGrowth.grownState_injective`.
* `ColorCode2D.tri19_face_mulVec_grownState`, `ColorCode2D.tri19_logicalX_mulVec_grownState`,
  `ColorCode2D.tri19_logicalZ_mulVec_grownState`.
-/

open Matrix

namespace ColorCodeGrowth

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The grown state (Gidney–Shutty–Jones, arXiv:2409.17595v1, Fig. `color-code-growth`): `ψ` on
the old qubits `e a`, and the unnormalized Bell state `|00⟩ + |11⟩` on every pair `{b, p b}`
of new qubits. -/
def grownState (e : α → β) (p : β → β) (ψ : (α → F2) → ℂ) : (β → F2) → ℂ :=
  fun t => if ∀ b, t (p b) = t b then ψ (t ∘ e) else 0

/-- An `X`-type Pauli constant on the pairs acts on the grown state through the old qubits
(Gidney–Shutty–Jones, arXiv:2409.17595v1, Fig. `color-code-growth`: `XX` fixes a Bell pair). -/
theorem ofX_mulVec_grownState (e : α → β) (p : β → β) (ψ : (α → F2) → ℂ) {v : β → F2}
    (hv : ∀ b, v (p b) = v b) :
    Pauli.toMatrix (Pauli.ofX v) *ᵥ grownState e p ψ =
      grownState e p (Pauli.toMatrix (Pauli.ofX (v ∘ e)) *ᵥ ψ) := by
  funext t
  rw [CSSCode.toMatrix_ofX_mulVec_apply, grownState, grownState]
  have hc : (∀ b, (t + v) (p b) = (t + v) b) ↔ ∀ b, t (p b) = t b := by
    refine forall_congr' fun b => ?_
    simp only [Pi.add_apply, hv b]
    exact add_left_inj _
  by_cases h : ∀ b, t (p b) = t b
  · rw [ite_eq_left (hc.2 h), ite_eq_left h, CSSCode.toMatrix_ofX_mulVec_apply]
    rfl
  · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h]

/-- A `Z`-type Pauli constant on the pairs acts on the grown state through the old qubits
(Gidney–Shutty–Jones, arXiv:2409.17595v1, Fig. `color-code-growth`: `ZZ` fixes a Bell pair):
on the support of the grown state the pairs contribute an even number to the parity. -/
theorem ofZ_mulVec_grownState {e : α → β} (he : Function.Injective e) {p : β → β}
    (hp : Function.Involutive p) (hfix : ∀ b, p b = b ↔ ∃ a, e a = b) (ψ : (α → F2) → ℂ)
    {v : β → F2} (hv : ∀ b, v (p b) = v b) :
    Pauli.toMatrix (Pauli.ofZ v) *ᵥ grownState e p ψ =
      grownState e p (Pauli.toMatrix (Pauli.ofZ (v ∘ e)) *ᵥ ψ) := by
  classical
  funext t
  rw [CSSCode.toMatrix_ofZ_mulVec_apply, grownState, grownState]
  by_cases h : ∀ b, t (p b) = t b
  · rw [ite_eq_left h, ite_eq_left h, CSSCode.toMatrix_ofZ_mulVec_apply]
    congr 3
    set S : Finset β := Finset.univ.image e
    have hS : ∀ b, b ∈ S ↔ ∃ a, e a = b := fun b => by simp [S]
    have hsplit : v ⬝ᵥ t = (∑ b ∈ S, v b * t b) +
        ∑ b, (if b ∈ S then 0 else v b * t b) := by
      rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ S <;> simp [hb]
    have hzero : ∑ b, (if b ∈ S then 0 else v b * t b) = 0 := by
      refine Finset.sum_ninvolution p (fun b => ?_) (fun b hb => ?_) (fun b => Finset.mem_univ _)
        hp
      · by_cases hb : b ∈ S
        · have hpb : p b = b := (hfix b).2 ((hS b).1 hb)
          simp [hb, hpb]
        · have hpb : p b ∉ S := fun hpb' => hb (by
            obtain ⟨a, ha⟩ := (hS _).1 hpb'
            have : p (p b) = p b := (hfix _).2 ⟨a, ha⟩
            rw [hp b] at this
            rw [this, ← ha]
            exact (hS _).2 ⟨a, rfl⟩)
          rw [ite_eq_right hb, ite_eq_right hpb, hv b, h b]
          exact CharTwo.add_self_eq_zero _
      · intro hpb
        apply hb
        have hbS : b ∈ S := (hS b).2 ((hfix b).1 hpb)
        simp [hbS]
    rw [hsplit, hzero, add_zero, dotProduct, Finset.sum_image fun a _ a' _ h => he h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
/-- **The grown state determines the old state** (Gidney–Shutty–Jones, arXiv:2409.17595v1:
growth keeps the logical state): `ψ ↦ grownState e p ψ` is injective when the fixed points of
`p` are the old qubits. -/
theorem grownState_injective {e : α → β} (he : Function.Injective e) {p : β → β}
    (hfix : ∀ b, p b = b ↔ ∃ a, e a = b) (hp : Function.Involutive p) :
    Function.Injective (grownState e p) := by
  classical
  intro ψ ψ' h
  funext s
  let t : β → F2 := fun b => if hb : ∃ a, e a = b then s hb.choose else 0
  have hte : t ∘ e = s := by
    funext a
    have hb : ∃ a', e a' = e a := ⟨a, rfl⟩
    simp only [Function.comp_apply, t, dite_eq_left hb]
    rw [he hb.choose_spec]
  have htp : ∀ b, t (p b) = t b := by
    intro b
    by_cases hb : ∃ a, e a = b
    · rw [(hfix b).2 hb]
    · have hpb : ¬ ∃ a, e a = p b := fun ⟨a, ha⟩ => hb (by
        have h1 : p (p b) = p b := (hfix _).2 ⟨a, ha⟩
        rw [hp b] at h1
        exact ⟨a, ha.trans h1.symm⟩)
      simp only [t, dite_eq_right hb, dite_eq_right hpb]
  have := congrFun h t
  simp only [grownState, ite_eq_left htp, hte] at this
  exact this

end ColorCodeGrowth

namespace ColorCode2D

open ColorCodeGrowth

/-- The placement of the `[[7, 1, 3]]` code `tri7` in the corner of the `[[19, 1, 5]]` code
`tri19` (Gidney–Shutty–Jones, arXiv:2409.17595v1, Fig. `color-code-growth`): the faces
`{0,1,2,3}`, `{0,1,4,5}`, `{0,2,4,6}` of `tri7` go to `{1,4,5,6}`, `{1,4,12,13}`, `{4,5,13,16}`. -/
def e7to19 : Fin 7 → Fin 19 := ![4, 1, 5, 6, 13, 12, 16]

/-- The Bell pairs `{0,2}`, `{3,9}`, `{7,8}`, `{10,15}`, `{11,18}`, `{14,17}` of the twelve new
qubits of `tri19`, as an involution fixing the old qubits (Gidney–Shutty–Jones,
arXiv:2409.17595v1, Fig. `color-code-growth`, the wedges). -/
def pair19 : Fin 19 → Fin 19 := ![2, 1, 0, 9, 4, 5, 6, 8, 7, 3, 15, 18, 12, 13, 17, 10, 16, 14, 11]

theorem e7to19_injective : Function.Injective e7to19 := by decide

theorem pair19_involutive : Function.Involutive pair19 := by
  intro b
  revert b
  decide

theorem pair19_eq_self_iff : ∀ b, pair19 b = b ↔ ∃ a, e7to19 a = b := by decide

/-- Every face of `tri19` of color `0` or `1` is constant on the Bell pairs. -/
theorem tri19_row_pair19 : ∀ i : Fin 9, tri19.color i ≠ 2 → ∀ b : Fin 19,
    tri19.checkMatrix.row i (pair19 b) = tri19.checkMatrix.row i b := by
  decide

/-- The faces of `tri19` of colors `0` and `1` restrict on the old qubits to a face of `tri7`
or to nothing. -/
theorem tri19_row_comp_e7to19 : ∀ i : Fin 9, tri19.color i ≠ 2 →
    tri19.checkMatrix.row i ∘ e7to19 = 0 ∨
      ∃ j, tri19.checkMatrix.row i ∘ e7to19 = tri7.checkMatrix.row j := by
  decide

/-- The restriction of a face of color `0` or `1` lies in the stabilizer code of `tri7`. -/
theorem tri19_row_comp_mem (i : Fin 9) (hi : tri19.color i ≠ 2) :
    tri19.checkMatrix.row i ∘ e7to19 ∈ LinearCode.ofGenerator tri7.checkMatrix := by
  rcases tri19_row_comp_e7to19 i hi with h | ⟨j, h⟩
  · rw [h]; exact Submodule.zero_mem _
  · rw [h]; exact LinearCode.row_mem_ofGenerator _ j

/-- **The grown state is fixed by the faces of the two matched colors** (Gidney–Shutty–Jones,
arXiv:2409.17595v1, Fig. `color-code-growth`: "the Bell pairs must be positioned to imply the
values of the blue and green stabilizers"): for every code state `ψ` of `tri7`, the grown
state on `tri19` is fixed by `X(F)` and `Z(F)` for every face `F` of `tri19` of color `0` or
`1`. The faces of color `2` are left to the next measurement cycle. -/
theorem tri19_face_mulVec_grownState {ψ : (Fin 7 → F2) → ℂ}
    (hψ : ψ ∈ tri7.toStabCode.codeSpace) (i : Fin 9) (hi : tri19.color i ≠ 2) :
    Pauli.toMatrix (Pauli.ofX (tri19.checkMatrix.row i)) *ᵥ grownState e7to19 pair19 ψ =
        grownState e7to19 pair19 ψ ∧
      Pauli.toMatrix (Pauli.ofZ (tri19.checkMatrix.row i)) *ᵥ grownState e7to19 pair19 ψ =
        grownState e7to19 pair19 ψ := by
  have hmem := tri19_row_comp_mem i hi
  constructor
  · rw [ofX_mulVec_grownState _ _ _ (tri19_row_pair19 i hi),
      (StabCode.mem_codeSpace.1 hψ) _ (CSSCode.ofX_mem_toStabCode_iff.2 hmem)]
  · rw [ofZ_mulVec_grownState e7to19_injective pair19_involutive pair19_eq_self_iff _
      (tri19_row_pair19 i hi),
      (StabCode.mem_codeSpace.1 hψ) _ (CSSCode.ofZ_mem_toStabCode_iff.2 hmem)]

/-- **Growth carries the logical `X`** (Gidney–Shutty–Jones, arXiv:2409.17595v1, §"Cultivation
stage"): the logical `X^{⊗19}` of `tri19` acts on the grown state as `X^{⊗7}` of `tri7` acts on
the old state. -/
theorem tri19_logicalX_mulVec_grownState (ψ : (Fin 7 → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofX (1 : Fin 19 → F2)) *ᵥ grownState e7to19 pair19 ψ =
      grownState e7to19 pair19 (Pauli.toMatrix (Pauli.ofX (1 : Fin 7 → F2)) *ᵥ ψ) :=
  ofX_mulVec_grownState _ _ _ fun _ => rfl

/-- **Growth carries the logical `Z`** (Gidney–Shutty–Jones, arXiv:2409.17595v1, §"Cultivation
stage"): the logical `Z^{⊗19}` of `tri19` acts on the grown state as `Z^{⊗7}` of `tri7` acts on
the old state. -/
theorem tri19_logicalZ_mulVec_grownState (ψ : (Fin 7 → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ (1 : Fin 19 → F2)) *ᵥ grownState e7to19 pair19 ψ =
      grownState e7to19 pair19 (Pauli.toMatrix (Pauli.ofZ (1 : Fin 7 → F2)) *ᵥ ψ) :=
  ofZ_mulVec_grownState e7to19_injective pair19_involutive pair19_eq_self_iff _ fun _ => rfl

end ColorCode2D
