/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistCoarse

/-!
# The decoded Gram form of leaf-faulty runs: one bad leaf set per side

This file proves Lemma 15.7 (p. 312) in Gram form with the operators of each run on its own bad
leaves. For two fault paths whose level-`0` bad sets are leaves, the decoded Gram form of their
runs is `∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`, where:
* `X_i` acts on the bad leaves of the first path and `Y_i` on those of the second;
* `gR κ' κ` is the ideal level-`0` effect of `κ` on the raw register.

This finer form is needed for the factories. The bad leaves of each path contain no malignant set
of a factory, but their union may contain one; at one round, any two distinct leaves of a factory
form a malignant set. So the form with operators on the union (`QHam.gram_coarse_jlevelW`) does
not determine the outputs of the factories.

The route is through one-sided frames. A path of the level `0` that avoids only the bad leaves of
the first path lifts to a frame of the level `n` along the first run. Along the second run, the
same frame conjugates the location operators of the second path into other location operators on
the same path. Decomposing the coarse operator `∑ X_iᴴ ⊗ Y_i` under the frames trivial on each
side's bad leaves splits it as stated.

A fallback route exists if the conjugated operators at re-preparations are monomial rather than
diagonal. It uses an operator form of the decoder for the leaf rectangles: the decoded run is
`∑_P K₀(P ψ) ⊗ ζ_P`, with junk vectors `ζ_P` independent of `ψ` and of the logical record. That
operator form implies the statement directly.

## Main statements

* `QHam.exists_frame_jlevelW_left`: the one-sided logical frame.
* `QHam.gramW_pmat_left`: the one-sided covariance of the Gram form.
* `QHam.gram_leaf_jlevelW`: the Gram form with one bad leaf set per side.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Section 13.4 (malignant sets of a distillation round).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Frames through a chain avoiding a set of locations, on any fault path -/

section Gen

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

open PFrame

/-- **The frame push through a location with two operators**: if the frame is clean at the cell
of the location and `K b π = ν b (π' K' (b + a))` for both outcomes `b`, then the location with
the operators `K` after the frame is the frame `U.next l a ν π'` after the location with the
operators `K'`. -/
theorem slotC_act₂ {U : PFrame L Q} {l : L} (hU : U.Clean l)
    (K K' : Bool → Matrix (Q → F2) (Q → F2) ℂ) (a : Bool) (ν : Bool → ℂ) (π' : Pauli Q)
    (h : ∀ b, K b * Pauli.toMatrix U.pauli = ν b • (Pauli.toMatrix π' * K' (b + a)))
    (ξ : Cfg L Q → ℂ) : slotC l K (U.act ξ) = (U.next l a ν π').act (slotC l K' ξ) := by
  funext p
  obtain ⟨s, x⟩ := p
  rw [slotC_eq_mulVec, act, ph_next hU.2]
  simp only [act, slotC_eq_mulVec]
  rw [ph_update_of_clean hU.2]
  have e1 : (fun y => U.ph s * (Pauli.toMatrix U.pauli *ᵥ fun y' =>
      ξ (Function.update s l false + U.flip, y')) y) =
      U.ph s • (Pauli.toMatrix U.pauli *ᵥ fun y' => ξ (Function.update (s + U.flip) l false, y'))
      := by
    funext y
    rw [update_add_of_false hU.1]
    rfl
  have e2 : (fun y => (K' ((s + (U.next l a ν π').flip) l) *ᵥ fun y' =>
      ξ (Function.update (s + (U.next l a ν π').flip) l false, y')) y) =
      (K' (s l + a) *ᵥ fun y' => ξ (Function.update (s + U.flip) l false, y')) := by
    have h1 : (s + (U.next l a ν π').flip) l = s l + a := by
      simp [next]
    have h2 : Function.update (s + (U.next l a ν π').flip) l false =
        Function.update (s + U.flip) l false := by
      funext l'
      by_cases h : l' = l
      · subst h
        simp
      · simp [next, Function.update_of_ne h]
    rw [h1, h2]
  rw [e1, e2, mulVec_smul, mulVec_mulVec, mulVec_mulVec, h (s l), smul_mulVec, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring_nf
  rfl

omit [Fintype L] [DecidableEq L] in
/-- The entries of `π' N π†` for Pauli operators `π`, `π'`. -/
theorem toMatrix_mul_mul_conj_apply (π π' : Pauli Q) (N : Matrix (Q → F2) (Q → F2) ℂ)
    (t s : Q → F2) :
    (Pauli.toMatrix π' * N * (Pauli.toMatrix π)ᴴ) t s =
      Complex.I ^ π'.phase.val * sg (π'.z ⬝ᵥ (t + π'.x)) * N (t + π'.x) (s + π.x) *
        star (Complex.I ^ π.phase.val * sg (π.z ⬝ᵥ (s + π.x))) := by
  have e : ∀ (a y : Q → F2), (a = y + π'.x ↔ y = a + π'.x) := fun a y => by
    constructor
    · rintro rfl
      rw [vec_add_add_self]
    · rintro rfl
      rw [vec_add_add_self]
  have e' : ∀ (a y : Q → F2), (a = y + π.x ↔ y = a + π.x) := fun a y => by
    constructor
    · rintro rfl
      rw [vec_add_add_self]
    · rintro rfl
      rw [vec_add_add_self]
  simp only [Matrix.mul_apply, conjTranspose_apply, Pauli.toMatrix_apply, e, e', ite_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [sum_eq_single (s + π.x) (fun y _ hy => by rw [ite_eq_right hy, star_zero, mul_zero])
    (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
  rfl

omit [Fintype L] [DecidableEq L] in
/-- **Conjugating a local matrix by two Pauli operators that agree off its support** gives a
matrix on the same support: `π' N π†` acts on `S` if `N` does and `π`, `π'` have the same bits
off `S`. -/
theorem isLocalMat_toMatrix_mul_mul {S : Finset Q} {N : Matrix (Q → F2) (Q → F2) ℂ}
    (hN : IsLocalMat S N) {π π' : Pauli Q} (hx : ∀ q ∉ S, π'.x q = π.x q)
    (hz : ∀ q ∉ S, π'.z q = π.z q) :
    IsLocalMat S (Pauli.toMatrix π' * N * (Pauli.toMatrix π)ᴴ) := by
  refine ⟨fun t s ⟨q, hq, hts⟩ => ?_, fun t s w hw => ?_⟩
  · rw [toMatrix_mul_mul_conj_apply, hN.1 _ _ ⟨q, hq, fun h => hts ?_⟩, mul_zero, zero_mul]
    have := congrArg (· + π.x q) h
    simp only [Pi.add_apply, hx q hq] at this
    rwa [add_assoc, add_assoc, F2.add_self, add_zero, add_zero] at this
  · have hd : π'.z ⬝ᵥ w = π.z ⬝ᵥ w := by
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : q ∈ S
      · rw [hw q hq, mul_zero, mul_zero]
      · rw [hz q hq]
    rw [toMatrix_mul_mul_conj_apply, toMatrix_mul_mul_conj_apply, add_right_comm t,
      add_right_comm s, hN.2 _ _ w hw, dotProduct_add π'.z (t + π'.x) w,
      dotProduct_add π.z (s + π.x) w, sg_add, sg_add, hd, star_mul', star_mul', star_mul']
    simp only [star_sg]
    calc _ = Complex.I ^ π'.phase.val * sg (π'.z ⬝ᵥ (t + π'.x)) * N (t + π'.x) (s + π.x) *
          (star (Complex.I ^ π.phase.val) * sg (π.z ⬝ᵥ (s + π.x))) *
            (sg (π.z ⬝ᵥ w) * sg (π.z ⬝ᵥ w)) := by ring
      _ = _ := by rw [sg_mul_self, mul_one]

omit [Fintype L] [DecidableEq L] [Fintype Q] in
/-- **A symplectic step changes the bits only on the qubits of its location.** -/
theorem sstep_off {β h p : Bool} {op : Op Q} {w w' : (Q → F2) × (Q → F2)} {a : Bool}
    (hs : SStep β h p op w w' a) : ∀ j ∉ opSupp op, w'.1 j = w.1 j ∧ w'.2 j = w.2 j := by
  intro j hj
  cases op with
  | prep q => exact hs.2.1 j fun e => hj (by simp [opSupp, e])
  | meas q => exact hs.2.1 j fun e => hj (by simp [opSupp, e])
  | cnot c t hct =>
    obtain ⟨-, rfl⟩ := hs
    have hc : j ≠ c := fun e => hj (by simp [opSupp, e])
    have ht : j ≠ t := fun e => hj (by simp [opSupp, e])
    cases β <;> simp [cxz, Function.update_of_ne hc, Function.update_of_ne ht]
  | wait q =>
    obtain ⟨-, rfl⟩ := hs
    have hq : j ≠ q := fun e => hj (by simp [opSupp, e])
    split_ifs <;> simp [sxz, hxz, Function.update_of_ne hq]

end Gen

section Chain

variable {Out : Type}

open PFrame

/-- **One step of a chain avoiding `A`, on a fault run of any fault path `Φ'`**: the location
with the operators `M' x.1` of a fault run on `Φ'`, conjugated by the step, is a location with
operators `K` allowed on `Φ'` at `x`. At a location of `A` the frame commutes with `M' x.1`; at
an ideal location `K` is ideal; at a faulty location outside `A`,
`K b = ν b π' M' x.1 (b + a) π†`, local since the step changes the frame only on the qubits of
the location. -/
theorem exists_slotC_act_of_astep (D : STower.Circuit Out) {A Φ' : Finset D.L}
    {M' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM' : M' ∈ Frames D Φ')
    {x : D.L × Op D.Q} (hx : x ∈ D.prog) {U W : PFrame D.L D.Q} (hs : AStep D A x U W) :
    ∃ K : Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ, (x.1 ∉ Φ' → K = idealK D x) ∧
      (x.1 ∈ Φ' → ∀ b, IsLocalMat (opSupp x.2) (K b)) ∧
      ∀ ξ, slotC x.1 K (U.act ξ) = W.act (slotC x.1 (M' x.1) ξ) := by
  obtain ⟨hA, hnA⟩ := hs
  have hloc : ∀ b, IsLocalMat (opSupp x.2) (M' x.1 b) := fun b => by
    by_cases hxΦ : x.1 ∈ Φ'
    · exact (hM' x hx).2 hxΦ b
    · rw [(hM' x hx).1 hxΦ]
      exact isLocalMat_skraus _ _ _ _ _ _
  by_cases hxA : x.1 ∈ A
  · obtain ⟨hc, htr, rfl⟩ := hA hxA
    refine ⟨M' x.1, (hM' x hx).1, (hM' x hx).2,
      fun ξ => slotC_act₂ hc _ _ false (fun _ => 1) U.pauli (fun b => ?_) ξ⟩
    rw [isLocalMat_mul_toMatrix (hloc b) htr, one_smul, QCoh.bool_add_false]
  · obtain ⟨a, ν, π', hc, hν, hK, rfl⟩ := hnA hxA
    by_cases hxΦ : x.1 ∈ Φ'
    · have hoff := sstep_off (sstep_of_fstep (d := D.dg x.1) ⟨a, ν, π', hc, hν, hK, rfl⟩)
      refine ⟨fun b => ν b • (Pauli.toMatrix π' * M' x.1 (b + a) * (Pauli.toMatrix U.pauli)ᴴ),
        fun h => absurd hxΦ h, fun _ b => (isLocalMat_toMatrix_mul_mul (hloc _)
          (fun q hq => (hoff q hq).1) (fun q hq => (hoff q hq).2)).smul _,
        fun ξ => slotC_act₂ hc _ _ a ν π' (fun b => ?_) ξ⟩
      have hu := mem_unitaryGroup_iff'.mp (Pauli.toMatrix_mem_unitaryGroup U.pauli)
      rw [smul_mul, Matrix.mul_assoc, ← star_eq_conjTranspose, hu, Matrix.mul_one]
    · refine ⟨M' x.1, (hM' x hx).1, fun h => absurd h hxΦ, fun ξ => ?_⟩
      rw [(hM' x hx).1 hxΦ]
      exact slotC_act₂ hc _ _ a ν π' hK ξ

/-- **A chain avoiding `A` carries the fault runs of any fault path `Φ'` to fault runs of `Φ'`**:
pushing the first frame of the chain through the program with the operators `M''` gives the last
frame after the program with the operators `M'`, for some `M''` allowed on `Φ'`. -/
theorem exists_frames_of_achain (D : STower.Circuit Out) {A Φ' : Finset D.L}
    {M' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM' : M' ∈ Frames D Φ') :
    ∀ {P : List (D.L × Op D.Q)} {U V : PFrame D.L D.Q}, AChain D A P U V →
      (∀ x ∈ P, x ∈ D.prog) → (P.map Prod.fst).Nodup →
      ∃ M'' ∈ Frames D Φ', ∀ ξ, P.foldl (fun ξ x => slotC x.1 (M'' x.1) ξ) (U.act ξ) =
        V.act (P.foldl (fun ξ x => slotC x.1 (M' x.1) ξ) ξ)
  | [], U, V, h, _, _ => ⟨M', hM', fun ξ => by
      change U = V at h
      subst h
      rfl⟩
  | x :: P, U, V, ⟨W, hs, hP⟩, hsub, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hx := hsub x List.mem_cons_self
    obtain ⟨K, hK1, hK2, hK⟩ := exists_slotC_act_of_astep D hM' hx hs
    obtain ⟨M₁, hM₁, h₁⟩ := exists_frames_of_achain D hM' hP
      (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd.2
    refine ⟨Function.update M₁ x.1 K, fun y hy => ?_, fun ξ => ?_⟩
    · by_cases hyx : y.1 = x.1
      · obtain rfl := List.inj_on_of_nodup_map D.nodup hy hx hyx
        rw [Function.update_self]
        exact ⟨hK1, hK2⟩
      · rw [Function.update_of_ne hyx]
        exact hM₁ y hy
    · simp only [List.foldl_cons]
      rw [Function.update_self, hK ξ, ← h₁]
      refine List.foldl_ext _ _ _ fun ξ' y hy => ?_
      rw [Function.update_of_ne fun e => hnd.1 (by rw [← e]; exact List.mem_map_of_mem hy)]

end Chain

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **A one-sided logical frame through the level `n`.** Let a path of the slice `κ'` of the
level `0`, from the raw frame `u`, avoid the level-`0` bad set of a fault path `Φ`. Then one
monomial symmetry `V` of the configurations of the level `n` does all of:
* it shifts the decoded record by the record flip of the path;
* it maps the fault run on `Φ` from `ψ` to that from `X^{u.1} Z^{u.2} ψ`;
* it maps the fault run on any `Φ'` from `φ` to the fault run on `Φ'` from `X^{u.1} Z^{u.2} φ`,
  with location operators conjugated by `V`. -/
theorem exists_frame_jlevelW_left (κ' : (compW A M F).C.L → Bool)
    {Ψ₀ : Finset (compW A M F).C.L} {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q}
    {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ Ψ₀)
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ) :
    ∃ V : PFrame (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q,
      (∀ l b, star (V.cph l b) * V.cph l b = 1) ∧
      (∀ p, readQ ((lvn A M F n).slice κ') (V.shiftE p) =
        readQ ((lvn A M F n).slice κ') p +
          (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) ∧
      (∀ ψ, runW A M F n N (pmat u.1 u.2 *ᵥ ψ) = V.act (runW A M F n N ψ)) ∧
      ∀ (Φ' : Finset (jlevelW (compMagic A M F) n).B.L) (N' : (jlevelW (compMagic A M F) n).B.L →
          Bool → Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
            ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ),
        N' ∈ Frames ((lvn A M F n).slice κ') Φ' →
        ∃ N'' ∈ Frames ((lvn A M F n).slice κ') Φ',
          ∀ φ, V.act (runW A M F n N' φ) = runW A M F n N'' (pmat u.1 u.2 *ᵥ φ) := by
  obtain ⟨W₀, W', F', hlog, hs, hdec⟩ := liftW A M F κ' Ψ₀ u wf Fl hpath n Φ Φ
    (union_subset hΦ hΦ)
  set U : PFrame (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q :=
    ⟨0, fun _ _ => 1, ⟨W₀.1, W₀.2, 0⟩⟩ with hU
  obtain ⟨V, hV, -, -, hfl⟩ := exists_achain_of_spath ((lvn A M F n).slice κ')
    (lvn A M F n).B.prog U W' F' (lvn A M F n).B.nodup (fun _ _ => ⟨rfl, rfl⟩) hs
  have hsub : ∀ x ∈ (lvn A M F n).B.prog, x ∈ ((lvn A M F n).slice κ').prog := fun _ h => h
  have hcph : ∀ l b, star (V.cph l b) * V.cph l b = 1 :=
    chain_cph_unit (chain_of_achain _ (idealM_mem_frames _ ∅) (empty_subset _) hV hsub)
      fun _ _ => by simp [hU]
  have hstart : ∀ ψ, U.act (QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ ψ)) =
      QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ (pmat u.1 u.2 *ᵥ ψ)) := fun ψ => by
    rw [act_cfgOf' U rfl fun _ _ => rfl, ← hlog ψ]
    rfl
  refine ⟨V, hcph, fun p => ?_, fun ψ => ?_, fun Φ' N' hN' => ?_⟩
  · obtain ⟨s, x⟩ := p
    have e := (regRec_add (lvn A M F n).B.prog s V.flip).trans
      (congrArg (regRec (lvn A M F n).B.prog s + ·) (regRec_congr _ fun y hy => hfl y hy))
    exact (congrArg ((lvn A M F n).roK κ') e).trans (hdec _)
  · exact (congrArg (fun ξ₀ => List.foldl _ ξ₀ _) (hstart ψ)).symm.trans
      (foldl_slotC_act N _ U V _ (chain_of_achain _ hN subset_union_left hV hsub))
  · obtain ⟨N'', hN'', h⟩ := exists_frames_of_achain _ hN' hV hsub (lvn A M F n).B.nodup
    exact ⟨N'', hN'', fun φ => (h _).symm.trans
      (congrArg (fun ξ₀ => List.foldl _ ξ₀ _) (hstart φ))⟩

/-- **One-sided covariance of the decoded Gram form.** For a path of the level `0` from the raw
frame `u` that avoids the bad leaves of `Φ`, with record flip `t`, and for any fault path `Φ'`:
each run on `Φ'` has a partner run on `Φ'` such that the Gram form at `κ` of the runs from
`X^{u.1} Z^{u.2} ψ` and `X^{u.1} Z^{u.2} φ` (the second with the partner operators) is the
Gram form at `κ + t` of the runs from `ψ` and `φ`. -/
theorem gramW_pmat_left (κ' : (compW A M F).C.L → Bool)
    {Ψ₀ : Finset (compW A M F).C.L} {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q}
    {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ Ψ₀)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    ∃ N'' ∈ Frames ((lvn A M F n).slice κ') Φ', ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ)
      (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N (pmat u.1 u.2 *ᵥ ψ))
          (runW A M F n N'' (pmat u.1 u.2 *ᵥ φ)) κ =
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ)
          (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) := by
  obtain ⟨V, hc, hsh, h1, h2⟩ := exists_frame_jlevelW_left A M F κ' hpath n hΦ hN
  obtain ⟨N'', hN'', h3⟩ := h2 Φ' N' hN'
  refine ⟨N'', hN'', fun ψ φ κ => ?_⟩
  rw [h1, ← h3, PFrame.act_eq_mono, PFrame.act_eq_mono]
  exact gramQ_symm _ V.shiftE V.mono (PFrame.star_mul_self_mono hc) _ hsh _ _ κ

-- SKEL unit=g15.dist_fine size=L route=gram_coarse_jlevelW split by gramW_pmat_left on each side
/-- **Lemma 15.7 in Gram form for leaf-faulty runs, one bad leaf set per side.** For two fault
paths of the level `n` whose level-`0` bad sets are leaves, there are operators `X_i` on the raw
qubits of the bad leaves of the first and `Y_i` on those of the second such that, for all raw
inputs and logical records, the decoded Gram form of the runs is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. -/
theorem gram_leaf_jlevelW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    ∃ (m : ℕ) (X Y : Fin m → Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ),
      (∀ i, IsLocalMat (leafBad A M F n Φ) (X i)) ∧
      (∀ i, IsLocalMat (leafBad A M F n Φ') (Y i)) ∧
      ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ =
          ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y i *ᵥ φ)) := by
  sorry

end QHam
