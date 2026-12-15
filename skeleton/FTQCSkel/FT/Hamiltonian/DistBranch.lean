/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistFine

/-!
# Leaf-faulty runs as combinations of Pauli-instrument runs

This file reduces Lemma 15.7 (p. 312) in Gram form, for leaf-faulty runs of the scheduled tower
with injection, to runs whose faulty locations carry *Pauli instruments*. At a location with
Kraus operators `K(m)` of the Pauli fault `f`, the Pauli instrument `(f, d, e)` is the pair of
operators `b ↦ (-1)^{e b} K_f(b + d)`: the record bit `b`, read with the relabelling `d` and the
sign `e`. Every location operator allowed on a fault path is a linear combination of Pauli
instruments (Theorem 10.1 in operator form, `QCoh.mem_span_skraus`, one record bit at a time).
The fault run is multilinear in the location operators, so it is a finite combination of runs
with Pauli instruments on the same fault path.

Pauli instruments are what the frames of the tower preserve: conjugating one by a Pauli frame
gives the same instrument up to a sign, since `K_f` is a Pauli operator times an ideal Kraus
operator, and the ideal Kraus operators are covariant.

The target form of the Gram form is the predicate `QHam.IsLeafGram`: operators on the bad
leaves of each side, around the ideal level-`0` effect `gR`. It is closed under sums and
scalar multiples, so it passes from Pauli-instrument runs to all fault runs.

## Main definitions

* `QHam.pinstOp`: the Pauli instrument `(f, d, e)` at a location.
* `QHam.pinstM`: Pauli instruments on a fault path, ideal operators elsewhere.
* `QHam.IsLeafGram`: the Gram form of Lemma 15.7 with one bad leaf set per side.

## Main statements

* `QHam.exists_pinst_expansion`: a fault run is a combination of Pauli-instrument runs.
* `QHam.isLeafGram_of_pinst`: the Gram form for Pauli-instrument runs gives it for all runs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 10.1 (Pauli expansion of local errors), Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Pauli instruments -/

section Inst

variable {Out : Type}

/-- **The Pauli instrument `(f, d, e)` at the location `l` of `D`**: on the record bit `b`, the
Kraus operator of the location with the Pauli fault `f` and outcome `b + d`, with the sign
`(-1)^{e b}`. -/
noncomputable def pinstOp (D : STower.Circuit Out) (l : D.L) (g : Fault × Bool × Bool) :
    Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  fun b => (if g.2.2 && b then (-1 : ℂ) else 1) •
    skraus (D.basis l) (D.had l) (D.ph l) (D.dg l) (opOf D l) g.1 (xor b g.2.1)

/-- **Pauli instruments on a fault path**: the instrument `g l` at the locations of `Φ`, the
ideal operators elsewhere. -/
noncomputable def pinstM (D : STower.Circuit Out) (Φ : Finset D.L)
    (g : D.L → Fault × Bool × Bool) : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  fun l => if l ∈ Φ then pinstOp D l (g l) else idealM D l

/-- Pauli instruments on `Φ` are location operators allowed on the fault path `Φ`. -/
theorem pinstM_mem_frames (D : STower.Circuit Out) (Φ : Finset D.L)
    (g : D.L → Fault × Bool × Bool) : pinstM D Φ g ∈ Frames D Φ := by
  intro x hx
  refine ⟨fun hxΦ => ?_, fun hxΦ b => ?_⟩
  · simp only [pinstM, hxΦ, ↓reduceIte]
    exact idealM_eq D hx
  · simp only [pinstM, hxΦ, ↓reduceIte, pinstOp]
    rw [opOf_eq' D hx]
    exact (isLocalMat_skraus_fault _ _ _ _ _ _ _).smul _

/-- **A Kraus operator on one record bit is a combination of two Pauli instruments**: the
operator `K_f(m)` on the record bit `b₀` (zero on the other) is
`½ (f, b₀ + m, 0) + ½ (-1)^{b₀} (f, b₀ + m, 1)`. -/
theorem single_skraus_mem_span (D : STower.Circuit Out) (l : D.L) (b₀ : Bool) (f : Fault)
    (m : Bool) :
    Pi.single b₀ (skraus (D.basis l) (D.had l) (D.ph l) (D.dg l) (opOf D l) f m) ∈
      Submodule.span ℂ (Set.range (pinstOp D l)) := by
  have e : Pi.single b₀ (skraus (D.basis l) (D.had l) (D.ph l) (D.dg l) (opOf D l) f m) =
      (1 / 2 : ℂ) • pinstOp D l (f, xor b₀ m, false) +
        ((if b₀ then -1 else 1) / 2 : ℂ) • pinstOp D l (f, xor b₀ m, true) := by
    funext b
    cases b <;> cases b₀ <;> cases m <;> simp [pinstOp] <;> module
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- **Every location operator allowed on a fault path is a combination of Pauli instruments**
(Theorem 10.1 in operator form, `QCoh.mem_span_skraus`, one record bit at a time). -/
theorem mem_span_pinstOp (D : STower.Circuit Out) (l : D.L)
    {K : Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hK : ∀ b, IsLocalMat (opSupp (opOf D l)) (K b)) :
    K ∈ Submodule.span ℂ (Set.range (pinstOp D l)) := by
  rw [← Finset.univ_sum_single K]
  refine Submodule.sum_mem _ fun b₀ _ => ?_
  have h1 := Submodule.apply_mem_span_image_of_mem_span
    (LinearMap.single ℂ (fun _ : Bool => Matrix (D.Q → F2) (D.Q → F2) ℂ) b₀)
    (mem_span_skraus (D.basis l) (D.had l) (D.ph l) (D.dg l) (opOf D l) false (hK b₀))
  refine Submodule.span_le.mpr ?_ h1
  rintro _ ⟨N, ⟨f, m, -, rfl⟩, rfl⟩
  exact single_skraus_mem_span D l b₀ f m

section Bil

variable {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- The location `l` acting on a family of amplitude vectors, as a bilinear map of its
operators and of the family. -/
noncomputable def slotCB (ι : Type) (l : L) :
    (Bool → Matrix (Q → F2) (Q → F2) ℂ) →ₗ[ℂ] (ι → Cfg L Q → ℂ) →ₗ[ℂ] (ι → Cfg L Q → ℂ) :=
  LinearMap.mk₂ ℂ (fun K v i => slotC l K (v i))
    (fun K K' v => by
      funext i p
      simp [slotC, Matrix.add_apply, add_mul, sum_add_distrib])
    (fun c K v => by
      funext i p
      simp [slotC, Matrix.smul_apply, mul_sum, mul_assoc])
    (fun K v v' => by
      funext i p
      simp [slotC, mul_add, sum_add_distrib])
    (fun c K v => by
      funext i p
      simp [slotC, mul_sum, mul_left_comm])

/-- The bilinear form of a location acts on each member of the family. -/
theorem slotCB_apply (ι : Type) (l : L) (K : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (v : ι → Cfg L Q → ℂ) (i : ι) : slotCB ι l K v i = slotC l K (v i) := rfl

end Bil

/-- A bilinear map sends spans into a submodule containing its values on the generators. -/
theorem apply₂_mem_of_mem_span {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂]
    [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃] (B : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) {s : Set M₁}
    {t : Set M₂} {p : Submodule ℂ M₃} {a : M₁} {b : M₂} (ha : a ∈ Submodule.span ℂ s)
    (hb : b ∈ Submodule.span ℂ t) (h : ∀ a ∈ s, ∀ b ∈ t, B a b ∈ p) : B a b ∈ p := by
  have hab := Submodule.apply_mem_map₂ B ha hb
  rw [Submodule.map₂_span_span] at hab
  refine Submodule.span_le.mpr ?_ hab
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

/-- **Prefix runs are combinations of Pauli-instrument runs.** For a family of location
operators allowed on the fault path `Φ` and a prefix `P` of distinct locations of the program,
the family of runs of `P` from the inputs `ξ i` lies in the span of the families of runs of `P`
with Pauli instruments on `Φ`. -/
theorem runF_mem_span_pinst (D : STower.Circuit Out) (Φ : Finset D.L)
    {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hN : N ∈ Frames D Φ) {ι : Type}
    (ξ : ι → Cfg D.L D.Q → ℂ) :
    ∀ P : List (D.L × Op D.Q), (P.map Prod.fst).Nodup → (∀ x ∈ P, x ∈ D.prog) →
      (fun i => QRead.runF (ξ i) P N) ∈
        Submodule.span ℂ (Set.range fun g i => QRead.runF (ξ i) P (pinstM D Φ g)) := by
  intro P
  induction P using List.reverseRecOn with
  | nil => exact fun _ _ => Submodule.subset_span ⟨fun _ => (0, false, false), rfl⟩
  | append_singleton P x ih =>
    intro hnd hP
    rw [List.map_append, List.nodup_append] at hnd
    have hx : x.1 ∉ P.map Prod.fst := fun h => hnd.2.2 _ h _ (List.mem_singleton_self _) rfl
    have hxp : x ∈ D.prog := hP x (List.mem_append_right _ (List.mem_singleton_self _))
    have hv := ih hnd.1 fun y hy => hP y (List.mem_append_left _ hy)
    have e : ∀ (K : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
        (fun i => QRead.runF (ξ i) (P ++ [x]) K) =
          slotCB ι x.1 (K x.1) fun i => QRead.runF (ξ i) P K := fun K => by
      funext i
      rw [slotCB_apply, QRead.runF_snoc]
    rw [e]
    by_cases hxΦ : x.1 ∈ Φ
    · have hK : ∀ b, IsLocalMat (opSupp (opOf D x.1)) (N x.1 b) := by
        rw [opOf_eq' D hxp]
        exact (hN x hxp).2 hxΦ
      refine apply₂_mem_of_mem_span _ (mem_span_pinstOp D x.1 hK) hv ?_
      rintro _ ⟨h, rfl⟩ _ ⟨g, rfl⟩
      refine Submodule.subset_span ⟨Function.update g x.1 h, ?_⟩
      dsimp only
      rw [e]
      have hP' : ∀ y ∈ P, pinstM D Φ (Function.update g x.1 h) y.1 = pinstM D Φ g y.1 := by
        intro y hy
        have hne : y.1 ≠ x.1 := fun h' => hx (h' ▸ List.mem_map_of_mem hy)
        simp only [pinstM, Function.update_of_ne hne]
      have hx' : pinstM D Φ (Function.update g x.1 h) x.1 = pinstOp D x.1 h := by
        simp only [pinstM, hxΦ, ↓reduceIte, Function.update_self]
      simp only [hx', QRead.runF_congr hP']
    · refine apply₂_mem_of_mem_span _ (Submodule.mem_span_singleton_self (N x.1)) hv ?_
      rintro _ rfl _ ⟨g, rfl⟩
      refine Submodule.subset_span ⟨g, ?_⟩
      dsimp only
      rw [e]
      have hx' : pinstM D Φ g x.1 = N x.1 := by
        simp only [pinstM, hxΦ, ↓reduceIte]
        rw [idealM_eq D hxp, (hN x hxp).1 hxΦ]
      rw [hx']

/-- **A fault run is a combination of Pauli-instrument runs**, with coefficients independent of
the input (Theorem 10.1 in operator form, at each location of the fault path). -/
theorem exists_runF_pinst (D : STower.Circuit Out) (Φ : Finset D.L)
    {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hN : N ∈ Frames D Φ) {ι : Type}
    (ξ : ι → Cfg D.L D.Q → ℂ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (g : Fin m → D.L → Fault × Bool × Bool), ∀ i,
      QRead.runF (ξ i) D.prog N = ∑ j, c j • QRead.runF (ξ i) D.prog (pinstM D Φ (g j)) := by
  obtain ⟨m, c, G, hG⟩ := Submodule.mem_span_set'.mp
    (runF_mem_span_pinst D Φ hN ξ D.prog D.nodup fun _ hx => hx)
  refine ⟨m, c, fun j => (G j).property.choose, fun i => ?_⟩
  have hi := congrFun hG.symm i
  rw [Finset.sum_apply] at hi
  rw [hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, ← (G j).property.choose_spec]

end Inst

/-! ### The Gram form with one bad leaf set per side -/

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The Gram form of Lemma 15.7 with one bad leaf set per side**: the sesquilinear family `G`
of the raw inputs and logical records is `∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`, with `X_i` acting on
the raw qubits of `S₁` and `Y_i` on those of `S₂`. -/
def IsLeafGram (κ' : (compW A M F).C.L → Bool) (S₁ S₂ : Finset (Rm × F.Lv))
    (G : ((Rm × F.Lv → F2) → ℂ) → ((Rm × F.Lv → F2) → ℂ) → ((compW A M F).C.L → Bool) → ℂ) :
    Prop :=
  ∃ (m : ℕ) (X Y : Fin m → Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ),
    (∀ i, IsLocalMat S₁ (X i)) ∧ (∀ i, IsLocalMat S₂ (Y i)) ∧
    ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      G ψ φ κ = ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y i *ᵥ φ))

variable {A M F}

/-- The zero family has the Gram form of Lemma 15.7. -/
theorem isLeafGram_zero (κ' : (compW A M F).C.L → Bool) (S₁ S₂ : Finset (Rm × F.Lv)) :
    IsLeafGram A M F κ' S₁ S₂ (fun _ _ _ => 0) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun _ _ _ => by simp⟩

/-- The Gram form of Lemma 15.7 is closed under sums. -/
theorem IsLeafGram.add {κ' : (compW A M F).C.L → Bool} {S₁ S₂ : Finset (Rm × F.Lv)}
    {G G' : ((Rm × F.Lv → F2) → ℂ) → ((Rm × F.Lv → F2) → ℂ) → ((compW A M F).C.L → Bool) → ℂ}
    (h : IsLeafGram A M F κ' S₁ S₂ G) (h' : IsLeafGram A M F κ' S₁ S₂ G') :
    IsLeafGram A M F κ' S₁ S₂ (fun ψ φ κ => G ψ φ κ + G' ψ φ κ) := by
  obtain ⟨m, X, Y, hX, hY, hG⟩ := h
  obtain ⟨m', X', Y', hX', hY', hG'⟩ := h'
  refine ⟨m + m', Fin.append X X', Fin.append Y Y', fun i => ?_, fun i => ?_,
    fun ψ φ κ => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hX i
    · rw [Fin.append_right]
      exact hX' i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hY i
    · rw [Fin.append_right]
      exact hY' i
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hG, hG']

/-- The Gram form of Lemma 15.7 is closed under scalar multiples. -/
theorem IsLeafGram.smul {κ' : (compW A M F).C.L → Bool} {S₁ S₂ : Finset (Rm × F.Lv)}
    {G : ((Rm × F.Lv → F2) → ℂ) → ((Rm × F.Lv → F2) → ℂ) → ((compW A M F).C.L → Bool) → ℂ}
    (c : ℂ) (h : IsLeafGram A M F κ' S₁ S₂ G) :
    IsLeafGram A M F κ' S₁ S₂ (fun ψ φ κ => c * G ψ φ κ) := by
  obtain ⟨m, X, Y, hX, hY, hG⟩ := h
  refine ⟨m, X, fun i => c • Y i, hX, fun i => (hY i).smul c, fun ψ φ κ => ?_⟩
  simp only [hG, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]

/-- The Gram form of Lemma 15.7 is closed under finite sums. -/
theorem IsLeafGram.sum {κ' : (compW A M F).C.L → Bool} {S₁ S₂ : Finset (Rm × F.Lv)}
    {ι : Type*} (s : Finset ι)
    {G : ι → ((Rm × F.Lv → F2) → ℂ) → ((Rm × F.Lv → F2) → ℂ) → ((compW A M F).C.L → Bool) → ℂ}
    (h : ∀ i ∈ s, IsLeafGram A M F κ' S₁ S₂ (G i)) :
    IsLeafGram A M F κ' S₁ S₂ (fun ψ φ κ => ∑ i ∈ s, G i ψ φ κ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLeafGram_zero κ' S₁ S₂
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (mem_insert_self j s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-! ### Expansion of a fault run into Pauli-instrument runs -/

/-- **A fault run is a finite combination of Pauli-instrument runs** on the same fault path,
with coefficients that do not depend on the raw input (Theorem 10.1 in operator form). -/
theorem exists_pinst_expansion (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (g : Fin m → (jlevelW (compMagic A M F) n).B.L →
      Fault × Bool × Bool), ∀ ψ : (Rm × F.Lv → F2) → ℂ,
      runW A M F n N ψ = ∑ j, c j • runW A M F n (pinstM ((lvn A M F n).slice κ') Φ (g j)) ψ :=
  exists_runF_pinst ((lvn A M F n).slice κ') Φ hN
    fun ψ => QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ ψ)

/-- **From Pauli-instrument runs to all fault runs.** If the decoded Gram forms of all pairs of
Pauli-instrument runs on `Φ` and `Φ'` have the form of Lemma 15.7 on the sets `S₁` and `S₂`, so
do those of all pairs of fault runs on `Φ` and `Φ'`. -/
theorem isLeafGram_of_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L} {S₁ S₂ : Finset (Rm × F.Lv)}
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ')
    (h : ∀ g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool,
      IsLeafGram A M F κ' S₁ S₂ fun ψ φ κ =>
        gramQ (readQ ((lvn A M F n).slice κ'))
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) ψ)
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' g') φ) κ) :
    IsLeafGram A M F κ' S₁ S₂ fun ψ φ κ =>
      gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ := by
  obtain ⟨m, c, g, hg⟩ := exists_pinst_expansion κ' n hN
  obtain ⟨m', c', g', hg'⟩ := exists_pinst_expansion κ' n hN'
  have e : ∀ ψ φ κ, gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ)
      (runW A M F n N' φ) κ = ∑ j, ∑ k, star (c j) * c' k *
        gramQ (readQ ((lvn A M F n).slice κ'))
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ (g j)) ψ)
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' (g' k)) φ) κ := by
    intro ψ φ κ
    rw [hg, hg']
    refine Eq.trans ?_ (gramQ_comb2 _ c c'
      (fun j => runW A M F n (pinstM ((lvn A M F n).slice κ') Φ (g j)) ψ)
      (fun k => runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' (g' k)) φ) κ)
    congr 1 <;> funext p <;> simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [e]
  refine IsLeafGram.sum _ fun j _ => IsLeafGram.sum _ fun k _ => (h (g j) (g' k)).smul _


end QHam
